# L7, encoder chunks, part 14: the chunks' tiling evidence EV over
# chunks2's ckL (k counting down) from each chunk's CPK (entile6's
# arithmetic, CK2, HEND, PSEG) and a list of per-chunk DFH inputs (PCK).
# See PROOF-PLAN.md (Encoder chunks, part 5).
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/divmod.bend as DM
import ../../proof-kit/arith.bend as Arith
import ./lz77.bend as L
import ./lzt.bend as T
import ./lzp.bend as P
import ./lzs.bend as S
import ./lzl.bend as Z
import ../../proof-kit/lists.bend as Lk
import ./concat.bend as Cn
import ./ubits.bend as U
import ./tables.bend as Tb
import ./writer.bend as Wr
import ./enbk.bend as Eb
import ./enloop.bend as El
import ./enstart.bend as Es
import ./enfuel2.bend as Fu2
import ./enhist.bend as Eh
import ./entile2.bend as E2
import ./entile3.bend as E3
import ./entile6.bend as E6
import ./chunks.bend as C
import ./chunks2.bend as C2
import ../deflate.bend as D
import ../../proof-kit/nat.bend as Nt

# chunk k's DFH (df_1 on each of its blocks, writer depth bound dm)
def WK(+k: U32, +n: U32, +count: U32, +S: Arr.D.BT, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool, +dm: Nat, +Q: Nat) -> Data:
  El.DFH(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) : U32) - (C.cs(0, k) - C.cb(0, k) : U32)) / 256 + 4 : U32)), False{}, Eb.semit(El.mpass(slow, U32.to_nat(((C.ce(0, n, k) - C.cb(0, k) : U32) - (C.cs(0, k) - C.cb(0, k) : U32) + 4 : U32)), 17n, C.cpT(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat(0)), (C.ce(0, n, k) - C.cb(0, k) : U32), lazy, nice, ch, Z.MZ{T.iloop(U32.to_nat(C.cd(0, k)), 17n, C.cpT(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat(0)), Pk.Zt(17n), Pk.Zt(15n), ((C.cs(0, k) - C.cb(0, k) : U32) - C.cd(0, k) : U32), (C.ce(0, n, k) - C.cb(0, k) : U32)), S.TS{[], Pk.Zt(4n), D.ts_mk(slow)}, (C.cs(0, k) - C.cb(0, k) : U32), 0, 0, 0, U32.is_ge((C.cs(0, k) - C.cb(0, k) : U32), (C.ce(0, n, k) - C.cb(0, k) : U32)), U32.is_ge((C.cs(0, k) - C.cb(0, k) : U32), (C.ce(0, n, k) - C.cb(0, k) : U32))}), (C.ce(0, n, k) - C.cb(0, k) : U32)), slow, U32.to_nat(((C.ce(0, n, k) - C.cb(0, k) : U32) - (C.cs(0, k) - C.cb(0, k) : U32) + 4 : U32)), 17n, Es.kE(slow), C.cpT(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat(0)), (C.ce(0, n, k) - C.cb(0, k) : U32), lazy, nice, ch, (True{} && U32.is_eq((k + 1 : U32), count)), 16n, dm, Q, U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32)), Z.MZ{T.iloop(U32.to_nat(C.cd(0, k)), 17n, C.cpT(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat(0)), Pk.Zt(17n), Pk.Zt(15n), ((C.cs(0, k) - C.cb(0, k) : U32) - C.cd(0, k) : U32), (C.ce(0, n, k) - C.cb(0, k) : U32)), S.TS{[], Pk.Zt(4n), D.ts_mk(slow)}, (C.cs(0, k) - C.cb(0, k) : U32), 0, 0, 0, U32.is_ge((C.cs(0, k) - C.cb(0, k) : U32), (C.ce(0, n, k) - C.cb(0, k) : U32)), U32.is_ge((C.cs(0, k) - C.cb(0, k) : U32), (C.ce(0, n, k) - C.cb(0, k) : U32))}, Wr.AW{[], 65536, 0, 0, 0}, 0n)

# chunks k, k - 1, .., down m of them: their DFHs
def PCK(m: Nat, +k: U32, +n: U32, +count: U32, +S: Arr.D.BT, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool, +dm: Nat, +Q: Nat) -> Data:
  match m:
    case 0n:
      {0n == 0n : Nat}
    case 1n+p:
      Sigma<&2, &2, WK(k, n, count, S, lazy, nice, ch, slow, dm, Q), _ => PCK(p, (k - 1 : U32), n, count, S, lazy, nice, ch, slow, dm, Q)>

# Exported: chunk k (starting at A = k C) as CP
def CPK(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}, +count: U32, +S: Arr.D.BT, +A: Nat, +hA: {A == Nat.mul(U32.to_nat(k), U32.to_nat(253952)) : Nat}, +lx: Bool, +hl: {(True{} && U32.is_eq((k + 1 : U32), count)) == lx : Bool}, +good: U32, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool, +Q: Nat,
    +dm: Nat, +hdm: {Nat.is_lt(dm, 16n) == False{} : Bool}, +hdm4: {Nat.is_lt(4n+dm, 32n) == True{} : Bool}, +h36: {Nat.is_lt(36n, Lk.Bd(dm)) == True{} : Bool}, +hD: {Tb.chk(Tb.KD{}, U32.to_nat(32768), 1) == True{} : Bool},
    +w: WK(k, n, count, S, lazy, nice, ch, slow, dm, Q))
    -> E2.CP(C.CkD{C.cpT(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat(0)), (C.cs(0, k) - C.cb(0, k) : U32), (C.ce(0, n, k) - C.cb(0, k) : U32), C.cd(0, k), (True{} && U32.is_eq((k + 1 : U32), count))}, 23n, S, A, U32.to_nat(C.ce(0, n, k)), lx, good, lazy, nice, ch, slow, Q):
  +G = P.pre(23n, S, U32.to_nat(C.cb(0, k)))
  +eA = Equal.trans(List<&2, U32>, P.pre(23n, S, A), P.pre(23n, S, Nat.add(U32.to_nat(C.cb(0, k)), U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32)))), Cn.lapp(P.pre(17n, C.cpT(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat(0)), U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32))), G),
    Equal.cong(Nat, List<&2, U32>, z => P.pre(23n, S, z), A, Nat.add(U32.to_nat(C.cb(0, k)), U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32))), Equal.trans(Nat, A, Nat.mul(U32.to_nat(k), U32.to_nat(253952)), Nat.add(U32.to_nat(C.cb(0, k)), U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32))), hA, Equal.sym(Nat, Nat.add(U32.to_nat(C.cb(0, k)), U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32))), Nat.mul(U32.to_nat(k), U32.to_nat(253952)), E6.eAS(k, n, hS)))),
    Eh.PSEG(U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32)), k, n, hS, S, E6.QNW(k, n, hS, U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32)), E6.SLN(k, n, hS))))
  +eE = Equal.trans(List<&2, U32>, P.pre(23n, S, U32.to_nat(C.ce(0, n, k))), P.pre(23n, S, Nat.add(U32.to_nat(C.cb(0, k)), U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)))), Cn.lapp(P.pre(17n, C.cpT(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat(0)), U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32))), G),
    Equal.cong(Nat, List<&2, U32>, z => P.pre(23n, S, z), U32.to_nat(C.ce(0, n, k)), Nat.add(U32.to_nat(C.cb(0, k)), U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32))), Equal.sym(Nat, Nat.add(U32.to_nat(C.cb(0, k)), U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32))), U32.to_nat(C.ce(0, n, k)), E6.eAE(k, n, hS))),
    Eh.PSEG(U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)), k, n, hS, S, E6.QNW(k, n, hS, U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)), Nt.le.refl(U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32))))))
  +h = C.cpT.perf(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat(0), Pk.Zt.perf(17n))
  +hM = E6.HM(k, n, hS, S)
  +hend = Fu2.HEND(slow, 17n, C.cpT(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat(0)), (C.ce(0, n, k) - C.cb(0, k) : U32), lazy, nice, ch, U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)), El.kc(slow), 19n, h, {==}, {==}, {==}, {==}, E6.HNB(k, n, hS), E6.HZ(k, n, hS), Es.KEC(slow), hD, (C.cs(0, k) - C.cb(0, k) : U32), T.iloop(U32.to_nat(C.cd(0, k)), 17n, C.cpT(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat(0)), Pk.Zt(17n), Pk.Zt(15n), ((C.cs(0, k) - C.cb(0, k) : U32) - C.cd(0, k) : U32), (C.ce(0, n, k) - C.cb(0, k) : U32)), E6.SLN(k, n, hS), Arr.BP.and.l(T.tle2(U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32)), T.iloop(U32.to_nat(C.cd(0, k)), 17n, C.cpT(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat(0)), Pk.Zt(17n), Pk.Zt(15n), ((C.cs(0, k) - C.cb(0, k) : U32) - C.cd(0, k) : U32), (C.ce(0, n, k) - C.cb(0, k) : U32))), P.mperf(T.iloop(U32.to_nat(C.cd(0, k)), 17n, C.cpT(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat(0)), Pk.Zt(17n), Pk.Zt(15n), ((C.cs(0, k) - C.cb(0, k) : U32) - C.cd(0, k) : U32), (C.ce(0, n, k) - C.cb(0, k) : U32))), hM), Arr.BP.and.r(T.tle2(U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32)), T.iloop(U32.to_nat(C.cd(0, k)), 17n, C.cpT(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat(0)), Pk.Zt(17n), Pk.Zt(15n), ((C.cs(0, k) - C.cb(0, k) : U32) - C.cd(0, k) : U32), (C.ce(0, n, k) - C.cb(0, k) : U32))), P.mperf(T.iloop(U32.to_nat(C.cd(0, k)), 17n, C.cpT(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat(0)), Pk.Zt(17n), Pk.Zt(15n), ((C.cs(0, k) - C.cb(0, k) : U32) - C.cd(0, k) : U32), (C.ce(0, n, k) - C.cb(0, k) : U32))), hM))
  (hl, (G, (eA, (eE, E3.CK2(C.cpT(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat(0)), 17n, h, {==}, {==}, (C.cs(0, k) - C.cb(0, k) : U32), (C.ce(0, n, k) - C.cb(0, k) : U32), C.cd(0, k), (True{} && U32.is_eq((k + 1 : U32), count)), good, lazy, nice, ch, slow, E6.HB(k, n, hS), U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)), El.kc(slow), 19n, {==}, {==}, E6.HNB(k, n, hS), E6.HZ(k, n, hS), Es.KEC(slow), hD, Q, dm, hdm, hdm4, h36, E6.SLN(k, n, hS), hM, hend, w)))))

