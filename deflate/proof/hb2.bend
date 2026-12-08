# Output length bound, part 2: one chunk's Sink holds fewer than Bd(dm) +
# 11 bytes, where dm is the writer depth bound of its blocks' DFH: from
# BKL's final writer af (wi at dm), CKV reads the Sink's bits back as
# view(cka af) then the pad, hb1's BV counts them (at most 8 hn(af) + 87)
# and hn(af) <= Bd(dm) (entile3's hn.le). LK2 takes entile3's CK2's inputs,
# LKK entile7's CPK's (chunk k of compress's list). See PROOF-PLAN.md
# (Output bound).
import Base
import ./spec.bend as Sp
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ./sink.bend as Sk
import ./writer.bend as Wr
import ./lzt.bend as T
import ./lzp.bend as P
import ./lzs.bend as S
import ./lzl.bend as Z
import ./topa.bend as Ta
import ./tables.bend as Tb
import ../../proof-kit/divmod.bend as DM
import ./enbk.bend as Eb
import ./enloop.bend as El
import ./enchk.bend as Ek
import ./enstart.bend as Es
import ./enfuel2.bend as Fu2
import ./entile.bend as Et
import ./entile3.bend as E3
import ./entile6.bend as E6
import ./entile7.bend as E7
import ./chunks.bend as C
import ./chunks2.bend as C2
import ./hb1.bend as H1b
import ../roundtrip.bend as R
import ../deflate.bend as D
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL
import ../../proof-kit/nat.bend as Nt

# the chunk's bytes from BKL's final writer af (sound at dm)
def LKA(+t: Arr.D.BT, +d: Nat, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +start: U32, +n: U32, +dd: U32, +last: Bool, +good: U32, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool,
    +hb: {T.ib(U32.to_nat(dd), d, (start - dd : U32), n) == True{} : Bool}, +dm: Nat, +hdm4: {Nat.is_lt(4n+dm, 32n) == True{} : Bool}, +h36: {Nat.is_lt(36n, Lk.Bd(dm)) == True{} : Bool}, +af: Wr.AW,
    +ebw: {D.bk_bw(D.bk_loop(U32.to_nat(((n - start) / 256 + 4 : U32)), D.Bk{Z.lzr(t, 1n+Es.kE(slow), n, Z.MZ{T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n), S.TS{[], Pk.Zt(4n), D.ts_mk(slow)}, start, 0, 0, 0, U32.is_ge(start, n), U32.is_ge(start, n)}), Wr.real(16n, Wr.AW{[], 65536, 0, 0, 0}, False{}), False{}}, D.Cf{good, lazy, nice, ch, slow}, last, (n - start + 4 : U32))) == Wr.real(16n, af, False{}) : D.Bw},
    +hw: {Wr.wi(16n, af, dm) == True{} : Bool})
    -> {Nat.is_lt(Pk.lenn(BL.sink_onto(D.ck_run_at(Arr.AR.toArr(t), start, n, dd, last, D.Cf{good, lazy, nice, ch, slow}), [])), Nat.add(Lk.Bd(dm), 11n)) == True{} : Bool}:
  +H = Sk.hn(Wr.aw.h(af))
  +H1 = Nat.is_lt(Nat.add(4n, Nat.add(16n, Sk.hn(Wr.aw.h(Ek.cka(16n, af, last))))), Lk.Bd(2n+dm))
  +H2 = Nat.is_lt(Nat.add(36n, H), Lk.Bd(2n+dm))
  +ro = E3.ROOM(af, last, dm, hw, hdm4, h36)
  +hw2 = E3.wi.s(16n, af, 1n+dm, E3.wi.s(16n, af, dm, hw))
  +X = Sp.app(Wr.aw.view(Ek.cka(16n, af, last)), Sp.zeros(Wr.padb(U32.to_nat(Wr.aw.cnt(Wr.drain(16n, Ek.cka(16n, af, last)))))))
  +ev = Et.CKV(t, d, h, hd, start, n, dd, last, good, lazy, nice, ch, slow, hb, 2n+dm, af, ebw, hw2, hdm4, Arr.BP.and.l(H1, H2, ro), Arr.BP.and.r(H1, H2, ro))
  +e = Equal.trans(Nat, Ta.d8(Pk.lenn(BL.sink_onto(D.ck_run_at(Arr.AR.toArr(t), start, n, dd, last, D.Cf{good, lazy, nice, ch, slow}), []))), Sp.blen(Sp.bbits(BL.sink_onto(D.ck_run_at(Arr.AR.toArr(t), start, n, dd, last, D.Cf{good, lazy, nice, ch, slow}), []))), Sp.blen(X),
    Equal.sym(Nat, Sp.blen(Sp.bbits(BL.sink_onto(D.ck_run_at(Arr.AR.toArr(t), start, n, dd, last, D.Cf{good, lazy, nice, ch, slow}), []))), Ta.d8(Pk.lenn(BL.sink_onto(D.ck_run_at(Arr.AR.toArr(t), start, n, dd, last, D.Cf{good, lazy, nice, ch, slow}), []))), Ta.blen.bb(BL.sink_onto(D.ck_run_at(Arr.AR.toArr(t), start, n, dd, last, D.Cf{good, lazy, nice, ch, slow}), []))),
    Equal.cong(List<&2, Bool>, Nat, l => Sp.blen(l), Sp.bbits(BL.sink_onto(D.ck_run_at(Arr.AR.toArr(t), start, n, dd, last, D.Cf{good, lazy, nice, ch, slow}), [])), X, ev))
  +h1 = C2.le.rw(Ta.d8(Pk.lenn(BL.sink_onto(D.ck_run_at(Arr.AR.toArr(t), start, n, dd, last, D.Cf{good, lazy, nice, ch, slow}), []))), Sp.blen(X), Nat.add(Ta.d8(H), 87n), e, H1b.BV(af, last, dm, hw, hdm4, h36))
  +eR = Equal.trans(Nat, Ta.d8(Nat.add(H, 11n)), Nat.add(Ta.d8(H), Ta.d8(11n)), 1n+Nat.add(Ta.d8(H), 87n), Ta.d8.add(H, 11n), Arr.C4.Nat.add_succ(Ta.d8(H), 87n))
  +h2 = Equal.trans(Bool, Nat.is_lt(Ta.d8(Pk.lenn(BL.sink_onto(D.ck_run_at(Arr.AR.toArr(t), start, n, dd, last, D.Cf{good, lazy, nice, ch, slow}), []))), Ta.d8(Nat.add(H, 11n))), Nat.is_lt(Ta.d8(Pk.lenn(BL.sink_onto(D.ck_run_at(Arr.AR.toArr(t), start, n, dd, last, D.Cf{good, lazy, nice, ch, slow}), []))), 1n+Nat.add(Ta.d8(H), 87n)), True{},
    Equal.cong(Nat, Bool, x => Nat.is_lt(Ta.d8(Pk.lenn(BL.sink_onto(D.ck_run_at(Arr.AR.toArr(t), start, n, dd, last, D.Cf{good, lazy, nice, ch, slow}), []))), x), Ta.d8(Nat.add(H, 11n)), 1n+Nat.add(Ta.d8(H), 87n), eR), h1)
  DM.lt.le(Pk.lenn(BL.sink_onto(D.ck_run_at(Arr.AR.toArr(t), start, n, dd, last, D.Cf{good, lazy, nice, ch, slow}), [])), Nat.add(H, 11n), Nat.add(Lk.Bd(dm), 11n), H1b.d8.lt(Pk.lenn(BL.sink_onto(D.ck_run_at(Arr.AR.toArr(t), start, n, dd, last, D.Cf{good, lazy, nice, ch, slow}), [])), Nat.add(H, 11n), h2), Nt.add.le.l(H, Lk.Bd(dm), 11n, E3.hn.le(16n, af, dm, hw)))

# from any BKL result at the chunk's start
def LKR(+t: Arr.D.BT, +d: Nat, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +start: U32, +n: U32, +dd: U32, +last: Bool, +good: U32, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool,
    +hb: {T.ib(U32.to_nat(dd), d, (start - dd : U32), n) == True{} : Bool}, +N: Nat, +Q: Nat, +dm: Nat, +hdm4: {Nat.is_lt(4n+dm, 32n) == True{} : Bool}, +h36: {Nat.is_lt(36n, Lk.Bd(dm)) == True{} : Bool},
    r: El.BR(U32.to_nat(((n - start) / 256 + 4 : U32)), False{}, slow, (n - start + 4 : U32), d, Es.kE(slow), t, n, lazy, nice, ch, good, last, N, 16n, dm, Q, U32.to_nat(start), Z.MZ{T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n), S.TS{[], Pk.Zt(4n), D.ts_mk(slow)}, start, 0, 0, 0, U32.is_ge(start, n), U32.is_ge(start, n)}, Wr.AW{[], 65536, 0, 0, 0}, 0n))
    -> {Nat.is_lt(Pk.lenn(BL.sink_onto(D.ck_run_at(Arr.AR.toArr(t), start, n, dd, last, D.Cf{good, lazy, nice, ch, slow}), [])), Nat.add(Lk.Bd(dm), 11n)) == True{} : Bool}:
  match r:
    case (+af, r1):
      match r1:
        case (+fs, r2):
          match r2:
            case (+ebw, r3):
              match r3:
                case (+hv, r4):
                  match r4:
                    case (+hw, r5):
                      LKA(t, d, h, hd, start, n, dd, last, good, lazy, nice, ch, slow, hb, dm, hdm4, h36, af, ebw, hw)

# Exported: one chunk's bytes number fewer than Bd(dm) + 11 (entile3's CK2's inputs)
def LK2(+t: Arr.D.BT, +d: Nat, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +start: U32, +n: U32, +dd: U32, +last: Bool, +good: U32, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool,
    +hb: {T.ib(U32.to_nat(dd), d, (start - dd : U32), n) == True{} : Bool}, +N: Nat, +ku: U32, +Db: Nat, +hN: {U32.to_nat(n) == N : Nat},
    +hDb: {Nat.is_lt(Db, 32n) == True{} : Bool}, +hNb: {Nat.is_lt(Nat.add(N, 3n), Arr.AR.P2(Db)) == True{} : Bool}, +hZ: {Nat.is_lt(1n+Pk.q4(4n+N), Arr.AR.P2(d)) == True{} : Bool},
    +heK: El.KE(slow, ku), +hD: {Tb.chk(Tb.KD{}, U32.to_nat(32768), 1) == True{} : Bool}, +Q: Nat, +dm: Nat, +hdm: {Nat.is_lt(dm, 16n) == False{} : Bool}, +hdm4: {Nat.is_lt(4n+dm, 32n) == True{} : Bool}, +h36: {Nat.is_lt(36n, Lk.Bd(dm)) == True{} : Bool},
    +hI: {Nat.is_lt(U32.to_nat(start), 1n+N) == True{} : Bool}, +hM: {Bool.and(T.tle2(U32.to_nat(start), T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n)), P.mperf(T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n))) == True{} : Bool},
    +hend: {El.mend(U32.to_nat(((n - start) / 256 + 4 : U32)), False{}, Eb.semit(El.mpass(slow, U32.to_nat((n - start + 4 : U32)), d, t, n, lazy, nice, ch, Z.MZ{T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n), S.TS{[], Pk.Zt(4n), D.ts_mk(slow)}, start, 0, 0, 0, U32.is_ge(start, n), U32.is_ge(start, n)}), n), slow, U32.to_nat((n - start + 4 : U32)), d, t, n, lazy, nice, ch, Z.MZ{T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n), S.TS{[], Pk.Zt(4n), D.ts_mk(slow)}, start, 0, 0, 0, U32.is_ge(start, n), U32.is_ge(start, n)}) == True{} : Bool},
    +w: El.DFH(U32.to_nat(((n - start) / 256 + 4 : U32)), False{}, Eb.semit(El.mpass(slow, U32.to_nat((n - start + 4 : U32)), d, t, n, lazy, nice, ch, Z.MZ{T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n), S.TS{[], Pk.Zt(4n), D.ts_mk(slow)}, start, 0, 0, 0, U32.is_ge(start, n), U32.is_ge(start, n)}), n), slow, U32.to_nat((n - start + 4 : U32)), d, Es.kE(slow), t, n, lazy, nice, ch, last, 16n, dm, Q, U32.to_nat(start), Z.MZ{T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n), S.TS{[], Pk.Zt(4n), D.ts_mk(slow)}, start, 0, 0, 0, U32.is_ge(start, n), U32.is_ge(start, n)}, Wr.AW{[], 65536, 0, 0, 0}, 0n))
    -> {Nat.is_lt(Pk.lenn(BL.sink_onto(D.ck_run_at(Arr.AR.toArr(t), start, n, dd, last, D.Cf{good, lazy, nice, ch, slow}), [])), Nat.add(Lk.Bd(dm), 11n)) == True{} : Bool}:
  LKR(t, d, h, hd, start, n, dd, last, good, lazy, nice, ch, slow, hb, N, Q, dm, hdm4, h36, Es.BKS(slow, d, t, n, lazy, nice, ch, good, last, N, ku, Db, h, hd, h2, hN, hDb, hNb, hZ, heK, hD, dm, hdm, Q, start, T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n), 0n, hI, Arr.BP.and.l(T.tle2(U32.to_nat(start), T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n)), P.mperf(T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n)), hM), Arr.BP.and.r(T.tle2(U32.to_nat(start), T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n)), P.mperf(T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n)), hM), hend, w))


# Exported: chunk k of compress's chunk list: its bytes number fewer than Bd(dm) + 11
def LKK(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}, +count: U32, +S: Arr.D.BT, +good: U32, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool, +Q: Nat,
    +dm: Nat, +hdm: {Nat.is_lt(dm, 16n) == False{} : Bool}, +hdm4: {Nat.is_lt(4n+dm, 32n) == True{} : Bool}, +h36: {Nat.is_lt(36n, Lk.Bd(dm)) == True{} : Bool}, +hD: {Tb.chk(Tb.KD{}, U32.to_nat(32768), 1) == True{} : Bool},
    +w: E7.WK(k, n, count, S, lazy, nice, ch, slow, dm, Q))
    -> {Nat.is_lt(Pk.lenn(BL.sink_onto(D.ck_run(C.rk(C.CkD{C.cpT(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat(0)), (C.cs(0, k) - C.cb(0, k) : U32), (C.ce(0, n, k) - C.cb(0, k) : U32), C.cd(0, k), (True{} && U32.is_eq((k + 1 : U32), count))}), D.Cf{good, lazy, nice, ch, slow}), [])), Nat.add(Lk.Bd(dm), 11n)) == True{} : Bool}:
  +h = C.cpT.perf(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat(0), Pk.Zt.perf(17n))
  +hM = E6.HM(k, n, hS, S)
  +hend = Fu2.HEND(slow, 17n, C.cpT(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat(0)), (C.ce(0, n, k) - C.cb(0, k) : U32), lazy, nice, ch, U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)), El.kc(slow), 19n, h, {==}, {==}, {==}, {==}, E6.HNB(k, n, hS), E6.HZ(k, n, hS), Es.KEC(slow), hD, (C.cs(0, k) - C.cb(0, k) : U32), T.iloop(U32.to_nat(C.cd(0, k)), 17n, C.cpT(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat(0)), Pk.Zt(17n), Pk.Zt(15n), ((C.cs(0, k) - C.cb(0, k) : U32) - C.cd(0, k) : U32), (C.ce(0, n, k) - C.cb(0, k) : U32)), E6.SLN(k, n, hS), Arr.BP.and.l(T.tle2(U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32)), T.iloop(U32.to_nat(C.cd(0, k)), 17n, C.cpT(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat(0)), Pk.Zt(17n), Pk.Zt(15n), ((C.cs(0, k) - C.cb(0, k) : U32) - C.cd(0, k) : U32), (C.ce(0, n, k) - C.cb(0, k) : U32))), P.mperf(T.iloop(U32.to_nat(C.cd(0, k)), 17n, C.cpT(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat(0)), Pk.Zt(17n), Pk.Zt(15n), ((C.cs(0, k) - C.cb(0, k) : U32) - C.cd(0, k) : U32), (C.ce(0, n, k) - C.cb(0, k) : U32))), hM), Arr.BP.and.r(T.tle2(U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32)), T.iloop(U32.to_nat(C.cd(0, k)), 17n, C.cpT(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat(0)), Pk.Zt(17n), Pk.Zt(15n), ((C.cs(0, k) - C.cb(0, k) : U32) - C.cd(0, k) : U32), (C.ce(0, n, k) - C.cb(0, k) : U32))), P.mperf(T.iloop(U32.to_nat(C.cd(0, k)), 17n, C.cpT(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat(0)), Pk.Zt(17n), Pk.Zt(15n), ((C.cs(0, k) - C.cb(0, k) : U32) - C.cd(0, k) : U32), (C.ce(0, n, k) - C.cb(0, k) : U32))), hM))
  C.RK.lt(C.cpT(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat(0)), (C.cs(0, k) - C.cb(0, k) : U32), (C.ce(0, n, k) - C.cb(0, k) : U32), C.cd(0, k), (True{} && U32.is_eq((k + 1 : U32), count)), D.Cf{good, lazy, nice, ch, slow}, Nat.add(Lk.Bd(dm), 11n),
    LK2(C.cpT(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat(0)), 17n, h, {==}, {==}, (C.cs(0, k) - C.cb(0, k) : U32), (C.ce(0, n, k) - C.cb(0, k) : U32), C.cd(0, k), (True{} && U32.is_eq((k + 1 : U32), count)), good, lazy, nice, ch, slow, E6.HB(k, n, hS), U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)), El.kc(slow), 19n, {==}, {==}, E6.HNB(k, n, hS), E6.HZ(k, n, hS), Es.KEC(slow), hD, Q, dm, hdm, hdm4, h36, E6.SLN(k, n, hS), hM, hend, w))
