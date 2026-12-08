# L7, encoder chunks, part 10: room for a chunk's end without a size
# hypothesis. BKL's final writer satisfies wi at the depth bound dm the
# blocks' facts (DFH) carry, so its bytes number at most Bd(dm); at the
# bound 2 + dm the end (the empty stored block, the flush) has room. CK2 is
# entile's CK1 with roomR discharged. See PROOF-PLAN.md (Encoder chunks, part 4).
import Base
import ./spec.bend as Sp
import ./stream.bend as St
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ./sink.bend as Sk
import ./writer.bend as Wr
import ./decoder.bend as Dc
import ./lzt.bend as T
import ./lzp.bend as P
import ./lzs.bend as S
import ./lzl.bend as Z
import ./ubits.bend as U
import ./topa.bend as Ta
import ./tables.bend as Tb
import ./enbk.bend as Eb
import ./enloop.bend as El
import ./enchk.bend as Ek
import ./enstart.bend as Es
import ./ensb.bend as Eo
import ./entile.bend as Et
import ./chunks.bend as C
import ../roundtrip.bend as R
import ../deflate.bend as D
import ../../byte-words/words.bend as Words
import ../../proof-kit/nat.bend as Nt


def bd.pos(+y: Nat) -> {Nat.is_lt(0n, Lk.Bd(y)) == True{} : Bool}:
  Nt.lt.s.dbl(0n, Nat.double(Arr.AR.P2(y)), {==}, Nt.lt.s.dbl(0n, Arr.AR.P2(y), {==}, Arr.AR.p2.pos(y)))

def le.dbl(+x: Nat, +B: Nat, +h: {Nat.is_lt(x, 1n+B) == True{} : Bool}, +hp: {Nat.is_lt(0n, B) == True{} : Bool}) -> {Nat.is_lt(x, 1n+Nat.double(B)) == True{} : Bool}:
  Arr.V.Lt.succ(x, Nat.double(B), Nt.lt.s.dbl(x, B, h, hp))

def bd.add(k: Nat, +a: Nat, +x: Nat, +hx: {Nat.is_lt(x, 1n+Lk.Bd(a)) == True{} : Bool}) -> {Nat.is_lt(x, 1n+Lk.Bd(Nat.add(k, a))) == True{} : Bool}:
  match k:
    case 0n:
      hx
    case 1n+(+q):
      le.dbl(x, Lk.Bd(Nat.add(q, a)), bd.add(q, a, x, hx), bd.pos(Nat.add(q, a)))

def bd.le(+a: Nat, +b: Nat, +x: Nat, +hx: {Nat.is_lt(x, 1n+Lk.Bd(a)) == True{} : Bool}, +hab: {Nat.is_lt(b, a) == False{} : Bool}) -> {Nat.is_lt(x, 1n+Lk.Bd(b)) == True{} : Bool}:
  +eb = Equal.trans(Nat, Nat.add(Nat.sub(b, a), a), Nat.add(a, Nat.sub(b, a)), b, Arr.C4.Nat.add_comm(Nat.sub(b, a), a), Wr.add.sub(a, b, hab))
  Equal.trans(Bool, Nat.is_lt(x, 1n+Lk.Bd(b)), Nat.is_lt(x, 1n+Lk.Bd(Nat.add(Nat.sub(b, a), a))), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(x, 1n+Lk.Bd(z)), b, Nat.add(Nat.sub(b, a), a), Equal.sym(Nat, Nat.add(Nat.sub(b, a), a), b, eb)),
    bd.add(Nat.sub(b, a), a, x, hx))

def inv.wf(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +dm: Nat, +hi: {Sk.inv(d0, h, C, p, dm) == True{} : Bool}) -> {Sk.wf(d0, h) == True{} : Bool}:
  Arr.BP.and.r(Bool.not(Nat.is_lt(dm, Sk.dep(d0, h))), Sk.wf(d0, h), Arr.BP.and.r(Nat.is_eq(U32.to_nat(p), Sk.hn(h)), Bool.and(Bool.not(Nat.is_lt(dm, Sk.dep(d0, h))), Sk.wf(d0, h)), Sk.inv.r(d0, h, C, p, dm, hi)))

# a sound writer's bytes fit its depth bound
def hn.le(+d0: Nat, a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}) -> {Nat.is_lt(Sk.hn(Wr.aw.h(a)), 1n+Lk.Bd(dm)) == True{} : Bool}:
  match a:
    case Wr.AW{+h, +C, +p, +buf, +cnt}:
      +hi = Wr.wi.inv(d0, h, C, p, buf, cnt, dm, hw)
      bd.le(Sk.dep(d0, h), dm, Sk.hn(h), Sk.wf.le(d0, h, inv.wf(d0, h, C, p, dm, hi)), Sk.inv.d(d0, h, C, p, dm, hi))

# the depth bound can grow
def wi.s(+d0: Nat, a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}) -> {Wr.wi(d0, a, 1n+dm) == True{} : Bool}:
  match a:
    case Wr.AW{+h, +C, +p, +buf, +cnt}:
      +hi = Wr.wi.inv(d0, h, C, p, buf, cnt, dm, hw)
      +hi2 = Sk.inv.mk(d0, h, C, p, 1n+dm, Sk.inv.C(d0, h, C, p, dm, hi), Sk.inv.p(d0, h, C, p, dm, hi), Dc.ge.s(dm, Sk.dep(d0, h), Sk.inv.d(d0, h, C, p, dm, hi)), inv.wf(d0, h, C, p, dm, hi))
      Wr.wi.mk(d0, h, C, p, buf, cnt, 1n+dm, hi2, Wr.wi.cnt(d0, h, C, p, buf, cnt, dm, hw), Wr.wi.z(d0, h, C, p, buf, cnt, dm, hw))

def lt.k(+X: Nat, +k: Nat, +B: Nat, +hX: {Nat.is_lt(X, 1n+B) == True{} : Bool}, +hk: {Nat.is_lt(k, B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(k, X), Nat.double(B)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Nat.add(k, X), Nat.double(B)), Nat.is_lt(Nat.add(X, k), Nat.double(B)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.double(B)), Nat.add(k, X), Nat.add(X, k), Arr.C4.Nat.add_comm(k, X)),
    Nt.addlt(X, k, B, hX, hk))

# Exported: room for the end at depth bound 2 + dm
def ROOM(+af: Wr.AW, last: Bool, +dm: Nat, +hw: {Wr.wi(16n, af, dm) == True{} : Bool}, +hdm4: {Nat.is_lt(4n+dm, 32n) == True{} : Bool}, +h36: {Nat.is_lt(36n, Lk.Bd(dm)) == True{} : Bool})
    -> {Bool.and(Nat.is_lt(Nat.add(4n, Nat.add(16n, Sk.hn(Wr.aw.h(Ek.cka(16n, af, last))))), Lk.Bd(2n+dm)), Nat.is_lt(Nat.add(36n, Sk.hn(Wr.aw.h(af))), Lk.Bd(2n+dm))) == True{} : Bool}:
  match last:
    case True{}:
      +X = Sk.hn(Wr.aw.h(af))
      +hX = hn.le(16n, af, dm, hw)
      +h20 = Arr.V.Lt.mono(20n, 16n, Lk.Bd(dm), h36)
      Arr.BP.and.mk(Nat.is_lt(Nat.add(20n, X), Lk.Bd(2n+dm)), Nat.is_lt(Nat.add(36n, X), Lk.Bd(2n+dm)),
        Sk.bd.up(1n+dm, Nat.add(20n, X), lt.k(X, 20n, Lk.Bd(dm), hX, h20)),
        Sk.bd.up(1n+dm, Nat.add(36n, X), lt.k(X, 36n, Lk.Bd(dm), hX, h36)))
    case False{}:
      +X = Sk.hn(Wr.aw.h(af))
      +Y = Sk.hn(Wr.aw.h(Wr.ase(16n, af)))
      +hX = hn.le(16n, af, dm, hw)
      +h20 = Arr.V.Lt.mono(20n, 16n, Lk.Bd(dm), h36)
      +hs = lt.k(X, 36n, Lk.Bd(dm), hX, h36)
      +w1 = Wr.SE.wi(16n, af, 1n+dm, wi.s(16n, af, dm, hw), C.lt.pred(3n+dm, 32n, hdm4), hs)
      +hY = hn.le(16n, Wr.ase(16n, af), 1n+dm, w1)
      Arr.BP.and.mk(Nat.is_lt(Nat.add(20n, Y), Lk.Bd(2n+dm)), Nat.is_lt(Nat.add(36n, X), Lk.Bd(2n+dm)),
        lt.k(Y, 20n, Lk.Bd(1n+dm), hY, Sk.bd.up(dm, 20n, h20)),
        Sk.bd.up(1n+dm, Nat.add(36n, X), hs))

# one chunk from any BKL result at its start whose final writer is sound at dm
def CKR2(+t: Arr.D.BT, +d: Nat, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +start: U32, +n: U32, +dd: U32, +last: Bool, +good: U32, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool,
    +hb: {T.ib(U32.to_nat(dd), d, (start - dd : U32), n) == True{} : Bool}, +N: Nat, +Q: Nat, +dm: Nat, +hdm4: {Nat.is_lt(4n+dm, 32n) == True{} : Bool}, +h36: {Nat.is_lt(36n, Lk.Bd(dm)) == True{} : Bool},
    r: El.BR(U32.to_nat(((n - start) / 256 + 4 : U32)), False{}, slow, (n - start + 4 : U32), d, Es.kE(slow), t, n, lazy, nice, ch, good, last, N, 16n, dm, Q, U32.to_nat(start), Z.MZ{T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n), S.TS{[], Pk.Zt(4n), D.ts_mk(slow)}, start, 0, 0, 0, U32.is_ge(start, n), U32.is_ge(start, n)}, Wr.AW{[], 65536, 0, 0, 0}, 0n))
    -> Et.CKO(t, d, start, n, dd, last, good, lazy, nice, ch, slow, N, Q):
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
                      match r5:
                        case (+hsem, r6):
                          match r6:
                            case (+hwf, +hne):
                              Et.CKB(t, d, h, hd, start, n, dd, last, good, lazy, nice, ch, slow, hb, N, Q, 2n+dm, hdm4, (af, (fs, (ebw, (hv, (wi.s(16n, af, 1n+dm, wi.s(16n, af, dm, hw)), (hsem, (hwf, hne))))))), ROOM(af, last, dm, hw, hdm4, h36))

# Exported: one chunk, from its run's end (hend), df_1's effect on each
# block (w, DFH, at writer depth bound dm), the dictionary's tables (hM)
def CK2(+t: Arr.D.BT, +d: Nat, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +start: U32, +n: U32, +dd: U32, +last: Bool, +good: U32, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool,
    +hb: {T.ib(U32.to_nat(dd), d, (start - dd : U32), n) == True{} : Bool}, +N: Nat, +ku: U32, +Db: Nat, +hN: {U32.to_nat(n) == N : Nat},
    +hDb: {Nat.is_lt(Db, 32n) == True{} : Bool}, +hNb: {Nat.is_lt(Nat.add(N, 3n), Arr.AR.P2(Db)) == True{} : Bool}, +hZ: {Nat.is_lt(1n+Pk.q4(4n+N), Arr.AR.P2(d)) == True{} : Bool},
    +heK: El.KE(slow, ku), +hD: {Tb.chk(Tb.KD{}, U32.to_nat(32768), 1) == True{} : Bool}, +Q: Nat, +dm: Nat, +hdm: {Nat.is_lt(dm, 16n) == False{} : Bool}, +hdm4: {Nat.is_lt(4n+dm, 32n) == True{} : Bool}, +h36: {Nat.is_lt(36n, Lk.Bd(dm)) == True{} : Bool},
    +hI: {Nat.is_lt(U32.to_nat(start), 1n+N) == True{} : Bool}, +hM: {Bool.and(T.tle2(U32.to_nat(start), T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n)), P.mperf(T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n))) == True{} : Bool},
    +hend: {El.mend(U32.to_nat(((n - start) / 256 + 4 : U32)), False{}, Eb.semit(El.mpass(slow, U32.to_nat((n - start + 4 : U32)), d, t, n, lazy, nice, ch, Z.MZ{T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n), S.TS{[], Pk.Zt(4n), D.ts_mk(slow)}, start, 0, 0, 0, U32.is_ge(start, n), U32.is_ge(start, n)}), n), slow, U32.to_nat((n - start + 4 : U32)), d, t, n, lazy, nice, ch, Z.MZ{T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n), S.TS{[], Pk.Zt(4n), D.ts_mk(slow)}, start, 0, 0, 0, U32.is_ge(start, n), U32.is_ge(start, n)}) == True{} : Bool},
    +w: El.DFH(U32.to_nat(((n - start) / 256 + 4 : U32)), False{}, Eb.semit(El.mpass(slow, U32.to_nat((n - start + 4 : U32)), d, t, n, lazy, nice, ch, Z.MZ{T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n), S.TS{[], Pk.Zt(4n), D.ts_mk(slow)}, start, 0, 0, 0, U32.is_ge(start, n), U32.is_ge(start, n)}), n), slow, U32.to_nat((n - start + 4 : U32)), d, Es.kE(slow), t, n, lazy, nice, ch, last, 16n, dm, Q, U32.to_nat(start), Z.MZ{T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n), S.TS{[], Pk.Zt(4n), D.ts_mk(slow)}, start, 0, 0, 0, U32.is_ge(start, n), U32.is_ge(start, n)}, Wr.AW{[], 65536, 0, 0, 0}, 0n))
    -> Et.CKO(t, d, start, n, dd, last, good, lazy, nice, ch, slow, N, Q):
  CKR2(t, d, h, hd, start, n, dd, last, good, lazy, nice, ch, slow, hb, N, Q, dm, hdm4, h36, Es.BKS(slow, d, t, n, lazy, nice, ch, good, last, N, ku, Db, h, hd, h2, hN, hDb, hNb, hZ, heK, hD, dm, hdm, Q, start, T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n), 0n, hI, Arr.BP.and.l(T.tle2(U32.to_nat(start), T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n)), P.mperf(T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n)), hM), Arr.BP.and.r(T.tle2(U32.to_nat(start), T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n)), P.mperf(T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n)), hM), hend, w))
