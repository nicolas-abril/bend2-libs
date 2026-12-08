# L7, encoder chunks, part 4: a chunk's Sink. ck_go starts bk_loop on the
# model state (a fresh store at i0, the empty writer); ck_end hands the
# final writer to ck_fin, which adds the empty stored block unless last
# and ends the stream: its bytes read back are the final writer's bits
# then zeros to the byte. See PROOF-PLAN.md (Encoder chunks).
import Base
import ./spec.bend as Sp
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ./sink.bend as Sk
import ./writer.bend as Wr
import ./lzt.bend as T
import ./lzs.bend as S
import ./lzl.bend as Z
import ../roundtrip.bend as R
import ../deflate.bend as D
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL

# the writer ck_fin ends: the final one, or after the empty stored block
def cka(+d0: Nat, +a: Wr.AW, last: Bool) -> Wr.AW:
  match last:
    case True{}:
      a
    case False{}:
      Wr.ase(d0, a)

# bw_fin on any abstract writer
def FINA(+d0: Nat, a: Wr.AW, +more: Bool, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hs: {Nat.is_lt(Nat.add(4n, Nat.add(16n, Sk.hn(Wr.aw.h(a)))), Lk.Bd(dm)) == True{} : Bool})
    -> {Sp.bbits(BL.sink_onto(D.bw_fin(Wr.real(d0, a, more)), [])) == Sp.app(Wr.aw.view(a), Sp.zeros(Wr.padb(U32.to_nat(Wr.aw.cnt(Wr.drain(d0, a)))))) : List<&2, Bool>}:
  match a:
    case Wr.AW{+h, +C, +p, +buf, +cnt}:
      Wr.FIN(d0, h, C, p, buf, cnt, more, dm, hw, hdm30, hs)

# the writer before ck_fin is sound (and after the stored block, if any)
def CKW(last: Bool, +d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hs2: {Nat.is_lt(Nat.add(36n, Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool})
    -> {Wr.wi(d0, cka(d0, a, last), dm) == True{} : Bool}:
  match last:
    case True{}:
      hw
    case False{}:
      Wr.SE.wi(d0, a, dm, hw, hdm30, hs2)

# Exported: ck_fin's bytes read back (hs1: room for the end, hs2: for the
# empty stored block)
def CKF(last: Bool, +d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool},
    +hs1: {Nat.is_lt(Nat.add(4n, Nat.add(16n, Sk.hn(Wr.aw.h(cka(d0, a, last))))), Lk.Bd(dm)) == True{} : Bool}, +hs2: {Nat.is_lt(Nat.add(36n, Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool})
    -> {Sp.bbits(BL.sink_onto(D.ck_fin(Wr.real(d0, a, False{}), last), [])) == Sp.app(Wr.aw.view(cka(d0, a, last)), Sp.zeros(Wr.padb(U32.to_nat(Wr.aw.cnt(Wr.drain(d0, cka(d0, a, last))))))) : List<&2, Bool>}:
  match last:
    case True{}:
      FINA(d0, a, False{}, dm, hw, hdm30, hs1)
    case False{}:
      +A2 = Wr.ase(d0, a)
      Equal.trans(List<&2, Bool>, Sp.bbits(BL.sink_onto(D.bw_fin(D.stored_empty(Wr.real(d0, a, False{}))), [])), Sp.bbits(BL.sink_onto(D.bw_fin(Wr.real(d0, A2, False{})), [])), Sp.app(Wr.aw.view(A2), Sp.zeros(Wr.padb(U32.to_nat(Wr.aw.cnt(Wr.drain(d0, A2)))))),
        Equal.cong(D.Bw, List<&2, Bool>, x => Sp.bbits(BL.sink_onto(D.bw_fin(x), [])), D.stored_empty(Wr.real(d0, a, False{})), Wr.real(d0, A2, False{}), Wr.SE.ok(d0, a, False{}, dm, hw, hdm30, hs2)),
        FINA(d0, A2, False{}, dm, Wr.SE.wi(d0, a, dm, hw, hdm30, hs2), hdm30, hs1))

# Exported: ck_go is bk_loop from the model's first state (fresh store at
# i0, done = i0 >= n, the empty writer), then ck_end
def CKG(+t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +i0: U32, +n: U32, +cf: D.Cf, +last: Bool, +Dk: Nat, +eDk: {U32.to_nat(D.pick(U32.is_eq(D.ts_mk(D.cf_slow(cf)), 16383), 15, 16)) == Dk : Nat})
    -> {D.ck_go(D.In{Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp)}, i0, n, cf, last) == D.ck_end(D.bk_loop(U32.to_nat(((n - i0) / 256 + 4 : U32)), D.Bk{Z.lzr(t, Dk, n, Z.MZ{T.MT{th, tp}, S.TS{[], Pk.Zt(4n), D.ts_mk(D.cf_slow(cf))}, i0, 0, 0, 0, U32.is_ge(i0, n), U32.is_ge(i0, n)}), Wr.real(16n, Wr.AW{[], 65536, 0, 0, 0}, False{}), False{}}, cf, last, (n - i0 + 4 : U32)), last) : Words.Sink}:
  +mk = D.ts_mk(D.cf_slow(cf))
  +dn = U32.is_ge(i0, n)
  +F0 = U32.to_nat(((n - i0) / 256 + 4 : U32))
  Equal.trans(Words.Sink, D.ck_end(D.bk_loop(F0, D.Bk{D.Lz{Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp), D.ts_new(mk), i0, n, 0, 0, 0, dn, dn}, D.Bw{Words.sink_new(), 0, 0, False{}}, False{}}, cf, last, (n - i0 + 4 : U32)), last),
    D.ck_end(D.bk_loop(F0, D.Bk{D.Lz{Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp), S.tsr(Dk, S.TS{[], Pk.Zt(4n), mk}), i0, n, 0, 0, 0, dn, dn}, D.Bw{Words.sink_new(), 0, 0, False{}}, False{}}, cf, last, (n - i0 + 4 : U32)), last),
    D.ck_end(D.bk_loop(F0, D.Bk{Z.lzr(t, Dk, n, Z.MZ{T.MT{th, tp}, S.TS{[], Pk.Zt(4n), mk}, i0, 0, 0, 0, dn, dn}), Wr.real(16n, Wr.AW{[], 65536, 0, 0, 0}, False{}), False{}}, cf, last, (n - i0 + 4 : U32)), last),
    Equal.cong(D.Ts, Words.Sink, x => D.ck_end(D.bk_loop(F0, D.Bk{D.Lz{Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp), x, i0, n, 0, 0, 0, dn, dn}, D.Bw{Words.sink_new(), 0, 0, False{}}, False{}}, cf, last, (n - i0 + 4 : U32)), last), D.ts_new(mk), S.tsr(Dk, S.TS{[], Pk.Zt(4n), mk}), S.NEW(Dk, mk, eDk)),
    Equal.cong(D.Bw, Words.Sink, x => D.ck_end(D.bk_loop(F0, D.Bk{D.Lz{Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp), S.tsr(Dk, S.TS{[], Pk.Zt(4n), mk}), i0, n, 0, 0, 0, dn, dn}, x, False{}}, cf, last, (n - i0 + 4 : U32)), last), D.Bw{Words.sink_new(), 0, 0, False{}}, Wr.real(16n, Wr.AW{[], 65536, 0, 0, 0}, False{}), Wr.INIT.ok()))

# Exported: with bk_loop's final writer af (BKL's first equation), the
# chunk's bytes read back are af's bits (then the empty stored block
# unless last) then zeros to the byte
def CKS(+t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +i0: U32, +n: U32, +cf: D.Cf, +last: Bool, +Dk: Nat, +eDk: {U32.to_nat(D.pick(U32.is_eq(D.ts_mk(D.cf_slow(cf)), 16383), 15, 16)) == Dk : Nat},
    +af: Wr.AW, +dm: Nat,
    +ebw: {D.bk_bw(D.bk_loop(U32.to_nat(((n - i0) / 256 + 4 : U32)), D.Bk{Z.lzr(t, Dk, n, Z.MZ{T.MT{th, tp}, S.TS{[], Pk.Zt(4n), D.ts_mk(D.cf_slow(cf))}, i0, 0, 0, 0, U32.is_ge(i0, n), U32.is_ge(i0, n)}), Wr.real(16n, Wr.AW{[], 65536, 0, 0, 0}, False{}), False{}}, cf, last, (n - i0 + 4 : U32))) == Wr.real(16n, af, False{}) : D.Bw},
    +hw: {Wr.wi(16n, af, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool},
    +hs1: {Nat.is_lt(Nat.add(4n, Nat.add(16n, Sk.hn(Wr.aw.h(cka(16n, af, last))))), Lk.Bd(dm)) == True{} : Bool}, +hs2: {Nat.is_lt(Nat.add(36n, Sk.hn(Wr.aw.h(af))), Lk.Bd(dm)) == True{} : Bool})
    -> {Sp.bbits(BL.sink_onto(D.ck_go(D.In{Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp)}, i0, n, cf, last), [])) == Sp.app(Wr.aw.view(cka(16n, af, last)), Sp.zeros(Wr.padb(U32.to_nat(Wr.aw.cnt(Wr.drain(16n, cka(16n, af, last))))))) : List<&2, Bool>}:
  +F0 = U32.to_nat(((n - i0) / 256 + 4 : U32))
  Equal.trans(List<&2, Bool>, Sp.bbits(BL.sink_onto(D.ck_go(D.In{Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp)}, i0, n, cf, last), [])), Sp.bbits(BL.sink_onto(D.ck_fin(Wr.real(16n, af, False{}), last), [])), Sp.app(Wr.aw.view(cka(16n, af, last)), Sp.zeros(Wr.padb(U32.to_nat(Wr.aw.cnt(Wr.drain(16n, cka(16n, af, last))))))),
    Equal.cong(Words.Sink, List<&2, Bool>, x => Sp.bbits(BL.sink_onto(x, [])), D.ck_go(D.In{Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp)}, i0, n, cf, last), D.ck_fin(Wr.real(16n, af, False{}), last),
      Equal.trans(Words.Sink, D.ck_go(D.In{Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp)}, i0, n, cf, last), D.ck_end(D.bk_loop(F0, D.Bk{Z.lzr(t, Dk, n, Z.MZ{T.MT{th, tp}, S.TS{[], Pk.Zt(4n), D.ts_mk(D.cf_slow(cf))}, i0, 0, 0, 0, U32.is_ge(i0, n), U32.is_ge(i0, n)}), Wr.real(16n, Wr.AW{[], 65536, 0, 0, 0}, False{}), False{}}, cf, last, (n - i0 + 4 : U32)), last), D.ck_fin(Wr.real(16n, af, False{}), last),
        CKG(t, th, tp, i0, n, cf, last, Dk, eDk),
        Equal.cong(D.Bw, Words.Sink, x => D.ck_fin(x, last), D.bk_bw(D.bk_loop(F0, D.Bk{Z.lzr(t, Dk, n, Z.MZ{T.MT{th, tp}, S.TS{[], Pk.Zt(4n), D.ts_mk(D.cf_slow(cf))}, i0, 0, 0, 0, U32.is_ge(i0, n), U32.is_ge(i0, n)}), Wr.real(16n, Wr.AW{[], 65536, 0, 0, 0}, False{}), False{}}, cf, last, (n - i0 + 4 : U32))), Wr.real(16n, af, False{}), ebw))),
    CKF(last, 16n, af, dm, hw, hdm30, hs1, hs2))

# Exported: ck_run_at inserts the dictionary into empty tables (lzt's IL),
# then runs ck_go on them
def CKR(+t: Arr.D.BT, +d: Nat, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +start: U32, +n: U32, +dd: U32, +last: Bool, +cf: D.Cf,
    +hb: {T.ib(U32.to_nat(dd), d, (start - dd : U32), n) == True{} : Bool})
    -> {D.ck_run_at(Arr.AR.toArr(t), start, n, dd, last, cf) == D.ck_go(T.mtr(t, T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n)), start, n, cf, last) : Words.Sink}:
  +F = U32.to_nat(dd)
  +j = (start - dd : U32)
  Equal.trans(Words.Sink, D.ck_go(D.ins_loop(F, D.In{Arr.AR.toArr(t), Array.new(U32, 17n, 0), Array.new(U32, 15n, 0)}, j, n), start, n, cf, last),
    D.ck_go(D.ins_loop(F, D.In{Arr.AR.toArr(t), Arr.AR.toArr(Pk.Zt(17n)), Arr.AR.toArr(Pk.Zt(15n))}, j, n), start, n, cf, last),
    D.ck_go(T.mtr(t, T.iloop(F, d, t, Pk.Zt(17n), Pk.Zt(15n), j, n)), start, n, cf, last),
    Equal.trans(Words.Sink, D.ck_go(D.ins_loop(F, D.In{Arr.AR.toArr(t), Array.new(U32, 17n, 0), Array.new(U32, 15n, 0)}, j, n), start, n, cf, last),
      D.ck_go(D.ins_loop(F, D.In{Arr.AR.toArr(t), Arr.AR.toArr(Pk.Zt(17n)), Array.new(U32, 15n, 0)}, j, n), start, n, cf, last),
      D.ck_go(D.ins_loop(F, D.In{Arr.AR.toArr(t), Arr.AR.toArr(Pk.Zt(17n)), Arr.AR.toArr(Pk.Zt(15n))}, j, n), start, n, cf, last),
      Equal.cong(Array<U32>, Words.Sink, x => D.ck_go(D.ins_loop(F, D.In{Arr.AR.toArr(t), x, Array.new(U32, 15n, 0)}, j, n), start, n, cf, last), Array.new(U32, 17n, 0), Arr.AR.toArr(Pk.Zt(17n)), Pk.Zt.new(17n)),
      Equal.cong(Array<U32>, Words.Sink, x => D.ck_go(D.ins_loop(F, D.In{Arr.AR.toArr(t), Arr.AR.toArr(Pk.Zt(17n)), x}, j, n), start, n, cf, last), Array.new(U32, 15n, 0), Arr.AR.toArr(Pk.Zt(15n)), Pk.Zt.new(15n))),
    Equal.cong(D.In, Words.Sink, x => D.ck_go(x, start, n, cf, last), D.ins_loop(F, D.In{Arr.AR.toArr(t), Arr.AR.toArr(Pk.Zt(17n)), Arr.AR.toArr(Pk.Zt(15n))}, j, n), T.mtr(t, T.iloop(F, d, t, Pk.Zt(17n), Pk.Zt(15n), j, n)),
      T.IL(F, d, t, h, hd, Pk.Zt(17n), Pk.Zt.perf(17n), Pk.Zt(15n), Pk.Zt.perf(15n), j, n, hb)))

# Exported: CKS on the tables M the dictionary left (z0 = MZ{M, fresh
# store, i0, 0, 0, 0, done, done})
def CKSM(M: T.MT, +t: Arr.D.BT, +i0: U32, +n: U32, +cf: D.Cf, +last: Bool, +Dk: Nat, +eDk: {U32.to_nat(D.pick(U32.is_eq(D.ts_mk(D.cf_slow(cf)), 16383), 15, 16)) == Dk : Nat},
    +af: Wr.AW, +dm: Nat,
    +ebw: {D.bk_bw(D.bk_loop(U32.to_nat(((n - i0) / 256 + 4 : U32)), D.Bk{Z.lzr(t, Dk, n, Z.MZ{M, S.TS{[], Pk.Zt(4n), D.ts_mk(D.cf_slow(cf))}, i0, 0, 0, 0, U32.is_ge(i0, n), U32.is_ge(i0, n)}), Wr.real(16n, Wr.AW{[], 65536, 0, 0, 0}, False{}), False{}}, cf, last, (n - i0 + 4 : U32))) == Wr.real(16n, af, False{}) : D.Bw},
    +hw: {Wr.wi(16n, af, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool},
    +hs1: {Nat.is_lt(Nat.add(4n, Nat.add(16n, Sk.hn(Wr.aw.h(cka(16n, af, last))))), Lk.Bd(dm)) == True{} : Bool}, +hs2: {Nat.is_lt(Nat.add(36n, Sk.hn(Wr.aw.h(af))), Lk.Bd(dm)) == True{} : Bool})
    -> {Sp.bbits(BL.sink_onto(D.ck_go(T.mtr(t, M), i0, n, cf, last), [])) == Sp.app(Wr.aw.view(cka(16n, af, last)), Sp.zeros(Wr.padb(U32.to_nat(Wr.aw.cnt(Wr.drain(16n, cka(16n, af, last))))))) : List<&2, Bool>}:
  match M:
    case T.MT{+th, +tp}:
      CKS(t, th, tp, i0, n, cf, last, Dk, eDk, af, dm, ebw, hw, hdm30, hs1, hs2)
