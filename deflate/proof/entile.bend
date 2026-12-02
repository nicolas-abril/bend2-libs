# L7, encoder chunks, part 7: one chunk's Sink as spec bits. From BKL's
# result at the chunk's start (BKS: af, fs and their facts) and room for
# the end, ck_run_at's bytes read back are enc(fc, 0) then padding P, with
# fc = fs (last chunk) or fs then the empty stored block (P = [] then: the
# Sink ends on a byte), fc's bytes after the input before the chunk are
# the input to its end, fc is well formed (final only if last) and
# nonempty. See PROOF-PLAN.md (Encoder chunks).
import Base
import ./spec.bend as Sp
import ./stream.bend as St
import ./array.bend as Arr
import ./packed.bend as Pk
import ./link.bend as Lk
import ./sink.bend as Sk
import ./writer.bend as Wr
import ./decoder.bend as Dc
import ./lzt.bend as T
import ./lzp.bend as P
import ./lzs.bend as S
import ./lzl.bend as Z
import ./enloop.bend as El
import ./enchk.bend as Ek
import ./enstart.bend as Es
import ./ensb.bend as Eo
import ../roundtrip.bend as R
import ../deflate.bend as D
import gralha-byte-words@0.1.0.0/words.bend as Words

def isnilB(+bs: List<&2, Bool>) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{+b, +r}:
      False{}

# the padding: none after a chunk that is not the last
def pl(last: Bool, +Pd: List<&2, Bool>) -> Bool:
  match last:
    case True{}:
      True{}
    case False{}:
      isnilB(Pd)

# a chunk's blocks: fs, then the empty stored block unless last
def ckf(+fs: List<&2, St.Fb>, last: Bool) -> List<&2, St.Fb>:
  match last:
    case True{}:
      fs
    case False{}:
      El.fapp(fs, [St.Fb{False{}, St.BS{[]}}])

# the chunk's result
def CKO(+t: Arr.D.BT, +d: Nat, +start: U32, +n: U32, +dd: U32, +last: Bool, +good: U32, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool, +N: Nat, +Q: Nat) -> Data:
  Sigma<&2, &2, List<&2, St.Fb>, fc => Sigma<&2, &2, List<&2, Bool>, Pd => Sigma<&2, &2, {Sp.bbits(R.sink_onto(D.ck_run_at(Arr.AR.toArr(t), start, n, dd, last, D.Cf{good, lazy, nice, ch, slow}), [])) == Sp.app(St.enc(fc, 0n), Pd) : List<&2, Bool>}, _ => Sigma<&2, &2, {pl(last, Pd) == True{} : Bool}, _ => Sigma<&2, &2, {St.sem(fc, P.pre(d, t, U32.to_nat(start))) == P.pre(d, t, N) : List<&2, U32>}, _ => Sigma<&2, &2, {El.wfc(fc, P.pre(d, t, U32.to_nat(start)), Q, last) == True{} : Bool}, _ => {Dc.isnilF(fc) == False{} : Bool}>>>>>>

# the chunk's bytes read back: the final writer's (then the stored block's) bits, then the pad
def CKV(+t: Arr.D.BT, +d: Nat, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +start: U32, +n: U32, +dd: U32, +last: Bool, +good: U32, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool,
    +hb: {T.ib(U32.to_nat(dd), d, (start - dd : U32), n) == True{} : Bool}, +dm: Nat, +af: Wr.AW,
    +ebw: {D.bk_bw(D.bk_loop(U32.to_nat(((n - start) / 256 + 4 : U32)), D.Bk{Z.lzr(t, 1n+Es.kE(slow), n, Z.MZ{T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n), S.TS{[], Pk.Zt(4n), D.ts_mk(slow)}, start, 0, 0, 0, U32.is_ge(start, n), U32.is_ge(start, n)}), Wr.real(16n, Wr.AW{[], 65536, 0, 0, 0}, False{}), False{}}, D.Cf{good, lazy, nice, ch, slow}, last, (n - start + 4 : U32))) == Wr.real(16n, af, False{}) : D.Bw},
    +hw: {Wr.wi(16n, af, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool},
    +hs1: {Nat.is_lt(Nat.add(4n, Nat.add(16n, Sk.hn(Wr.aw.h(Ek.cka(16n, af, last))))), Lk.Bd(dm)) == True{} : Bool}, +hs2: {Nat.is_lt(Nat.add(36n, Sk.hn(Wr.aw.h(af))), Lk.Bd(dm)) == True{} : Bool})
    -> {Sp.bbits(R.sink_onto(D.ck_run_at(Arr.AR.toArr(t), start, n, dd, last, D.Cf{good, lazy, nice, ch, slow}), [])) == Sp.app(Wr.aw.view(Ek.cka(16n, af, last)), Sp.zeros(Wr.padb(U32.to_nat(Wr.aw.cnt(Wr.drain(16n, Ek.cka(16n, af, last))))))) : List<&2, Bool>}:
  +Mi = T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n)
  Equal.trans(List<&2, Bool>, Sp.bbits(R.sink_onto(D.ck_run_at(Arr.AR.toArr(t), start, n, dd, last, D.Cf{good, lazy, nice, ch, slow}), [])), Sp.bbits(R.sink_onto(D.ck_go(T.mtr(t, Mi), start, n, D.Cf{good, lazy, nice, ch, slow}, last), [])), Sp.app(Wr.aw.view(Ek.cka(16n, af, last)), Sp.zeros(Wr.padb(U32.to_nat(Wr.aw.cnt(Wr.drain(16n, Ek.cka(16n, af, last))))))),
    Equal.cong(Words.Sink, List<&2, Bool>, x => Sp.bbits(R.sink_onto(x, [])), D.ck_run_at(Arr.AR.toArr(t), start, n, dd, last, D.Cf{good, lazy, nice, ch, slow}), D.ck_go(T.mtr(t, Mi), start, n, D.Cf{good, lazy, nice, ch, slow}, last), Ek.CKR(t, d, h, hd, start, n, dd, last, D.Cf{good, lazy, nice, ch, slow}, hb)),
    Ek.CKSM(Mi, t, start, n, D.Cf{good, lazy, nice, ch, slow}, last, 1n+Es.kE(slow), Es.EDK(slow), af, dm, ebw, hw, hdm30, hs1, hs2))

# the last chunk: its blocks as BKL made them
def CKL(+t: Arr.D.BT, +d: Nat, +start: U32, +n: U32, +dd: U32, +good: U32, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool, +N: Nat, +Q: Nat, +af: Wr.AW, +fs: List<&2, St.Fb>,
    +ev: {Sp.bbits(R.sink_onto(D.ck_run_at(Arr.AR.toArr(t), start, n, dd, True{}, D.Cf{good, lazy, nice, ch, slow}), [])) == Sp.app(Wr.aw.view(af), Sp.zeros(Wr.padb(U32.to_nat(Wr.aw.cnt(Wr.drain(16n, af)))))) : List<&2, Bool>},
    +hv: {Wr.aw.view(af) == St.enc(fs, 0n) : List<&2, Bool>},
    +hsem: {St.sem(fs, P.pre(d, t, U32.to_nat(start))) == P.pre(d, t, N) : List<&2, U32>}, +hwf: {El.wfc(fs, P.pre(d, t, U32.to_nat(start)), Q, True{}) == True{} : Bool}, +hne: {Dc.isnilF(fs) == False{} : Bool})
    -> CKO(t, d, start, n, dd, True{}, good, lazy, nice, ch, slow, N, Q):
  +Pd = Sp.zeros(Wr.padb(U32.to_nat(Wr.aw.cnt(Wr.drain(16n, af)))))
  (fs, (Pd, (Equal.trans(List<&2, Bool>, Sp.bbits(R.sink_onto(D.ck_run_at(Arr.AR.toArr(t), start, n, dd, True{}, D.Cf{good, lazy, nice, ch, slow}), [])), Sp.app(Wr.aw.view(af), Pd), Sp.app(St.enc(fs, 0n), Pd), ev,
    Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Sp.app(l, Pd), Wr.aw.view(af), St.enc(fs, 0n), hv)), ({==}, (hsem, (hwf, hne))))))

# a middle chunk: then the empty stored block, no pad
def CKM(+t: Arr.D.BT, +d: Nat, +start: U32, +n: U32, +dd: U32, +good: U32, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool, +N: Nat, +Q: Nat, +dm: Nat, +af: Wr.AW, +fs: List<&2, St.Fb>,
    +ev: {Sp.bbits(R.sink_onto(D.ck_run_at(Arr.AR.toArr(t), start, n, dd, False{}, D.Cf{good, lazy, nice, ch, slow}), [])) == Sp.app(Wr.aw.view(Wr.ase(16n, af)), Sp.zeros(Wr.padb(U32.to_nat(Wr.aw.cnt(Wr.drain(16n, Wr.ase(16n, af))))))) : List<&2, Bool>},
    +hv: {Wr.aw.view(af) == St.enc(fs, 0n) : List<&2, Bool>},
    +hw: {Wr.wi(16n, af, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hs2: {Nat.is_lt(Nat.add(36n, Sk.hn(Wr.aw.h(af))), Lk.Bd(dm)) == True{} : Bool},
    +hsem: {St.sem(fs, P.pre(d, t, U32.to_nat(start))) == P.pre(d, t, N) : List<&2, U32>}, +hwf: {El.wfc(fs, P.pre(d, t, U32.to_nat(start)), Q, False{}) == True{} : Bool}, +hne: {Dc.isnilF(fs) == False{} : Bool})
    -> CKO(t, d, start, n, dd, False{}, good, lazy, nice, ch, slow, N, Q):
  +SB : List<&2, St.Fb> = [St.Fb{False{}, St.BS{[]}}]
  +H = P.pre(d, t, U32.to_nat(start))
  +Pd = Sp.zeros(Wr.padb(U32.to_nat(Wr.aw.cnt(Wr.drain(16n, Wr.ase(16n, af))))))
  +e1 = Equal.trans(List<&2, Bool>, Wr.aw.view(Wr.ase(16n, af)), Sp.app(Wr.aw.view(af), St.enc(SB, Sp.blen(Wr.aw.view(af)))), St.enc(El.fapp(fs, SB), 0n),
    Eo.SEE(16n, af, dm, hw, hdm30, hs2),
    Equal.trans(List<&2, Bool>, Sp.app(Wr.aw.view(af), St.enc(SB, Sp.blen(Wr.aw.view(af)))), Sp.app(St.enc(fs, 0n), St.enc(SB, Sp.blen(St.enc(fs, 0n)))), St.enc(El.fapp(fs, SB), 0n),
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Sp.app(l, St.enc(SB, Sp.blen(l))), Wr.aw.view(af), St.enc(fs, 0n), hv),
      Equal.sym(List<&2, Bool>, St.enc(El.fapp(fs, SB), 0n), Sp.app(St.enc(fs, 0n), St.enc(SB, Sp.blen(St.enc(fs, 0n)))), El.enc.fapp(fs, SB, 0n))))
  +eb = Equal.trans(List<&2, Bool>, Sp.bbits(R.sink_onto(D.ck_run_at(Arr.AR.toArr(t), start, n, dd, False{}, D.Cf{good, lazy, nice, ch, slow}), [])), Sp.app(Wr.aw.view(Wr.ase(16n, af)), Pd), Sp.app(St.enc(El.fapp(fs, SB), 0n), Pd), ev,
    Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Sp.app(l, Pd), Wr.aw.view(Wr.ase(16n, af)), St.enc(El.fapp(fs, SB), 0n), e1))
  +ep = Equal.cong(Nat, Bool, k => isnilB(Sp.zeros(k)), Wr.padb(U32.to_nat(Wr.aw.cnt(Wr.drain(16n, Wr.ase(16n, af))))), 0n, Eo.PZ(16n, af, dm, hw, hdm30, hs2))
  +es = Equal.trans(List<&2, U32>, St.sem(El.fapp(fs, SB), H), St.sem(SB, St.sem(fs, H)), P.pre(d, t, N), El.sem.fapp(fs, SB, H),
    Equal.trans(List<&2, U32>, St.sem(SB, St.sem(fs, H)), St.sem(fs, H), P.pre(d, t, N), Eo.SEM(St.sem(fs, H)), hsem))
  +ew = El.wfc.app(fs, SB, H, Q, False{}, hwf, Eo.WFE(St.sem(fs, H), Q), {==})
  (El.fapp(fs, SB), (Pd, (eb, (ep, (es, (ew, El.ne.fapp(fs, SB, hne)))))))

# Exported: one chunk from BKL's result at its start (BKS's af and fs with
# their facts, and room for the end)
def CKC(last: Bool, +t: Arr.D.BT, +d: Nat, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +start: U32, +n: U32, +dd: U32, +good: U32, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool,
    +hb: {T.ib(U32.to_nat(dd), d, (start - dd : U32), n) == True{} : Bool}, +N: Nat, +Q: Nat, +dm: Nat, +af: Wr.AW, +fs: List<&2, St.Fb>,
    +ebw: {D.bk_bw(D.bk_loop(U32.to_nat(((n - start) / 256 + 4 : U32)), D.Bk{Z.lzr(t, 1n+Es.kE(slow), n, Z.MZ{T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n), S.TS{[], Pk.Zt(4n), D.ts_mk(slow)}, start, 0, 0, 0, U32.is_ge(start, n), U32.is_ge(start, n)}), Wr.real(16n, Wr.AW{[], 65536, 0, 0, 0}, False{}), False{}}, D.Cf{good, lazy, nice, ch, slow}, last, (n - start + 4 : U32))) == Wr.real(16n, af, False{}) : D.Bw},
    +hv: {Wr.aw.view(af) == Sp.app(Wr.aw.view(Wr.AW{[], 65536, 0, 0, 0}), St.enc(fs, 0n)) : List<&2, Bool>},
    +hw: {Wr.wi(16n, af, dm) == True{} : Bool},
    +hsem: {St.sem(fs, P.pre(d, t, U32.to_nat(start))) == P.pre(d, t, N) : List<&2, U32>}, +hwf: {El.wfc(fs, P.pre(d, t, U32.to_nat(start)), Q, last) == True{} : Bool}, +hne: {Dc.isnilF(fs) == False{} : Bool},
    +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool},
    +hs1: {Nat.is_lt(Nat.add(4n, Nat.add(16n, Sk.hn(Wr.aw.h(Ek.cka(16n, af, last))))), Lk.Bd(dm)) == True{} : Bool}, +hs2: {Nat.is_lt(Nat.add(36n, Sk.hn(Wr.aw.h(af))), Lk.Bd(dm)) == True{} : Bool})
    -> CKO(t, d, start, n, dd, last, good, lazy, nice, ch, slow, N, Q):
  match last:
    case True{}:
      CKL(t, d, start, n, dd, good, lazy, nice, ch, slow, N, Q, af, fs, CKV(t, d, h, hd, start, n, dd, True{}, good, lazy, nice, ch, slow, hb, dm, af, ebw, hw, hdm30, hs1, hs2), hv, hsem, hwf, hne)
    case False{}:
      CKM(t, d, start, n, dd, good, lazy, nice, ch, slow, N, Q, dm, af, fs, CKV(t, d, h, hd, start, n, dd, False{}, good, lazy, nice, ch, slow, hb, dm, af, ebw, hw, hdm30, hs1, hs2), hv, hw, hdm30, hs2, hsem, hwf, hne)
