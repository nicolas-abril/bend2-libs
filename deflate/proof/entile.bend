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
import ../roundtrip.bend as R
import ../deflate.bend as D
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL

def isnilB(+bs: List<&2, Bool>) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{+b, +r}:
      False{}

# the padding: none after a chunk that is not the last, under a byte after the last
def pl(last: Bool, +Pd: List<&2, Bool>) -> Bool:
  match last:
    case True{}:
      Nat.is_lt(Sp.blen(Pd), 8n)
    case False{}:
      isnilB(Pd)

# the last pad is under a byte: zeros(padb c) has padb(c) < 8 bits
def zp.lt8(+c: Nat) -> {Nat.is_lt(Sp.blen(Sp.zeros(Wr.padb(c))), 8n) == True{} : Bool}:
  match c:
    case 0n:
      {==}
    case 1n+(+x0):
      match x0:
        case 0n:
          {==}
        case 1n+(+x1):
          match x1:
            case 0n:
              {==}
            case 1n+(+x2):
              match x2:
                case 0n:
                  {==}
                case 1n+(+x3):
                  match x3:
                    case 0n:
                      {==}
                    case 1n+(+x4):
                      match x4:
                        case 0n:
                          {==}
                        case 1n+(+x5):
                          match x5:
                            case 0n:
                              {==}
                            case 1n+(+x6):
                              match x6:
                                case 0n:
                                  {==}
                                case 1n+(+x7):
                                  match x7:
                                    case 0n:
                                      {==}
                                    case 1n+(+x8):
                                      {==}

# a chunk's blocks: fs, then the empty stored block unless last
def ckf(+fs: List<&2, St.Fb>, last: Bool) -> List<&2, St.Fb>:
  match last:
    case True{}:
      fs
    case False{}:
      El.fapp(fs, [St.Fb{False{}, St.BS{[]}}])

# the chunk's result
def CKO(+t: Arr.D.BT, +d: Nat, +start: U32, +n: U32, +dd: U32, +last: Bool, +good: U32, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool, +N: Nat, +Q: Nat) -> Data:
  Sigma<&2, &2, List<&2, St.Fb>, fc => Sigma<&2, &2, List<&2, Bool>, Pd => Sigma<&2, &2, {Sp.bbits(BL.sink_onto(D.ck_run_at(Arr.AR.toArr(t), start, n, dd, last, D.Cf{good, lazy, nice, ch, slow}), [])) == Sp.app(St.enc(fc, 0n), Pd) : List<&2, Bool>}, _ => Sigma<&2, &2, {pl(last, Pd) == True{} : Bool}, _ => Sigma<&2, &2, {St.sem(fc, P.pre(d, t, U32.to_nat(start))) == P.pre(d, t, N) : List<&2, U32>}, _ => Sigma<&2, &2, {El.wfc(fc, P.pre(d, t, U32.to_nat(start)), Q, last) == True{} : Bool}, _ => {Dc.isnilF(fc) == False{} : Bool}>>>>>>

# ebw's slow as CKSM states it (cf_slow of the config), over variables:
# the two differ only there, and the run's tables stay variables
def EBc(-t: Arr.D.BT, -M: T.MT, +Dk: Nat, +n: U32, +i0: U32, +good: U32, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool, -last: Bool, -af: Wr.AW, -Z4: Arr.D.BT, -W0: D.Bw,
    +e: {D.bk_bw(D.bk_loop(U32.to_nat(((n - i0) / 256 + 4 : U32)), D.Bk{Z.lzr(t, Dk, n, Z.MZ{M, S.TS{[], Z4, D.ts_mk(slow)}, i0, 0, 0, 0, U32.is_ge(i0, n), U32.is_ge(i0, n)}), W0, False{}}, D.Cf{good, lazy, nice, ch, slow}, last, (n - i0 + 4 : U32))) == Wr.real(16n, af, False{}) : D.Bw})
    -> {D.bk_bw(D.bk_loop(U32.to_nat(((n - i0) / 256 + 4 : U32)), D.Bk{Z.lzr(t, Dk, n, Z.MZ{M, S.TS{[], Z4, D.ts_mk(D.cf_slow(D.Cf{good, lazy, nice, ch, slow}))}, i0, 0, 0, 0, U32.is_ge(i0, n), U32.is_ge(i0, n)}), W0, False{}}, D.Cf{good, lazy, nice, ch, slow}, last, (n - i0 + 4 : U32))) == Wr.real(16n, af, False{}) : D.Bw}:
  e

# CKV's bits with cka(af, last) at a known last, over a variable for the
# run's bits (cka steps there and nowhere else)
def EVt(-X: List<&2, Bool>, -af: Wr.AW, +e: {X == Sp.app(Wr.aw.view(Ek.cka(16n, af, True{})), Sp.zeros(Wr.padb(U32.to_nat(Wr.aw.cnt(Wr.drain(16n, Ek.cka(16n, af, True{}))))))) : List<&2, Bool>})
    -> {X == Sp.app(Wr.aw.view(af), Sp.zeros(Wr.padb(U32.to_nat(Wr.aw.cnt(Wr.drain(16n, af)))))) : List<&2, Bool>}:
  e

def EVf(-X: List<&2, Bool>, -af: Wr.AW, +e: {X == Sp.app(Wr.aw.view(Ek.cka(16n, af, False{})), Sp.zeros(Wr.padb(U32.to_nat(Wr.aw.cnt(Wr.drain(16n, Ek.cka(16n, af, False{}))))))) : List<&2, Bool>})
    -> {X == Sp.app(Wr.aw.view(Wr.ase(16n, af)), Sp.zeros(Wr.padb(U32.to_nat(Wr.aw.cnt(Wr.drain(16n, Wr.ase(16n, af))))))) : List<&2, Bool>}:
  e

# the chunk's bytes read back: the final writer's (then the stored block's) bits, then the pad
def CKV(+t: Arr.D.BT, +d: Nat, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +start: U32, +n: U32, +dd: U32, +last: Bool, +good: U32, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool,
    +hb: {T.ib(U32.to_nat(dd), d, (start - dd : U32), n) == True{} : Bool}, +dm: Nat, +af: Wr.AW,
    +ebw: {D.bk_bw(D.bk_loop(U32.to_nat(((n - start) / 256 + 4 : U32)), D.Bk{Z.lzr(t, 1n+Es.kE(slow), n, Z.MZ{T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n), S.TS{[], Pk.Zt(4n), D.ts_mk(slow)}, start, 0, 0, 0, U32.is_ge(start, n), U32.is_ge(start, n)}), Wr.real(16n, Wr.AW{[], 65536, 0, 0, 0}, False{}), False{}}, D.Cf{good, lazy, nice, ch, slow}, last, (n - start + 4 : U32))) == Wr.real(16n, af, False{}) : D.Bw},
    +hw: {Wr.wi(16n, af, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool},
    +hs1: {Nat.is_lt(Nat.add(4n, Nat.add(16n, Sk.hn(Wr.aw.h(Ek.cka(16n, af, last))))), Lk.Bd(dm)) == True{} : Bool}, +hs2: {Nat.is_lt(Nat.add(36n, Sk.hn(Wr.aw.h(af))), Lk.Bd(dm)) == True{} : Bool})
    -> {Sp.bbits(BL.sink_onto(D.ck_run_at(Arr.AR.toArr(t), start, n, dd, last, D.Cf{good, lazy, nice, ch, slow}), [])) == Sp.app(Wr.aw.view(Ek.cka(16n, af, last)), Sp.zeros(Wr.padb(U32.to_nat(Wr.aw.cnt(Wr.drain(16n, Ek.cka(16n, af, last))))))) : List<&2, Bool>}:
  +Mi = T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n)
  Equal.trans(List<&2, Bool>, Sp.bbits(BL.sink_onto(D.ck_run_at(Arr.AR.toArr(t), start, n, dd, last, D.Cf{good, lazy, nice, ch, slow}), [])), Sp.bbits(BL.sink_onto(D.ck_go(T.mtr(t, Mi), start, n, D.Cf{good, lazy, nice, ch, slow}, last), [])), Sp.app(Wr.aw.view(Ek.cka(16n, af, last)), Sp.zeros(Wr.padb(U32.to_nat(Wr.aw.cnt(Wr.drain(16n, Ek.cka(16n, af, last))))))),
    Equal.cong(Words.Sink, List<&2, Bool>, x => Sp.bbits(BL.sink_onto(x, [])), D.ck_run_at(Arr.AR.toArr(t), start, n, dd, last, D.Cf{good, lazy, nice, ch, slow}), D.ck_go(T.mtr(t, Mi), start, n, D.Cf{good, lazy, nice, ch, slow}, last), Ek.CKR(t, d, h, hd, start, n, dd, last, D.Cf{good, lazy, nice, ch, slow}, hb)),
    Ek.CKSM(Mi, t, start, n, D.Cf{good, lazy, nice, ch, slow}, last, 1n+Es.kE(slow), Es.EDK(slow), af, dm,
      EBc(t, Mi, 1n+Es.kE(slow), n, start, good, lazy, nice, ch, slow, last, af, Pk.Zt(4n), Wr.real(16n, Wr.AW{[], 65536, 0, 0, 0}, False{}), ebw), hw, hdm30, hs1, hs2))

# the last chunk: its blocks as BKL made them
def CKL(+t: Arr.D.BT, +d: Nat, +start: U32, +n: U32, +dd: U32, +good: U32, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool, +N: Nat, +Q: Nat, +af: Wr.AW, +fs: List<&2, St.Fb>,
    +ev: {Sp.bbits(BL.sink_onto(D.ck_run_at(Arr.AR.toArr(t), start, n, dd, True{}, D.Cf{good, lazy, nice, ch, slow}), [])) == Sp.app(Wr.aw.view(af), Sp.zeros(Wr.padb(U32.to_nat(Wr.aw.cnt(Wr.drain(16n, af)))))) : List<&2, Bool>},
    +hv: {Wr.aw.view(af) == St.enc(fs, 0n) : List<&2, Bool>},
    +hsem: {St.sem(fs, P.pre(d, t, U32.to_nat(start))) == P.pre(d, t, N) : List<&2, U32>}, +hwf: {El.wfc(fs, P.pre(d, t, U32.to_nat(start)), Q, True{}) == True{} : Bool}, +hne: {Dc.isnilF(fs) == False{} : Bool})
    -> CKO(t, d, start, n, dd, True{}, good, lazy, nice, ch, slow, N, Q):
  +Pd = Sp.zeros(Wr.padb(U32.to_nat(Wr.aw.cnt(Wr.drain(16n, af)))))
  (fs, (Pd, (Equal.trans(List<&2, Bool>, Sp.bbits(BL.sink_onto(D.ck_run_at(Arr.AR.toArr(t), start, n, dd, True{}, D.Cf{good, lazy, nice, ch, slow}), [])), Sp.app(Wr.aw.view(af), Pd), Sp.app(St.enc(fs, 0n), Pd), ev,
    Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Sp.app(l, Pd), Wr.aw.view(af), St.enc(fs, 0n), hv)), (zp.lt8(U32.to_nat(Wr.aw.cnt(Wr.drain(16n, af)))), (hsem, (hwf, hne))))))

# a middle chunk: then the empty stored block, no pad
def CKM(+t: Arr.D.BT, +d: Nat, +start: U32, +n: U32, +dd: U32, +good: U32, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool, +N: Nat, +Q: Nat, +dm: Nat, +af: Wr.AW, +fs: List<&2, St.Fb>,
    +ev: {Sp.bbits(BL.sink_onto(D.ck_run_at(Arr.AR.toArr(t), start, n, dd, False{}, D.Cf{good, lazy, nice, ch, slow}), [])) == Sp.app(Wr.aw.view(Wr.ase(16n, af)), Sp.zeros(Wr.padb(U32.to_nat(Wr.aw.cnt(Wr.drain(16n, Wr.ase(16n, af))))))) : List<&2, Bool>},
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
  +eb = Equal.trans(List<&2, Bool>, Sp.bbits(BL.sink_onto(D.ck_run_at(Arr.AR.toArr(t), start, n, dd, False{}, D.Cf{good, lazy, nice, ch, slow}), [])), Sp.app(Wr.aw.view(Wr.ase(16n, af)), Pd), Sp.app(St.enc(El.fapp(fs, SB), 0n), Pd), ev,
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
      CKL(t, d, start, n, dd, good, lazy, nice, ch, slow, N, Q, af, fs, EVt(Sp.bbits(BL.sink_onto(D.ck_run_at(Arr.AR.toArr(t), start, n, dd, True{}, D.Cf{good, lazy, nice, ch, slow}), [])), af, CKV(t, d, h, hd, start, n, dd, True{}, good, lazy, nice, ch, slow, hb, dm, af, ebw, hw, hdm30, hs1, hs2)), hv, hsem, hwf, hne)
    case False{}:
      CKM(t, d, start, n, dd, good, lazy, nice, ch, slow, N, Q, dm, af, fs, EVf(Sp.bbits(BL.sink_onto(D.ck_run_at(Arr.AR.toArr(t), start, n, dd, False{}, D.Cf{good, lazy, nice, ch, slow}), [])), af, CKV(t, d, h, hd, start, n, dd, False{}, good, lazy, nice, ch, slow, hb, dm, af, ebw, hw, hdm30, hs1, hs2)), hv, hw, hdm30, hs2, hsem, hwf, hne)

# room for the chunk's end in BKL's final writer
def roomR(+fuel: Nat, +fin: Bool, +slow: Bool, +lf: U32, +d: Nat, +E: Nat, +t: Arr.D.BT, +n: U32, +lazy: U32, +nice: U32, +ch: U32, +good: U32, +last: Bool, +N: Nat, +d0: Nat, +dm: Nat, +Q: Nat, +B: Nat, +z: Z.MZ, +a: Wr.AW, +o: Nat,
    r: El.BR(fuel, fin, slow, lf, d, E, t, n, lazy, nice, ch, good, last, N, d0, dm, Q, B, z, a, o)) -> Bool:
  match r:
    case (+af, r1):
      Bool.and(Nat.is_lt(Nat.add(4n, Nat.add(16n, Sk.hn(Wr.aw.h(Ek.cka(16n, af, last))))), Lk.Bd(dm)), Nat.is_lt(Nat.add(36n, Sk.hn(Wr.aw.h(af))), Lk.Bd(dm)))

# Exported: one chunk from any BKL result at its start (BKS's), given room
# for the end in its final writer
def CKB(+t: Arr.D.BT, +d: Nat, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +start: U32, +n: U32, +dd: U32, +last: Bool, +good: U32, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool,
    +hb: {T.ib(U32.to_nat(dd), d, (start - dd : U32), n) == True{} : Bool}, +N: Nat, +Q: Nat, +dm: Nat, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool},
    r: El.BR(U32.to_nat(((n - start) / 256 + 4 : U32)), False{}, slow, (n - start + 4 : U32), d, Es.kE(slow), t, n, lazy, nice, ch, good, last, N, 16n, dm, Q, U32.to_nat(start), Z.MZ{T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n), S.TS{[], Pk.Zt(4n), D.ts_mk(slow)}, start, 0, 0, 0, U32.is_ge(start, n), U32.is_ge(start, n)}, Wr.AW{[], 65536, 0, 0, 0}, 0n),
    +hr: {roomR(U32.to_nat(((n - start) / 256 + 4 : U32)), False{}, slow, (n - start + 4 : U32), d, Es.kE(slow), t, n, lazy, nice, ch, good, last, N, 16n, dm, Q, U32.to_nat(start), Z.MZ{T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n), S.TS{[], Pk.Zt(4n), D.ts_mk(slow)}, start, 0, 0, 0, U32.is_ge(start, n), U32.is_ge(start, n)}, Wr.AW{[], 65536, 0, 0, 0}, 0n, r) == True{} : Bool})
    -> CKO(t, d, start, n, dd, last, good, lazy, nice, ch, slow, N, Q):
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
                              +H1 = Nat.is_lt(Nat.add(4n, Nat.add(16n, Sk.hn(Wr.aw.h(Ek.cka(16n, af, last))))), Lk.Bd(dm))
                              +H2 = Nat.is_lt(Nat.add(36n, Sk.hn(Wr.aw.h(af))), Lk.Bd(dm))
                              CKC(last, t, d, h, hd, start, n, dd, good, lazy, nice, ch, slow, hb, N, Q, dm, af, fs, ebw, hv, hw, hsem, hwf, hne, hdm30, Arr.BP.and.l(H1, H2, hr), Arr.BP.and.r(H1, H2, hr))

# Exported: one chunk, from its run's end (hend) and df_1's effect on each
# block (w, DFH), the dictionary's tables (hM, Es.MTI) and room for the end
# in the final writer (hr)
def CK1(+t: Arr.D.BT, +d: Nat, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +start: U32, +n: U32, +dd: U32, +last: Bool, +good: U32, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool,
    +hb: {T.ib(U32.to_nat(dd), d, (start - dd : U32), n) == True{} : Bool}, +N: Nat, +ku: U32, +Db: Nat, +hN: {U32.to_nat(n) == N : Nat},
    +hDb: {Nat.is_lt(Db, 32n) == True{} : Bool}, +hNb: {Nat.is_lt(Nat.add(N, 3n), Arr.AR.P2(Db)) == True{} : Bool}, +hZ: {Nat.is_lt(1n+Pk.q4(4n+N), Arr.AR.P2(d)) == True{} : Bool},
    +heK: El.KE(slow, ku), +hD: {Tb.chk(Tb.KD{}, U32.to_nat(32768), 1) == True{} : Bool}, +Q: Nat, +dm: Nat, +hdm: {Nat.is_lt(dm, 16n) == False{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool},
    +hI: {Nat.is_lt(U32.to_nat(start), 1n+N) == True{} : Bool}, +hM: {Bool.and(T.tle2(U32.to_nat(start), T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n)), P.mperf(T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n))) == True{} : Bool},
    +hend: {El.mend(U32.to_nat(((n - start) / 256 + 4 : U32)), False{}, Eb.semit(El.mpass(slow, U32.to_nat((n - start + 4 : U32)), d, t, n, lazy, nice, ch, Z.MZ{T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n), S.TS{[], Pk.Zt(4n), D.ts_mk(slow)}, start, 0, 0, 0, U32.is_ge(start, n), U32.is_ge(start, n)}), n), slow, U32.to_nat((n - start + 4 : U32)), d, t, n, lazy, nice, ch, Z.MZ{T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n), S.TS{[], Pk.Zt(4n), D.ts_mk(slow)}, start, 0, 0, 0, U32.is_ge(start, n), U32.is_ge(start, n)}) == True{} : Bool},
    +w: El.DFH(U32.to_nat(((n - start) / 256 + 4 : U32)), False{}, Eb.semit(El.mpass(slow, U32.to_nat((n - start + 4 : U32)), d, t, n, lazy, nice, ch, Z.MZ{T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n), S.TS{[], Pk.Zt(4n), D.ts_mk(slow)}, start, 0, 0, 0, U32.is_ge(start, n), U32.is_ge(start, n)}), n), slow, U32.to_nat((n - start + 4 : U32)), d, Es.kE(slow), t, n, lazy, nice, ch, last, 16n, dm, Q, U32.to_nat(start), Z.MZ{T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n), S.TS{[], Pk.Zt(4n), D.ts_mk(slow)}, start, 0, 0, 0, U32.is_ge(start, n), U32.is_ge(start, n)}, Wr.AW{[], 65536, 0, 0, 0}, 0n),
    +hr: {roomR(U32.to_nat(((n - start) / 256 + 4 : U32)), False{}, slow, (n - start + 4 : U32), d, Es.kE(slow), t, n, lazy, nice, ch, good, last, N, 16n, dm, Q, U32.to_nat(start), Z.MZ{T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n), S.TS{[], Pk.Zt(4n), D.ts_mk(slow)}, start, 0, 0, 0, U32.is_ge(start, n), U32.is_ge(start, n)}, Wr.AW{[], 65536, 0, 0, 0}, 0n, Es.BKS(slow, d, t, n, lazy, nice, ch, good, last, N, ku, Db, h, hd, h2, hN, hDb, hNb, hZ, heK, hD, dm, hdm, Q, start, T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n), 0n, hI, Arr.BP.and.l(T.tle2(U32.to_nat(start), T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n)), P.mperf(T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n)), hM), Arr.BP.and.r(T.tle2(U32.to_nat(start), T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n)), P.mperf(T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n)), hM), hend, w)) == True{} : Bool})
    -> CKO(t, d, start, n, dd, last, good, lazy, nice, ch, slow, N, Q):
  CKB(t, d, h, hd, start, n, dd, last, good, lazy, nice, ch, slow, hb, N, Q, dm, hdm30, Es.BKS(slow, d, t, n, lazy, nice, ch, good, last, N, ku, Db, h, hd, h2, hN, hDb, hNb, hZ, heK, hD, dm, hdm, Q, start, T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n), 0n, hI, Arr.BP.and.l(T.tle2(U32.to_nat(start), T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n)), P.mperf(T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n)), hM), Arr.BP.and.r(T.tle2(U32.to_nat(start), T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n)), P.mperf(T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n)), hM), hend, w), hr)

# Joining chunks
# --------------

def nilB(Pd: List<&2, Bool>, +h: {isnilB(Pd) == True{} : Bool}) -> {Pd == [] : List<&2, Bool>}:
  match Pd:
    case Nil{}:
      {==}
    case Con{+b, +r}:
      Arr.C1.Bool.clash.ft({Con{b, r} == [] : List<&2, Bool>}, h)

# Exported: a chunk that is not the last (no pad) then any stream: one
# stream (the second's offset is a whole number of bytes)
def JN(+f1: List<&2, St.Fb>, +f2: List<&2, St.Fb>, +P2: List<&2, Bool>, +z1: List<&2, U32>, +Pd1: List<&2, Bool>,
    +e1: {Sp.bbits(z1) == Sp.app(St.enc(f1, 0n), Pd1) : List<&2, Bool>}, +hp: {pl(False{}, Pd1) == True{} : Bool})
    -> {Sp.app(Sp.bbits(z1), Sp.app(St.enc(f2, 0n), P2)) == Sp.app(St.enc(El.fapp(f1, f2), 0n), P2) : List<&2, Bool>}:
  +E1 = St.enc(f1, 0n)
  +E2 = St.enc(f2, 0n)
  +m = Pk.lenn(z1)
  +ez = Equal.trans(List<&2, Bool>, Sp.bbits(z1), Sp.app(E1, Pd1), E1, e1,
    Equal.trans(List<&2, Bool>, Sp.app(E1, Pd1), Sp.app(E1, []), E1, Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Sp.app(E1, l), Pd1, [], nilB(Pd1, hp)), U.app.nil(E1)))
  +hl = Equal.trans(Nat, Sp.blen(E1), Sp.blen(Sp.bbits(z1)), Wr.d8(m), Equal.cong(List<&2, Bool>, Nat, l => Sp.blen(l), E1, Sp.bbits(z1), Equal.sym(List<&2, Bool>, Sp.bbits(z1), E1, ez)), Ta.blen.bb(z1))
  +ee = Equal.trans(List<&2, Bool>, St.enc(f2, Sp.blen(E1)), St.enc(f2, Wr.d8(m)), E2, Equal.cong(Nat, List<&2, Bool>, k => St.enc(f2, k), Sp.blen(E1), Wr.d8(m), hl),
    Equal.trans(List<&2, Bool>, St.enc(f2, Wr.d8(m)), St.enc(f2, Nat.add(Wr.d8(m), 0n)), E2, Equal.cong(Nat, List<&2, Bool>, k => St.enc(f2, k), Wr.d8(m), Nat.add(Wr.d8(m), 0n), Equal.sym(Nat, Nat.add(Wr.d8(m), 0n), Wr.d8(m), Arr.C4.Nat.add_zero(Wr.d8(m)))), Eo.ENC8(f2, m, 0n)))
  +ef = Equal.trans(List<&2, Bool>, St.enc(El.fapp(f1, f2), 0n), Sp.app(E1, St.enc(f2, Sp.blen(E1))), Sp.app(E1, E2), El.enc.fapp(f1, f2, 0n), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Sp.app(E1, l), St.enc(f2, Sp.blen(E1)), E2, ee))
  Equal.trans(List<&2, Bool>, Sp.app(Sp.bbits(z1), Sp.app(E2, P2)), Sp.app(E1, Sp.app(E2, P2)), Sp.app(St.enc(El.fapp(f1, f2), 0n), P2),
    Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Sp.app(l, Sp.app(E2, P2)), Sp.bbits(z1), E1, ez),
    Equal.trans(List<&2, Bool>, Sp.app(E1, Sp.app(E2, P2)), Sp.app(Sp.app(E1, E2), P2), Sp.app(St.enc(El.fapp(f1, f2), 0n), P2), Equal.sym(List<&2, Bool>, Sp.app(Sp.app(E1, E2), P2), Sp.app(E1, Sp.app(E2, P2)), U.app.assoc(E1, E2, P2)),
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Sp.app(l, P2), Sp.app(E1, E2), St.enc(El.fapp(f1, f2), 0n), Equal.sym(List<&2, Bool>, St.enc(El.fapp(f1, f2), 0n), Sp.app(E1, E2), ef))))
