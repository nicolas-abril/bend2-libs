# The decoder's end step (PAR-PLAN.md 12, xpb 60's task 3): run.bend's next
# at a state with the chain's batch done (rest []) and the next batch at or
# past the input's end (size <= p). The start's states (QA, QB, QC) are at
# p = 0 < size; QD's NV is NB there (NA has p < size), so the view the chain
# ends at (lce's END: Tq) is the input's last: eof, stop 2^32 - 1; lfi2's
# LDI then gives RDone and the window put out (a CJ chain is going, RGo,
# which dn at that stop rules out as lfi2's RGOX does), and the junk is
# stripped (lrz's OUJ, ljk's ORJ / RCAN): lrz's FINI. No law.
import Base
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/topa.bend as Ta
import ../../../deflate/proof/lzs.bend as Lz
import ../../../deflate/proof/stream.bend as St
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/packed.bend as Pk
import ../../../u64/u64.bend as U64
import ../../../u64/proof/word.bend as Uw
import ../../plan.bend as Pl
import ../chain.bend as C
import ../run.bend as Rn
import ./lround.bend as Lr
import ./lplace.bend as Lp
import ./lnfl.bend as Lnf
import ./lhq.bend as Lhq
import ./lwin.bend as Lw
import ./lswp2.bend as Lsw2
import ./lcw1.bend as Lcw1
import ./lcw2.bend as Lcw2
import ./lrg.bend as Lrg
import ./lcr2.bend as Lcr2
import ./lvw0.bend as Lw0
import ./lvw1.bend as Lw1
import ./lvq.bend as Lvq
import ./lvn.bend as Lvn
import ./lemp.bend as Lemp
import ./lce.bend as Lce
import ./ljk.bend as Ljk
import ./lrz.bend as Lrz
import ./lrz2.bend as Lrz2
import ./lfi2.bend as Lfi2

# Arithmetic
# ----------

# Exported: a batch at 0 is not at or past a nonempty input's end
def ZB(+size: U32, +bp: U32, +h0: {bp == 0 : U32}, +hpos: {U32.is_lt(0, size) == True{} : Bool}, +hn: {U32.is_le(size, bp) == True{} : Bool}) -> {False{} == True{} : Bool}:
  +h3 = Nt.lt.le(U32.to_nat(size), U32.to_nat(0), U32.to_nat(bp), Nt.u.lt(0, size, hpos), Lz.ule.nat(size, bp, hn))
  (%h0 : {Nat.is_lt(U32.to_nat(0), U32.to_nat(_)) == True{} : Bool}; h3)

# Exported: a batch below the input's end is not at or past it
def NAX(+size: U32, +bp: U32, +h4: {U32.is_lt(bp, size) == True{} : Bool}, +hn: {U32.is_le(size, bp) == True{} : Bool}) -> {False{} == True{} : Bool}:
  +B0 = U32.to_nat(bp)
  +h3 = Nt.lt.le(U32.to_nat(size), B0, B0, Nt.u.lt(bp, size, h4), Lz.ule.nat(size, bp, hn))
  Equal.trans(Bool, False{}, Nat.is_lt(B0, B0), True{}, Equal.sym(Bool, Nat.is_lt(B0, B0), False{}, Pk.lt.irrefl(B0)), h3)

# Exported: the bytes left at q are at most cs0 when q + cs0 is past the
# input's end
def LFL(+size: U32, +cs0: U32, +q: U32, +hq: {U32.is_lt(q, size) == True{} : Bool},
    +e2: {U32.to_nat((q + cs0 : U32)) == Nat.add(U32.to_nat(q), U32.to_nat(cs0)) : Nat}, +hl: {U32.is_lt((q + cs0 : U32), size) == False{} : Bool})
    -> {Nat.is_lt(U32.to_nat(Lw0.vlf(size, q)), 1n+U32.to_nat(cs0)) == True{} : Bool}:
  +Q0 = U32.to_nat(q)
  +V = U32.to_nat(Lw0.vlf(size, q))
  +C0 = U32.to_nat(cs0)
  +S0 = U32.to_nat(size)
  +X = U32.to_nat((q + cs0 : U32))
  +h1 = Nt.nlt.le(S0, X, Nt.u.nlt((q + cs0 : U32), size, hl))
  +h2 = Equal.trans(Bool, Nat.is_lt(S0, 1n+Nat.add(Q0, C0)), Nat.is_lt(S0, 1n+X), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(S0, 1n+x), Nat.add(Q0, C0), X, Equal.sym(Nat, X, Nat.add(Q0, C0), e2)), h1)
  +h3 = Equal.trans(Bool, Nat.is_lt(Nat.add(Q0, V), 1n+Nat.add(Q0, C0)), Nat.is_lt(S0, 1n+Nat.add(Q0, C0)), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, 1n+Nat.add(Q0, C0)), Nat.add(Q0, V), S0, Lw0.VLF(size, q, hq)), h2)
  Nt.nlt.le(V, C0, Lvn.LEC(Q0, V, C0, h3))

# Exported: the last view's stop is the largest word
def VVM(+size: U32, +cs0: U32, +q: U32, +hq: {U32.is_lt(q, size) == True{} : Bool},
    +e2: {U32.to_nat((q + cs0 : U32)) == Nat.add(U32.to_nat(q), U32.to_nat(cs0)) : Nat}, +hl: {U32.is_lt((q + cs0 : U32), size) == False{} : Bool})
    -> {Lw1.vvs(size, cs0, q) == 4294967295 : U32}:
  Equal.cong(Bool, U32, c => D.pick(c, 4294967295, ((q + cs0) << 3n : U32)), U32.is_le(Lw0.vlf(size, q), cs0), True{}, Lz.ule.of(Lw0.vlf(size, q), cs0, LFL(size, cs0, q, hq, e2, hl)))

# Exported: the last view ends the input (its eof)
def EOFT(+size: U32, +look: U32, +cs0: U32, +q: U32, +hq: {U32.is_lt(q, size) == True{} : Bool},
    +e2: {U32.to_nat((q + cs0 : U32)) == Nat.add(U32.to_nat(q), U32.to_nat(cs0)) : Nat}, +hl: {U32.is_lt((q + cs0 : U32), size) == False{} : Bool},
    +hcl0: {U32.to_nat((cs0 + look : U32)) == Nat.add(U32.to_nat(cs0), U32.to_nat(look)) : Nat})
    -> {U32.is_eq(Rn.vw_n(size, look, cs0, q), Lw0.vlf(size, q)) == True{} : Bool}:
  +A = (cs0 + look : U32)
  +W0 = Lw0.vlf(size, q)
  +V = U32.to_nat(W0)
  +C0 = U32.to_nat(cs0)
  +X0 = U32.to_nat(A)
  +hCX = Nt.le.rwr(X0, Nat.add(C0, U32.to_nat(look)), C0, hcl0, Nt.le.addr(C0, U32.to_nat(look)))
  +hVX = Nt.le.trans(V, C0, X0, LFL(size, cs0, q, hq, e2, hl), hCX)
  +hc = Equal.trans(Bool, U32.is_lt(A, W0), Nat.is_lt(X0, V), False{}, Arr.AR.u32.lt(A, W0), Nt.le.flip(V, X0, hVX))
  Equal.trans(Bool, U32.is_eq(D.pick(U32.is_lt(A, W0), A, W0), W0), U32.is_eq(D.pick(False{}, A, W0), W0), True{},
    Equal.cong(Bool, Bool, c => U32.is_eq(D.pick(c, A, W0), W0), U32.is_lt(A, W0), False{}, hc), Nt.ueqr(W0))

# Exported: 1 + the largest word is 2^(1 + e31) (e31 = 31 a variable, so
# that the checker never meets 2^32 closed on both sides)
def HMX(+u: U32, +hu: {u == 4294967295 : U32}, +e31: Nat, +h31: {e31 == 31n : Nat}) -> {1n+U32.to_nat(u) == Arr.AR.P2(1n+e31) : Nat}:
  +m = U32.to_nat(u)
  +e1 = Lvq.UMX(m, U32.to_nat(U32.add(u, 1)), U64.bit(U32.is_lt(U32.add(u, 1), u)), U32.to_nat(1), Uw.A32(u, 1),
    (%Equal.sym(U32, u, 4294967295, hu) : {U32.to_nat(U32.add(_, 1)) == 0n : Nat}; {==}),
    (%Equal.sym(U32, u, 4294967295, hu) : {U64.bit(U32.is_lt(U32.add(_, 1), _)) == 1n : Nat}; {==}), {==})
  +e2 = Equal.trans(Nat, Arr.C4.Nat.up(32n, 1n), U64.up(32n, 1n), 1n+m, Equal.sym(Nat, U64.up(32n, 1n), Arr.C4.Nat.up(32n, 1n), Lvq.UPE(32n, 1n)),
    Equal.trans(Nat, U64.up(32n, 1n), Nat.add(m, 1n), 1n+m, e1, Arr.C4.Nat.add_comm(m, 1n)))
  +e3 = Equal.cong(Nat, Nat, x => Arr.C4.Nat.up(1n+x, 1n), e31, 31n, h31)
  Equal.sym(Nat, Arr.AR.P2(1n+e31), 1n+m, Equal.trans(Nat, Arr.C4.Nat.up(1n+e31, 1n), Arr.C4.Nat.up(32n, 1n), 1n+m, e3, e2))

# or(False, x) is x
def ORF(+x: Bool, +h: {Bool.or(False{}, x) == True{} : Bool}) -> {x == True{} : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      h

# Exported: the pieces of w's chain are wl(w)'s
def COCW(+w: Lcw2.Cw, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat) -> {Lfi2.coc(Lcw2.chw(w, d, z, I, N, n, e)) == Lp.ocd(Lemp.wl(w)) : List<&1, C.Oc>}:
  match w:
    case Lcw2.WI{+cs}:
      match cs:
        case Lsw2.Cs{+x, +p, +l, +crc, +cnt, +total, +from, +em, +eofr, +s}:
          {==}
    case Lcw2.WJ{+cj}:
      match cj:
        case Lcw1.Cj{+x, +p, +l, +y, +crc, +cnt, +total, +from, +em, +eofr}:
          {==}

# A chain due a cut (CJ) is going: not done at the last stop
# ----------------------------------------------------------

# lfi2's RGOX with the invariant's window o2 apart from the chain's o
def RGOXJ(at: Rr.At, -a: Array<U32>, +bp: U32, +n1: U32, +buf: U32, +bc: U32, -o: Array<U32>, -o2: Array<U32>, +pos: U32, ph: W.Ph, +last: Bool,
    +crc: U32, +cnt: U32, +total: U32, +from: U32, -eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, +base: U32, +stop: U32, +e31: Nat, +h31: {e31 == 31n : Nat}, +hmx: {1n+U32.to_nat(stop) == Arr.AR.P2(1n+e31) : Nat},
    +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, +P: Nat, +v: Nat,
    +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +hsk: {Nat.is_lt(Ta.d8(U32.to_nat(bp)), U32.to_nat(bc)) == False{} : Bool},
    +hdn: {Lp.dn(C.place(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, base), stop) == True{} : Bool},
    +ra: R4.RA(K, at, W.Wz{D.Br{a, bp, n1, buf, bc}, o2, pos, ph, last}, crc, cnt, from, eof, Rr.RGo{}, d, z, I, N, n, e, lim, Q, G, out, m)) -> {False{} == True{} : Bool}:
  match at:
    case Rr.AMem{+seen}:
      +q = (((bp + base) << 3n) - bc : U32)
      +hd = Lhq.DNA(Rr.AMem{seen}, a, bp, n1, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, stop, hdn)
      +hE = Lp.ENV.hE(z, I, N, n, d, eof, e, lim, Q, Lp.HY.env(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop, hy))
      +hBp = Lp.AF.RM(K, W.Wz{D.Br{a, bp, n1, buf, bc}, o2, pos, ph, last}, from, crc, cnt, eof, seen, d, z, I, N, n, e, lim, Q, G, out, m, hE, ra)
      +hq = Lfi2.PQL(v, e31, h31, Lp.HY.hv(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop, hy), bp, base, bc, N, hBp, Lp.HY.hB(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop, hy), hsk, stop, hmx)
      Equal.trans(Bool, False{}, U32.is_le(stop, q), True{}, Equal.sym(Bool, U32.is_le(stop, q), False{}, hq), hd)
    case Rr.ATrl{}:
      Lhq.DNA(Rr.ATrl{}, a, bp, n1, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, stop, hdn)
    case Rr.AHdr{}:
      Lhq.DNA(Rr.AHdr{}, a, bp, n1, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, stop, hdn)
    case Rr.AFirst{}:
      Lhq.DNA(Rr.AFirst{}, a, bp, n1, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, stop, hdn)
    case Rr.AScan{fl, hp}:
      Lhq.DNA(Rr.AScan{fl, hp}, a, bp, n1, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, stop, hdn)

# Exported: a chain with CJ done (dn) at the last stop, not stk: absurd
def ENDJ(c: C.Ch, +base: U32, +stop: U32, +e31: Nat, +h31: {e31 == 31n : Nat}, +hmx: {1n+U32.to_nat(stop) == Arr.AR.P2(1n+e31) : Nat}, +K: R4.Km,
    +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +P: Nat, +v: Nat,
    +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +ob: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat,
    +cj: Lw.CJ(c, K, d, z, I, N, n, eof, e, lim, Q, ob, Wb, G, m), +hdn: {Lp.dn(C.place(c, base), stop) == True{} : Bool}, +hsk: {Lp.stk(c) == False{} : Bool}) -> {False{} == True{} : Bool}:
  match c:
    case C.Ch{rd, +em, oc}:
      match rd:
        case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eofr, st}:
          match zz:
            case W.Wz{br, o, +pos, ph, +last}:
              match br:
                case D.Br{a, +bp, +n1, +buf, +bc}:
                  match cj:
                    case (+p, +j1):
                      match j1:
                        case (+hat, +j2):
                          match j2:
                            case (+hst, +j3):
                              match j3:
                                case (+os, +j4):
                                  match j4:
                                    case (+ey, +j5):
                                      match j5:
                                        case (+y, +j6):
                                          match j6:
                                            case (+ho, +j7):
                                              match j7:
                                                case (+hpos, +j8):
                                                  match j8:
                                                    case (+hfr, +j9):
                                                      match j9:
                                                        case (+hO, +j10):
                                                          match j10:
                                                            case (+sfx, +j11):
                                                              match j11:
                                                                case (+h2e, +j12):
                                                                  match j12:
                                                                    case (+pf, +j13):
                                                                      match j13:
                                                                        case (+hlB, +j14):
                                                                          match j14:
                                                                            case (+hBA, +j15):
                                                                              match j15:
                                                                                case (+hce, +j16):
                                                                                  match j16:
                                                                                    case (+hco, +j17):
                                                                                      match j17:
                                                                                        case (+ri, +hh):
                                                                                          match ri:
                                                                                            case (+heo, +r2):
                                                                                              match r2:
                                                                                                case (+hs, +ra):
                                                                                                  RGOXJ(at, a, bp, n1, buf, bc, o, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, stop, e31, h31, hmx, K, d, z, I, N, n, eof, e, lim, Q, G, ob, m, P, v, hy, hsk,
                                                                                                    (%hst : {Lp.dn(C.place(C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, _}, em, oc}, base), stop) == True{} : Bool}; hdn),
                                                                                                    (%Equal.sym(Rr.At, at, Lr.pa(p), hat) : R4.RA(K, _, W.Wz{D.Br{a, bp, n1, buf, bc}, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last}, crc, cnt, from, eof, Rr.RGo{}, d, z, I, N, n, e, lim, Q, G, ob, m); ra))

# The end
# -------

# Exported: run.bend's last at the chain of CW, done at the input's last
# view: RDone and the window put out (CI: lfi2's LDI; CJ: absurd)
def ENDC(j: Bool, c: C.Ch, +base: U32, +stop: U32, +e31: Nat, +h31: {e31 == 31n : Nat}, +hmx: {1n+U32.to_nat(stop) == Arr.AR.P2(1n+e31) : Nat}, +K: R4.Km, +hk: {R4.isok(K) == True{} : Bool},
    +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +heof: {eof == True{} : Bool}, +e: Nat, +lim: U32, +Q: Nat, +P: Nat, +v: Nat,
    +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +ob: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat,
    +cw: Lw.CW(j, c, c, c, K, d, z, I, N, n, eof, e, lim, Q, ob, Wb, G, m), +hdn: {Lp.dn(C.place(c, base), stop) == True{} : Bool},
    +hnf: {Lnf.nfc(c) == True{} : Bool}, +hsk: {Lp.stk(c) == False{} : Bool}, +l: List<&2, Lp.Od>, +hl: {Lfi2.coc(c) == Lp.ocd(l) : List<&1, C.Oc>},
    b: Rn.Bt, +ll: Rn.Lp, +cf: Rn.Cf, +t16: Nat)
    -> Lfi2.GL(Rn.last(C.Cb{c, base}, b, ll, cf, t16), b, ll, cf, t16, Wb, ob):
  match j:
    case True{}:
      Nt.clash.ft(Lfi2.GL(Rn.last(C.Cb{c, base}, b, ll, cf, t16), b, ll, cf, t16, Wb, ob), ENDJ(c, base, stop, e31, h31, hmx, K, d, z, I, N, n, eof, e, lim, Q, P, v, hy, ob, Wb, G, m, cw, hdn, hsk))
    case False{}:
      Lfi2.LDI(c, base, stop, e31, h31, hmx, K, hk, d, z, I, N, n, eof, heof, e, lim, Q, P, v, hy, ob, Wb, G, m, cw, hdn, hnf, hsk, l, hl, b, ll, cf, t16)

# Exported: the facts of the last view: eof, its stop the largest word
def EF(+eof: Bool, +stop: U32, +e31: Nat) -> Data:
  Sigma<&2, &2, {eof == True{} : Bool}, _ => {1n+U32.to_nat(stop) == Arr.AR.P2(1n+e31) : Nat}>

# Exported: the view a chain ends at (Tq) with NV at p >= size is the
# input's last (NB)
def ENDV(+Tq: Lcr2.Vq, +size: U32, +look: U32, +bp: U32, +nv: Lvn.NV<Tq, size, look, bp>, +hn: {U32.is_le(size, bp) == True{} : Bool}, +hlk: {look == 130048 : U32},
    +I: Nat, +N: Nat, +eof: Bool, +base: U32, +stop: U32, +eT: {Lcr2.Vq{I, N, eof, base, stop} == Tq : Lcr2.Vq}, +e31: Nat, +h31: {e31 == 31n : Nat}) -> EF(eof, stop, e31):
  match nv:
    case Lvn.NA{+q, +cs0, +cr0, +hT, +hq, +e4, +e2, +h4}:
      Nt.clash.ft(EF(eof, stop, e31), NAX(size, bp, h4, hn))
    case Lvn.NB{+q, +cs0, +cr0, +hT, +hq, +e2, +hl, +h4}:
      +ew = Equal.trans(Lcr2.Vq, Lcr2.Vq{I, N, eof, base, stop}, Tq, Lvq.vqv(size, look, cs0, q), eT, hT)
      +E0 = U32.is_eq(Rn.vw_n(size, look, cs0, q), Lw0.vlf(size, q))
      +he = Equal.trans(Bool, eof, E0, True{}, Equal.sym(Bool, E0, eof, Lvn.EQE(I, N, eof, base, stop, size, look, cs0, q, ew)), EOFT(size, look, cs0, q, hq, e2, hl, Lvn.HCLL(cs0, look, hlk, cr0)))
      +hs = Equal.trans(U32, stop, Lw1.vvs(size, cs0, q), 4294967295, Equal.sym(U32, Lw1.vvs(size, cs0, q), stop, Lvn.EQS(I, N, eof, base, stop, size, look, cs0, q, ew)), VVM(size, cs0, q, hq, e2, hl))
      (he, HMX(stop, hs, e31, h31))

# Exported: CRI with nothing left at the input's last view: run.bend's
# last there is RDone with the window put out
def ENDK(+w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat,
    +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Lcr2.Vq,
    +e31: Nat, +h31: {e31 == 31n : Nat}, +ef: EF(eof, stop, e31),
    +cri: Lcr2.CRI(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, False{}, []}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq),
    +hk: {R4.isok(K) == True{} : Bool}, b: Rn.Bt, +ll: Rn.Lp, +cf: Rn.Cf, +t16: Nat)
    -> Lfi2.GL(Rn.last(C.Cb{Lcw2.chw(w, d, z, I, N, n, e), base}, b, ll, cf, t16), b, ll, cf, t16, Wb, out):
  match ef:
    case (+heof, +hmx):
      match cri:
        case (+hy, +c1):
          match c1:
            case (+cw, +c2):
              match c2:
                case (+sk, +c3):
                  match c3:
                    case (+nf, +c4):
                      match c4:
                        case (+dn, +vr):
                          ENDC(j, Lcw2.chw(w, d, z, I, N, n, e), base, stop, e31, h31, hmx, K, hk, d, z, I, N, n, eof, heof, e, lim, Q, P, v, hy, out, Wb, G, m, cw,
                            ORF(Lp.dn(C.place(Lcw2.chw(w, d, z, I, N, n, e), base), stop), dn), nf, sk, Lemp.wl(w), COCW(w, d, z, I, N, n, e), b, ll, cf, t16)

# FINI from the strip of the junk
def FINJ(+l0: List<&2, Lp.Od>, -b: Rn.Bt, +l: Rn.Lp, +cf: Rn.Cf, +t16: Nat, +W2: List<&2, U32>, +Wt: List<&2, U32>, +Jall: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat,
    +ew: {W2 == St.onto(List.append(&2, U32, Lk.rev_onto(Jall, []), out), []) : List<&2, U32>},
    +r: Sigma<&2, &2, List<&2, U32>, Wt2 => Sigma<&2, &2, {W2 == Lk.lapp(Wt2, Jall) : List<&2, U32>}, _ => Lr.OU(Lp.ocd(l0), Wt2, Wt)>>)
    -> Lrz.FINI(List.reverse(&1, C.Oc, Lp.ocd(l0)), Rn.Pz{C.start(4n), [], b, l, cf, t16}, Rr.RDone{}, Wt, z, K, out, e, lim, e32):
  match r:
    case (+Wt2, +r1):
      match r1:
        case (+eW, +ou2):
          +o2 = St.onto(out, [])
          +O1 = List.append(&2, U32, Lk.rev_onto(Jall, []), out)
          +h = Equal.trans(List<&2, U32>, Lk.lapp(Wt2, Jall), W2, Lk.lapp(o2, Jall), Equal.sym(List<&2, U32>, W2, Lk.lapp(Wt2, Jall), eW),
            Equal.trans(List<&2, U32>, W2, St.onto(O1, []), Lk.lapp(o2, Jall), ew, Ljk.ORJ(Jall, out)))
          ({==}, (l0, ({==}, (Wt2, (ou2, Ljk.RCAN(Wt2, o2, Jall, h))))))

# Exported: NXI at last from LDI's GL over the junk
def FING(-c: C.Ch, +base: U32, -b: Rn.Bt, +l: Rn.Lp, +cf: Rn.Cf, +t16: Nat, +Wt: List<&2, U32>, +Jall: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat,
    +gl: Lfi2.GL(Rn.last(C.Cb{c, base}, b, l, cf, t16), b, l, cf, t16, Lk.lapp(Wt, Jall), List.append(&2, U32, Lk.rev_onto(Jall, []), out)))
    -> Lrz.NXI(Rn.last(C.Cb{c, base}, b, l, cf, t16), Wt, z, K, out, e, lim, e32):
  match gl:
    case (+l0, +g1):
      match g1:
        case (+eq, +g2):
          match g2:
            case (+W2, +g3):
              match g3:
                case (+ou, +ew):
                  (%Equal.sym(Rn.Nx, Rn.last(C.Cb{c, base}, b, l, cf, t16), Rn.Nx{List.reverse(&1, C.Oc, Lp.ocd(l0)), Rn.Pz{C.start(4n), [], b, l, cf, t16}, Rr.RDone{}}, eq) : Lrz.NXI(_, Wt, z, K, out, e, lim, e32);
                    FINJ(l0, b, l, cf, t16, W2, Wt, Jall, z, K, out, e, lim, e32, ew, Lrz.OUJ(l0, W2, Wt, Jall, ou)))

# Exported: QD's end: the step's pieces and the output, RDone
def ENDD(-c: C.Cb, +bspec: Bool, +bp: U32, +bp2: U32, xs: List<&1, C.Sx>, +fd: Pl.Found, +bspec2: Bool, +bp3: U32, t: C.Rt, +l: Rn.Lp, +cf: Rn.Cf, +t16: Nat,
    +Wt: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +hk: {R4.isok(K) == True{} : Bool}, +e31: Nat, +h31: {e31 == 31n : Nat},
    +hn: {U32.is_le(Rn.cf_size(cf), bp) == True{} : Bool}, +hlk: {Rn.cf_look(cf) == 130048 : U32},
    +w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +son: Bool, +vds: List<&2, Lrg.Vd>, +Jall: List<&2, U32>, +B: Nat, +Tq: Lcr2.Vq,
    +ec: {c == C.Cb{Lcw2.chw(w, d, z, I, N, n, e), base} : C.Cb}, +er: {[] == Lcr2.rst(son, stop, Lrg.vsxs(z, vds, 16384n, 17n)) : List<&1, C.Sx>},
    +cri: Lcr2.CRI(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, K, z, e, lim, S.p2(15n), List.append(&2, U32, Lk.rev_onto(Jall, []), out), Lk.lapp(Wt, Jall), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, B, Tq),
    +nv: Lvn.NV<Tq, Rn.cf_size(cf), Rn.cf_look(cf), bp>)
    -> Lrz.NXI(Rn.last(c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, l, cf, t16), Wt, z, K, out, e, lim, e32):
  +O1 = List.append(&2, U32, Lk.rev_onto(Jall, []), out)
  +W1 = Lk.lapp(Wt, Jall)
  +hr = Equal.sym(List<&1, C.Sx>, [], Lcr2.rst(son, stop, Lrg.vsxs(z, vds, 16384n, 17n)), er)
  +eT = Lce.END(w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds, K, z, e, lim, S.p2(15n), O1, W1, 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, B, Tq, cri, hr)
  +cri0 = Lrz2.ENDZ(w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds, K, z, e, lim, S.p2(15n), O1, W1, 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, B, Tq, hr, cri)
  +ef = ENDV(Tq, Rn.cf_size(cf), Rn.cf_look(cf), bp, nv, hn, hlk, I, N, eof, base, stop, eT, e31, h31)
  (%Equal.sym(C.Cb, c, C.Cb{Lcw2.chw(w, d, z, I, N, n, e), base}, ec) : Lrz.NXI(Rn.last(_, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, l, cf, t16), Wt, z, K, out, e, lim, e32);
    FING(Lcw2.chw(w, d, z, I, N, n, e), base, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, l, cf, t16, Wt, Jall, z, K, out, e, lim, e32,
      ENDK(w, j, d, I, N, n, eof, P, v, base, stop, G, m, K, z, e, lim, S.p2(15n), O1, W1, 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, B, Tq, e31, h31, ef, cri0, hk,
        Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, l, cf, t16)))

# the state at the end: the start's (p = 0) cannot be, QD ends
def ENDR(-c: C.Cb, +bspec: Bool, +bp: U32, +bp2: U32, xs: List<&1, C.Sx>, +fd: Pl.Found, +bspec2: Bool, +bp3: U32, t: C.Rt, +l: Rn.Lp, +cf: Rn.Cf, +t16: Nat,
    +Wt: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +hk: {R4.isok(K) == True{} : Bool}, +e31: Nat, +h31: {e31 == 31n : Nat},
    +hn: {U32.is_le(Rn.cf_size(cf), bp) == True{} : Bool}, +gf: Lrz.GF(cf, z), +rq: Lrz.RQ<c, [], xs, t, bspec, bp, bp2, bspec2, bp3, cf, Wt, z, K, out, e, lim, e32>)
    -> Lrz.NXI(Rn.last(c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, l, cf, t16), Wt, z, K, out, e, lim, e32):
  match gf:
    case (+hlk, +g1):
      match g1:
        case (+hsz, +hpos):
          match rq:
            case Lrz.QA{+ec, +er, +ex, +et, +h0, +h1, +h2, +ew}:
              Nt.clash.ft(Lrz.NXI(Rn.last(c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, l, cf, t16), Wt, z, K, out, e, lim, e32), ZB(Rn.cf_size(cf), bp, h0, hpos, hn))
            case Lrz.QB{+ec, +er, +ex, +h0, +h1, +tb, +ew}:
              Nt.clash.ft(Lrz.NXI(Rn.last(c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, l, cf, t16), Wt, z, K, out, e, lim, e32), ZB(Rn.cf_size(cf), bp, h0, hpos, hn))
            case Lrz.QC{+ec, +er, +h0, +xb, +tb, +ew}:
              Nt.clash.ft(Lrz.NXI(Rn.last(c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, l, cf, t16), Wt, z, K, out, e, lim, e32), ZB(Rn.cf_size(cf), bp, h0, hpos, hn))
            case Lrz.QD{+w, +j, +d, +I, +N, +n, +eof, +P, +v, +base, +stop, +G, +m, +son, +vds, +Jall, +B, +Tq, +ec, +er, +cri, +hB0, +nv, +xb, +tb}:
              ENDD(c, bspec, bp, bp2, xs, fd, bspec2, bp3, t, l, cf, t16, Wt, z, K, out, e, lim, e32, hk, e31, h31, hn, hlk,
                w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds, Jall, B, Tq, ec, er, cri, nv)

# run.bend's turn at the end
def TURNE(end: Bool, +hend: {end == True{} : Bool}, -c: C.Cb, +bspec: Bool, +bp: U32, +bp2: U32, -xs: List<&1, C.Sx>, +fd: Pl.Found, +bspec2: Bool, +bp3: U32, -t: C.Rt, +l: Rn.Lp, +cf: Rn.Cf, +t16: Nat,
    +Wt: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat,
    +r: Lrz.NXI(Rn.last(c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, l, cf, t16), Wt, z, K, out, e, lim, e32))
    -> Lrz.SPI(Rn.turn(end, c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, l, cf, t16), Wt, z, K, out, e, lim, e32):
  match end:
    case True{}:
      r
    case False{}:
      Nt.clash.ft(Lrz.SPI(Rn.turn(False{}, c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, l, cf, t16), Wt, z, K, out, e, lim, e32), hend)

# Exported: run.bend's next with the chain's batch done (rest []) and the
# next batch at or past the input's end: the end (FINI)
def ENDQ(-c: C.Cb, +bspec: Bool, +bp: U32, +bp2: U32, xs: List<&1, C.Sx>, +fd: Pl.Found, +bspec2: Bool, +bp3: U32, t: C.Rt, +l: Rn.Lp, +cf: Rn.Cf, +t16: Nat,
    +Wt: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +hk: {R4.isok(K) == True{} : Bool}, +e31: Nat, +h31: {e31 == 31n : Nat},
    +hn: {U32.is_le(Rn.cf_size(cf), bp) == True{} : Bool}, +hz: Lrz.PZI(Rn.Pz{c, [], Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, l, cf, t16}, Wt, z, K, out, e, lim, e32))
    -> Lrz.SPI(Rn.next(Rn.Pz{c, [], Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, l, cf, t16}), Wt, z, K, out, e, lim, e32):
  match hz:
    case (+gf, +rq):
      TURNE(U32.is_le(Rn.cf_size(cf), bp), hn, c, bspec, bp, bp2, xs, fd, bspec2, bp3, t, l, cf, t16, Wt, z, K, out, e, lim, e32,
        ENDR(c, bspec, bp, bp2, xs, fd, bspec2, bp3, t, l, cf, t16, Wt, z, K, out, e, lim, e32, hk, e31, h31, hn, gf, rq))

def main() -> Unit:
  Unit{}
