# Lemma C's restart (PAR-PLAN.md 3, C, REST). A segment stopped at its stop
# is at a block head (wstep's SH snapshot, not after the final block) with
# the invariant INV for some model of the blocks left. When the buffer check
# (chk.bend's rd_check) passes on its reader, the reader seg.bend's
# start_at builds at the key has the same view of the input (proof/chk's
# CHK), so the same invariant holds for start_at's state, with the same
# model, history, output and tail: a fresh segment from the key (start_at,
# then seg) runs as lemma A's does, to a stop with the invariant (RSEG).
# Nothing about the model is compared or rebuilt: only the reader changes.
import Base
import ../../deflate/SPEC.bend as Sp
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/stream.bend as St
import ../../deflate/proof/reader.bend as Rd
import ../../deflate/proof/rbits.bend as RB
import ../../deflate/proof/hblock.bend as Hb
import ../../deflate/proof/wmodel.bend as Wm
import ../../deflate/proof/wput.bend as Wp
import ../../deflate/proof/wrun.bend as Wr
import ../../deflate/proof/whuf.bend as Wh
import ../../deflate/proof/wmem.bend as Mw
import ../../deflate/proof/wstep.bend as Ws
import ../../deflate/proof/wview.bend as Wvw
import ../../deflate/proof/wend.bend as Wn
import ../../deflate/proof/wfill.bend as Wf
import ../../deflate/proof/wvb.bend as Wv
import ../../deflate/proof/wtop.bend as Wt
import ../../deflate/wdrive.bend as Wd
import ../../deflate/proof/decoder.bend as Dc
import ../../deflate/proof/dts.bend as Ds
import ../../deflate/proof/topa.bend as Ta
import ../../deflate/proof/cs11.bend as C11
import ../../deflate/deflate.bend as D
import ../../deflate/window.bend as W
import ../../byte-words/words.bend as Words
import ../seg.bend as SG
import ../chk.bend as CK
import ./seg.bend as Sg
import ./aseg.bend as As
import ./chk.bend as CC
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt


# the window's length and its reach
def WLE(+xb: Nat, +hxb: {Nat.is_lt(16n, xb) == False{} : Bool}, eof: Bool, +N: Nat) -> {Nat.is_lt(N, 1n+Wr.ew(xb, eof, N)) == True{} : Bool}:
  match eof:
    case True{}:
      Nt.le.addr(N, xb)
    case False{}:
      Nt.le.refl(N)

def ENB(+xb: Nat, +hxb: {Nat.is_lt(16n, xb) == False{} : Bool}, eof: Bool, +N: Nat, +B: Nat, +h: {Nat.is_lt(Wr.ew(xb, eof, N), B) == True{} : Bool}) -> {Nat.is_lt(N, B) == True{} : Bool}:
  match eof:
    case True{}:
      Nt.lelt(N, Nat.add(N, xb), B, Nt.le.addr(N, xb), h)
    case False{}:
      h

def REST.go(+mfl: U32, +xb: Nat, +hxb: {Nat.is_lt(16n, xb) == False{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +Q: Nat, +T: List<&2, Bool>, +F: List<&2, U32>, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hEd: {Nat.is_lt(Wr.ew(xb, eof, N), Lk.Bd(d)) == True{} : Bool},
    +hi: {Hb.rinv(r) == True{} : Bool}, +hP: {Bool.and(Bool.not(eof), Nat.is_lt(N, Hb.rP(r))) == False{} : Bool},
    +hV: {Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), xb), Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r)) == S.app(Wm.menc(Wm.MH{o, fs, ps}), T) : List<&2, Bool>},
    g3: Sigma<&2, &2, {U32.to_nat(pos) == Pk.lenn(os) : Nat}, _ => Sigma<&2, &2, {Wh.gok(os, G, Q) == False{} : Bool}, _ => Sigma<&2, &2, {Bool.and(Wm.mwf(Wm.MH{o, fs, ps}, Lk.lapp(os, G), Q), Mw.mwm(Wm.MH{o, fs, ps}, os, mfl, Q)) == True{} : Bool}, _ => {Wm.msem(Wm.MH{o, fs, ps}, Lk.lapp(os, G)) == F : List<&2, U32>}>>>,
    q: Sigma<&2, &2, {Ws.mpk(Wm.MH{o, fs, ps}) == True{} : Bool}, _ => Sigma<&2, &2, {Dc.r8(Nat.add(Ws.mend(Wm.MH{o, fs, ps}), S.blen(T))) == 0n : Nat}, _ => {Dc.beq(False{}, Dc.isnilF(fs)) == True{} : Bool}>>,
    ck: CC.CKR(Wp.win(z, I, N), Wr.ew(xb, eof, N), Hb.rpos(r), Hb.rbuf(r), Hb.rcnt(r), Hb.rP(r), Hb.rC(r)))
    -> Ws.INV(mfl, xb, z, I, N, eof, T, Q, F, G, os, pos, Ws.SH{As.r0(CK.ck_b(Hb.rpos(r), Hb.rcnt(r)), U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), CK.ck_j(Hb.rpos(r), Hb.rcnt(r)), U32.to_nat((8 - CK.ck_j(Hb.rpos(r), Hb.rcnt(r)) : U32)), Pk.Sp(Wp.win(z, I, N), U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))))), o, fs, ps, False{}}):
  match ck:
    case (+hbn, +c1):
      match c1:
        case (+hj8, +hv):
          +wn = Wp.win(z, I, N)
          +b = CK.ck_b(Hb.rpos(r), Hb.rcnt(r))
          +j = CK.ck_j(Hb.rpos(r), Hb.rcnt(r))
          +Bn = U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r)))
          +jn = U32.to_nat(CK.ck_j(Hb.rpos(r), Hb.rcnt(r)))
          +Cn = U32.to_nat((8 - CK.ck_j(Hb.rpos(r), Hb.rcnt(r)) : U32))
          +x = Pk.Sp(Wp.win(z, I, N), U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))))
          +E = Wr.ew(xb, eof, N)
          +wl = Wr.wlen(z, I, N, hzI)
          +hNd = ENB(xb, hxb, eof, N, Lk.Bd(d), hEd)
          +hBN = Equal.trans(Bool, Nat.is_lt(Bn, N), Nat.is_lt(Bn, Pk.lenn(wn)), True{}, Equal.cong(Nat, Bool, y => Nat.is_lt(Bn, y), N, Pk.lenn(wn), Equal.sym(Nat, Pk.lenn(wn), N, wl)), hbn)
          +hB = Nt.lelt(1n+Bn, N, Arr.C4.Nat.up(32n, 1n), hBN, Arr.BP.lt.trans(N, Lk.Bd(d), Arr.C4.Nat.up(32n, 1n), hNd, Lk.Bd.lt(d, h2)))
          +ri0 = As.RI0(b, Bn, {==}, hB, j, jn, {==}, Cn, CC.CN8(j, hj8), x, Rd.Sp.hi(wn, Bn))
          +hP0 = Equal.trans(Bool, Bool.and(Bool.not(eof), Nat.is_lt(N, 1n+Bn)), Bool.and(Bool.not(eof), False{}), False{},
            Equal.cong(Bool, Bool, c => Bool.and(Bool.not(eof), c), Nat.is_lt(N, 1n+Bn), False{}, Arr.BP.lt.succ.flip(1n+Bn, N, hBN)), RB.and.f(Bool.not(eof)))
          +Y = Wr.wy(xb, eof, z, I, N)
          +w0 = Wr.WX(xb, eof, z, I, N, hE, hzI, 1n+Bn, Cn, U32.shrn(x, jn), hP0)
          +w1 = Wr.WX(xb, eof, z, I, N, hE, hzI, Hb.rP(r), Hb.rC(r), Hb.rbuf(r), hP)
          +VA0 = Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), xb), Nat.add(I, 1n+Bn), Cn, U32.shrn(x, jn))
          +VA1 = Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), xb), Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r))
          +VW0 = Rd.VW(wn, E, 1n+Bn, Cn, U32.shrn(x, jn))
          +VW1 = Rd.VW(wn, E, Hb.rP(r), Hb.rC(r), Hb.rbuf(r))
          +hV0 = Equal.trans(List<&2, Bool>, VA0, S.app(VW0, Y), S.app(Wm.menc(Wm.MH{o, fs, ps}), T), w0,
            Equal.trans(List<&2, Bool>, S.app(VW0, Y), S.app(VW1, Y), S.app(Wm.menc(Wm.MH{o, fs, ps}), T), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, Y), VW0, VW1, hv),
              Equal.trans(List<&2, Bool>, S.app(VW1, Y), VA1, S.app(Wm.menc(Wm.MH{o, fs, ps}), T), Equal.sym(List<&2, Bool>, VA1, S.app(VW1, Y), w1), hV)))
          (((ri0, (hP0, (hV0, g3))), q))

# Exported: a stopped segment's invariant at a block head, with the buffer
# check passed, holds for start_at's reader at the key
def REST(+mfl: U32, +xb: Nat, +hxb: {Nat.is_lt(16n, xb) == False{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +Q: Nat, +T: List<&2, Bool>, +F: List<&2, U32>, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hEd: {Nat.is_lt(Wr.ew(xb, eof, N), Lk.Bd(d)) == True{} : Bool},
    +hI: Ws.INV(mfl, xb, z, I, N, eof, T, Q, F, G, os, pos, Ws.SH{r, o, fs, ps, False{}}), +hck: {CC.ok(CK.rd_check(Hb.BR(d, Wp.win(z, I, N), n, r))) == True{} : Bool})
    -> Ws.INV(mfl, xb, z, I, N, eof, T, Q, F, G, os, pos, Ws.SH{As.r0(CK.ck_b(Hb.rpos(r), Hb.rcnt(r)), U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), CK.ck_j(Hb.rpos(r), Hb.rcnt(r)), U32.to_nat((8 - CK.ck_j(Hb.rpos(r), Hb.rcnt(r)) : U32)), Pk.Sp(Wp.win(z, I, N), U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))))), o, fs, ps, False{}}):
  match hI:
    case (+g, +q):
      match g:
        case (+hi, +g1):
          match g1:
            case (+hP, +g2):
              match g2:
                case (+hV, +g3):
                  +wn = Wp.win(z, I, N)
                  +wl = Wr.wlen(z, I, N, hzI)
                  +hNd = ENB(xb, hxb, eof, N, Lk.Bd(d), hEd)
                  +hl = Equal.trans(Bool, Nat.is_lt(Pk.lenn(wn), Lk.Bd(d)), Nat.is_lt(N, Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, y => Nat.is_lt(y, Lk.Bd(d)), Pk.lenn(wn), N, wl), hNd)
                  +hnw = Equal.trans(Nat, U32.to_nat(n), N, Pk.lenn(wn), hn, Equal.sym(Nat, Pk.lenn(wn), N, wl))
                  +E = Wr.ew(xb, eof, N)
                  +hLE = Equal.trans(Bool, Nat.is_lt(Pk.lenn(wn), 1n+E), Nat.is_lt(N, 1n+E), True{}, Equal.cong(Nat, Bool, y => Nat.is_lt(y, 1n+E), Pk.lenn(wn), N, wl), WLE(xb, hxb, eof, N))
                  +ck = CC.CHK(d, hd, h2, wn, hl, n, hnw, E, hLE, Hb.rpos(r), Hb.rbuf(r), Hb.rcnt(r), Hb.rP(r), Hb.rC(r), Hb.ri.P(r, hi), Hb.ri.C(r, hi), hck)
                  REST.go(mfl, xb, hxb, z, I, N, n, d, eof, Q, T, F, G, os, pos, r, o, fs, ps, hd, h2, hn, hzI, hE, hEd, hi, hP, hV, g3, q, ck)


# the check's facts from the stopped invariant
def REST.ck(+mfl: U32, +xb: Nat, +hxb: {Nat.is_lt(16n, xb) == False{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +Q: Nat, +T: List<&2, Bool>, +F: List<&2, U32>, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hEd: {Nat.is_lt(Wr.ew(xb, eof, N), Lk.Bd(d)) == True{} : Bool},
    +hI: Ws.INV(mfl, xb, z, I, N, eof, T, Q, F, G, os, pos, Ws.SH{r, o, fs, ps, False{}}), +hck: {CC.ok(CK.rd_check(Hb.BR(d, Wp.win(z, I, N), n, r))) == True{} : Bool})
    -> CC.CKR(Wp.win(z, I, N), Wr.ew(xb, eof, N), Hb.rpos(r), Hb.rbuf(r), Hb.rcnt(r), Hb.rP(r), Hb.rC(r)):
  +hi = Ws.INV.R(mfl, xb, z, I, N, eof, T, Q, F, os, G, pos, Ws.SH{r, o, fs, ps, False{}}, hI)
  +wn = Wp.win(z, I, N)
  +wl = Wr.wlen(z, I, N, hzI)
  +hNd = ENB(xb, hxb, eof, N, Lk.Bd(d), hEd)
  +hl = Equal.trans(Bool, Nat.is_lt(Pk.lenn(wn), Lk.Bd(d)), Nat.is_lt(N, Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, y => Nat.is_lt(y, Lk.Bd(d)), Pk.lenn(wn), N, wl), hNd)
  +hnw = Equal.trans(Nat, U32.to_nat(n), N, Pk.lenn(wn), hn, Equal.sym(Nat, Pk.lenn(wn), N, wl))
  +E = Wr.ew(xb, eof, N)
  +hLE = Equal.trans(Bool, Nat.is_lt(Pk.lenn(wn), 1n+E), Nat.is_lt(N, 1n+E), True{}, Equal.cong(Nat, Bool, y => Nat.is_lt(y, 1n+E), Pk.lenn(wn), N, wl), WLE(xb, hxb, eof, N))
  CC.CHK(d, hd, h2, wn, hl, n, hnw, E, hLE, Hb.rpos(r), Hb.rbuf(r), Hb.rcnt(r), Hb.rP(r), Hb.rC(r), Hb.ri.P(r, hi), Hb.ri.C(r, hi), hck)

# the key is below N
def REST.bn(+xb: Nat, +hxb: {Nat.is_lt(16n, xb) == False{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +r: Hb.RS, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool},
    ck: CC.CKR(Wp.win(z, I, N), Wr.ew(xb, eof, N), Hb.rpos(r), Hb.rbuf(r), Hb.rcnt(r), Hb.rP(r), Hb.rC(r))) -> {Nat.is_lt(U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), N) == True{} : Bool}:
  match ck:
    case (+hbn, +c1):
      +wl = Wr.wlen(z, I, N, hzI)
      Equal.trans(Bool, Nat.is_lt(U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), N), Nat.is_lt(U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), Pk.lenn(Wp.win(z, I, N))), True{}, Equal.cong(Nat, Bool, y => Nat.is_lt(U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), y), N, Pk.lenn(Wp.win(z, I, N)), Equal.sym(Nat, Pk.lenn(Wp.win(z, I, N)), N, wl)), hbn)

# a snapshot's code state does not depend on its model offset
def WZO(+d: Nat, +rs: List<&2, U32>, +n: U32, +e: Nat, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +o1: Nat, +o2: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>) -> {Ws.wz(d, rs, n, e, os, pos, Ws.SH{r, o1, fs, ps, False{}}, Ws.KL{}) == Ws.wz(d, rs, n, e, os, pos, Ws.SH{r, o2, fs, ps, False{}}, Ws.KL{}) : W.Wz}:
  {==}

# Exported: lemma A from a restart. A segment stopped at its stop, at a
# block head with the invariant for some model, the buffer check passed:
# the fresh segment from the key (start_at with the same output window,
# then seg with wdrive's fuel) keeps the invariant for the same model,
# history, output F and tail T, and stops as lemma A's does.
# Exported: from INV at a restart snapshot at key (b, j), start_at + seg
# ends in RQS (lemma A's form), for any history (the true run, a plane)
def SEGS(+mfl: U32, +xb: Nat, +hxb: {Nat.is_lt(16n, xb) == False{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hEd: {Nat.is_lt(Wr.ew(xb, eof, N), Lk.Bd(d)) == True{} : Bool}, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +hQ: {S.p2(15n) == Q : Nat}, +dF1: Nat, +FL: Arr.D.BT, +lf: List<&2, Nat>, +ef: {St.fixlit() == lf : List<&2, Nat>}, +dF2: Nat, +FD: Arr.D.BT, +ld: List<&2, Nat>, +ed: {St.fixdst() == ld : List<&2, Nat>}, +hh: {D.fixed_rich() == D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})} : D.Hs}, +hF1: {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}, +hF2: {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool}, +hN64: {Nat.is_lt(Nat.add(N, 64n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +stop: U32, +T: List<&2, Bool>, +F: List<&2, U32>, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +b: U32, +j: U32, +hbn: {Nat.is_lt(U32.to_nat(b), N) == True{} : Bool}, +inv: Ws.INV(mfl, xb, z, I, N, eof, T, Q, F, G, os, pos, Ws.SH{As.r0(b, U32.to_nat(b), j, U32.to_nat((8 - j : U32)), Pk.Sp(Wp.win(z, I, N), U32.to_nat(b))), o, fs, ps, False{}}))
    -> Sigma<&2, &2, Ws.Rr, y => Sg.RQS(mfl, xb, SG.seg(Wd.wfuel(n, lim), SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Arr.AR.toArr(Pk.packr(e, os)), pos), lim, eof, stop, mfl), z, I, N, n, d, eof, e, Q, T, F, G, lim, stop, os, y)>:
  +s0 : Ws.Sp = Ws.SH{As.r0(b, U32.to_nat(b), j, U32.to_nat((8 - j : U32)), Pk.Sp(Wp.win(z, I, N), U32.to_nat(b))), o, fs, ps, False{}}
  +hNd = ENB(xb, hxb, eof, N, Lk.Bd(d), hEd)
  +hf = Wv.VB(xb, hxb, z, I, N, eof, n, hn, lim, Ws.srd(s0), Ws.INV.R(mfl, xb, z, I, N, eof, T, Q, F, os, G, pos, s0, inv))
  +rn = Sg.SEG(mfl, Wd.wfuel(n, lim), xb, hxb, z, I, N, n, d, eof, e, lim, Q, T, F, G, hd, h2, hn, hzI, hE, hEd, he, h2e, hlim, hQ, hT, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, hN64, stop, os, pos, s0, inv, hO, hf)
  +sta = Equal.trans(W.Wz, SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Arr.AR.toArr(Pk.packr(e, os)), pos), Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, As.sh0(z, I, N, b, U32.to_nat(b), j, U32.to_nat(j), U32.to_nat((8 - j : U32)), fs, ps), Ws.KL{}), Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s0, Ws.KL{}),
    As.STA(z, I, N, n, d, hd, hNd, e, os, pos, b, U32.to_nat(b), {==}, hbn, j, U32.to_nat(j), U32.to_nat((8 - j : U32)), fs, ps), WZO(d, Wp.win(z, I, N), n, e, os, pos, As.r0(b, U32.to_nat(b), j, U32.to_nat((8 - j : U32)), Pk.Sp(Wp.win(z, I, N), U32.to_nat(b))), U32.to_nat(j), o, fs, ps))
  Sg.RQT(mfl, xb, SG.seg(Wd.wfuel(n, lim), SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Arr.AR.toArr(Pk.packr(e, os)), pos), lim, eof, stop, mfl), SG.seg(Wd.wfuel(n, lim), Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s0, Ws.KL{}), lim, eof, stop, mfl),
    Equal.cong(W.Wz, W.Wz, w => SG.seg(Wd.wfuel(n, lim), w, lim, eof, stop, mfl), SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Arr.AR.toArr(Pk.packr(e, os)), pos), Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s0, Ws.KL{}), sta),
    z, I, N, n, d, eof, e, Q, T, F, G, lim, stop, os, os, ([], {==}), rn)

def RSEG(+mfl: U32, +xb: Nat, +hxb: {Nat.is_lt(16n, xb) == False{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hEd: {Nat.is_lt(Wr.ew(xb, eof, N), Lk.Bd(d)) == True{} : Bool}, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +hQ: {S.p2(15n) == Q : Nat}, +dF1: Nat, +FL: Arr.D.BT, +lf: List<&2, Nat>, +ef: {St.fixlit() == lf : List<&2, Nat>}, +dF2: Nat, +FD: Arr.D.BT, +ld: List<&2, Nat>, +ed: {St.fixdst() == ld : List<&2, Nat>}, +hh: {D.fixed_rich() == D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})} : D.Hs}, +hF1: {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}, +hF2: {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool}, +hN64: {Nat.is_lt(Nat.add(N, 64n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +stop: U32,
    +T: List<&2, Bool>, +F: List<&2, U32>, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>,
    +hI: Ws.INV(mfl, xb, z, I, N, eof, T, Q, F, G, os, pos, Ws.SH{r, o, fs, ps, False{}}), +hck: {CC.ok(CK.rd_check(Hb.BR(d, Wp.win(z, I, N), n, r))) == True{} : Bool},
    +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool})
    -> Sigma<&2, &2, Ws.Rr, y => Sg.RQS(mfl, xb, SG.seg(Wd.wfuel(n, lim), SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), CK.ck_b(Hb.rpos(r), Hb.rcnt(r)), CK.ck_j(Hb.rpos(r), Hb.rcnt(r)), n, Arr.AR.toArr(Pk.packr(e, os)), pos), lim, eof, stop, mfl), z, I, N, n, d, eof, e, Q, T, F, G, lim, stop, os, y)>:
  +inv = REST(mfl, xb, hxb, z, I, N, n, d, eof, Q, T, F, G, os, pos, r, o, fs, ps, hd, h2, hn, hzI, hE, hEd, hI, hck)
  +ck = REST.ck(mfl, xb, hxb, z, I, N, n, d, eof, Q, T, F, G, os, pos, r, o, fs, ps, hd, h2, hn, hzI, hE, hEd, hI, hck)
  SEGS(mfl, xb, hxb, z, I, N, n, d, eof, e, lim, Q, hd, h2, hn, hzI, hE, hEd, he, h2e, hlim, hQ, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, hN64, stop, T, F, G, os, pos, o, fs, ps, hT, hO, CK.ck_b(Hb.rpos(r), Hb.rcnt(r)), CK.ck_j(Hb.rpos(r), Hb.rcnt(r)), REST.bn(xb, hxb, z, I, N, n, d, eof, r, hzI, ck), inv)
