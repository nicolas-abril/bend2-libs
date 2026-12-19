# The reader never moves back on lanes (hxk, PAR-PLAN.md 10): lseg.bend's
# SEG (seg.bend's seg on lanes) with lmseg.bend's one more fact, the
# reader's view of the input at the end is no longer than at the start. A
# slice that goes on reads bits (wstep's prog, MEAS); one that stops keeps
# its reader (SAME below, lmono's EQV). Written by gen_lmsegl.py.
import Base
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/stream.bend as St
import ../../../deflate/proof/reader.bend as Rd
import ../../../deflate/proof/hblock.bend as Hb
import ../../../deflate/proof/wmodel.bend as Wm
import ../../../deflate/proof/wput.bend as Wp
import ../../../deflate/proof/wrun.bend as Wr
import ../../../deflate/proof/whuf.bend as Wh
import ../../../deflate/proof/weof.bend as We
import ../../../deflate/proof/wstep.bend as Ws
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../seg.bend as SG
import ../seg.bend as P
import ../lane.bend as Ln
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/nat.bend as Nt
import ../../proof/seg.bend as Sg
import ./lmono.bend as Lm
import ./lrep.bend as R
import ./lloop.bend as Ll
import ./lhuf.bend as Lh
import ./lstep.bend as Lt
import ./lseg.bend as Lsg

# A stopped lane slice keeps its reader
# -------------------------------------

def WCR(full: Bool, short: Bool, +k: U32, br: D.Br, out: Array<U32>, +pos: U32, hs: D.Hs, +last: Bool, +h: {Lm.stay(P.wc_run(full, short, k, br, out, pos, hs, last)) == True{} : Bool}) -> {Lm.zr(P.wc_run(full, short, k, br, out, pos, hs, last)) == Lm.zrb(br) : Hb.RS}:
  match full, short:
    case True{}, x:
      {==}
    case False{}, True{}:
      {==}
    case False{}, False{}:
      Lm.FT({Lm.zr(P.wc_run(False{}, False{}, k, br, out, pos, hs, last)) == Lm.zrb(br) : Hb.RS}, Lm.stay(W.wc_of(Ln.codes(k, br, out, pos, hs, last))), Lm.WCO(Ln.codes(k, br, out, pos, hs, last)), h)

def SHF(r: D.Br & U32, out: Array<U32>, +pos: U32, hs: D.Hs, +last: Bool, +lim: U32, +h: {Lm.stay(P.sl_huf(r, out, pos, hs, last, lim)) == True{} : Bool}) -> {Lm.zr(P.sl_huf(r, out, pos, hs, last, lim)) == Lm.bro(r) : Hb.RS}:
  match r:
    case (br, +b):
      +kr = (W.room(pos, lim) / 258 : U32)
      +ki = D.pick(U32.is_lt(16, b), ((b - 16 : U32) / 6 : U32), 0)
      WCR(U32.is_eq(kr, 0), U32.is_eq(W.min(kr, ki), 0), W.min(kr, ki), br, out, pos, hs, last, h)

def WSR(full: Bool, short: Bool, +m: U32, +left: U32, br: D.Br, out: Array<U32>, +pos: U32, +last: Bool, +h: {Lm.stay(P.ws_run(full, short, m, left, br, out, pos, last)) == True{} : Bool}) -> {Lm.zr(P.ws_run(full, short, m, left, br, out, pos, last)) == Lm.zrb(br) : Hb.RS}:
  match full, short:
    case True{}, x:
      {==}
    case False{}, True{}:
      {==}
    case False{}, False{}:
      Lm.FT({Lm.zr(P.ws_run(False{}, False{}, m, left, br, out, pos, last)) == Lm.zrb(br) : Hb.RS}, Lm.stay(W.ws_of(P.st_copy(U32.to_nat((m .&. 3 : U32)), P.st_words(U32.to_nat((m >> 2n : U32)), D.Inf{br, out, 0, pos, last})), (left - m : U32))), Lm.WSO(P.st_copy(U32.to_nat((m .&. 3 : U32)), P.st_words(U32.to_nat((m >> 2n : U32)), D.Inf{br, out, 0, pos, last})), (left - m : U32)), h)

def SST(r: D.Br & U32, out: Array<U32>, +pos: U32, +left: U32, +last: Bool, +lim: U32, +eof: Bool, +h: {Lm.stay(P.sl_sto(r, out, pos, left, last, lim, eof)) == True{} : Bool}) -> {Lm.zr(P.sl_sto(r, out, pos, left, last, lim, eof)) == Lm.bro(r) : Hb.RS}:
  match r:
    case (br, +bb):
      +a = D.pick(eof, D.pick(U32.is_lt(bb, 64), 0, (bb - 64 : U32)), bb)
      +rr = W.room(pos, lim)
      +m = W.min(W.min(left, rr), a)
      WSR(U32.is_eq(rr, 0), U32.is_eq(m, 0), m, left, br, out, pos, last, h)

# Exported: a lane slice from a snapshot that leaves the decoder stopped
# keeps its reader (lmono's SAME on lanes)
def SAME(s: Ws.Sp, +d: Nat, +rs: List<&2, U32>, +n: U32, out: Array<U32>, +pos: U32, +lim: U32, +eof: Bool, +h: {Lm.stay(Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, rs, n, Ws.srd(s)), eof), out, pos, Ws.slast(s), lim, eof)) == True{} : Bool}) -> {Lm.zr(Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, rs, n, Ws.srd(s)), eof), out, pos, Ws.slast(s), lim, eof)) == Lm.zrb(Hb.BR(d, rs, n, Ws.srd(s))) : Hb.RS}:
  match s:
    case Ws.SE{+r, +o, +ps}:
      {==}
    case Ws.SH{+r, +o, +fs, +ps, last}:
      match last:
        case True{}:
          {==}
        case False{}:
          Lm.SHL(W.avail(Hb.BR(d, rs, n, r), eof), out, pos, eof, h)
    case Ws.SU{+r, +l1, +l2, +ts, +fin, +o, +fs, +ps, +dl1, +Lt1, +nU1, +dl2, +Lt2, +nU2}:
      SHF(W.avail(Hb.BR(d, rs, n, r), eof), out, pos, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, fin, lim, h)
    case Ws.SS{+p, +P, +bs, +fin, +o, +fs, +ps, +left}:
      SST(W.avail(Hb.BR(d, rs, n, Hb.RS{p, 0, 0, P, 0n}), eof), out, pos, left, fin, lim, eof, h)

# Exported: a segment's outcome (seg.bend's RQS) and its reader's view no
# longer than s0's
def RQM(+xb: Nat, lhs: W.Wz, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +Tw: Arr.D.BT, +Q: Nat, +T: List<&2, Bool>, +F: List<&2, U32>, +G: List<&2, U32>, +lim: U32, +stop: U32, +os: List<&2, U32>, +s0: Ws.Sp, +x: Ws.Rr) -> Data:
  match x:
    case Ws.Rr{+os2, +pos2, +s2, +k}:
      Sigma<&2, &2, Lsg.RQS(xb, lhs, z, I, N, n, d, eof, e, Tw, Q, T, F, G, lim, stop, os, Ws.Rr{os2, pos2, s2, k}), _ => {Nat.is_lt(S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(s2))), 1n+S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(s0)))) == True{} : Bool}>

# an outcome moved along an equation of its starting states, from a window
# os1 extending os and a snapshot s1 whose view is no longer than s0's
def MQT(+xb: Nat, A: W.Wz, B: W.Wz, +eAB: {A == B : W.Wz}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +Tw: Arr.D.BT, +Q: Nat, +T: List<&2, Bool>, +F: List<&2, U32>, +G: List<&2, U32>, +lim: U32, +stop: U32, +os: List<&2, U32>, +os1: List<&2, U32>, +ex: Ws.SFX(os1, os), +s0: Ws.Sp, +s1: Ws.Sp, +hle: {Nat.is_lt(S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(s1))), 1n+S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(s0)))) == True{} : Bool}, st: Sigma<&2, &2, Ws.Rr, x => RQM(xb, B, z, I, N, n, d, eof, e, Tw, Q, T, F, G, lim, stop, os1, s1, x)>) -> Sigma<&2, &2, Ws.Rr, x => RQM(xb, A, z, I, N, n, d, eof, e, Tw, Q, T, F, G, lim, stop, os, s0, x)>:
  match st:
    case (+y, +ry):
      match y:
        case Ws.Rr{+os2, +pos2, +s2, +k}:
          match ry:
            case (+rq, +hm):
              match rq:
                case (+eB, +r1):
                  match r1:
                    case (+inv, +r2):
                      match r2:
                        case (+dn, +r3):
                          match r3:
                            case (+ow, +ex2):
                              (Ws.Rr{os2, pos2, s2, k}, ((Lh.LZ.tr(A, d, Wp.win(z, I, N), n, e, Tw, Ws.srd(s2), os2, pos2, Ws.wrap(k, Ws.sph(s2)), Ws.slast(s2), B, eAB, eB), (inv, (dn, (ow, Ws.sfx.trans(os2, os1, os, ex2, ex))))), Nt.le.trans(S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(s2))), S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(s1))), S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(s0))), hm, hle)))

# At a boundary: the stop test c stops the segment (the reader as it was)
# or the next slice runs (rec)
def HS(c: Bool, +xb: Nat, +hxb: {Nat.is_lt(16n, xb) == False{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +T: List<&2, Bool>, +F: List<&2, U32>, +G: List<&2, U32>, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hEd: {Nat.is_lt(Wr.ew(xb, eof, N), Lk.Bd(d)) == True{} : Bool}, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Nat.double(Arr.AR.P2(e))) == True{} : Bool}, +hQ: {S.p2(15n) == Q : Nat}, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool}, +Tw: Arr.D.BT, +hTw: {Ll.ids(Tw, 256n) == True{} : Bool}, +dF1: Nat, +FL: Arr.D.BT, +lf: List<&2, Nat>, +ef: {St.fixlit() == lf : List<&2, Nat>}, +dF2: Nat, +FD: Arr.D.BT, +ld: List<&2, Nat>, +ed: {St.fixdst() == ld : List<&2, Nat>}, +hh: {D.fixed_rich() == D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})} : D.Hs}, +hF1: {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}, +hF2: {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool}, +hN64: {Nat.is_lt(Nat.add(N, 64n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +stop: U32, +os: List<&2, U32>, +pos: U32, +Ga: Arr.D.BT, +hGa: {Bool.and(Arr.AR.perf(e, Ga), R.rep(Tw, e, Ga, os)) == True{} : Bool}, +hB: {Nat.is_lt(Pk.lenn(os), Q) == False{} : Bool}, +r: Hb.RS, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +last: Bool, +es: {Bool.and(Bool.not(last), U32.is_le(stop, ((Hb.rpos(r) << 3n) - Hb.rcnt(r) : U32))) == c : Bool},
    +hI: Ws.INV(0, xb, z, I, N, eof, T, Q, F, G, os, pos, Ws.SH{r, o, fs, ps, last}), +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +fp: Nat,
    rec: Sigma<&2, &2, Ws.Rr, y => RQM(xb, P.seg(fp, Lt.lslice(0, Ws.sph(Ws.SH{r, o, fs, ps, last}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SH{r, o, fs, ps, last})), eof), Arr.AR.toArr(Ga), pos, Ws.slast(Ws.SH{r, o, fs, ps, last}), lim, eof), lim, eof, stop), z, I, N, n, d, eof, e, Tw, Q, T, F, G, lim, stop, os, Ws.SH{r, o, fs, ps, last}, y)>) -> Sigma<&2, &2, Ws.Rr, y => RQM(xb, P.seg(1n+fp, Lsg.lwz(d, Wp.win(z, I, N), n, Ga, pos, Ws.SH{r, o, fs, ps, last}, Ws.KL{}), lim, eof, stop), z, I, N, n, d, eof, e, Tw, Q, T, F, G, lim, stop, os, Ws.SH{r, o, fs, ps, last}, y)>:
  match c:
    case True{}:
      (Ws.Rr{os, pos, Ws.SH{r, o, fs, ps, last}, Ws.KF{}}, (((Ga, (Equal.trans(W.Wz, P.seg(fp, SG.seg_pre((Hb.BR(d, Wp.win(z, I, N), n, r), Bool.and(Bool.not(last), U32.is_le(stop, ((Hb.rpos(r) << 3n) - Hb.rcnt(r) : U32)))), Arr.AR.toArr(Ga), pos, last, lim, eof, 0), lim, eof, stop), P.seg(fp, Lsg.lwz(d, Wp.win(z, I, N), n, Ga, pos, Ws.SH{r, o, fs, ps, last}, Ws.KF{}), lim, eof, stop), Lsg.lwz(d, Wp.win(z, I, N), n, Ga, pos, Ws.SH{r, o, fs, ps, last}, Ws.KF{}),
        Equal.cong(Bool, W.Wz, b => P.seg(fp, SG.seg_pre((Hb.BR(d, Wp.win(z, I, N), n, r), b), Arr.AR.toArr(Ga), pos, last, lim, eof, 0), lim, eof, stop), Bool.and(Bool.not(last), U32.is_le(stop, ((Hb.rpos(r) << 3n) - Hb.rcnt(r) : U32))), True{}, es),
        Lsg.SSF(fp, d, Wp.win(z, I, N), n, Ga, pos, Ws.SH{r, o, fs, ps, last}, lim, eof, stop)), hGa)),
        (hI, (Sg.OR2(Nat.is_lt(U32.to_nat(lim), Nat.add(U32.to_nat(pos), 258n)), Bool.and(Bool.not(last), U32.is_le(stop, ((Hb.rpos(r) << 3n) - Hb.rcnt(r) : U32))), es), (hO, ([], {==}))))), Nt.le.refl(S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(Ws.SH{r, o, fs, ps, last}))))))
    case False{}:
      MQT(xb, P.seg(fp, SG.seg_pre((Hb.BR(d, Wp.win(z, I, N), n, r), Bool.and(Bool.not(last), U32.is_le(stop, ((Hb.rpos(r) << 3n) - Hb.rcnt(r) : U32)))), Arr.AR.toArr(Ga), pos, last, lim, eof, 0), lim, eof, stop), P.seg(fp, Lt.lslice(0, Ws.sph(Ws.SH{r, o, fs, ps, last}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SH{r, o, fs, ps, last})), eof), Arr.AR.toArr(Ga), pos, Ws.slast(Ws.SH{r, o, fs, ps, last}), lim, eof), lim, eof, stop),
        Equal.trans(W.Wz, P.seg(fp, SG.seg_pre((Hb.BR(d, Wp.win(z, I, N), n, r), Bool.and(Bool.not(last), U32.is_le(stop, ((Hb.rpos(r) << 3n) - Hb.rcnt(r) : U32)))), Arr.AR.toArr(Ga), pos, last, lim, eof, 0), lim, eof, stop), P.seg(fp, SG.seg_pre((Hb.BR(d, Wp.win(z, I, N), n, r), False{}), Arr.AR.toArr(Ga), pos, last, lim, eof, 0), lim, eof, stop), P.seg(fp, Lt.lslice(0, Ws.sph(Ws.SH{r, o, fs, ps, last}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SH{r, o, fs, ps, last})), eof), Arr.AR.toArr(Ga), pos, Ws.slast(Ws.SH{r, o, fs, ps, last}), lim, eof), lim, eof, stop),
          Equal.cong(Bool, W.Wz, b => P.seg(fp, SG.seg_pre((Hb.BR(d, Wp.win(z, I, N), n, r), b), Arr.AR.toArr(Ga), pos, last, lim, eof, 0), lim, eof, stop), Bool.and(Bool.not(last), U32.is_le(stop, ((Hb.rpos(r) << 3n) - Hb.rcnt(r) : U32))), False{}, es),
          Equal.cong(W.Wz, W.Wz, w => P.seg(fp, w, lim, eof, stop), SG.seg_pre((Hb.BR(d, Wp.win(z, I, N), n, r), False{}), Arr.AR.toArr(Ga), pos, last, lim, eof, 0), Lt.lslice(0, Ws.sph(Ws.SH{r, o, fs, ps, last}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SH{r, o, fs, ps, last})), eof), Arr.AR.toArr(Ga), pos, Ws.slast(Ws.SH{r, o, fs, ps, last}), lim, eof), {==})),
        z, I, N, n, d, eof, e, Tw, Q, T, F, G, lim, stop, os, os, ([], {==}), Ws.SH{r, o, fs, ps, last}, Ws.SH{r, o, fs, ps, last}, Nt.le.refl(S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(Ws.SH{r, o, fs, ps, last})))), rec)

# the segment after a slice st from s, on by itself (with the next slice
# or the stop test) until it stops
def R(fuel: Nat, +xb: Nat, +hxb: {Nat.is_lt(16n, xb) == False{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +T: List<&2, Bool>, +F: List<&2, U32>, +G: List<&2, U32>, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hEd: {Nat.is_lt(Wr.ew(xb, eof, N), Lk.Bd(d)) == True{} : Bool}, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Nat.double(Arr.AR.P2(e))) == True{} : Bool}, +hQ: {S.p2(15n) == Q : Nat}, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool}, +Tw: Arr.D.BT, +hTw: {Ll.ids(Tw, 256n) == True{} : Bool}, +dF1: Nat, +FL: Arr.D.BT, +lf: List<&2, Nat>, +ef: {St.fixlit() == lf : List<&2, Nat>}, +dF2: Nat, +FD: Arr.D.BT, +ld: List<&2, Nat>, +ed: {St.fixdst() == ld : List<&2, Nat>}, +hh: {D.fixed_rich() == D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})} : D.Hs}, +hF1: {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}, +hF2: {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool}, +hN64: {Nat.is_lt(Nat.add(N, 64n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +stop: U32, +os: List<&2, U32>, +pos: U32, +Ga: Arr.D.BT, +hGa: {Bool.and(Arr.AR.perf(e, Ga), R.rep(Tw, e, Ga, os)) == True{} : Bool}, +hB: {Nat.is_lt(Pk.lenn(os), Q) == False{} : Bool}, +s: Ws.Sp, +hI: Ws.INV(0, xb, z, I, N, eof, T, Q, F, G, os, pos, s), +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +hf: {Nat.is_lt(S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(s))), 1n+fuel) == True{} : Bool}, st: Sigma<&2, &2, Ws.Rr, x => Lt.LSR(0, xb, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), z, I, N, n, d, eof, e, Tw, Q, T, F, G, lim, os, s, x)>) -> Sigma<&2, &2, Ws.Rr, y => RQM(xb, P.seg(fuel, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lim, eof, stop), z, I, N, n, d, eof, e, Tw, Q, T, F, G, lim, stop, os, s, y)>:
  match fuel:
    case 0n:
      match st:
        case (+x, +hx):
          match x:
            case Ws.Rr{+os1, +pos1, +s1, +k1}:
              match s1:
                case Ws.SH{+r, +o, +fs, +ps, +last}:
                  match k1:
                    case Ws.KL{}:
                      match hx:
                        case (+eq1, +q):
                          match eq1:
                            case (+g1, +eh):
                              match eh:
                                case (+qe, +hG1):
                                  match q:
                                    case (+inv1, +q2):
                                      match q2:
                                        case (+pr1, +q3):
                                          match q3:
                                            case (+ow1, +ex1):
                                              Nt.lt0.no(Sigma<&2, &2, Ws.Rr, y => RQM(xb, P.seg(0n, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lim, eof, stop), z, I, N, n, d, eof, e, Tw, Q, T, F, G, lim, stop, os, s, y)>, S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(Ws.SH{r, o, fs, ps, last}))), Nt.lt.le(S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(s))), S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(Ws.SH{r, o, fs, ps, last}))), 0n, Ws.MEAS(xb, z, I, N, eof, hE, hzI, T, Ws.srd(s), Ws.smod(s), Ws.INV.P(0, xb, z, I, N, eof, T, Q, F, os, G, pos, s, hI), Ws.INV.V(0, xb, z, I, N, eof, T, Q, F, os, G, pos, s, hI), Ws.srd(Ws.SH{r, o, fs, ps, last}), Ws.smod(Ws.SH{r, o, fs, ps, last}), Ws.INV.P(0, xb, z, I, N, eof, T, Q, F, os1, G, pos1, Ws.SH{r, o, fs, ps, last}, inv1), Ws.INV.V(0, xb, z, I, N, eof, T, Q, F, os1, G, pos1, Ws.SH{r, o, fs, ps, last}, inv1), pr1), hf))
                    case Ws.KF{}:
                      match hx:
                        case (+eq1, +q):
                          match eq1:
                            case (+g1, +eh):
                              match eh:
                                case (+qe, +hG1):
                                  match q:
                                    case (+inv1, +q2):
                                      match q2:
                                        case (+pr1, +q3):
                                          match q3:
                                            case (+ow1, +ex1):
                                              match ow1:
                                                case (+ob1, +kb1):
                                                  (Ws.Rr{os1, pos1, Ws.SH{r, o, fs, ps, last}, Ws.KF{}}, (((g1, (Equal.trans(W.Wz, P.seg(0n, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lim, eof, stop), P.seg(0n, Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SH{r, o, fs, ps, last}, Ws.KF{}), lim, eof, stop), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SH{r, o, fs, ps, last}, Ws.KF{}), Equal.cong(W.Wz, W.Wz, w => P.seg(0n, w, lim, eof, stop), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SH{r, o, fs, ps, last}, Ws.KF{}), qe), Lsg.SSF(0n, d, Wp.win(z, I, N), n, g1, pos1, Ws.SH{r, o, fs, ps, last}, lim, eof, stop)), hG1)), (inv1, (Sg.OR1(Nat.is_lt(U32.to_nat(lim), Nat.add(U32.to_nat(pos1), 258n)), Sg.stp(d, Wp.win(z, I, N), n, stop, Ws.SH{r, o, fs, ps, last}), kb1), (ob1, ex1)))), Lm.EQV(d, Wp.win(z, I, N), n, Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(Ws.SH{r, o, fs, ps, last}), Ws.srd(s), Ws.INV.R(0, xb, z, I, N, eof, T, Q, F, os1, G, pos1, Ws.SH{r, o, fs, ps, last}, inv1), Ws.INV.R(0, xb, z, I, N, eof, T, Q, F, os, G, pos, s, hI), Equal.trans(Hb.RS, Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SH{r, o, fs, ps, last}))), Lm.zr(Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof)), Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s))), Equal.sym(Hb.RS, Lm.zr(Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof)), Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SH{r, o, fs, ps, last}))), Equal.cong(W.Wz, Hb.RS, w => Lm.zr(w), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SH{r, o, fs, ps, last}, Ws.KF{}), qe)), SAME(s, d, Wp.win(z, I, N), n, Arr.AR.toArr(Ga), pos, lim, eof, Equal.cong(W.Wz, Bool, w => Lm.stay(w), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SH{r, o, fs, ps, last}, Ws.KF{}), qe))))))
                    case Ws.KI{}:
                      match hx:
                        case (+eq1, +q):
                          match eq1:
                            case (+g1, +eh):
                              match eh:
                                case (+qe, +hG1):
                                  match q:
                                    case (+inv1, +q2):
                                      match q2:
                                        case (+pr1, +q3):
                                          match q3:
                                            case (+ow1, +ex1):
                                              match ow1:
                                                case (+ob1, +kb1):
                                                  (Ws.Rr{os1, pos1, Ws.SH{r, o, fs, ps, last}, Ws.KI{}}, (((g1, (Equal.trans(W.Wz, P.seg(0n, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lim, eof, stop), P.seg(0n, Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SH{r, o, fs, ps, last}, Ws.KI{}), lim, eof, stop), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SH{r, o, fs, ps, last}, Ws.KI{}), Equal.cong(W.Wz, W.Wz, w => P.seg(0n, w, lim, eof, stop), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SH{r, o, fs, ps, last}, Ws.KI{}), qe), Lsg.SSI(0n, d, Wp.win(z, I, N), n, g1, pos1, Ws.SH{r, o, fs, ps, last}, lim, eof, stop)), hG1)), (inv1, (kb1, (ob1, ex1)))), Lm.EQV(d, Wp.win(z, I, N), n, Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(Ws.SH{r, o, fs, ps, last}), Ws.srd(s), Ws.INV.R(0, xb, z, I, N, eof, T, Q, F, os1, G, pos1, Ws.SH{r, o, fs, ps, last}, inv1), Ws.INV.R(0, xb, z, I, N, eof, T, Q, F, os, G, pos, s, hI), Equal.trans(Hb.RS, Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SH{r, o, fs, ps, last}))), Lm.zr(Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof)), Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s))), Equal.sym(Hb.RS, Lm.zr(Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof)), Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SH{r, o, fs, ps, last}))), Equal.cong(W.Wz, Hb.RS, w => Lm.zr(w), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SH{r, o, fs, ps, last}, Ws.KI{}), qe)), SAME(s, d, Wp.win(z, I, N), n, Arr.AR.toArr(Ga), pos, lim, eof, Equal.cong(W.Wz, Bool, w => Lm.stay(w), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SH{r, o, fs, ps, last}, Ws.KI{}), qe))))))
                case Ws.SU{+r, +l1, +l2, +ts, +fin, +o, +fs, +ps, +dl1, +Lt1, +nU1, +dl2, +Lt2, +nU2}:
                  match k1:
                    case Ws.KL{}:
                      match hx:
                        case (+eq1, +q):
                          match eq1:
                            case (+g1, +eh):
                              match eh:
                                case (+qe, +hG1):
                                  match q:
                                    case (+inv1, +q2):
                                      match q2:
                                        case (+pr1, +q3):
                                          match q3:
                                            case (+ow1, +ex1):
                                              Nt.lt0.no(Sigma<&2, &2, Ws.Rr, y => RQM(xb, P.seg(0n, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lim, eof, stop), z, I, N, n, d, eof, e, Tw, Q, T, F, G, lim, stop, os, s, y)>, S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}))), Nt.lt.le(S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(s))), S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}))), 0n, Ws.MEAS(xb, z, I, N, eof, hE, hzI, T, Ws.srd(s), Ws.smod(s), Ws.INV.P(0, xb, z, I, N, eof, T, Q, F, os, G, pos, s, hI), Ws.INV.V(0, xb, z, I, N, eof, T, Q, F, os, G, pos, s, hI), Ws.srd(Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), Ws.smod(Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), Ws.INV.P(0, xb, z, I, N, eof, T, Q, F, os1, G, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, inv1), Ws.INV.V(0, xb, z, I, N, eof, T, Q, F, os1, G, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, inv1), pr1), hf))
                    case Ws.KF{}:
                      match hx:
                        case (+eq1, +q):
                          match eq1:
                            case (+g1, +eh):
                              match eh:
                                case (+qe, +hG1):
                                  match q:
                                    case (+inv1, +q2):
                                      match q2:
                                        case (+pr1, +q3):
                                          match q3:
                                            case (+ow1, +ex1):
                                              match ow1:
                                                case (+ob1, +kb1):
                                                  (Ws.Rr{os1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KF{}}, (((g1, (Equal.trans(W.Wz, P.seg(0n, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lim, eof, stop), P.seg(0n, Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KF{}), lim, eof, stop), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KF{}), Equal.cong(W.Wz, W.Wz, w => P.seg(0n, w, lim, eof, stop), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KF{}), qe), Lsg.SSF(0n, d, Wp.win(z, I, N), n, g1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, lim, eof, stop)), hG1)), (inv1, (Sg.OR1(Nat.is_lt(U32.to_nat(lim), Nat.add(U32.to_nat(pos1), 258n)), Sg.stp(d, Wp.win(z, I, N), n, stop, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), kb1), (ob1, ex1)))), Lm.EQV(d, Wp.win(z, I, N), n, Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), Ws.srd(s), Ws.INV.R(0, xb, z, I, N, eof, T, Q, F, os1, G, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, inv1), Ws.INV.R(0, xb, z, I, N, eof, T, Q, F, os, G, pos, s, hI), Equal.trans(Hb.RS, Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}))), Lm.zr(Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof)), Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s))), Equal.sym(Hb.RS, Lm.zr(Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof)), Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}))), Equal.cong(W.Wz, Hb.RS, w => Lm.zr(w), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KF{}), qe)), SAME(s, d, Wp.win(z, I, N), n, Arr.AR.toArr(Ga), pos, lim, eof, Equal.cong(W.Wz, Bool, w => Lm.stay(w), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KF{}), qe))))))
                    case Ws.KI{}:
                      match hx:
                        case (+eq1, +q):
                          match eq1:
                            case (+g1, +eh):
                              match eh:
                                case (+qe, +hG1):
                                  match q:
                                    case (+inv1, +q2):
                                      match q2:
                                        case (+pr1, +q3):
                                          match q3:
                                            case (+ow1, +ex1):
                                              match ow1:
                                                case (+ob1, +kb1):
                                                  (Ws.Rr{os1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KI{}}, (((g1, (Equal.trans(W.Wz, P.seg(0n, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lim, eof, stop), P.seg(0n, Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KI{}), lim, eof, stop), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KI{}), Equal.cong(W.Wz, W.Wz, w => P.seg(0n, w, lim, eof, stop), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KI{}), qe), Lsg.SSI(0n, d, Wp.win(z, I, N), n, g1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, lim, eof, stop)), hG1)), (inv1, (kb1, (ob1, ex1)))), Lm.EQV(d, Wp.win(z, I, N), n, Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), Ws.srd(s), Ws.INV.R(0, xb, z, I, N, eof, T, Q, F, os1, G, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, inv1), Ws.INV.R(0, xb, z, I, N, eof, T, Q, F, os, G, pos, s, hI), Equal.trans(Hb.RS, Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}))), Lm.zr(Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof)), Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s))), Equal.sym(Hb.RS, Lm.zr(Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof)), Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}))), Equal.cong(W.Wz, Hb.RS, w => Lm.zr(w), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KI{}), qe)), SAME(s, d, Wp.win(z, I, N), n, Arr.AR.toArr(Ga), pos, lim, eof, Equal.cong(W.Wz, Bool, w => Lm.stay(w), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KI{}), qe))))))
                case Ws.SS{+p, +P, +bs, +fin, +o, +fs, +ps, +left}:
                  match k1:
                    case Ws.KL{}:
                      match hx:
                        case (+eq1, +q):
                          match eq1:
                            case (+g1, +eh):
                              match eh:
                                case (+qe, +hG1):
                                  match q:
                                    case (+inv1, +q2):
                                      match q2:
                                        case (+pr1, +q3):
                                          match q3:
                                            case (+ow1, +ex1):
                                              Nt.lt0.no(Sigma<&2, &2, Ws.Rr, y => RQM(xb, P.seg(0n, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lim, eof, stop), z, I, N, n, d, eof, e, Tw, Q, T, F, G, lim, stop, os, s, y)>, S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(Ws.SS{p, P, bs, fin, o, fs, ps, left}))), Nt.lt.le(S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(s))), S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(Ws.SS{p, P, bs, fin, o, fs, ps, left}))), 0n, Ws.MEAS(xb, z, I, N, eof, hE, hzI, T, Ws.srd(s), Ws.smod(s), Ws.INV.P(0, xb, z, I, N, eof, T, Q, F, os, G, pos, s, hI), Ws.INV.V(0, xb, z, I, N, eof, T, Q, F, os, G, pos, s, hI), Ws.srd(Ws.SS{p, P, bs, fin, o, fs, ps, left}), Ws.smod(Ws.SS{p, P, bs, fin, o, fs, ps, left}), Ws.INV.P(0, xb, z, I, N, eof, T, Q, F, os1, G, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, inv1), Ws.INV.V(0, xb, z, I, N, eof, T, Q, F, os1, G, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, inv1), pr1), hf))
                    case Ws.KF{}:
                      match hx:
                        case (+eq1, +q):
                          match eq1:
                            case (+g1, +eh):
                              match eh:
                                case (+qe, +hG1):
                                  match q:
                                    case (+inv1, +q2):
                                      match q2:
                                        case (+pr1, +q3):
                                          match q3:
                                            case (+ow1, +ex1):
                                              match ow1:
                                                case (+ob1, +kb1):
                                                  (Ws.Rr{os1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, Ws.KF{}}, (((g1, (Equal.trans(W.Wz, P.seg(0n, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lim, eof, stop), P.seg(0n, Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, Ws.KF{}), lim, eof, stop), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, Ws.KF{}), Equal.cong(W.Wz, W.Wz, w => P.seg(0n, w, lim, eof, stop), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, Ws.KF{}), qe), Lsg.SSF(0n, d, Wp.win(z, I, N), n, g1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, lim, eof, stop)), hG1)), (inv1, (Sg.OR1(Nat.is_lt(U32.to_nat(lim), Nat.add(U32.to_nat(pos1), 258n)), Sg.stp(d, Wp.win(z, I, N), n, stop, Ws.SS{p, P, bs, fin, o, fs, ps, left}), kb1), (ob1, ex1)))), Lm.EQV(d, Wp.win(z, I, N), n, Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(Ws.SS{p, P, bs, fin, o, fs, ps, left}), Ws.srd(s), Ws.INV.R(0, xb, z, I, N, eof, T, Q, F, os1, G, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, inv1), Ws.INV.R(0, xb, z, I, N, eof, T, Q, F, os, G, pos, s, hI), Equal.trans(Hb.RS, Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SS{p, P, bs, fin, o, fs, ps, left}))), Lm.zr(Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof)), Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s))), Equal.sym(Hb.RS, Lm.zr(Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof)), Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SS{p, P, bs, fin, o, fs, ps, left}))), Equal.cong(W.Wz, Hb.RS, w => Lm.zr(w), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, Ws.KF{}), qe)), SAME(s, d, Wp.win(z, I, N), n, Arr.AR.toArr(Ga), pos, lim, eof, Equal.cong(W.Wz, Bool, w => Lm.stay(w), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, Ws.KF{}), qe))))))
                    case Ws.KI{}:
                      match hx:
                        case (+eq1, +q):
                          match eq1:
                            case (+g1, +eh):
                              match eh:
                                case (+qe, +hG1):
                                  match q:
                                    case (+inv1, +q2):
                                      match q2:
                                        case (+pr1, +q3):
                                          match q3:
                                            case (+ow1, +ex1):
                                              match ow1:
                                                case (+ob1, +kb1):
                                                  (Ws.Rr{os1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, Ws.KI{}}, (((g1, (Equal.trans(W.Wz, P.seg(0n, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lim, eof, stop), P.seg(0n, Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, Ws.KI{}), lim, eof, stop), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, Ws.KI{}), Equal.cong(W.Wz, W.Wz, w => P.seg(0n, w, lim, eof, stop), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, Ws.KI{}), qe), Lsg.SSI(0n, d, Wp.win(z, I, N), n, g1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, lim, eof, stop)), hG1)), (inv1, (kb1, (ob1, ex1)))), Lm.EQV(d, Wp.win(z, I, N), n, Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(Ws.SS{p, P, bs, fin, o, fs, ps, left}), Ws.srd(s), Ws.INV.R(0, xb, z, I, N, eof, T, Q, F, os1, G, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, inv1), Ws.INV.R(0, xb, z, I, N, eof, T, Q, F, os, G, pos, s, hI), Equal.trans(Hb.RS, Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SS{p, P, bs, fin, o, fs, ps, left}))), Lm.zr(Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof)), Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s))), Equal.sym(Hb.RS, Lm.zr(Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof)), Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SS{p, P, bs, fin, o, fs, ps, left}))), Equal.cong(W.Wz, Hb.RS, w => Lm.zr(w), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, Ws.KI{}), qe)), SAME(s, d, Wp.win(z, I, N), n, Arr.AR.toArr(Ga), pos, lim, eof, Equal.cong(W.Wz, Bool, w => Lm.stay(w), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, Ws.KI{}), qe))))))
                case Ws.SE{+r, +o, +ps}:
                  match k1:
                    case Ws.KL{}:
                      match hx:
                        case (+eq1, +q):
                          match eq1:
                            case (+g1, +eh):
                              match eh:
                                case (+qe, +hG1):
                                  match q:
                                    case (+inv1, +q2):
                                      match q2:
                                        case (+pr1, +q3):
                                          match q3:
                                            case (+ow1, +ex1):
                                              match ow1:
                                                case (+ob1, +kb1):
                                                  (Ws.Rr{os1, pos1, Ws.SE{r, o, ps}, Ws.KL{}}, (((g1, (Equal.trans(W.Wz, P.seg(0n, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lim, eof, stop), P.seg(0n, Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, Ws.KL{}), lim, eof, stop), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, Ws.KL{}), Equal.cong(W.Wz, W.Wz, w => P.seg(0n, w, lim, eof, stop), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, Ws.KL{}), qe), Lsg.SSE(0n, d, Wp.win(z, I, N), n, g1, pos1, r, o, ps, lim, eof, stop)), hG1)), (inv1, ({==}, (ob1, ex1)))), Lm.EQV(d, Wp.win(z, I, N), n, Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(Ws.SE{r, o, ps}), Ws.srd(s), Ws.INV.R(0, xb, z, I, N, eof, T, Q, F, os1, G, pos1, Ws.SE{r, o, ps}, inv1), Ws.INV.R(0, xb, z, I, N, eof, T, Q, F, os, G, pos, s, hI), Equal.trans(Hb.RS, Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SE{r, o, ps}))), Lm.zr(Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof)), Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s))), Equal.sym(Hb.RS, Lm.zr(Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof)), Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SE{r, o, ps}))), Equal.cong(W.Wz, Hb.RS, w => Lm.zr(w), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, Ws.KL{}), qe)), SAME(s, d, Wp.win(z, I, N), n, Arr.AR.toArr(Ga), pos, lim, eof, Equal.cong(W.Wz, Bool, w => Lm.stay(w), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, Ws.KL{}), qe))))))
                    case Ws.KF{}:
                      match hx:
                        case (+eq1, +q):
                          match eq1:
                            case (+g1, +eh):
                              match eh:
                                case (+qe, +hG1):
                                  match q:
                                    case (+inv1, +q2):
                                      match q2:
                                        case (+pr1, +q3):
                                          match q3:
                                            case (+ow1, +ex1):
                                              match ow1:
                                                case (+ob1, +kb1):
                                                  (Ws.Rr{os1, pos1, Ws.SE{r, o, ps}, Ws.KF{}}, (((g1, (Equal.trans(W.Wz, P.seg(0n, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lim, eof, stop), P.seg(0n, Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, Ws.KF{}), lim, eof, stop), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, Ws.KF{}), Equal.cong(W.Wz, W.Wz, w => P.seg(0n, w, lim, eof, stop), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, Ws.KF{}), qe), Lsg.SSF(0n, d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, lim, eof, stop)), hG1)), (inv1, (Sg.OR1(Nat.is_lt(U32.to_nat(lim), Nat.add(U32.to_nat(pos1), 258n)), Sg.stp(d, Wp.win(z, I, N), n, stop, Ws.SE{r, o, ps}), kb1), (ob1, ex1)))), Lm.EQV(d, Wp.win(z, I, N), n, Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(Ws.SE{r, o, ps}), Ws.srd(s), Ws.INV.R(0, xb, z, I, N, eof, T, Q, F, os1, G, pos1, Ws.SE{r, o, ps}, inv1), Ws.INV.R(0, xb, z, I, N, eof, T, Q, F, os, G, pos, s, hI), Equal.trans(Hb.RS, Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SE{r, o, ps}))), Lm.zr(Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof)), Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s))), Equal.sym(Hb.RS, Lm.zr(Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof)), Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SE{r, o, ps}))), Equal.cong(W.Wz, Hb.RS, w => Lm.zr(w), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, Ws.KF{}), qe)), SAME(s, d, Wp.win(z, I, N), n, Arr.AR.toArr(Ga), pos, lim, eof, Equal.cong(W.Wz, Bool, w => Lm.stay(w), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, Ws.KF{}), qe))))))
                    case Ws.KI{}:
                      match hx:
                        case (+eq1, +q):
                          match eq1:
                            case (+g1, +eh):
                              match eh:
                                case (+qe, +hG1):
                                  match q:
                                    case (+inv1, +q2):
                                      match q2:
                                        case (+pr1, +q3):
                                          match q3:
                                            case (+ow1, +ex1):
                                              match ow1:
                                                case (+ob1, +kb1):
                                                  (Ws.Rr{os1, pos1, Ws.SE{r, o, ps}, Ws.KI{}}, (((g1, (Equal.trans(W.Wz, P.seg(0n, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lim, eof, stop), P.seg(0n, Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, Ws.KI{}), lim, eof, stop), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, Ws.KI{}), Equal.cong(W.Wz, W.Wz, w => P.seg(0n, w, lim, eof, stop), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, Ws.KI{}), qe), Lsg.SSI(0n, d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, lim, eof, stop)), hG1)), (inv1, (kb1, (ob1, ex1)))), Lm.EQV(d, Wp.win(z, I, N), n, Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(Ws.SE{r, o, ps}), Ws.srd(s), Ws.INV.R(0, xb, z, I, N, eof, T, Q, F, os1, G, pos1, Ws.SE{r, o, ps}, inv1), Ws.INV.R(0, xb, z, I, N, eof, T, Q, F, os, G, pos, s, hI), Equal.trans(Hb.RS, Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SE{r, o, ps}))), Lm.zr(Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof)), Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s))), Equal.sym(Hb.RS, Lm.zr(Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof)), Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SE{r, o, ps}))), Equal.cong(W.Wz, Hb.RS, w => Lm.zr(w), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, Ws.KI{}), qe)), SAME(s, d, Wp.win(z, I, N), n, Arr.AR.toArr(Ga), pos, lim, eof, Equal.cong(W.Wz, Bool, w => Lm.stay(w), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, Ws.KI{}), qe))))))
    case 1n+(+fp):
      match st:
        case (+x, +hx):
          match x:
            case Ws.Rr{+os1, +pos1, +s1, +k1}:
              match s1:
                case Ws.SH{+r, +o, +fs, +ps, +last}:
                  match k1:
                    case Ws.KL{}:
                      match hx:
                        case (+eq1, +q):
                          match eq1:
                            case (+g1, +eh):
                              match eh:
                                case (+qe, +hG1):
                                  match q:
                                    case (+inv1, +q2):
                                      match q2:
                                        case (+pr1, +q3):
                                          match q3:
                                            case (+ow1, +ex1):
                                              match ow1:
                                                case (+ob1, +kb1):
                                                  +hB1 = Lsg.sfx.hB(os1, os, Q, ex1, hB)
                                                  MQT(xb, P.seg(1n+fp, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lim, eof, stop), P.seg(1n+fp, Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SH{r, o, fs, ps, last}, Ws.KL{}), lim, eof, stop), Equal.cong(W.Wz, W.Wz, w => P.seg(1n+fp, w, lim, eof, stop), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SH{r, o, fs, ps, last}, Ws.KL{}), qe), z, I, N, n, d, eof, e, Tw, Q, T, F, G, lim, stop, os, os1, ex1, s, Ws.SH{r, o, fs, ps, last}, Nt.lt.le1(S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(Ws.SH{r, o, fs, ps, last}))), S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(s))), Ws.MEAS(xb, z, I, N, eof, hE, hzI, T, Ws.srd(s), Ws.smod(s), Ws.INV.P(0, xb, z, I, N, eof, T, Q, F, os, G, pos, s, hI), Ws.INV.V(0, xb, z, I, N, eof, T, Q, F, os, G, pos, s, hI), Ws.srd(Ws.SH{r, o, fs, ps, last}), Ws.smod(Ws.SH{r, o, fs, ps, last}), Ws.INV.P(0, xb, z, I, N, eof, T, Q, F, os1, G, pos1, Ws.SH{r, o, fs, ps, last}, inv1), Ws.INV.V(0, xb, z, I, N, eof, T, Q, F, os1, G, pos1, Ws.SH{r, o, fs, ps, last}, inv1), pr1)),
                                                    HS(Bool.and(Bool.not(last), U32.is_le(stop, ((Hb.rpos(r) << 3n) - Hb.rcnt(r) : U32))), xb, hxb, z, I, N, n, d, eof, e, lim, Q, T, F, G, hd, h2, hn, hzI, hE, hEd, he, h2e, hlim, hQ, hT, Tw, hTw, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, hN64, stop, os1, pos1, g1, hG1, hB1, r, o, fs, ps, last, {==}, inv1, ob1, fp, R(fp, xb, hxb, z, I, N, n, d, eof, e, lim, Q, T, F, G, hd, h2, hn, hzI, hE, hEd, he, h2e, hlim, hQ, hT, Tw, hTw, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, hN64, stop, os1, pos1, g1, hG1, hB1, Ws.SH{r, o, fs, ps, last}, inv1, ob1, Nt.lt.le(S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(s))), S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(Ws.SH{r, o, fs, ps, last}))), 1n+fp, Ws.MEAS(xb, z, I, N, eof, hE, hzI, T, Ws.srd(s), Ws.smod(s), Ws.INV.P(0, xb, z, I, N, eof, T, Q, F, os, G, pos, s, hI), Ws.INV.V(0, xb, z, I, N, eof, T, Q, F, os, G, pos, s, hI), Ws.srd(Ws.SH{r, o, fs, ps, last}), Ws.smod(Ws.SH{r, o, fs, ps, last}), Ws.INV.P(0, xb, z, I, N, eof, T, Q, F, os1, G, pos1, Ws.SH{r, o, fs, ps, last}, inv1), Ws.INV.V(0, xb, z, I, N, eof, T, Q, F, os1, G, pos1, Ws.SH{r, o, fs, ps, last}, inv1), pr1), hf), Lt.STEP(0, xb, hxb, z, I, N, n, d, eof, e, lim, Q, T, F, G, hd, h2, hn, hzI, hE, hEd, he, h2e, hlim, hQ, hT, Tw, hTw, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, hN64, os1, pos1, g1, hG1, hB1, Ws.SH{r, o, fs, ps, last}, inv1, ob1))))
                    case Ws.KF{}:
                      match hx:
                        case (+eq1, +q):
                          match eq1:
                            case (+g1, +eh):
                              match eh:
                                case (+qe, +hG1):
                                  match q:
                                    case (+inv1, +q2):
                                      match q2:
                                        case (+pr1, +q3):
                                          match q3:
                                            case (+ow1, +ex1):
                                              match ow1:
                                                case (+ob1, +kb1):
                                                  (Ws.Rr{os1, pos1, Ws.SH{r, o, fs, ps, last}, Ws.KF{}}, (((g1, (Equal.trans(W.Wz, P.seg(1n+fp, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lim, eof, stop), P.seg(1n+fp, Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SH{r, o, fs, ps, last}, Ws.KF{}), lim, eof, stop), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SH{r, o, fs, ps, last}, Ws.KF{}), Equal.cong(W.Wz, W.Wz, w => P.seg(1n+fp, w, lim, eof, stop), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SH{r, o, fs, ps, last}, Ws.KF{}), qe), Lsg.SSF(1n+fp, d, Wp.win(z, I, N), n, g1, pos1, Ws.SH{r, o, fs, ps, last}, lim, eof, stop)), hG1)), (inv1, (Sg.OR1(Nat.is_lt(U32.to_nat(lim), Nat.add(U32.to_nat(pos1), 258n)), Sg.stp(d, Wp.win(z, I, N), n, stop, Ws.SH{r, o, fs, ps, last}), kb1), (ob1, ex1)))), Lm.EQV(d, Wp.win(z, I, N), n, Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(Ws.SH{r, o, fs, ps, last}), Ws.srd(s), Ws.INV.R(0, xb, z, I, N, eof, T, Q, F, os1, G, pos1, Ws.SH{r, o, fs, ps, last}, inv1), Ws.INV.R(0, xb, z, I, N, eof, T, Q, F, os, G, pos, s, hI), Equal.trans(Hb.RS, Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SH{r, o, fs, ps, last}))), Lm.zr(Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof)), Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s))), Equal.sym(Hb.RS, Lm.zr(Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof)), Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SH{r, o, fs, ps, last}))), Equal.cong(W.Wz, Hb.RS, w => Lm.zr(w), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SH{r, o, fs, ps, last}, Ws.KF{}), qe)), SAME(s, d, Wp.win(z, I, N), n, Arr.AR.toArr(Ga), pos, lim, eof, Equal.cong(W.Wz, Bool, w => Lm.stay(w), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SH{r, o, fs, ps, last}, Ws.KF{}), qe))))))
                    case Ws.KI{}:
                      match hx:
                        case (+eq1, +q):
                          match eq1:
                            case (+g1, +eh):
                              match eh:
                                case (+qe, +hG1):
                                  match q:
                                    case (+inv1, +q2):
                                      match q2:
                                        case (+pr1, +q3):
                                          match q3:
                                            case (+ow1, +ex1):
                                              match ow1:
                                                case (+ob1, +kb1):
                                                  (Ws.Rr{os1, pos1, Ws.SH{r, o, fs, ps, last}, Ws.KI{}}, (((g1, (Equal.trans(W.Wz, P.seg(1n+fp, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lim, eof, stop), P.seg(1n+fp, Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SH{r, o, fs, ps, last}, Ws.KI{}), lim, eof, stop), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SH{r, o, fs, ps, last}, Ws.KI{}), Equal.cong(W.Wz, W.Wz, w => P.seg(1n+fp, w, lim, eof, stop), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SH{r, o, fs, ps, last}, Ws.KI{}), qe), Lsg.SSI(1n+fp, d, Wp.win(z, I, N), n, g1, pos1, Ws.SH{r, o, fs, ps, last}, lim, eof, stop)), hG1)), (inv1, (kb1, (ob1, ex1)))), Lm.EQV(d, Wp.win(z, I, N), n, Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(Ws.SH{r, o, fs, ps, last}), Ws.srd(s), Ws.INV.R(0, xb, z, I, N, eof, T, Q, F, os1, G, pos1, Ws.SH{r, o, fs, ps, last}, inv1), Ws.INV.R(0, xb, z, I, N, eof, T, Q, F, os, G, pos, s, hI), Equal.trans(Hb.RS, Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SH{r, o, fs, ps, last}))), Lm.zr(Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof)), Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s))), Equal.sym(Hb.RS, Lm.zr(Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof)), Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SH{r, o, fs, ps, last}))), Equal.cong(W.Wz, Hb.RS, w => Lm.zr(w), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SH{r, o, fs, ps, last}, Ws.KI{}), qe)), SAME(s, d, Wp.win(z, I, N), n, Arr.AR.toArr(Ga), pos, lim, eof, Equal.cong(W.Wz, Bool, w => Lm.stay(w), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SH{r, o, fs, ps, last}, Ws.KI{}), qe))))))
                case Ws.SU{+r, +l1, +l2, +ts, +fin, +o, +fs, +ps, +dl1, +Lt1, +nU1, +dl2, +Lt2, +nU2}:
                  match k1:
                    case Ws.KL{}:
                      match hx:
                        case (+eq1, +q):
                          match eq1:
                            case (+g1, +eh):
                              match eh:
                                case (+qe, +hG1):
                                  match q:
                                    case (+inv1, +q2):
                                      match q2:
                                        case (+pr1, +q3):
                                          match q3:
                                            case (+ow1, +ex1):
                                              match ow1:
                                                case (+ob1, +kb1):
                                                  +hB1 = Lsg.sfx.hB(os1, os, Q, ex1, hB)
                                                  MQT(xb, P.seg(1n+fp, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lim, eof, stop), P.seg(1n+fp, Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KL{}), lim, eof, stop), Equal.cong(W.Wz, W.Wz, w => P.seg(1n+fp, w, lim, eof, stop), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KL{}), qe), z, I, N, n, d, eof, e, Tw, Q, T, F, G, lim, stop, os, os1, ex1, s, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Nt.lt.le1(S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}))), S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(s))), Ws.MEAS(xb, z, I, N, eof, hE, hzI, T, Ws.srd(s), Ws.smod(s), Ws.INV.P(0, xb, z, I, N, eof, T, Q, F, os, G, pos, s, hI), Ws.INV.V(0, xb, z, I, N, eof, T, Q, F, os, G, pos, s, hI), Ws.srd(Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), Ws.smod(Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), Ws.INV.P(0, xb, z, I, N, eof, T, Q, F, os1, G, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, inv1), Ws.INV.V(0, xb, z, I, N, eof, T, Q, F, os1, G, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, inv1), pr1)),
                                                    R(fp, xb, hxb, z, I, N, n, d, eof, e, lim, Q, T, F, G, hd, h2, hn, hzI, hE, hEd, he, h2e, hlim, hQ, hT, Tw, hTw, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, hN64, stop, os1, pos1, g1, hG1, hB1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, inv1, ob1, Nt.lt.le(S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(s))), S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}))), 1n+fp, Ws.MEAS(xb, z, I, N, eof, hE, hzI, T, Ws.srd(s), Ws.smod(s), Ws.INV.P(0, xb, z, I, N, eof, T, Q, F, os, G, pos, s, hI), Ws.INV.V(0, xb, z, I, N, eof, T, Q, F, os, G, pos, s, hI), Ws.srd(Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), Ws.smod(Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), Ws.INV.P(0, xb, z, I, N, eof, T, Q, F, os1, G, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, inv1), Ws.INV.V(0, xb, z, I, N, eof, T, Q, F, os1, G, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, inv1), pr1), hf), Lt.STEP(0, xb, hxb, z, I, N, n, d, eof, e, lim, Q, T, F, G, hd, h2, hn, hzI, hE, hEd, he, h2e, hlim, hQ, hT, Tw, hTw, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, hN64, os1, pos1, g1, hG1, hB1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, inv1, ob1)))
                    case Ws.KF{}:
                      match hx:
                        case (+eq1, +q):
                          match eq1:
                            case (+g1, +eh):
                              match eh:
                                case (+qe, +hG1):
                                  match q:
                                    case (+inv1, +q2):
                                      match q2:
                                        case (+pr1, +q3):
                                          match q3:
                                            case (+ow1, +ex1):
                                              match ow1:
                                                case (+ob1, +kb1):
                                                  (Ws.Rr{os1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KF{}}, (((g1, (Equal.trans(W.Wz, P.seg(1n+fp, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lim, eof, stop), P.seg(1n+fp, Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KF{}), lim, eof, stop), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KF{}), Equal.cong(W.Wz, W.Wz, w => P.seg(1n+fp, w, lim, eof, stop), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KF{}), qe), Lsg.SSF(1n+fp, d, Wp.win(z, I, N), n, g1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, lim, eof, stop)), hG1)), (inv1, (Sg.OR1(Nat.is_lt(U32.to_nat(lim), Nat.add(U32.to_nat(pos1), 258n)), Sg.stp(d, Wp.win(z, I, N), n, stop, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), kb1), (ob1, ex1)))), Lm.EQV(d, Wp.win(z, I, N), n, Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), Ws.srd(s), Ws.INV.R(0, xb, z, I, N, eof, T, Q, F, os1, G, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, inv1), Ws.INV.R(0, xb, z, I, N, eof, T, Q, F, os, G, pos, s, hI), Equal.trans(Hb.RS, Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}))), Lm.zr(Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof)), Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s))), Equal.sym(Hb.RS, Lm.zr(Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof)), Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}))), Equal.cong(W.Wz, Hb.RS, w => Lm.zr(w), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KF{}), qe)), SAME(s, d, Wp.win(z, I, N), n, Arr.AR.toArr(Ga), pos, lim, eof, Equal.cong(W.Wz, Bool, w => Lm.stay(w), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KF{}), qe))))))
                    case Ws.KI{}:
                      match hx:
                        case (+eq1, +q):
                          match eq1:
                            case (+g1, +eh):
                              match eh:
                                case (+qe, +hG1):
                                  match q:
                                    case (+inv1, +q2):
                                      match q2:
                                        case (+pr1, +q3):
                                          match q3:
                                            case (+ow1, +ex1):
                                              match ow1:
                                                case (+ob1, +kb1):
                                                  (Ws.Rr{os1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KI{}}, (((g1, (Equal.trans(W.Wz, P.seg(1n+fp, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lim, eof, stop), P.seg(1n+fp, Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KI{}), lim, eof, stop), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KI{}), Equal.cong(W.Wz, W.Wz, w => P.seg(1n+fp, w, lim, eof, stop), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KI{}), qe), Lsg.SSI(1n+fp, d, Wp.win(z, I, N), n, g1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, lim, eof, stop)), hG1)), (inv1, (kb1, (ob1, ex1)))), Lm.EQV(d, Wp.win(z, I, N), n, Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), Ws.srd(s), Ws.INV.R(0, xb, z, I, N, eof, T, Q, F, os1, G, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, inv1), Ws.INV.R(0, xb, z, I, N, eof, T, Q, F, os, G, pos, s, hI), Equal.trans(Hb.RS, Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}))), Lm.zr(Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof)), Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s))), Equal.sym(Hb.RS, Lm.zr(Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof)), Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}))), Equal.cong(W.Wz, Hb.RS, w => Lm.zr(w), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KI{}), qe)), SAME(s, d, Wp.win(z, I, N), n, Arr.AR.toArr(Ga), pos, lim, eof, Equal.cong(W.Wz, Bool, w => Lm.stay(w), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KI{}), qe))))))
                case Ws.SS{+p, +P, +bs, +fin, +o, +fs, +ps, +left}:
                  match k1:
                    case Ws.KL{}:
                      match hx:
                        case (+eq1, +q):
                          match eq1:
                            case (+g1, +eh):
                              match eh:
                                case (+qe, +hG1):
                                  match q:
                                    case (+inv1, +q2):
                                      match q2:
                                        case (+pr1, +q3):
                                          match q3:
                                            case (+ow1, +ex1):
                                              match ow1:
                                                case (+ob1, +kb1):
                                                  +hB1 = Lsg.sfx.hB(os1, os, Q, ex1, hB)
                                                  MQT(xb, P.seg(1n+fp, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lim, eof, stop), P.seg(1n+fp, Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, Ws.KL{}), lim, eof, stop), Equal.cong(W.Wz, W.Wz, w => P.seg(1n+fp, w, lim, eof, stop), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, Ws.KL{}), qe), z, I, N, n, d, eof, e, Tw, Q, T, F, G, lim, stop, os, os1, ex1, s, Ws.SS{p, P, bs, fin, o, fs, ps, left}, Nt.lt.le1(S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(Ws.SS{p, P, bs, fin, o, fs, ps, left}))), S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(s))), Ws.MEAS(xb, z, I, N, eof, hE, hzI, T, Ws.srd(s), Ws.smod(s), Ws.INV.P(0, xb, z, I, N, eof, T, Q, F, os, G, pos, s, hI), Ws.INV.V(0, xb, z, I, N, eof, T, Q, F, os, G, pos, s, hI), Ws.srd(Ws.SS{p, P, bs, fin, o, fs, ps, left}), Ws.smod(Ws.SS{p, P, bs, fin, o, fs, ps, left}), Ws.INV.P(0, xb, z, I, N, eof, T, Q, F, os1, G, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, inv1), Ws.INV.V(0, xb, z, I, N, eof, T, Q, F, os1, G, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, inv1), pr1)),
                                                    R(fp, xb, hxb, z, I, N, n, d, eof, e, lim, Q, T, F, G, hd, h2, hn, hzI, hE, hEd, he, h2e, hlim, hQ, hT, Tw, hTw, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, hN64, stop, os1, pos1, g1, hG1, hB1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, inv1, ob1, Nt.lt.le(S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(s))), S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(Ws.SS{p, P, bs, fin, o, fs, ps, left}))), 1n+fp, Ws.MEAS(xb, z, I, N, eof, hE, hzI, T, Ws.srd(s), Ws.smod(s), Ws.INV.P(0, xb, z, I, N, eof, T, Q, F, os, G, pos, s, hI), Ws.INV.V(0, xb, z, I, N, eof, T, Q, F, os, G, pos, s, hI), Ws.srd(Ws.SS{p, P, bs, fin, o, fs, ps, left}), Ws.smod(Ws.SS{p, P, bs, fin, o, fs, ps, left}), Ws.INV.P(0, xb, z, I, N, eof, T, Q, F, os1, G, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, inv1), Ws.INV.V(0, xb, z, I, N, eof, T, Q, F, os1, G, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, inv1), pr1), hf), Lt.STEP(0, xb, hxb, z, I, N, n, d, eof, e, lim, Q, T, F, G, hd, h2, hn, hzI, hE, hEd, he, h2e, hlim, hQ, hT, Tw, hTw, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, hN64, os1, pos1, g1, hG1, hB1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, inv1, ob1)))
                    case Ws.KF{}:
                      match hx:
                        case (+eq1, +q):
                          match eq1:
                            case (+g1, +eh):
                              match eh:
                                case (+qe, +hG1):
                                  match q:
                                    case (+inv1, +q2):
                                      match q2:
                                        case (+pr1, +q3):
                                          match q3:
                                            case (+ow1, +ex1):
                                              match ow1:
                                                case (+ob1, +kb1):
                                                  (Ws.Rr{os1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, Ws.KF{}}, (((g1, (Equal.trans(W.Wz, P.seg(1n+fp, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lim, eof, stop), P.seg(1n+fp, Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, Ws.KF{}), lim, eof, stop), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, Ws.KF{}), Equal.cong(W.Wz, W.Wz, w => P.seg(1n+fp, w, lim, eof, stop), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, Ws.KF{}), qe), Lsg.SSF(1n+fp, d, Wp.win(z, I, N), n, g1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, lim, eof, stop)), hG1)), (inv1, (Sg.OR1(Nat.is_lt(U32.to_nat(lim), Nat.add(U32.to_nat(pos1), 258n)), Sg.stp(d, Wp.win(z, I, N), n, stop, Ws.SS{p, P, bs, fin, o, fs, ps, left}), kb1), (ob1, ex1)))), Lm.EQV(d, Wp.win(z, I, N), n, Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(Ws.SS{p, P, bs, fin, o, fs, ps, left}), Ws.srd(s), Ws.INV.R(0, xb, z, I, N, eof, T, Q, F, os1, G, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, inv1), Ws.INV.R(0, xb, z, I, N, eof, T, Q, F, os, G, pos, s, hI), Equal.trans(Hb.RS, Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SS{p, P, bs, fin, o, fs, ps, left}))), Lm.zr(Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof)), Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s))), Equal.sym(Hb.RS, Lm.zr(Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof)), Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SS{p, P, bs, fin, o, fs, ps, left}))), Equal.cong(W.Wz, Hb.RS, w => Lm.zr(w), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, Ws.KF{}), qe)), SAME(s, d, Wp.win(z, I, N), n, Arr.AR.toArr(Ga), pos, lim, eof, Equal.cong(W.Wz, Bool, w => Lm.stay(w), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, Ws.KF{}), qe))))))
                    case Ws.KI{}:
                      match hx:
                        case (+eq1, +q):
                          match eq1:
                            case (+g1, +eh):
                              match eh:
                                case (+qe, +hG1):
                                  match q:
                                    case (+inv1, +q2):
                                      match q2:
                                        case (+pr1, +q3):
                                          match q3:
                                            case (+ow1, +ex1):
                                              match ow1:
                                                case (+ob1, +kb1):
                                                  (Ws.Rr{os1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, Ws.KI{}}, (((g1, (Equal.trans(W.Wz, P.seg(1n+fp, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lim, eof, stop), P.seg(1n+fp, Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, Ws.KI{}), lim, eof, stop), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, Ws.KI{}), Equal.cong(W.Wz, W.Wz, w => P.seg(1n+fp, w, lim, eof, stop), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, Ws.KI{}), qe), Lsg.SSI(1n+fp, d, Wp.win(z, I, N), n, g1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, lim, eof, stop)), hG1)), (inv1, (kb1, (ob1, ex1)))), Lm.EQV(d, Wp.win(z, I, N), n, Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(Ws.SS{p, P, bs, fin, o, fs, ps, left}), Ws.srd(s), Ws.INV.R(0, xb, z, I, N, eof, T, Q, F, os1, G, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, inv1), Ws.INV.R(0, xb, z, I, N, eof, T, Q, F, os, G, pos, s, hI), Equal.trans(Hb.RS, Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SS{p, P, bs, fin, o, fs, ps, left}))), Lm.zr(Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof)), Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s))), Equal.sym(Hb.RS, Lm.zr(Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof)), Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SS{p, P, bs, fin, o, fs, ps, left}))), Equal.cong(W.Wz, Hb.RS, w => Lm.zr(w), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, Ws.KI{}), qe)), SAME(s, d, Wp.win(z, I, N), n, Arr.AR.toArr(Ga), pos, lim, eof, Equal.cong(W.Wz, Bool, w => Lm.stay(w), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, Ws.KI{}), qe))))))
                case Ws.SE{+r, +o, +ps}:
                  match k1:
                    case Ws.KL{}:
                      match hx:
                        case (+eq1, +q):
                          match eq1:
                            case (+g1, +eh):
                              match eh:
                                case (+qe, +hG1):
                                  match q:
                                    case (+inv1, +q2):
                                      match q2:
                                        case (+pr1, +q3):
                                          match q3:
                                            case (+ow1, +ex1):
                                              match ow1:
                                                case (+ob1, +kb1):
                                                  (Ws.Rr{os1, pos1, Ws.SE{r, o, ps}, Ws.KL{}}, (((g1, (Equal.trans(W.Wz, P.seg(1n+fp, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lim, eof, stop), P.seg(1n+fp, Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, Ws.KL{}), lim, eof, stop), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, Ws.KL{}), Equal.cong(W.Wz, W.Wz, w => P.seg(1n+fp, w, lim, eof, stop), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, Ws.KL{}), qe), Lsg.SSE(1n+fp, d, Wp.win(z, I, N), n, g1, pos1, r, o, ps, lim, eof, stop)), hG1)), (inv1, ({==}, (ob1, ex1)))), Lm.EQV(d, Wp.win(z, I, N), n, Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(Ws.SE{r, o, ps}), Ws.srd(s), Ws.INV.R(0, xb, z, I, N, eof, T, Q, F, os1, G, pos1, Ws.SE{r, o, ps}, inv1), Ws.INV.R(0, xb, z, I, N, eof, T, Q, F, os, G, pos, s, hI), Equal.trans(Hb.RS, Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SE{r, o, ps}))), Lm.zr(Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof)), Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s))), Equal.sym(Hb.RS, Lm.zr(Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof)), Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SE{r, o, ps}))), Equal.cong(W.Wz, Hb.RS, w => Lm.zr(w), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, Ws.KL{}), qe)), SAME(s, d, Wp.win(z, I, N), n, Arr.AR.toArr(Ga), pos, lim, eof, Equal.cong(W.Wz, Bool, w => Lm.stay(w), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, Ws.KL{}), qe))))))
                    case Ws.KF{}:
                      match hx:
                        case (+eq1, +q):
                          match eq1:
                            case (+g1, +eh):
                              match eh:
                                case (+qe, +hG1):
                                  match q:
                                    case (+inv1, +q2):
                                      match q2:
                                        case (+pr1, +q3):
                                          match q3:
                                            case (+ow1, +ex1):
                                              match ow1:
                                                case (+ob1, +kb1):
                                                  (Ws.Rr{os1, pos1, Ws.SE{r, o, ps}, Ws.KF{}}, (((g1, (Equal.trans(W.Wz, P.seg(1n+fp, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lim, eof, stop), P.seg(1n+fp, Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, Ws.KF{}), lim, eof, stop), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, Ws.KF{}), Equal.cong(W.Wz, W.Wz, w => P.seg(1n+fp, w, lim, eof, stop), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, Ws.KF{}), qe), Lsg.SSF(1n+fp, d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, lim, eof, stop)), hG1)), (inv1, (Sg.OR1(Nat.is_lt(U32.to_nat(lim), Nat.add(U32.to_nat(pos1), 258n)), Sg.stp(d, Wp.win(z, I, N), n, stop, Ws.SE{r, o, ps}), kb1), (ob1, ex1)))), Lm.EQV(d, Wp.win(z, I, N), n, Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(Ws.SE{r, o, ps}), Ws.srd(s), Ws.INV.R(0, xb, z, I, N, eof, T, Q, F, os1, G, pos1, Ws.SE{r, o, ps}, inv1), Ws.INV.R(0, xb, z, I, N, eof, T, Q, F, os, G, pos, s, hI), Equal.trans(Hb.RS, Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SE{r, o, ps}))), Lm.zr(Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof)), Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s))), Equal.sym(Hb.RS, Lm.zr(Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof)), Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SE{r, o, ps}))), Equal.cong(W.Wz, Hb.RS, w => Lm.zr(w), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, Ws.KF{}), qe)), SAME(s, d, Wp.win(z, I, N), n, Arr.AR.toArr(Ga), pos, lim, eof, Equal.cong(W.Wz, Bool, w => Lm.stay(w), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, Ws.KF{}), qe))))))
                    case Ws.KI{}:
                      match hx:
                        case (+eq1, +q):
                          match eq1:
                            case (+g1, +eh):
                              match eh:
                                case (+qe, +hG1):
                                  match q:
                                    case (+inv1, +q2):
                                      match q2:
                                        case (+pr1, +q3):
                                          match q3:
                                            case (+ow1, +ex1):
                                              match ow1:
                                                case (+ob1, +kb1):
                                                  (Ws.Rr{os1, pos1, Ws.SE{r, o, ps}, Ws.KI{}}, (((g1, (Equal.trans(W.Wz, P.seg(1n+fp, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lim, eof, stop), P.seg(1n+fp, Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, Ws.KI{}), lim, eof, stop), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, Ws.KI{}), Equal.cong(W.Wz, W.Wz, w => P.seg(1n+fp, w, lim, eof, stop), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, Ws.KI{}), qe), Lsg.SSI(1n+fp, d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, lim, eof, stop)), hG1)), (inv1, (kb1, (ob1, ex1)))), Lm.EQV(d, Wp.win(z, I, N), n, Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(Ws.SE{r, o, ps}), Ws.srd(s), Ws.INV.R(0, xb, z, I, N, eof, T, Q, F, os1, G, pos1, Ws.SE{r, o, ps}, inv1), Ws.INV.R(0, xb, z, I, N, eof, T, Q, F, os, G, pos, s, hI), Equal.trans(Hb.RS, Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SE{r, o, ps}))), Lm.zr(Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof)), Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s))), Equal.sym(Hb.RS, Lm.zr(Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof)), Lm.zrb(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SE{r, o, ps}))), Equal.cong(W.Wz, Hb.RS, w => Lm.zr(w), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, Ws.KI{}), qe)), SAME(s, d, Wp.win(z, I, N), n, Arr.AR.toArr(Ga), pos, lim, eof, Equal.cong(W.Wz, Bool, w => Lm.stay(w), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), Lsg.lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, Ws.KI{}), qe))))))

# Exported: lemma A's run, and the reader never moved back. From a snapshot with the invariant, seg with
# more fuel than the window view's bits stops (at the end, at a boundary
# at or past stop, the window full, or the input short) with the invariant
def SEG(fuel: Nat, +xb: Nat, +hxb: {Nat.is_lt(16n, xb) == False{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +T: List<&2, Bool>, +F: List<&2, U32>, +G: List<&2, U32>, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hEd: {Nat.is_lt(Wr.ew(xb, eof, N), Lk.Bd(d)) == True{} : Bool}, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Nat.double(Arr.AR.P2(e))) == True{} : Bool}, +hQ: {S.p2(15n) == Q : Nat}, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool}, +Tw: Arr.D.BT, +hTw: {Ll.ids(Tw, 256n) == True{} : Bool}, +dF1: Nat, +FL: Arr.D.BT, +lf: List<&2, Nat>, +ef: {St.fixlit() == lf : List<&2, Nat>}, +dF2: Nat, +FD: Arr.D.BT, +ld: List<&2, Nat>, +ed: {St.fixdst() == ld : List<&2, Nat>}, +hh: {D.fixed_rich() == D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})} : D.Hs}, +hF1: {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}, +hF2: {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool}, +hN64: {Nat.is_lt(Nat.add(N, 64n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +stop: U32, +os: List<&2, U32>, +pos: U32, +Ga: Arr.D.BT, +hGa: {Bool.and(Arr.AR.perf(e, Ga), R.rep(Tw, e, Ga, os)) == True{} : Bool}, +hB: {Nat.is_lt(Pk.lenn(os), Q) == False{} : Bool}, +s: Ws.Sp, +hI: Ws.INV(0, xb, z, I, N, eof, T, Q, F, G, os, pos, s), +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +hf: {Nat.is_lt(S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(s))), fuel) == True{} : Bool}) -> Sigma<&2, &2, Ws.Rr, y => RQM(xb, P.seg(fuel, Lsg.lwz(d, Wp.win(z, I, N), n, Ga, pos, s, Ws.KL{}), lim, eof, stop), z, I, N, n, d, eof, e, Tw, Q, T, F, G, lim, stop, os, s, y)>:
  match fuel:
    case 0n:
      Nt.lt0.no(Sigma<&2, &2, Ws.Rr, y => RQM(xb, P.seg(0n, Lsg.lwz(d, Wp.win(z, I, N), n, Ga, pos, s, Ws.KL{}), lim, eof, stop), z, I, N, n, d, eof, e, Tw, Q, T, F, G, lim, stop, os, s, y)>, S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(s))), hf)
    case 1n+(+fp):
      match s:
        case Ws.SE{+r, +o, +ps}:
          (Ws.Rr{os, pos, Ws.SE{r, o, ps}, Ws.KL{}}, (((Ga, ({==}, hGa)), (hI, ({==}, (hO, ([], {==}))))), Nt.le.refl(S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(Ws.SE{r, o, ps}))))))
        case Ws.SH{+r, +o, +fs, +ps, +last}:
          HS(Bool.and(Bool.not(last), U32.is_le(stop, ((Hb.rpos(r) << 3n) - Hb.rcnt(r) : U32))), xb, hxb, z, I, N, n, d, eof, e, lim, Q, T, F, G, hd, h2, hn, hzI, hE, hEd, he, h2e, hlim, hQ, hT, Tw, hTw, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, hN64, stop, os, pos, Ga, hGa, hB, r, o, fs, ps, last, {==}, hI, hO, fp, R(fp, xb, hxb, z, I, N, n, d, eof, e, lim, Q, T, F, G, hd, h2, hn, hzI, hE, hEd, he, h2e, hlim, hQ, hT, Tw, hTw, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, hN64, stop, os, pos, Ga, hGa, hB, Ws.SH{r, o, fs, ps, last}, hI, hO, hf, Lt.STEP(0, xb, hxb, z, I, N, n, d, eof, e, lim, Q, T, F, G, hd, h2, hn, hzI, hE, hEd, he, h2e, hlim, hQ, hT, Tw, hTw, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, hN64, os, pos, Ga, hGa, hB, Ws.SH{r, o, fs, ps, last}, hI, hO)))
        case Ws.SU{+r, +l1, +l2, +ts, +fin, +o, +fs, +ps, +dl1, +Lt1, +nU1, +dl2, +Lt2, +nU2}:
          R(fp, xb, hxb, z, I, N, n, d, eof, e, lim, Q, T, F, G, hd, h2, hn, hzI, hE, hEd, he, h2e, hlim, hQ, hT, Tw, hTw, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, hN64, stop, os, pos, Ga, hGa, hB, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, hI, hO, hf, Lt.STEP(0, xb, hxb, z, I, N, n, d, eof, e, lim, Q, T, F, G, hd, h2, hn, hzI, hE, hEd, he, h2e, hlim, hQ, hT, Tw, hTw, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, hN64, os, pos, Ga, hGa, hB, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, hI, hO))
        case Ws.SS{+p, +P, +bs, +fin, +o, +fs, +ps, +left}:
          R(fp, xb, hxb, z, I, N, n, d, eof, e, lim, Q, T, F, G, hd, h2, hn, hzI, hE, hEd, he, h2e, hlim, hQ, hT, Tw, hTw, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, hN64, stop, os, pos, Ga, hGa, hB, Ws.SS{p, P, bs, fin, o, fs, ps, left}, hI, hO, hf, Lt.STEP(0, xb, hxb, z, I, N, n, d, eof, e, lim, Q, T, F, G, hd, h2, hn, hzI, hE, hEd, he, h2e, hlim, hQ, hT, Tw, hTw, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, hN64, os, pos, Ga, hGa, hB, Ws.SS{p, P, bs, fin, o, fs, ps, left}, hI, hO))
