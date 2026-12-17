# A segment on lanes (seg.bend's seg) against the model: pgzip/proof/seg.bend's
# SEG with a lane array standing for the window's bytes (lhuf.bend's LZ).
# From a snapshot with the invariant it stops with the invariant: at the
# stream's end, at a boundary at or past the stop bit, the lanes' room
# used, or the view's end. Written by gen_lseg.py.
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
import ../../../pgzip/seg.bend as SG
import ../../../pgzip/proof/seg.bend as Sg
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/nat.bend as Nt
import ../seg.bend as P
import ./lrep.bend as R
import ./lloop.bend as Ll
import ./lhuf.bend as Lh
import ./lstep.bend as Lt

# the decoder's state snapshot s stands for, left by k, its lanes t
def lwz(+d: Nat, +rs: List<&2, U32>, +n: U32, +t: Arr.D.BT, +pos: U32, +s: Ws.Sp, +k: Ws.Sk) -> W.Wz:
  W.Wz{Hb.BR(d, rs, n, Ws.srd(s)), Arr.AR.toArr(t), pos, Ws.wrap(k, Ws.sph(s)), Ws.slast(s)}

# a longer window still holds Q bytes
def app.hB(Y: List<&2, U32>, +os: List<&2, U32>, +Q: Nat, +h: {Nat.is_lt(Pk.lenn(os), Q) == False{} : Bool}) -> {Nat.is_lt(Pk.lenn(Lk.lapp(Y, os)), Q) == False{} : Bool}:
  match Y:
    case Nil{}:
      h
    case Con{+y, +t}:
      +x = Pk.lenn(Lk.lapp(t, os))
      Nt.le.nlt(Q, 1n+x, Nt.le.trans(Q, x, 1n+x, Nt.nlt.le(Q, x, app.hB(t, os, Q, h)), Nt.lt.le1(x, 1n+x, Nt.lt.self(x))))

def sfx.hB(+os1: List<&2, U32>, +os: List<&2, U32>, +Q: Nat, ex: Ws.SFX(os1, os), +h: {Nat.is_lt(Pk.lenn(os), Q) == False{} : Bool}) -> {Nat.is_lt(Pk.lenn(os1), Q) == False{} : Bool}:
  match ex:
    case (+Y, +q):
      %Equal.sym(List<&2, U32>, os1, Lk.lapp(Y, os), q) : {Nat.is_lt(Pk.lenn(_), Q) == False{} : Bool}
      app.hB(Y, os, Q, h)

# Exported: a segment's outcome: the state it gives (lhs), INV, how it
# stopped, the output window within lim, the new window os2 extends os
def RQS(+xb: Nat, lhs: W.Wz, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +Tw: Arr.D.BT, +Q: Nat, +T: List<&2, Bool>, +F: List<&2, U32>, +G: List<&2, U32>, +lim: U32, +stop: U32, +os: List<&2, U32>, +x: Ws.Rr) -> Data:
  match x:
    case Ws.Rr{+os2, +pos2, +s2, +k}:
      Sigma<&2, &2, Lt.LQ(lhs, d, Wp.win(z, I, N), n, e, Tw, os2, pos2, s2, k), _ =>
      Sigma<&2, &2, Ws.INV(0, xb, z, I, N, eof, T, Q, F, G, os2, pos2, s2), _ =>
      Sigma<&2, &2, {Sg.fin(k, s2, d, Wp.win(z, I, N), n, stop, eof, pos2, lim, N) == True{} : Bool}, _ =>
      Sigma<&2, &2, {Nat.is_lt(Pk.lenn(os2), 1n+U32.to_nat(lim)) == True{} : Bool}, _ => Ws.SFX(os2, os)>>>>

# a stopped state stays
def SSF(p: Nat, +d: Nat, +rs: List<&2, U32>, +n: U32, +t: Arr.D.BT, +pos: U32, +s: Ws.Sp, +lim: U32, +eof: Bool, +stop: U32) -> {P.seg(p, lwz(d, rs, n, t, pos, s, Ws.KF{}), lim, eof, stop) == lwz(d, rs, n, t, pos, s, Ws.KF{}) : W.Wz}:
  match p:
    case 0n:
      {==}
    case 1n+(+q):
      {==}

def SSI(p: Nat, +d: Nat, +rs: List<&2, U32>, +n: U32, +t: Arr.D.BT, +pos: U32, +s: Ws.Sp, +lim: U32, +eof: Bool, +stop: U32) -> {P.seg(p, lwz(d, rs, n, t, pos, s, Ws.KI{}), lim, eof, stop) == lwz(d, rs, n, t, pos, s, Ws.KI{}) : W.Wz}:
  match p:
    case 0n:
      {==}
    case 1n+(+q):
      {==}

def SSE(p: Nat, +d: Nat, +rs: List<&2, U32>, +n: U32, +t: Arr.D.BT, +pos: U32, +r: Hb.RS, +o: Nat, +ps: List<&2, List<&2, Bool>>, +lim: U32, +eof: Bool, +stop: U32) -> {P.seg(p, lwz(d, rs, n, t, pos, Ws.SE{r, o, ps}, Ws.KL{}), lim, eof, stop) == lwz(d, rs, n, t, pos, Ws.SE{r, o, ps}, Ws.KL{}) : W.Wz}:
  match p:
    case 0n:
      {==}
    case 1n+(+q):
      {==}

# a segment's outcome moved along an equation of its starting states, from
# a window os1 extending os
def RQT1(+xb: Nat, A: W.Wz, B: W.Wz, +eAB: {A == B : W.Wz}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +Tw: Arr.D.BT, +Q: Nat, +T: List<&2, Bool>, +F: List<&2, U32>, +G: List<&2, U32>, +lim: U32, +stop: U32, +os: List<&2, U32>, +os1: List<&2, U32>, +ex: Ws.SFX(os1, os), +y: Ws.Rr, ry: RQS(xb, B, z, I, N, n, d, eof, e, Tw, Q, T, F, G, lim, stop, os1, y)) -> Sigma<&2, &2, Ws.Rr, x => RQS(xb, A, z, I, N, n, d, eof, e, Tw, Q, T, F, G, lim, stop, os, x)>:
  match y:
    case Ws.Rr{+os2, +pos2, +s2, +k}:
      match ry:
        case (+eB, +r1):
          match r1:
            case (+inv, +r2):
              match r2:
                case (+dn, +r3):
                  match r3:
                    case (+ow, +ex2):
                      (Ws.Rr{os2, pos2, s2, k}, (Lh.LZ.tr(A, d, Wp.win(z, I, N), n, e, Tw, Ws.srd(s2), os2, pos2, Ws.wrap(k, Ws.sph(s2)), Ws.slast(s2), B, eAB, eB), (inv, (dn, (ow, Ws.sfx.trans(os2, os1, os, ex2, ex))))))

def RQT(+xb: Nat, A: W.Wz, B: W.Wz, +eAB: {A == B : W.Wz}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +Tw: Arr.D.BT, +Q: Nat, +T: List<&2, Bool>, +F: List<&2, U32>, +G: List<&2, U32>, +lim: U32, +stop: U32, +os: List<&2, U32>, +os1: List<&2, U32>, +ex: Ws.SFX(os1, os), st: Sigma<&2, &2, Ws.Rr, x => RQS(xb, B, z, I, N, n, d, eof, e, Tw, Q, T, F, G, lim, stop, os1, x)>) -> Sigma<&2, &2, Ws.Rr, x => RQS(xb, A, z, I, N, n, d, eof, e, Tw, Q, T, F, G, lim, stop, os, x)>:
  match st:
    case (+y, +ry):
      RQT1(xb, A, B, eAB, z, I, N, n, d, eof, e, Tw, Q, T, F, G, lim, stop, os, os1, ex, y, ry)

# At a boundary: the stop test c (at_stop's Bool, e) stops the segment
# (KF at SH, the window unchanged) or the next slice runs (rec: the
# segment from that slice on)
def HS(c: Bool, +xb: Nat, +hxb: {Nat.is_lt(16n, xb) == False{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +T: List<&2, Bool>, +F: List<&2, U32>, +G: List<&2, U32>, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hEd: {Nat.is_lt(Wr.ew(xb, eof, N), Lk.Bd(d)) == True{} : Bool}, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Nat.double(Arr.AR.P2(e))) == True{} : Bool}, +hQ: {S.p2(15n) == Q : Nat}, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool}, +Tw: Arr.D.BT, +hTw: {Ll.ids(Tw, 256n) == True{} : Bool}, +dF1: Nat, +FL: Arr.D.BT, +lf: List<&2, Nat>, +ef: {St.fixlit() == lf : List<&2, Nat>}, +dF2: Nat, +FD: Arr.D.BT, +ld: List<&2, Nat>, +ed: {St.fixdst() == ld : List<&2, Nat>}, +hh: {D.fixed_rich() == D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})} : D.Hs}, +hF1: {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}, +hF2: {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool}, +hN64: {Nat.is_lt(Nat.add(N, 64n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +stop: U32, +os: List<&2, U32>, +pos: U32, +Ga: Arr.D.BT, +hGa: {Bool.and(Arr.AR.perf(e, Ga), R.rep(Tw, e, Ga, os)) == True{} : Bool}, +hB: {Nat.is_lt(Pk.lenn(os), Q) == False{} : Bool}, +r: Hb.RS, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +last: Bool, +es: {Bool.and(Bool.not(last), U32.is_le(stop, ((Hb.rpos(r) << 3n) - Hb.rcnt(r) : U32))) == c : Bool},
    +hI: Ws.INV(0, xb, z, I, N, eof, T, Q, F, G, os, pos, Ws.SH{r, o, fs, ps, last}), +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +fp: Nat,
    rec: Sigma<&2, &2, Ws.Rr, y => RQS(xb, P.seg(fp, Lt.lslice(0, Ws.sph(Ws.SH{r, o, fs, ps, last}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SH{r, o, fs, ps, last})), eof), Arr.AR.toArr(Ga), pos, Ws.slast(Ws.SH{r, o, fs, ps, last}), lim, eof), lim, eof, stop), z, I, N, n, d, eof, e, Tw, Q, T, F, G, lim, stop, os, y)>) -> Sigma<&2, &2, Ws.Rr, y => RQS(xb, P.seg(1n+fp, lwz(d, Wp.win(z, I, N), n, Ga, pos, Ws.SH{r, o, fs, ps, last}, Ws.KL{}), lim, eof, stop), z, I, N, n, d, eof, e, Tw, Q, T, F, G, lim, stop, os, y)>:
  match c:
    case True{}:
      (Ws.Rr{os, pos, Ws.SH{r, o, fs, ps, last}, Ws.KF{}}, ((Ga, (Equal.trans(W.Wz, P.seg(fp, SG.seg_pre((Hb.BR(d, Wp.win(z, I, N), n, r), Bool.and(Bool.not(last), U32.is_le(stop, ((Hb.rpos(r) << 3n) - Hb.rcnt(r) : U32)))), Arr.AR.toArr(Ga), pos, last, lim, eof, 0), lim, eof, stop), P.seg(fp, lwz(d, Wp.win(z, I, N), n, Ga, pos, Ws.SH{r, o, fs, ps, last}, Ws.KF{}), lim, eof, stop), lwz(d, Wp.win(z, I, N), n, Ga, pos, Ws.SH{r, o, fs, ps, last}, Ws.KF{}),
        Equal.cong(Bool, W.Wz, b => P.seg(fp, SG.seg_pre((Hb.BR(d, Wp.win(z, I, N), n, r), b), Arr.AR.toArr(Ga), pos, last, lim, eof, 0), lim, eof, stop), Bool.and(Bool.not(last), U32.is_le(stop, ((Hb.rpos(r) << 3n) - Hb.rcnt(r) : U32))), True{}, es),
        SSF(fp, d, Wp.win(z, I, N), n, Ga, pos, Ws.SH{r, o, fs, ps, last}, lim, eof, stop)), hGa)),
        (hI, (Sg.OR2(Nat.is_lt(U32.to_nat(lim), Nat.add(U32.to_nat(pos), 258n)), Bool.and(Bool.not(last), U32.is_le(stop, ((Hb.rpos(r) << 3n) - Hb.rcnt(r) : U32))), es), (hO, ([], {==}))))))
    case False{}:
      RQT(xb, P.seg(fp, SG.seg_pre((Hb.BR(d, Wp.win(z, I, N), n, r), Bool.and(Bool.not(last), U32.is_le(stop, ((Hb.rpos(r) << 3n) - Hb.rcnt(r) : U32)))), Arr.AR.toArr(Ga), pos, last, lim, eof, 0), lim, eof, stop), P.seg(fp, Lt.lslice(0, Ws.sph(Ws.SH{r, o, fs, ps, last}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SH{r, o, fs, ps, last})), eof), Arr.AR.toArr(Ga), pos, Ws.slast(Ws.SH{r, o, fs, ps, last}), lim, eof), lim, eof, stop),
        Equal.trans(W.Wz, P.seg(fp, SG.seg_pre((Hb.BR(d, Wp.win(z, I, N), n, r), Bool.and(Bool.not(last), U32.is_le(stop, ((Hb.rpos(r) << 3n) - Hb.rcnt(r) : U32)))), Arr.AR.toArr(Ga), pos, last, lim, eof, 0), lim, eof, stop), P.seg(fp, SG.seg_pre((Hb.BR(d, Wp.win(z, I, N), n, r), False{}), Arr.AR.toArr(Ga), pos, last, lim, eof, 0), lim, eof, stop), P.seg(fp, Lt.lslice(0, Ws.sph(Ws.SH{r, o, fs, ps, last}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SH{r, o, fs, ps, last})), eof), Arr.AR.toArr(Ga), pos, Ws.slast(Ws.SH{r, o, fs, ps, last}), lim, eof), lim, eof, stop),
          Equal.cong(Bool, W.Wz, b => P.seg(fp, SG.seg_pre((Hb.BR(d, Wp.win(z, I, N), n, r), b), Arr.AR.toArr(Ga), pos, last, lim, eof, 0), lim, eof, stop), Bool.and(Bool.not(last), U32.is_le(stop, ((Hb.rpos(r) << 3n) - Hb.rcnt(r) : U32))), False{}, es),
          Equal.cong(W.Wz, W.Wz, w => P.seg(fp, w, lim, eof, stop), SG.seg_pre((Hb.BR(d, Wp.win(z, I, N), n, r), False{}), Arr.AR.toArr(Ga), pos, last, lim, eof, 0), Lt.lslice(0, Ws.sph(Ws.SH{r, o, fs, ps, last}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SH{r, o, fs, ps, last})), eof), Arr.AR.toArr(Ga), pos, Ws.slast(Ws.SH{r, o, fs, ps, last}), lim, eof), {==})),
        z, I, N, n, d, eof, e, Tw, Q, T, F, G, lim, stop, os, os, ([], {==}), rec)

# the segment after a slice st from s, on by itself (with the next slice
# or the stop test) until it stops
def R(fuel: Nat, +xb: Nat, +hxb: {Nat.is_lt(16n, xb) == False{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +T: List<&2, Bool>, +F: List<&2, U32>, +G: List<&2, U32>, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hEd: {Nat.is_lt(Wr.ew(xb, eof, N), Lk.Bd(d)) == True{} : Bool}, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Nat.double(Arr.AR.P2(e))) == True{} : Bool}, +hQ: {S.p2(15n) == Q : Nat}, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool}, +Tw: Arr.D.BT, +hTw: {Ll.ids(Tw, 256n) == True{} : Bool}, +dF1: Nat, +FL: Arr.D.BT, +lf: List<&2, Nat>, +ef: {St.fixlit() == lf : List<&2, Nat>}, +dF2: Nat, +FD: Arr.D.BT, +ld: List<&2, Nat>, +ed: {St.fixdst() == ld : List<&2, Nat>}, +hh: {D.fixed_rich() == D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})} : D.Hs}, +hF1: {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}, +hF2: {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool}, +hN64: {Nat.is_lt(Nat.add(N, 64n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +stop: U32, +os: List<&2, U32>, +pos: U32, +Ga: Arr.D.BT, +hGa: {Bool.and(Arr.AR.perf(e, Ga), R.rep(Tw, e, Ga, os)) == True{} : Bool}, +hB: {Nat.is_lt(Pk.lenn(os), Q) == False{} : Bool}, +s: Ws.Sp, +hI: Ws.INV(0, xb, z, I, N, eof, T, Q, F, G, os, pos, s), +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +hf: {Nat.is_lt(S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(s))), 1n+fuel) == True{} : Bool}, st: Sigma<&2, &2, Ws.Rr, x => Lt.LSR(0, xb, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), z, I, N, n, d, eof, e, Tw, Q, T, F, G, lim, os, s, x)>) -> Sigma<&2, &2, Ws.Rr, y => RQS(xb, P.seg(fuel, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lim, eof, stop), z, I, N, n, d, eof, e, Tw, Q, T, F, G, lim, stop, os, y)>:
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
                                              Nt.lt0.no(Sigma<&2, &2, Ws.Rr, y => RQS(xb, P.seg(0n, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lim, eof, stop), z, I, N, n, d, eof, e, Tw, Q, T, F, G, lim, stop, os, y)>, S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(Ws.SH{r, o, fs, ps, last}))), Nt.lt.le(S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(s))), S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(Ws.SH{r, o, fs, ps, last}))), 0n, Ws.MEAS(xb, z, I, N, eof, hE, hzI, T, Ws.srd(s), Ws.smod(s), Ws.INV.P(0, xb, z, I, N, eof, T, Q, F, os, G, pos, s, hI), Ws.INV.V(0, xb, z, I, N, eof, T, Q, F, os, G, pos, s, hI), Ws.srd(Ws.SH{r, o, fs, ps, last}), Ws.smod(Ws.SH{r, o, fs, ps, last}), Ws.INV.P(0, xb, z, I, N, eof, T, Q, F, os1, G, pos1, Ws.SH{r, o, fs, ps, last}, inv1), Ws.INV.V(0, xb, z, I, N, eof, T, Q, F, os1, G, pos1, Ws.SH{r, o, fs, ps, last}, inv1), pr1), hf))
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
                                                  (Ws.Rr{os1, pos1, Ws.SH{r, o, fs, ps, last}, Ws.KF{}}, ((g1, (Equal.trans(W.Wz, P.seg(0n, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lim, eof, stop), P.seg(0n, lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SH{r, o, fs, ps, last}, Ws.KF{}), lim, eof, stop), lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SH{r, o, fs, ps, last}, Ws.KF{}), Equal.cong(W.Wz, W.Wz, w => P.seg(0n, w, lim, eof, stop), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SH{r, o, fs, ps, last}, Ws.KF{}), qe), SSF(0n, d, Wp.win(z, I, N), n, g1, pos1, Ws.SH{r, o, fs, ps, last}, lim, eof, stop)), hG1)), (inv1, (Sg.OR1(Nat.is_lt(U32.to_nat(lim), Nat.add(U32.to_nat(pos1), 258n)), Sg.stp(d, Wp.win(z, I, N), n, stop, Ws.SH{r, o, fs, ps, last}), kb1), (ob1, ex1)))))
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
                                                  (Ws.Rr{os1, pos1, Ws.SH{r, o, fs, ps, last}, Ws.KI{}}, ((g1, (Equal.trans(W.Wz, P.seg(0n, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lim, eof, stop), P.seg(0n, lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SH{r, o, fs, ps, last}, Ws.KI{}), lim, eof, stop), lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SH{r, o, fs, ps, last}, Ws.KI{}), Equal.cong(W.Wz, W.Wz, w => P.seg(0n, w, lim, eof, stop), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SH{r, o, fs, ps, last}, Ws.KI{}), qe), SSI(0n, d, Wp.win(z, I, N), n, g1, pos1, Ws.SH{r, o, fs, ps, last}, lim, eof, stop)), hG1)), (inv1, (kb1, (ob1, ex1)))))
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
                                              Nt.lt0.no(Sigma<&2, &2, Ws.Rr, y => RQS(xb, P.seg(0n, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lim, eof, stop), z, I, N, n, d, eof, e, Tw, Q, T, F, G, lim, stop, os, y)>, S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}))), Nt.lt.le(S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(s))), S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}))), 0n, Ws.MEAS(xb, z, I, N, eof, hE, hzI, T, Ws.srd(s), Ws.smod(s), Ws.INV.P(0, xb, z, I, N, eof, T, Q, F, os, G, pos, s, hI), Ws.INV.V(0, xb, z, I, N, eof, T, Q, F, os, G, pos, s, hI), Ws.srd(Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), Ws.smod(Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), Ws.INV.P(0, xb, z, I, N, eof, T, Q, F, os1, G, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, inv1), Ws.INV.V(0, xb, z, I, N, eof, T, Q, F, os1, G, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, inv1), pr1), hf))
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
                                                  (Ws.Rr{os1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KF{}}, ((g1, (Equal.trans(W.Wz, P.seg(0n, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lim, eof, stop), P.seg(0n, lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KF{}), lim, eof, stop), lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KF{}), Equal.cong(W.Wz, W.Wz, w => P.seg(0n, w, lim, eof, stop), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KF{}), qe), SSF(0n, d, Wp.win(z, I, N), n, g1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, lim, eof, stop)), hG1)), (inv1, (Sg.OR1(Nat.is_lt(U32.to_nat(lim), Nat.add(U32.to_nat(pos1), 258n)), Sg.stp(d, Wp.win(z, I, N), n, stop, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), kb1), (ob1, ex1)))))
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
                                                  (Ws.Rr{os1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KI{}}, ((g1, (Equal.trans(W.Wz, P.seg(0n, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lim, eof, stop), P.seg(0n, lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KI{}), lim, eof, stop), lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KI{}), Equal.cong(W.Wz, W.Wz, w => P.seg(0n, w, lim, eof, stop), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KI{}), qe), SSI(0n, d, Wp.win(z, I, N), n, g1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, lim, eof, stop)), hG1)), (inv1, (kb1, (ob1, ex1)))))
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
                                              Nt.lt0.no(Sigma<&2, &2, Ws.Rr, y => RQS(xb, P.seg(0n, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lim, eof, stop), z, I, N, n, d, eof, e, Tw, Q, T, F, G, lim, stop, os, y)>, S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(Ws.SS{p, P, bs, fin, o, fs, ps, left}))), Nt.lt.le(S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(s))), S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(Ws.SS{p, P, bs, fin, o, fs, ps, left}))), 0n, Ws.MEAS(xb, z, I, N, eof, hE, hzI, T, Ws.srd(s), Ws.smod(s), Ws.INV.P(0, xb, z, I, N, eof, T, Q, F, os, G, pos, s, hI), Ws.INV.V(0, xb, z, I, N, eof, T, Q, F, os, G, pos, s, hI), Ws.srd(Ws.SS{p, P, bs, fin, o, fs, ps, left}), Ws.smod(Ws.SS{p, P, bs, fin, o, fs, ps, left}), Ws.INV.P(0, xb, z, I, N, eof, T, Q, F, os1, G, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, inv1), Ws.INV.V(0, xb, z, I, N, eof, T, Q, F, os1, G, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, inv1), pr1), hf))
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
                                                  (Ws.Rr{os1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, Ws.KF{}}, ((g1, (Equal.trans(W.Wz, P.seg(0n, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lim, eof, stop), P.seg(0n, lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, Ws.KF{}), lim, eof, stop), lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, Ws.KF{}), Equal.cong(W.Wz, W.Wz, w => P.seg(0n, w, lim, eof, stop), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, Ws.KF{}), qe), SSF(0n, d, Wp.win(z, I, N), n, g1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, lim, eof, stop)), hG1)), (inv1, (Sg.OR1(Nat.is_lt(U32.to_nat(lim), Nat.add(U32.to_nat(pos1), 258n)), Sg.stp(d, Wp.win(z, I, N), n, stop, Ws.SS{p, P, bs, fin, o, fs, ps, left}), kb1), (ob1, ex1)))))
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
                                                  (Ws.Rr{os1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, Ws.KI{}}, ((g1, (Equal.trans(W.Wz, P.seg(0n, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lim, eof, stop), P.seg(0n, lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, Ws.KI{}), lim, eof, stop), lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, Ws.KI{}), Equal.cong(W.Wz, W.Wz, w => P.seg(0n, w, lim, eof, stop), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, Ws.KI{}), qe), SSI(0n, d, Wp.win(z, I, N), n, g1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, lim, eof, stop)), hG1)), (inv1, (kb1, (ob1, ex1)))))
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
                                                  (Ws.Rr{os1, pos1, Ws.SE{r, o, ps}, Ws.KL{}}, ((g1, (Equal.trans(W.Wz, P.seg(0n, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lim, eof, stop), P.seg(0n, lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, Ws.KL{}), lim, eof, stop), lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, Ws.KL{}), Equal.cong(W.Wz, W.Wz, w => P.seg(0n, w, lim, eof, stop), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, Ws.KL{}), qe), SSE(0n, d, Wp.win(z, I, N), n, g1, pos1, r, o, ps, lim, eof, stop)), hG1)), (inv1, ({==}, (ob1, ex1)))))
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
                                                  (Ws.Rr{os1, pos1, Ws.SE{r, o, ps}, Ws.KF{}}, ((g1, (Equal.trans(W.Wz, P.seg(0n, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lim, eof, stop), P.seg(0n, lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, Ws.KF{}), lim, eof, stop), lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, Ws.KF{}), Equal.cong(W.Wz, W.Wz, w => P.seg(0n, w, lim, eof, stop), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, Ws.KF{}), qe), SSF(0n, d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, lim, eof, stop)), hG1)), (inv1, (Sg.OR1(Nat.is_lt(U32.to_nat(lim), Nat.add(U32.to_nat(pos1), 258n)), Sg.stp(d, Wp.win(z, I, N), n, stop, Ws.SE{r, o, ps}), kb1), (ob1, ex1)))))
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
                                                  (Ws.Rr{os1, pos1, Ws.SE{r, o, ps}, Ws.KI{}}, ((g1, (Equal.trans(W.Wz, P.seg(0n, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lim, eof, stop), P.seg(0n, lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, Ws.KI{}), lim, eof, stop), lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, Ws.KI{}), Equal.cong(W.Wz, W.Wz, w => P.seg(0n, w, lim, eof, stop), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, Ws.KI{}), qe), SSI(0n, d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, lim, eof, stop)), hG1)), (inv1, (kb1, (ob1, ex1)))))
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
                                                  +hB1 = sfx.hB(os1, os, Q, ex1, hB)
                                                  RQT(xb, P.seg(1n+fp, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lim, eof, stop), P.seg(1n+fp, lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SH{r, o, fs, ps, last}, Ws.KL{}), lim, eof, stop), Equal.cong(W.Wz, W.Wz, w => P.seg(1n+fp, w, lim, eof, stop), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SH{r, o, fs, ps, last}, Ws.KL{}), qe), z, I, N, n, d, eof, e, Tw, Q, T, F, G, lim, stop, os, os1, ex1,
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
                                                  (Ws.Rr{os1, pos1, Ws.SH{r, o, fs, ps, last}, Ws.KF{}}, ((g1, (Equal.trans(W.Wz, P.seg(1n+fp, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lim, eof, stop), P.seg(1n+fp, lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SH{r, o, fs, ps, last}, Ws.KF{}), lim, eof, stop), lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SH{r, o, fs, ps, last}, Ws.KF{}), Equal.cong(W.Wz, W.Wz, w => P.seg(1n+fp, w, lim, eof, stop), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SH{r, o, fs, ps, last}, Ws.KF{}), qe), SSF(1n+fp, d, Wp.win(z, I, N), n, g1, pos1, Ws.SH{r, o, fs, ps, last}, lim, eof, stop)), hG1)), (inv1, (Sg.OR1(Nat.is_lt(U32.to_nat(lim), Nat.add(U32.to_nat(pos1), 258n)), Sg.stp(d, Wp.win(z, I, N), n, stop, Ws.SH{r, o, fs, ps, last}), kb1), (ob1, ex1)))))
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
                                                  (Ws.Rr{os1, pos1, Ws.SH{r, o, fs, ps, last}, Ws.KI{}}, ((g1, (Equal.trans(W.Wz, P.seg(1n+fp, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lim, eof, stop), P.seg(1n+fp, lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SH{r, o, fs, ps, last}, Ws.KI{}), lim, eof, stop), lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SH{r, o, fs, ps, last}, Ws.KI{}), Equal.cong(W.Wz, W.Wz, w => P.seg(1n+fp, w, lim, eof, stop), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SH{r, o, fs, ps, last}, Ws.KI{}), qe), SSI(1n+fp, d, Wp.win(z, I, N), n, g1, pos1, Ws.SH{r, o, fs, ps, last}, lim, eof, stop)), hG1)), (inv1, (kb1, (ob1, ex1)))))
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
                                                  +hB1 = sfx.hB(os1, os, Q, ex1, hB)
                                                  RQT(xb, P.seg(1n+fp, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lim, eof, stop), P.seg(1n+fp, lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KL{}), lim, eof, stop), Equal.cong(W.Wz, W.Wz, w => P.seg(1n+fp, w, lim, eof, stop), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KL{}), qe), z, I, N, n, d, eof, e, Tw, Q, T, F, G, lim, stop, os, os1, ex1,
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
                                                  (Ws.Rr{os1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KF{}}, ((g1, (Equal.trans(W.Wz, P.seg(1n+fp, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lim, eof, stop), P.seg(1n+fp, lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KF{}), lim, eof, stop), lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KF{}), Equal.cong(W.Wz, W.Wz, w => P.seg(1n+fp, w, lim, eof, stop), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KF{}), qe), SSF(1n+fp, d, Wp.win(z, I, N), n, g1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, lim, eof, stop)), hG1)), (inv1, (Sg.OR1(Nat.is_lt(U32.to_nat(lim), Nat.add(U32.to_nat(pos1), 258n)), Sg.stp(d, Wp.win(z, I, N), n, stop, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), kb1), (ob1, ex1)))))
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
                                                  (Ws.Rr{os1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KI{}}, ((g1, (Equal.trans(W.Wz, P.seg(1n+fp, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lim, eof, stop), P.seg(1n+fp, lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KI{}), lim, eof, stop), lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KI{}), Equal.cong(W.Wz, W.Wz, w => P.seg(1n+fp, w, lim, eof, stop), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KI{}), qe), SSI(1n+fp, d, Wp.win(z, I, N), n, g1, pos1, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, lim, eof, stop)), hG1)), (inv1, (kb1, (ob1, ex1)))))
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
                                                  +hB1 = sfx.hB(os1, os, Q, ex1, hB)
                                                  RQT(xb, P.seg(1n+fp, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lim, eof, stop), P.seg(1n+fp, lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, Ws.KL{}), lim, eof, stop), Equal.cong(W.Wz, W.Wz, w => P.seg(1n+fp, w, lim, eof, stop), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, Ws.KL{}), qe), z, I, N, n, d, eof, e, Tw, Q, T, F, G, lim, stop, os, os1, ex1,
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
                                                  (Ws.Rr{os1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, Ws.KF{}}, ((g1, (Equal.trans(W.Wz, P.seg(1n+fp, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lim, eof, stop), P.seg(1n+fp, lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, Ws.KF{}), lim, eof, stop), lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, Ws.KF{}), Equal.cong(W.Wz, W.Wz, w => P.seg(1n+fp, w, lim, eof, stop), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, Ws.KF{}), qe), SSF(1n+fp, d, Wp.win(z, I, N), n, g1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, lim, eof, stop)), hG1)), (inv1, (Sg.OR1(Nat.is_lt(U32.to_nat(lim), Nat.add(U32.to_nat(pos1), 258n)), Sg.stp(d, Wp.win(z, I, N), n, stop, Ws.SS{p, P, bs, fin, o, fs, ps, left}), kb1), (ob1, ex1)))))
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
                                                  (Ws.Rr{os1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, Ws.KI{}}, ((g1, (Equal.trans(W.Wz, P.seg(1n+fp, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lim, eof, stop), P.seg(1n+fp, lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, Ws.KI{}), lim, eof, stop), lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, Ws.KI{}), Equal.cong(W.Wz, W.Wz, w => P.seg(1n+fp, w, lim, eof, stop), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, Ws.KI{}), qe), SSI(1n+fp, d, Wp.win(z, I, N), n, g1, pos1, Ws.SS{p, P, bs, fin, o, fs, ps, left}, lim, eof, stop)), hG1)), (inv1, (kb1, (ob1, ex1)))))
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
                                                  (Ws.Rr{os1, pos1, Ws.SE{r, o, ps}, Ws.KL{}}, ((g1, (Equal.trans(W.Wz, P.seg(1n+fp, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lim, eof, stop), P.seg(1n+fp, lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, Ws.KL{}), lim, eof, stop), lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, Ws.KL{}), Equal.cong(W.Wz, W.Wz, w => P.seg(1n+fp, w, lim, eof, stop), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, Ws.KL{}), qe), SSE(1n+fp, d, Wp.win(z, I, N), n, g1, pos1, r, o, ps, lim, eof, stop)), hG1)), (inv1, ({==}, (ob1, ex1)))))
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
                                                  (Ws.Rr{os1, pos1, Ws.SE{r, o, ps}, Ws.KF{}}, ((g1, (Equal.trans(W.Wz, P.seg(1n+fp, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lim, eof, stop), P.seg(1n+fp, lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, Ws.KF{}), lim, eof, stop), lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, Ws.KF{}), Equal.cong(W.Wz, W.Wz, w => P.seg(1n+fp, w, lim, eof, stop), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, Ws.KF{}), qe), SSF(1n+fp, d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, lim, eof, stop)), hG1)), (inv1, (Sg.OR1(Nat.is_lt(U32.to_nat(lim), Nat.add(U32.to_nat(pos1), 258n)), Sg.stp(d, Wp.win(z, I, N), n, stop, Ws.SE{r, o, ps}), kb1), (ob1, ex1)))))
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
                                                  (Ws.Rr{os1, pos1, Ws.SE{r, o, ps}, Ws.KI{}}, ((g1, (Equal.trans(W.Wz, P.seg(1n+fp, Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lim, eof, stop), P.seg(1n+fp, lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, Ws.KI{}), lim, eof, stop), lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, Ws.KI{}), Equal.cong(W.Wz, W.Wz, w => P.seg(1n+fp, w, lim, eof, stop), Lt.lslice(0, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Ga), pos, Ws.slast(s), lim, eof), lwz(d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, Ws.KI{}), qe), SSI(1n+fp, d, Wp.win(z, I, N), n, g1, pos1, Ws.SE{r, o, ps}, lim, eof, stop)), hG1)), (inv1, (kb1, (ob1, ex1)))))

# Exported: lemma A's run. From a snapshot with the invariant, seg with
# more fuel than the window view's bits stops (at the end, at a boundary
# at or past stop, the window full, or the input short) with the invariant
def SEG(fuel: Nat, +xb: Nat, +hxb: {Nat.is_lt(16n, xb) == False{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +T: List<&2, Bool>, +F: List<&2, U32>, +G: List<&2, U32>, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hEd: {Nat.is_lt(Wr.ew(xb, eof, N), Lk.Bd(d)) == True{} : Bool}, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Nat.double(Arr.AR.P2(e))) == True{} : Bool}, +hQ: {S.p2(15n) == Q : Nat}, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool}, +Tw: Arr.D.BT, +hTw: {Ll.ids(Tw, 256n) == True{} : Bool}, +dF1: Nat, +FL: Arr.D.BT, +lf: List<&2, Nat>, +ef: {St.fixlit() == lf : List<&2, Nat>}, +dF2: Nat, +FD: Arr.D.BT, +ld: List<&2, Nat>, +ed: {St.fixdst() == ld : List<&2, Nat>}, +hh: {D.fixed_rich() == D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})} : D.Hs}, +hF1: {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}, +hF2: {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool}, +hN64: {Nat.is_lt(Nat.add(N, 64n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +stop: U32, +os: List<&2, U32>, +pos: U32, +Ga: Arr.D.BT, +hGa: {Bool.and(Arr.AR.perf(e, Ga), R.rep(Tw, e, Ga, os)) == True{} : Bool}, +hB: {Nat.is_lt(Pk.lenn(os), Q) == False{} : Bool}, +s: Ws.Sp, +hI: Ws.INV(0, xb, z, I, N, eof, T, Q, F, G, os, pos, s), +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +hf: {Nat.is_lt(S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(s))), fuel) == True{} : Bool}) -> Sigma<&2, &2, Ws.Rr, y => RQS(xb, P.seg(fuel, lwz(d, Wp.win(z, I, N), n, Ga, pos, s, Ws.KL{}), lim, eof, stop), z, I, N, n, d, eof, e, Tw, Q, T, F, G, lim, stop, os, y)>:
  match fuel:
    case 0n:
      Nt.lt0.no(Sigma<&2, &2, Ws.Rr, y => RQS(xb, P.seg(0n, lwz(d, Wp.win(z, I, N), n, Ga, pos, s, Ws.KL{}), lim, eof, stop), z, I, N, n, d, eof, e, Tw, Q, T, F, G, lim, stop, os, y)>, S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(s))), hf)
    case 1n+(+fp):
      match s:
        case Ws.SE{+r, +o, +ps}:
          (Ws.Rr{os, pos, Ws.SE{r, o, ps}, Ws.KL{}}, ((Ga, ({==}, hGa)), (hI, ({==}, (hO, ([], {==}))))))
        case Ws.SH{+r, +o, +fs, +ps, +last}:
          HS(Bool.and(Bool.not(last), U32.is_le(stop, ((Hb.rpos(r) << 3n) - Hb.rcnt(r) : U32))), xb, hxb, z, I, N, n, d, eof, e, lim, Q, T, F, G, hd, h2, hn, hzI, hE, hEd, he, h2e, hlim, hQ, hT, Tw, hTw, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, hN64, stop, os, pos, Ga, hGa, hB, r, o, fs, ps, last, {==}, hI, hO, fp, R(fp, xb, hxb, z, I, N, n, d, eof, e, lim, Q, T, F, G, hd, h2, hn, hzI, hE, hEd, he, h2e, hlim, hQ, hT, Tw, hTw, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, hN64, stop, os, pos, Ga, hGa, hB, Ws.SH{r, o, fs, ps, last}, hI, hO, hf, Lt.STEP(0, xb, hxb, z, I, N, n, d, eof, e, lim, Q, T, F, G, hd, h2, hn, hzI, hE, hEd, he, h2e, hlim, hQ, hT, Tw, hTw, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, hN64, os, pos, Ga, hGa, hB, Ws.SH{r, o, fs, ps, last}, hI, hO)))
        case Ws.SU{+r, +l1, +l2, +ts, +fin, +o, +fs, +ps, +dl1, +Lt1, +nU1, +dl2, +Lt2, +nU2}:
          R(fp, xb, hxb, z, I, N, n, d, eof, e, lim, Q, T, F, G, hd, h2, hn, hzI, hE, hEd, he, h2e, hlim, hQ, hT, Tw, hTw, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, hN64, stop, os, pos, Ga, hGa, hB, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, hI, hO, hf, Lt.STEP(0, xb, hxb, z, I, N, n, d, eof, e, lim, Q, T, F, G, hd, h2, hn, hzI, hE, hEd, he, h2e, hlim, hQ, hT, Tw, hTw, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, hN64, os, pos, Ga, hGa, hB, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, hI, hO))
        case Ws.SS{+p, +P, +bs, +fin, +o, +fs, +ps, +left}:
          R(fp, xb, hxb, z, I, N, n, d, eof, e, lim, Q, T, F, G, hd, h2, hn, hzI, hE, hEd, he, h2e, hlim, hQ, hT, Tw, hTw, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, hN64, stop, os, pos, Ga, hGa, hB, Ws.SS{p, P, bs, fin, o, fs, ps, left}, hI, hO, hf, Lt.STEP(0, xb, hxb, z, I, N, n, d, eof, e, lim, Q, T, F, G, hd, h2, hn, hzI, hE, hEd, he, h2e, hlim, hQ, hT, Tw, hTw, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, hN64, os, pos, Ga, hGa, hB, Ws.SS{p, P, bs, fin, o, fs, ps, left}, hI, hO))
