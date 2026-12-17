# Lemma A' (PAR-PLAN.md 3): a segment paused at its view's end goes on,
# on any larger view of the same input, as lemma A's segment does. Written
# by gen_aview.py from proof/seg.bend's SEG parameters.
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
import ../../deflate/proof/enhist.bend as Eh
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
import ./seg.bend as Sg
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

# the paused snapshot set on the new view is the live one, moved by sw
def RSE(+d0: Nat, +R0: List<&2, U32>, +n0: U32, +d: Nat, +R: List<&2, U32>, +n: U32, +e: Nat, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +sw: U32, +Sx: Nat)
    -> {SG.reseat(Ws.wz(d0, R0, n0, e, os, pos, s, Ws.KI{}), Arr.AR.toArr(Pk.packr(d, R)), sw, n) == Ws.wz(d, R, n, e, os, pos, Wf.ssh(s, sw, Sx), Ws.KL{}) : W.Wz}:
  match s:
    case Ws.SH{+r, +o, +fs, +ps, +last}:
      {==}
    case Ws.SU{+r, +l1, +l2, +ts, +fin, +o, +fs, +ps, +dl1, +Lt1, +nU1, +dl2, +Lt2, +nU2}:
      {==}
    case Ws.SS{+p, +P, +bs, +fin, +o, +fs, +ps, +left}:
      {==}
    case Ws.SE{+r, +o, +ps}:
      {==}

# Exported: lemma A'. A pause (KI) of a segment over the view z[I0, I0 + N0)
# (n0 bytes, not the input's end), with the invariant lemma A gives it; a
# view z[I, I + N) whose byte 0 is the old one's byte sw (hs, eV) and that
# still holds the reader (hP). The segment set on the new view (reseat) and
# run keeps the invariant for the same blocks (T, F, G as before: so the
# output and where it ends are those of a decode with the larger view from
# the start), and stops as lemma A's does, at the same kinds of place.
def AVIEW(+mfl: U32, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +T: List<&2, Bool>, +F: List<&2, U32>, +G: List<&2, U32>, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hEd: {Nat.is_lt(Wr.ew(16n, eof, N), Lk.Bd(d)) == True{} : Bool}, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +hQ: {S.p2(15n) == Q : Nat}, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool}, +dF1: Nat, +FL: Arr.D.BT, +lf: List<&2, Nat>, +ef: {St.fixlit() == lf : List<&2, Nat>}, +dF2: Nat, +FD: Arr.D.BT, +ld: List<&2, Nat>, +ed: {St.fixdst() == ld : List<&2, Nat>}, +hh: {D.fixed_rich() == D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})} : D.Hs}, +hF1: {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}, +hF2: {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool}, +hN64: {Nat.is_lt(Nat.add(N, 64n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +stop: U32,
    +d0: Nat, +I0: Nat, +N0: Nat, +n0: U32, +sw: U32, +Sx: Nat, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp,
    +hI: Ws.INV(mfl, 16n, z, I0, N0, False{}, T, Q, F, G, os, pos, s), +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool},
    +hs: {U32.to_nat((Hb.rpos(Ws.srd(s)) - sw : U32)) == Nat.sub(Hb.rP(Ws.srd(s)), Sx) : Nat}, +hP: {Nat.is_lt(N, Nat.sub(Hb.rP(Ws.srd(s)), Sx)) == False{} : Bool}, +eV: {Nat.add(I, Nat.sub(Hb.rP(Ws.srd(s)), Sx)) == Nat.add(I0, Hb.rP(Ws.srd(s))) : Nat})
    -> Sigma<&2, &2, Ws.Rr, y => Sg.RQS(mfl, 16n, SG.seg(Wd.wfuel(n, lim), SG.reseat(Ws.wz(d0, Wp.win(z, I0, N0), n0, e, os, pos, s, Ws.KI{}), Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), sw, n), lim, eof, stop, mfl), z, I, N, n, d, eof, e, Q, T, F, G, lim, stop, os, y)>:
  +inv = Wf.INV.F(mfl, z, I0, N0, I, N, eof, T, Q, F, G, os, pos, sw, Sx, s, hI, hs, hP, eV)
  +s1 = Wf.ssh(s, sw, Sx)
  +hf = Wv.VB(16n, {==}, z, I, N, eof, n, hn, lim, Ws.srd(s1), Ws.INV.R(mfl, 16n, z, I, N, eof, T, Q, F, os, G, pos, s1, inv))
  Sg.RQT(mfl, 16n, SG.seg(Wd.wfuel(n, lim), SG.reseat(Ws.wz(d0, Wp.win(z, I0, N0), n0, e, os, pos, s, Ws.KI{}), Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), sw, n), lim, eof, stop, mfl), SG.seg(Wd.wfuel(n, lim), Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, Wf.ssh(s, sw, Sx), Ws.KL{}), lim, eof, stop, mfl),
    Equal.cong(W.Wz, W.Wz, w => SG.seg(Wd.wfuel(n, lim), w, lim, eof, stop, mfl), SG.reseat(Ws.wz(d0, Wp.win(z, I0, N0), n0, e, os, pos, s, Ws.KI{}), Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), sw, n), Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, Wf.ssh(s, sw, Sx), Ws.KL{}), RSE(d0, Wp.win(z, I0, N0), n0, d, Wp.win(z, I, N), n, e, os, pos, s, sw, Sx)),
    z, I, N, n, d, eof, e, Q, T, F, G, lim, stop, os, os, ([], {==}), Sg.SEG(mfl, Wd.wfuel(n, lim), 16n, {==}, z, I, N, n, d, eof, e, lim, Q, T, F, G, hd, h2, hn, hzI, hE, hEd, he, h2e, hlim, hQ, hT, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, hN64, stop, os, pos, s1, inv, hO, hf))
