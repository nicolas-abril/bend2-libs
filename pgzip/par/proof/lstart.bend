# A segment on lanes from a restart key (seg.bend's start_at, then the lanes'
# seg): pgzip/proof/rest.bend's SEGS with a lane array Ga standing for the
# window's bytes through a table Tw (lrep.bend). A region's first chunk is
# this with the marker lanes for the 32 KiB before its key, whatever they
# are. Written by gen_lstart.py.
import Base
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/stream.bend as St
import ../../../deflate/proof/hblock.bend as Hb
import ../../../deflate/proof/wput.bend as Wp
import ../../../deflate/proof/wrun.bend as Wr
import ../../../deflate/proof/wstep.bend as Ws
import ../../../deflate/proof/wvb.bend as Wv
import ../../../deflate/proof/wtop.bend as Wt
import ../../../deflate/wdrive.bend as Wd
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../byte-words/words.bend as Words
import ../../seg.bend as SG
import ../../proof/aseg.bend as As
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/nat.bend as Nt
import ../../proof/rest.bend as Rs
import ../seg.bend as P
import ./lrep.bend as R
import ./lloop.bend as Ll
import ./lseg.bend as Lg

# start_at's state is the restart snapshot's
def STAL(+z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hNd: {Nat.is_lt(N, Lk.Bd(d)) == True{} : Bool}, +Ga: Arr.D.BT, +pos: U32, +b: U32, +hBN: {Nat.is_lt(U32.to_nat(b), N) == True{} : Bool}, +j: U32, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>) ->
    {SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Arr.AR.toArr(Ga), pos) == Lg.lwz(d, Wp.win(z, I, N), n, Ga, pos, Ws.SH{As.r0(b, U32.to_nat(b), j, U32.to_nat((8 - j : U32)), Pk.Sp(Wp.win(z, I, N), U32.to_nat(b))), o, fs, ps, False{}}, Ws.KL{}) : W.Wz}:
  +wn = Wp.win(z, I, N)
  +hBd = As.LTT(U32.to_nat(b), N, Lk.Bd(d), hBN, hNd)
  +hL = Nt.lelt(Pk.lenn(wn), N, Lk.Bd(d), Equal.trans(Bool, Nat.is_lt(Pk.lenn(wn), 1n+N), Nat.is_lt(Pk.lenn(List.take(&2, U32, List.drop(&2, U32, z, I), N)), 1n+N), True{}, Equal.cong(Nat, Bool, y => Nat.is_lt(y, 1n+N), Pk.lenn(wn), Pk.lenn(List.take(&2, U32, List.drop(&2, U32, z, I), N)), Lk.ro.len0(List.take(&2, U32, List.drop(&2, U32, z, I), N))), Wt.TKL(List.drop(&2, U32, z, I), N)), hNd)
  +eb = Equal.trans(Array<U32> & U32, Words.byte_at(Arr.AR.toArr(Pk.packr(d, wn)), b), (Arr.AR.toArr(Pk.packr(d, wn)), Pk.M.byte(d, Pk.packr(d, wn), U32.to_nat(b))), (Arr.AR.toArr(Pk.packr(d, wn)), Pk.Sp(wn, U32.to_nat(b))), Lk.bt(d, hd, Pk.packr(d, wn), Pk.packr.perf(d, wn), b, U32.to_nat(b), {==}, hBd),
    Equal.cong(U32, Array<U32> & U32, y => (Arr.AR.toArr(Pk.packr(d, wn)), y), Pk.M.byte(d, Pk.packr(d, wn), U32.to_nat(b)), Pk.Sp(wn, U32.to_nat(b)), Pk.Read(d, wn, U32.to_nat(b), Pk.q4.lt(U32.to_nat(b), Arr.AR.P2(d), hBd), hL)))
  Equal.cong(Array<U32> & U32, W.Wz, r => SG.st_go(r, b, j, n, Arr.AR.toArr(Ga), pos), Words.byte_at(Arr.AR.toArr(Pk.packr(d, wn)), b), (Arr.AR.toArr(Pk.packr(d, wn)), Pk.Sp(wn, U32.to_nat(b))), eb)

# Exported
def SEGS(+xb: Nat, +hxb: {Nat.is_lt(16n, xb) == False{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hEd: {Nat.is_lt(Wr.ew(xb, eof, N), Lk.Bd(d)) == True{} : Bool}, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Nat.double(Arr.AR.P2(e))) == True{} : Bool}, +hQ: {S.p2(15n) == Q : Nat}, +dF1: Nat, +FL: Arr.D.BT, +lf: List<&2, Nat>, +ef: {St.fixlit() == lf : List<&2, Nat>}, +dF2: Nat, +FD: Arr.D.BT, +ld: List<&2, Nat>, +ed: {St.fixdst() == ld : List<&2, Nat>}, +hh: {D.fixed_rich() == D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})} : D.Hs}, +hF1: {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}, +hF2: {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool}, +hN64: {Nat.is_lt(Nat.add(N, 64n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +stop: U32, +Tw: Arr.D.BT, +hTw: {Ll.ids(Tw, 256n) == True{} : Bool}, +T: List<&2, Bool>, +F: List<&2, U32>, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +Ga: Arr.D.BT, +hGa: {Bool.and(Arr.AR.perf(e, Ga), R.rep(Tw, e, Ga, os)) == True{} : Bool}, +hB: {Nat.is_lt(Pk.lenn(os), Q) == False{} : Bool}, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +b: U32, +j: U32, +hbn: {Nat.is_lt(U32.to_nat(b), N) == True{} : Bool}, +inv: Ws.INV(0, xb, z, I, N, eof, T, Q, F, G, os, pos, Ws.SH{As.r0(b, U32.to_nat(b), j, U32.to_nat((8 - j : U32)), Pk.Sp(Wp.win(z, I, N), U32.to_nat(b))), o, fs, ps, False{}}))
    -> Sigma<&2, &2, Ws.Rr, y => Lg.RQS(xb, P.seg(Wd.wfuel(n, lim), SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Arr.AR.toArr(Ga), pos), lim, eof, stop), z, I, N, n, d, eof, e, Tw, Q, T, F, G, lim, stop, os, y)>:
  +s0 : Ws.Sp = Ws.SH{As.r0(b, U32.to_nat(b), j, U32.to_nat((8 - j : U32)), Pk.Sp(Wp.win(z, I, N), U32.to_nat(b))), o, fs, ps, False{}}
  +hNd = Rs.ENB(xb, hxb, eof, N, Lk.Bd(d), hEd)
  +hf = Wv.VB(xb, hxb, z, I, N, eof, n, hn, lim, Ws.srd(s0), Ws.INV.R(0, xb, z, I, N, eof, T, Q, F, os, G, pos, s0, inv))
  +rn = Lg.SEG(Wd.wfuel(n, lim), xb, hxb, z, I, N, n, d, eof, e, lim, Q, T, F, G, hd, h2, hn, hzI, hE, hEd, he, h2e, hlim, hQ, hT, Tw, hTw, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, hN64, stop, os, pos, Ga, hGa, hB, s0, inv, hO, hf)
  +sta = STAL(z, I, N, n, d, hd, hNd, Ga, pos, b, hbn, j, o, fs, ps)
  Lg.RQT(xb, P.seg(Wd.wfuel(n, lim), SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Arr.AR.toArr(Ga), pos), lim, eof, stop), P.seg(Wd.wfuel(n, lim), Lg.lwz(d, Wp.win(z, I, N), n, Ga, pos, s0, Ws.KL{}), lim, eof, stop),
    Equal.cong(W.Wz, W.Wz, w => P.seg(Wd.wfuel(n, lim), w, lim, eof, stop), SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Arr.AR.toArr(Ga), pos), Lg.lwz(d, Wp.win(z, I, N), n, Ga, pos, s0, Ws.KL{}), sta),
    z, I, N, n, d, eof, e, Tw, Q, T, F, G, lim, stop, os, os, ([], {==}), rn)
