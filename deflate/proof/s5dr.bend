# Soundness S5, the drive (PROOF-PLAN xsd 28): SLICE, one slice from any
# live state of the drive (s5j's JW), dispatched to the header (s5sh,
# s5hd), codes (s5hu) and stored (s5sd) steps; then s5j's run and drive
# over it: DRV, the drive said done from a live state gives RT there.
import Base
import ./spec.bend as S
import ./hblock.bend as Hb
import ./topa.bend as Ta
import ./hb1.bend as Hb1
import ./wstep.bend as Ws
import ./wdrv.bend as Wdr
import ./wfill.bend as Wf
import ./wdv.bend as Wdv
import ./weof.bend as We
import ./wput.bend as Wp
import ./wrun.bend as Wr
import ./wout.bend as Wo
import ./wget.bend as Wg
import ./s5rest.bend as S5r
import ./s5bk.bend as Bk
import ./stream.bend as St
import ./whuf.bend as Wh
import ./s5j.bend as J
import ./s5sh.bend as Sh
import ./s5hd.bend as Hdr
import ./wview.bend as Wv
import ./s5sd.bend as Sd
import ./s5hu.bend as Hu
import ./wmodel.bend as Wm
import ./wend.bend as Wen
import ./wu64.bend as Wu
import ./s5fin.bend as S5f
import ./s5end.bend as S5e
import ./s5h.bend as S5h
import ./cs2.bend as C2
import ./fviewc.bend as Fc
import ./fwalk.bend as Fwk
import ./floopc.bend as Flc
import ./floop.bend as Flp
import ./ffz.bend as Fz
import ./ffl.bend as Ffl
import ./sf4.bend as F4
import ./sf5.bend as F5
import ./sf5c.bend as Sf5c
import ./wbud.bend as Wb
import ./wcodes.bend as Wc
import ./wratio.bend as Wra
import ../fast.bend as F
import ./s5tr.bend as Tr
import ./sv6.bend as V6
import ./sh1.bend as Sh1
import ./sh3.bend as Sh3
import ./sh4.bend as Sh4
import ./fhd.bend as Fh
import ./wdyn.bend as Wdy
import ./wslice.bend as Wsl
import ./fcall.bend as Fcl
import ./decoder.bend as Dc
import ./dsz.bend as Z
import ./header.bend as Hh
import ./hdyn.bend as Hd
import ./rbits.bend as RB
import ./reader.bend as Rd
import ./stored.bend as So
import ./fview.bend as Fv
import ../wdrive.bend as Wd
import ../window.bend as W
import ../deflate.bend as D
import ../../u64/u64.bend as U64
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk


# The slice
# ---------

# a header slice past the final block (SLHE); else by its budget: a whole
# header in the view (s5hd's SLHB) or short (s5sh's SLHS)
def SLH.b(c: Bool, +q: Nat, +p: Nat, +z: List<&2, U32>, +k: Nat, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +hzk: {Nat.is_lt(Nat.add(Pk.lenn(z), k), U64.up(64n, 1n)) == True{} : Bool}, +Q: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +cin: U32, +lim: U32, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +w: Bool, +hQ: {S.p2(15n) == Q : Nat}, +hd29: {Nat.is_lt(d, 29n) == True{} : Bool}, +ek: {Arr.AR.P2(17n) == k : Nat}, +dF1: Nat, +FL: Arr.D.BT, +lf: List<&2, Nat>, +ef: {St.fixlit() == lf : List<&2, Nat>}, +dF2: Nat, +FD: Arr.D.BT, +ld: List<&2, Nat>, +ed: {St.fixdst() == ld : List<&2, Nat>}, +hh: {D.fixed_rich() == D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})} : D.Hs}, +hF1: {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}, +hF2: {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool}, +e18: {e == 18n : Nat}, +I: Nat, +N: Nat, +n: U32, +inb: U64.U64, +eof: Bool, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Wd.Wv>, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +L: Nat, j: J.JW<z, k, d, cin, lim, w, Q, I, N, n, inb, eof, os, pos, Ws.SH{r, o, fs, ps, False{}}, Ws.KL{}>, +hL: {Nat.is_lt(Pk.lenn(os), 1n+L) == True{} : Bool}, +hv: {J.dd(Wd.drive(p, Wd.dw_after(W.run(q, W.slice(True{}, Ws.sph(Ws.SH{r, o, fs, ps, False{}}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SH{r, o, fs, ps, False{}})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SH{r, o, fs, ps, False{}}), lim, eof, 0), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool}, rec: @I2: Nat -> @N2: Nat -> @n2: U32 -> @inb2: U64.U64 -> @eof2: Bool -> @ss2: List<&2, U32> -> @base2: U64.U64 -> @acc2: List<&2, Wd.Wv> -> @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I2, N2, n2, inb2, eof2, os2, pos2, s2, Ws.KL{}> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.DQ{Ws.wz(d, Wp.win(z, I2, N2), n2, e, os2, pos2, s2, Ws.KL{}), inb2, eof2, ss2, base2, acc2}, z, zn, cin, lim)) == True{} : Bool} -> J.RTS(z, k, zn, Q, I2, L2, s2), ih: @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @kk2: Ws.Sk -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I, N, n, inb, eof, os2, pos2, s2, kk2> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.dw_after(W.run(q, Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, kk2), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool} -> (@I2: Nat -> @N2: Nat -> @n2: U32 -> @inb2: U64.U64 -> @eof2: Bool -> @ss2: List<&2, U32> -> @base2: U64.U64 -> @acc2: List<&2, Wd.Wv> -> @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I2, N2, n2, inb2, eof2, os2, pos2, s2, Ws.KL{}> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.DQ{Ws.wz(d, Wp.win(z, I2, N2), n2, e, os2, pos2, s2, Ws.KL{}), inb2, eof2, ss2, base2, acc2}, z, zn, cin, lim)) == True{} : Bool} -> J.RTS(z, k, zn, Q, I2, L2, s2)) -> J.RTS(z, k, zn, Q, I, L2, s2), +eb: {U32.is_le(D.pick(eof, 1, 1024), Wh.bud(eof, Hb.rpos(r), n)) == c : Bool}) -> J.RTS(z, k, zn, Q, I, L, Ws.SH{r, o, fs, ps, False{}}):
  match c:
    case True{}:
      Hdr.SLHB(q, p, z, k, zn, hzn, hzk, Q, d, hd, h2, e, he, h2e, cin, lim, hlim, w, hQ, hd29, ek, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, I, N, n, inb, eof, ss, base, acc, os, pos, r, o, fs, ps, L, j, hL, hv, rec, ih, eb)
    case False{}:
      Sh.SLHS(q, p, z, k, zn, hzn, hzk, Q, d, hd, h2, e, he, h2e, cin, lim, hlim, w, I, N, n, inb, eof, ss, base, acc, os, pos, r, o, fs, ps, L, j, hL, hv, rec, ih, eb)

def SLH.l(last: Bool, +q: Nat, +p: Nat, +z: List<&2, U32>, +k: Nat, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +hzk: {Nat.is_lt(Nat.add(Pk.lenn(z), k), U64.up(64n, 1n)) == True{} : Bool}, +Q: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +cin: U32, +lim: U32, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +w: Bool, +hQ: {S.p2(15n) == Q : Nat}, +hd29: {Nat.is_lt(d, 29n) == True{} : Bool}, +ek: {Arr.AR.P2(17n) == k : Nat}, +dF1: Nat, +FL: Arr.D.BT, +lf: List<&2, Nat>, +ef: {St.fixlit() == lf : List<&2, Nat>}, +dF2: Nat, +FD: Arr.D.BT, +ld: List<&2, Nat>, +ed: {St.fixdst() == ld : List<&2, Nat>}, +hh: {D.fixed_rich() == D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})} : D.Hs}, +hF1: {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}, +hF2: {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool}, +e18: {e == 18n : Nat}, +I: Nat, +N: Nat, +n: U32, +inb: U64.U64, +eof: Bool, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Wd.Wv>, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +L: Nat, j: J.JW<z, k, d, cin, lim, w, Q, I, N, n, inb, eof, os, pos, Ws.SH{r, o, fs, ps, last}, Ws.KL{}>, +hL: {Nat.is_lt(Pk.lenn(os), 1n+L) == True{} : Bool}, +hv: {J.dd(Wd.drive(p, Wd.dw_after(W.run(q, W.slice(True{}, Ws.sph(Ws.SH{r, o, fs, ps, last}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SH{r, o, fs, ps, last})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SH{r, o, fs, ps, last}), lim, eof, 0), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool}, rec: @I2: Nat -> @N2: Nat -> @n2: U32 -> @inb2: U64.U64 -> @eof2: Bool -> @ss2: List<&2, U32> -> @base2: U64.U64 -> @acc2: List<&2, Wd.Wv> -> @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I2, N2, n2, inb2, eof2, os2, pos2, s2, Ws.KL{}> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.DQ{Ws.wz(d, Wp.win(z, I2, N2), n2, e, os2, pos2, s2, Ws.KL{}), inb2, eof2, ss2, base2, acc2}, z, zn, cin, lim)) == True{} : Bool} -> J.RTS(z, k, zn, Q, I2, L2, s2), ih: @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @kk2: Ws.Sk -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I, N, n, inb, eof, os2, pos2, s2, kk2> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.dw_after(W.run(q, Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, kk2), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool} -> (@I2: Nat -> @N2: Nat -> @n2: U32 -> @inb2: U64.U64 -> @eof2: Bool -> @ss2: List<&2, U32> -> @base2: U64.U64 -> @acc2: List<&2, Wd.Wv> -> @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I2, N2, n2, inb2, eof2, os2, pos2, s2, Ws.KL{}> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.DQ{Ws.wz(d, Wp.win(z, I2, N2), n2, e, os2, pos2, s2, Ws.KL{}), inb2, eof2, ss2, base2, acc2}, z, zn, cin, lim)) == True{} : Bool} -> J.RTS(z, k, zn, Q, I2, L2, s2)) -> J.RTS(z, k, zn, Q, I, L2, s2)) -> J.RTS(z, k, zn, Q, I, L, Ws.SH{r, o, fs, ps, last}):
  match last:
    case True{}:
      Sh.SLHE(q, p, z, k, zn, hzn, hzk, Q, d, hd, h2, e, he, h2e, cin, lim, hlim, w, I, N, n, inb, eof, ss, base, acc, os, pos, r, o, fs, ps, L, j, hL, hv, rec, ih)
    case False{}:
      SLH.b(U32.is_le(D.pick(eof, 1, 1024), Wh.bud(eof, Hb.rpos(r), n)), q, p, z, k, zn, hzn, hzk, Q, d, hd, h2, e, he, h2e, cin, lim, hlim, w, hQ, hd29, ek, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, e18, I, N, n, inb, eof, ss, base, acc, os, pos, r, o, fs, ps, L, j, hL, hv, rec, ih, {==})

# Exported: one slice from a live state (not past the stream's end): the
# header (SLH), the codes (s5hu's SLU) or a stored block's bytes (s5sd's
# SLS); the end state is not live
def SLICE(+q: Nat, +p: Nat, +z: List<&2, U32>, +k: Nat, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +hzk: {Nat.is_lt(Nat.add(Pk.lenn(z), k), U64.up(64n, 1n)) == True{} : Bool}, +Q: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +cin: U32, +lim: U32, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +w: Bool, +hQ: {S.p2(15n) == Q : Nat}, +hd29: {Nat.is_lt(d, 29n) == True{} : Bool}, +ek: {Arr.AR.P2(17n) == k : Nat}, +dF1: Nat, +FL: Arr.D.BT, +lf: List<&2, Nat>, +ef: {St.fixlit() == lf : List<&2, Nat>}, +dF2: Nat, +FD: Arr.D.BT, +ld: List<&2, Nat>, +ed: {St.fixdst() == ld : List<&2, Nat>}, +hh: {D.fixed_rich() == D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})} : D.Hs}, +hF1: {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}, +hF2: {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool}, +e18: {e == 18n : Nat}, +I: Nat, +N: Nat, +n: U32, +inb: U64.U64, +eof: Bool, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Wd.Wv>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +L: Nat, j: J.JW<z, k, d, cin, lim, w, Q, I, N, n, inb, eof, os, pos, s, Ws.KL{}>, +hL: {Nat.is_lt(Pk.lenn(os), 1n+L) == True{} : Bool}, +hsd: {Ws.sdone(s) == False{} : Bool}, +hv: {J.dd(Wd.drive(p, Wd.dw_after(W.run(q, W.slice(True{}, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(s), lim, eof, 0), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool}, rec: @I2: Nat -> @N2: Nat -> @n2: U32 -> @inb2: U64.U64 -> @eof2: Bool -> @ss2: List<&2, U32> -> @base2: U64.U64 -> @acc2: List<&2, Wd.Wv> -> @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I2, N2, n2, inb2, eof2, os2, pos2, s2, Ws.KL{}> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.DQ{Ws.wz(d, Wp.win(z, I2, N2), n2, e, os2, pos2, s2, Ws.KL{}), inb2, eof2, ss2, base2, acc2}, z, zn, cin, lim)) == True{} : Bool} -> J.RTS(z, k, zn, Q, I2, L2, s2), ih: @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @kk2: Ws.Sk -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I, N, n, inb, eof, os2, pos2, s2, kk2> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.dw_after(W.run(q, Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, kk2), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool} -> (@I2: Nat -> @N2: Nat -> @n2: U32 -> @inb2: U64.U64 -> @eof2: Bool -> @ss2: List<&2, U32> -> @base2: U64.U64 -> @acc2: List<&2, Wd.Wv> -> @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I2, N2, n2, inb2, eof2, os2, pos2, s2, Ws.KL{}> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.DQ{Ws.wz(d, Wp.win(z, I2, N2), n2, e, os2, pos2, s2, Ws.KL{}), inb2, eof2, ss2, base2, acc2}, z, zn, cin, lim)) == True{} : Bool} -> J.RTS(z, k, zn, Q, I2, L2, s2)) -> J.RTS(z, k, zn, Q, I, L2, s2)) -> J.RTS(z, k, zn, Q, I, L, s):
  match s:
    case Ws.SH{+r, +o, +fs, +ps, +last}:
      SLH.l(last, q, p, z, k, zn, hzn, hzk, Q, d, hd, h2, e, he, h2e, cin, lim, hlim, w, hQ, hd29, ek, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, e18, I, N, n, inb, eof, ss, base, acc, os, pos, r, o, fs, ps, L, j, hL, hv, rec, ih)
    case Ws.SU{+r, +l1, +l2, +us0, +fin, +o, +fs, +ps, +dl1, +Lt1, +nU1, +dl2, +Lt2, +nU2}:
      Hu.SLU(q, p, z, k, zn, hzn, hzk, Q, d, hd, h2, e, he, h2e, cin, lim, hlim, w, hQ, hd29, ek, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, e18, I, N, n, inb, eof, ss, base, acc, os, pos, r, l1, l2, us0, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2, L, j, hL, hv, rec, ih)
    case Ws.SS{+p0, +P0, +bs, +fin, +o, +fs, +ps, +left}:
      Sd.SLS(q, p, z, k, zn, hzn, hzk, Q, d, hd, h2, e, he, h2e, cin, lim, hlim, w, hQ, hd29, ek, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, I, N, n, inb, eof, ss, base, acc, os, pos, p0, P0, bs, fin, o, fs, ps, left, L, j, hL, hv, rec, ih)
    case Ws.SE{+r, +o, +ps}:
      Arr.C1.Bool.clash.tf(J.RTS(z, k, zn, Q, I, L, Ws.SE{r, o, ps}), hsd)

# The run
# -------

# a live state: past the final block the run stops, else one slice
def RUNS(+q: Nat, +p: Nat, +z: List<&2, U32>, +k: Nat, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +hzk: {Nat.is_lt(Nat.add(Pk.lenn(z), k), U64.up(64n, 1n)) == True{} : Bool}, +Q: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +cin: U32, +lim: U32, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +w: Bool, +hQ: {S.p2(15n) == Q : Nat}, +hd29: {Nat.is_lt(d, 29n) == True{} : Bool}, +ek: {Arr.AR.P2(17n) == k : Nat}, +dF1: Nat, +FL: Arr.D.BT, +lf: List<&2, Nat>, +ef: {St.fixlit() == lf : List<&2, Nat>}, +dF2: Nat, +FD: Arr.D.BT, +ld: List<&2, Nat>, +ed: {St.fixdst() == ld : List<&2, Nat>}, +hh: {D.fixed_rich() == D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})} : D.Hs}, +hF1: {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}, +hF2: {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool}, +e18: {e == 18n : Nat}, +I: Nat, +N: Nat, +n: U32, +inb: U64.U64, +eof: Bool, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Wd.Wv>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +L: Nat, j: J.JW<z, k, d, cin, lim, w, Q, I, N, n, inb, eof, os, pos, s, Ws.KL{}>, +hL: {Nat.is_lt(Pk.lenn(os), 1n+L) == True{} : Bool}, +hv: {J.dd(Wd.drive(p, Wd.dw_after(W.run(1n+q, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool}, rec: @I2: Nat -> @N2: Nat -> @n2: U32 -> @inb2: U64.U64 -> @eof2: Bool -> @ss2: List<&2, U32> -> @base2: U64.U64 -> @acc2: List<&2, Wd.Wv> -> @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I2, N2, n2, inb2, eof2, os2, pos2, s2, Ws.KL{}> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.DQ{Ws.wz(d, Wp.win(z, I2, N2), n2, e, os2, pos2, s2, Ws.KL{}), inb2, eof2, ss2, base2, acc2}, z, zn, cin, lim)) == True{} : Bool} -> J.RTS(z, k, zn, Q, I2, L2, s2), ih: @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @kk2: Ws.Sk -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I, N, n, inb, eof, os2, pos2, s2, kk2> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.dw_after(W.run(q, Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, kk2), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool} -> (@I2: Nat -> @N2: Nat -> @n2: U32 -> @inb2: U64.U64 -> @eof2: Bool -> @ss2: List<&2, U32> -> @base2: U64.U64 -> @acc2: List<&2, Wd.Wv> -> @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I2, N2, n2, inb2, eof2, os2, pos2, s2, Ws.KL{}> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.DQ{Ws.wz(d, Wp.win(z, I2, N2), n2, e, os2, pos2, s2, Ws.KL{}), inb2, eof2, ss2, base2, acc2}, z, zn, cin, lim)) == True{} : Bool} -> J.RTS(z, k, zn, Q, I2, L2, s2)) -> J.RTS(z, k, zn, Q, I, L2, s2)) -> J.RTS(z, k, zn, Q, I, L, s):
  match s:
    case Ws.SH{+r, +o, +fs, +ps, +last}:
      SLICE(q, p, z, k, zn, hzn, hzk, Q, d, hd, h2, e, he, h2e, cin, lim, hlim, w, hQ, hd29, ek, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, e18, I, N, n, inb, eof, ss, base, acc, os, pos, Ws.SH{r, o, fs, ps, last}, L, j, hL, {==}, hv, rec, ih)
    case Ws.SU{+r, +l1, +l2, +ts, +fin, +o, +fs, +ps, +dl1, +Lt1, +nU1, +dl2, +Lt2, +nU2}:
      SLICE(q, p, z, k, zn, hzn, hzk, Q, d, hd, h2, e, he, h2e, cin, lim, hlim, w, hQ, hd29, ek, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, e18, I, N, n, inb, eof, ss, base, acc, os, pos, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, L, j, hL, {==}, hv, rec, ih)
    case Ws.SS{+p0, +P0, +bs, +fin, +o, +fs, +ps, +left}:
      SLICE(q, p, z, k, zn, hzn, hzk, Q, d, hd, h2, e, he, h2e, cin, lim, hlim, w, hQ, hd29, ek, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, e18, I, N, n, inb, eof, ss, base, acc, os, pos, Ws.SS{p0, P0, bs, fin, o, fs, ps, left}, L, j, hL, {==}, hv, rec, ih)
    case Ws.SE{+r, +o, +ps}:
      J.DAF(p, z, k, zn, hzn, hzk, Q, d, hd, h2, e, he, h2e, cin, lim, hlim, w, I, N, n, inb, eof, ss, base, acc, os, pos, Ws.SE{r, o, ps}, Ws.KL{}, L, j, hL, hv, rec)

# a stopped state stays (full, short); a live one goes on
def RUNK(+q: Nat, +p: Nat, +z: List<&2, U32>, +k: Nat, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +hzk: {Nat.is_lt(Nat.add(Pk.lenn(z), k), U64.up(64n, 1n)) == True{} : Bool}, +Q: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +cin: U32, +lim: U32, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +w: Bool, +hQ: {S.p2(15n) == Q : Nat}, +hd29: {Nat.is_lt(d, 29n) == True{} : Bool}, +ek: {Arr.AR.P2(17n) == k : Nat}, +dF1: Nat, +FL: Arr.D.BT, +lf: List<&2, Nat>, +ef: {St.fixlit() == lf : List<&2, Nat>}, +dF2: Nat, +FD: Arr.D.BT, +ld: List<&2, Nat>, +ed: {St.fixdst() == ld : List<&2, Nat>}, +hh: {D.fixed_rich() == D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})} : D.Hs}, +hF1: {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}, +hF2: {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool}, +e18: {e == 18n : Nat}, +I: Nat, +N: Nat, +n: U32, +inb: U64.U64, +eof: Bool, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Wd.Wv>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +kk: Ws.Sk, +L: Nat, j: J.JW<z, k, d, cin, lim, w, Q, I, N, n, inb, eof, os, pos, s, kk>, +hL: {Nat.is_lt(Pk.lenn(os), 1n+L) == True{} : Bool}, +hv: {J.dd(Wd.drive(p, Wd.dw_after(W.run(1n+q, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, kk), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool}, rec: @I2: Nat -> @N2: Nat -> @n2: U32 -> @inb2: U64.U64 -> @eof2: Bool -> @ss2: List<&2, U32> -> @base2: U64.U64 -> @acc2: List<&2, Wd.Wv> -> @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I2, N2, n2, inb2, eof2, os2, pos2, s2, Ws.KL{}> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.DQ{Ws.wz(d, Wp.win(z, I2, N2), n2, e, os2, pos2, s2, Ws.KL{}), inb2, eof2, ss2, base2, acc2}, z, zn, cin, lim)) == True{} : Bool} -> J.RTS(z, k, zn, Q, I2, L2, s2), ih: @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @kk2: Ws.Sk -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I, N, n, inb, eof, os2, pos2, s2, kk2> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.dw_after(W.run(q, Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, kk2), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool} -> (@I2: Nat -> @N2: Nat -> @n2: U32 -> @inb2: U64.U64 -> @eof2: Bool -> @ss2: List<&2, U32> -> @base2: U64.U64 -> @acc2: List<&2, Wd.Wv> -> @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I2, N2, n2, inb2, eof2, os2, pos2, s2, Ws.KL{}> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.DQ{Ws.wz(d, Wp.win(z, I2, N2), n2, e, os2, pos2, s2, Ws.KL{}), inb2, eof2, ss2, base2, acc2}, z, zn, cin, lim)) == True{} : Bool} -> J.RTS(z, k, zn, Q, I2, L2, s2)) -> J.RTS(z, k, zn, Q, I, L2, s2)) -> J.RTS(z, k, zn, Q, I, L, s):
  match kk:
    case Ws.KL{}:
      RUNS(q, p, z, k, zn, hzn, hzk, Q, d, hd, h2, e, he, h2e, cin, lim, hlim, w, hQ, hd29, ek, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, e18, I, N, n, inb, eof, ss, base, acc, os, pos, s, L, j, hL, hv, rec, ih)
    case Ws.KF{}:
      J.DAF(p, z, k, zn, hzn, hzk, Q, d, hd, h2, e, he, h2e, cin, lim, hlim, w, I, N, n, inb, eof, ss, base, acc, os, pos, s, Ws.KF{}, L, j, hL, hv, rec)
    case Ws.KI{}:
      J.DAF(p, z, k, zn, hzn, hzk, Q, d, hd, h2, e, he, h2e, cin, lim, hlim, w, I, N, n, inb, eof, ss, base, acc, os, pos, s, Ws.KI{}, L, j, hL, hv, rec)

# Exported: a run with fuel q, then the drive at fuel p (rec) said done:
# RT at the run's first state
def RUNF(q: Nat, +p: Nat, +z: List<&2, U32>, +k: Nat, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +hzk: {Nat.is_lt(Nat.add(Pk.lenn(z), k), U64.up(64n, 1n)) == True{} : Bool}, +Q: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +cin: U32, +lim: U32, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +w: Bool, +hQ: {S.p2(15n) == Q : Nat}, +hd29: {Nat.is_lt(d, 29n) == True{} : Bool}, +ek: {Arr.AR.P2(17n) == k : Nat}, +dF1: Nat, +FL: Arr.D.BT, +lf: List<&2, Nat>, +ef: {St.fixlit() == lf : List<&2, Nat>}, +dF2: Nat, +FD: Arr.D.BT, +ld: List<&2, Nat>, +ed: {St.fixdst() == ld : List<&2, Nat>}, +hh: {D.fixed_rich() == D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})} : D.Hs}, +hF1: {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}, +hF2: {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool}, +e18: {e == 18n : Nat}, +I: Nat, +N: Nat, +n: U32, +inb: U64.U64, +eof: Bool, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Wd.Wv>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +kk: Ws.Sk, +L: Nat, j: J.JW<z, k, d, cin, lim, w, Q, I, N, n, inb, eof, os, pos, s, kk>, +hL: {Nat.is_lt(Pk.lenn(os), 1n+L) == True{} : Bool}, +hv: {J.dd(Wd.drive(p, Wd.dw_after(W.run(q, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, kk), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool}, rec: @I2: Nat -> @N2: Nat -> @n2: U32 -> @inb2: U64.U64 -> @eof2: Bool -> @ss2: List<&2, U32> -> @base2: U64.U64 -> @acc2: List<&2, Wd.Wv> -> @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I2, N2, n2, inb2, eof2, os2, pos2, s2, Ws.KL{}> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.DQ{Ws.wz(d, Wp.win(z, I2, N2), n2, e, os2, pos2, s2, Ws.KL{}), inb2, eof2, ss2, base2, acc2}, z, zn, cin, lim)) == True{} : Bool} -> J.RTS(z, k, zn, Q, I2, L2, s2)) -> J.RTS(z, k, zn, Q, I, L, s):
  match q:
    case 0n:
      J.DAF(p, z, k, zn, hzn, hzk, Q, d, hd, h2, e, he, h2e, cin, lim, hlim, w, I, N, n, inb, eof, ss, base, acc, os, pos, s, kk, L, j, hL, hv, rec)
    case 1n+(+q2):
      RUNK(q2, p, z, k, zn, hzn, hzk, Q, d, hd, h2, e, he, h2e, cin, lim, hlim, w, hQ, hd29, ek, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, e18, I, N, n, inb, eof, ss, base, acc, os, pos, s, kk, L, j, hL, hv, rec, os2 => pos2 => s2 => kk2 => L2 => j2 => hL2 => hv2 => rec2 => RUNF(q2, p, z, k, zn, hzn, hzk, Q, d, hd, h2, e, he, h2e, cin, lim, hlim, w, hQ, hd29, ek, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, e18, I, N, n, inb, eof, ss, base, acc, os2, pos2, s2, kk2, L2, j2, hL2, hv2, rec2))

# The drive
# ---------

# Exported: the drive with fuel f from a live state with JW said done: RT
# there
def DRV(f: Nat, +z: List<&2, U32>, +k: Nat, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +hzk: {Nat.is_lt(Nat.add(Pk.lenn(z), k), U64.up(64n, 1n)) == True{} : Bool}, +Q: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +cin: U32, +lim: U32, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +w: Bool, +hQ: {S.p2(15n) == Q : Nat}, +hd29: {Nat.is_lt(d, 29n) == True{} : Bool}, +ek: {Arr.AR.P2(17n) == k : Nat}, +dF1: Nat, +FL: Arr.D.BT, +lf: List<&2, Nat>, +ef: {St.fixlit() == lf : List<&2, Nat>}, +dF2: Nat, +FD: Arr.D.BT, +ld: List<&2, Nat>, +ed: {St.fixdst() == ld : List<&2, Nat>}, +hh: {D.fixed_rich() == D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})} : D.Hs}, +hF1: {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}, +hF2: {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool}, +e18: {e == 18n : Nat}, +I: Nat, +N: Nat, +n: U32, +inb: U64.U64, +eof: Bool, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Wd.Wv>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +L: Nat, j: J.JW<z, k, d, cin, lim, w, Q, I, N, n, inb, eof, os, pos, s, Ws.KL{}>, +hL: {Nat.is_lt(Pk.lenn(os), 1n+L) == True{} : Bool}, +hv: {J.dd(Wd.drive(f, Wd.DQ{Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), inb, eof, ss, base, acc}, z, zn, cin, lim)) == True{} : Bool}) -> J.RTS(z, k, zn, Q, I, L, s):
  match f:
    case 0n:
      Nt.clash.ft(J.RTS(z, k, zn, Q, I, L, s), hv)
    case 1n+(+p):
      RUNF(Wd.wfuel(n, lim), p, z, k, zn, hzn, hzk, Q, d, hd, h2, e, he, h2e, cin, lim, hlim, w, hQ, hd29, ek, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, e18, I, N, n, inb, eof, ss, base, acc, os, pos, s, Ws.KL{}, L, j, hL, hv, I2 => N2 => n2 => inb2 => eof2 => ss2 => base2 => acc2 => os2 => pos2 => s2 => L2 => j2 => hL2 => hv2 => DRV(p, z, k, zn, hzn, hzk, Q, d, hd, h2, e, he, h2e, cin, lim, hlim, w, hQ, hd29, ek, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, e18, I2, N2, n2, inb2, eof2, ss2, base2, acc2, os2, pos2, s2, L2, j2, hL2, hv2))
