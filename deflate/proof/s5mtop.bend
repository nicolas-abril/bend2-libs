# DEFLATE soundness at a member (PROOF-PLAN xgs 2): a reader at a member's
# deflate start (any floor mb, the window's history all below it, a fresh
# header state at byte I + P of z) whose run, with the caller's refills
# (rec, at every stop: a full output window or a short input), ends where
# the continuation Kx accepts the final block's end at exactly zn: the
# bytes from I + P inflate to some out with the rest of z from zn on.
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
import ./s5rm.bend as S5r
import ./s5bkm.bend as Bk
import ./stream.bend as St
import ./whuf.bend as Wh
import ./s5jm.bend as J
import ./s5shm.bend as Sh
import ./s5hdm.bend as Hdr
import ./wview.bend as Wv
import ./s5sdm.bend as Sd
import ./s5hum.bend as Hu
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
import ./s5drm.bend as Dm
import ./s5mst.bend as Ms
import ../SPEC.bend as Sp

# MSTART on RUNF's RT, the caller's post carried (xgs 15)
def MSX(+z: List<&2, U32>, +isb: {Sp.is_bytes(z) == True{} : Bool}, +k: Nat, +zn: U64.U64, +hzn: {Nat.is_lt(Pk.lenn(z), U64.to_nat(zn)) == False{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +A: Nat, +hA: {Nat.is_lt(Pk.lenn(z), A) == False{} : Bool}, -TE: Type, t: S5r.RX<S5r.RT<z, k, zn, Q, A, 0n, 0, 0n, S5r.DH{False{}}>, TE>) -> S5r.RX<Sigma<&2, &2, List<&2, U32>, out => Sp.Inflate<List.drop(&2, U32, z, A), out, List.drop(&2, U32, z, U64.to_nat(zn))>>, TE>:
  match t:
    case S5r.RX{a, x}:
      S5r.RX{Ms.MSTART(z, isb, k, zn, hzn, Q, hQ, A, hA, a), x}

# Exported
def MSOUND(q: Nat, +p: Nat, +z: List<&2, U32>, +k: Nat, +zn: U64.U64, +hzn: {Nat.is_lt(Pk.lenn(z), U64.to_nat(zn)) == False{} : Bool}, +hzk: {Nat.is_lt(Nat.add(Pk.lenn(z), k), U64.up(64n, 1n)) == True{} : Bool}, +Q: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +cin: U32, +lim: U32, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +w: Bool, -Kx: W.Wz -> Bool, -TE: Type, +mb: U32, +osf: Nat, +hQ: {S.p2(15n) == Q : Nat}, +hd29: {Nat.is_lt(d, 29n) == True{} : Bool}, +ek: {Arr.AR.P2(17n) == k : Nat}, +dF1: Nat, +FL: Arr.D.BT, +lf: List<&2, Nat>, +ef: {St.fixlit() == lf : List<&2, Nat>}, +dF2: Nat, +FD: Arr.D.BT, +ld: List<&2, Nat>, +ed: {St.fixdst() == ld : List<&2, Nat>}, +hh: {D.fixed_rich() == D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})} : D.Hs}, +hF1: {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}, +hF2: {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool}, +e18: {e == 18n : Nat}, +I: Nat, +N: Nat, +n: U32, +inb: U64.U64, +eof: Bool, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Wd.Wv>, +os: List<&2, U32>, +pos: U32, +rp: U32, +P: Nat, +o: Nat, +fs: List<&2, St.Fb>, +pss: List<&2, List<&2, Bool>>, j: J.JW<z, k, d, cin, lim, w, Q, I, N, n, inb, eof, os, pos, Ws.SH{Hb.RS{rp, 0, 0, P, 0n}, o, fs, pss, False{}}, Ws.KL{}>, +hL: J.HL(os, 0n, mb, osf), +hv: {J.dd(J.mdrive(p, J.mafter(W.run(q, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, Ws.SH{Hb.RS{rp, 0, 0, P, 0n}, o, fs, pss, False{}}, Ws.KL{}), lim, eof, mb), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim, Kx)) == True{} : Bool}, rec: @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @kk2: Ws.Sk -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I, N, n, inb, eof, os2, pos2, s2, kk2> -> J.HL(os2, L2, mb, osf) -> {J.kst(kk2) == True{} : Bool} -> {J.dd(J.mdrive(p, J.mafter(Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, kk2), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim, Kx)) == True{} : Bool} -> J.RTS(z, k, zn, Q, I, L2, s2, TE), hfw: J.FAR(d, Wp.win(z, I, N), n, Nat.add(N, k), Q, eof, Kx), hend: @os2: List<&2, U32> -> @pos2: U32 -> @r2: Hb.RS -> @o2: Nat -> @ps2: List<&2, List<&2, Bool>> -> J.JW<z, k, d, cin, lim, w, Q, I, N, n, inb, eof, os2, pos2, Ws.SE{r2, o2, ps2}, Ws.KL{}> -> {J.dd(J.mdrive(p, J.mafter(Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, Ws.SE{r2, o2, ps2}, Ws.KL{}), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim, Kx)) == True{} : Bool} -> TE, +isb: {Sp.is_bytes(z) == True{} : Bool}, +hA: {Nat.is_lt(Pk.lenn(z), Nat.add(I, P)) == False{} : Bool}) -> S5r.RX<Sigma<&2, &2, List<&2, U32>, out => Sp.Inflate<List.drop(&2, U32, z, Nat.add(I, P)), out, List.drop(&2, U32, z, U64.to_nat(zn))>>, TE>:
  MSX(z, isb, k, zn, hzn, Q, hQ, Nat.add(I, P), hA, TE, Dm.RUNF(q, p, z, k, zn, hzn, hzk, Q, d, hd, h2, e, he, h2e, cin, lim, hlim, w, Kx, TE, mb, osf, hQ, hd29, ek, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, e18, I, N, n, inb, eof, ss, base, acc, os, pos, Ws.SH{Hb.RS{rp, 0, 0, P, 0n}, o, fs, pss, False{}}, Ws.KL{}, 0n, j, hL, hv, rec, hfw, hend))
