# Soundness S5, the slice steps (PROOF-PLAN xsd 26): one slice from a live
# state of the drive (s5j's JW), then the run with fuel q and the drive
# said done, gives RT at the state, from RT at the state after the slice
# (ih: the run's recursion) and s5bk's steps back.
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
import ../wdrive.bend as Wd
import ../window.bend as W
import ../deflate.bend as D
import ../../u64/u64.bend as U64
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk


# Headers
# -------

# a stopped state stays through a run
def RSTOP(q: Nat, -br: D.Br, -out: Array<U32>, +pos: U32, -ph: W.Ph, -last: Bool, +lim: U32, +eof: Bool, +mb: U32) -> {W.run(q, W.Wz{br, out, pos, W.PIn{ph}, last}, lim, eof, mb) == W.Wz{br, out, pos, W.PIn{ph}, last} : W.Wz}:
  match q:
    case 0n:
      {==}
    case 1n+(+q2):
      {==}

# Exported: a bad result (W.bad: the stream's end, not the last block) is
# refuted by a drive that said done
def BADR(-A: Type, q: Nat, +p: Nat, -br: D.Br, -out: Array<U32>, +pos: U32, +inb: U64.U64, +eof: Bool, +z: List<&2, U32>, +zn: U64.U64, +cin: U32, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Wd.Wv>, +lim: U32, +h: {J.dd(Wd.drive(p, Wd.dw_after(W.run(q, W.bad(br, out, pos), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool}) -> A:
  match q:
    case 0n:
      J.DNO(A, p, acc, U64.zero(), z, zn, cin, lim, h)
    case 1n+(+q2):
      J.DNO(A, p, acc, U64.zero(), z, zn, cin, lim, h)

def E1K() -> {Arr.AR.P2(10n) == 1024n : Nat}:
  {==}

# Exported: the header place with the last flag set: the slice ends the
# stream (past the final block), RT there gives RT here (s5bk's BL)
def SLHE(+q: Nat, +p: Nat, +z: List<&2, U32>, +k: Nat, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +hzk: {Nat.is_lt(Nat.add(Pk.lenn(z), k), U64.up(64n, 1n)) == True{} : Bool}, +Q: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +cin: U32, +lim: U32, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +w: Bool, +I: Nat, +N: Nat, +n: U32, +inb: U64.U64, +eof: Bool, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Wd.Wv>, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +L: Nat, j: J.JW<z, k, d, cin, lim, w, Q, I, N, n, inb, eof, os, pos, Ws.SH{r, o, fs, ps, True{}}, Ws.KL{}>, +hL: {Nat.is_lt(Pk.lenn(os), 1n+L) == True{} : Bool}, +hv: {J.dd(Wd.drive(p, Wd.dw_after(W.run(q, W.slice(True{}, Ws.sph(Ws.SH{r, o, fs, ps, True{}}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SH{r, o, fs, ps, True{}})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SH{r, o, fs, ps, True{}}), lim, eof, 0), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool}, rec: @I2: Nat -> @N2: Nat -> @n2: U32 -> @inb2: U64.U64 -> @eof2: Bool -> @ss2: List<&2, U32> -> @base2: U64.U64 -> @acc2: List<&2, Wd.Wv> -> @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I2, N2, n2, inb2, eof2, os2, pos2, s2, Ws.KL{}> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.DQ{Ws.wz(d, Wp.win(z, I2, N2), n2, e, os2, pos2, s2, Ws.KL{}), inb2, eof2, ss2, base2, acc2}, z, zn, cin, lim)) == True{} : Bool} -> J.RTS(z, k, zn, Q, I2, L2, s2), ih: @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @kk2: Ws.Sk -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I, N, n, inb, eof, os2, pos2, s2, kk2> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.dw_after(W.run(q, Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, kk2), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool} -> (@I2: Nat -> @N2: Nat -> @n2: U32 -> @inb2: U64.U64 -> @eof2: Bool -> @ss2: List<&2, U32> -> @base2: U64.U64 -> @acc2: List<&2, Wd.Wv> -> @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I2, N2, n2, inb2, eof2, os2, pos2, s2, Ws.KL{}> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.DQ{Ws.wz(d, Wp.win(z, I2, N2), n2, e, os2, pos2, s2, Ws.KL{}), inb2, eof2, ss2, base2, acc2}, z, zn, cin, lim)) == True{} : Bool} -> J.RTS(z, k, zn, Q, I2, L2, s2)) -> J.RTS(z, k, zn, Q, I, L2, s2)) -> J.RTS(z, k, zn, Q, I, L, Ws.SH{r, o, fs, ps, True{}}):
  match j:
    case J.JW{+hn, +hi, +hzI, +hE, +hNB, +mf, +hr, +hat, +hO, +hC8, +hPw, +hx, +hk}:
      Bk.BL(z, k, zn, Q, Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r), L, ih(os, pos, Ws.SE{r, o, ps}, Ws.KL{}, L, J.JW{hn, hi, hzI, hE, hNB, mf, hr, hat, hO, hC8, hPw, {==}, {==}}, hL, hv, rec))

# the budget short before the input's end: fewer than 1024 bytes past the
# reader
def BSH(+p: U32, +n: U32, +P: Nat, +N: Nat, +hp: {U32.to_nat(p) == P : Nat}, +hn: {U32.to_nat(n) == N : Nat}, +hb: {U32.is_le(1024, We.xv(p, n)) == False{} : Bool}) -> {Nat.is_lt(Nat.sub(N, P), 1024n) == True{} : Bool}:
  +h1 = We.NOTF(Nat.is_lt(U32.to_nat(We.xv(p, n)), U32.to_nat(1024)), Equal.trans(Bool, Bool.not(Nat.is_lt(U32.to_nat(We.xv(p, n)), U32.to_nat(1024))), U32.is_le(1024, We.xv(p, n)), False{}, Equal.sym(Bool, U32.is_le(1024, We.xv(p, n)), Bool.not(Nat.is_lt(U32.to_nat(We.xv(p, n)), U32.to_nat(1024))), Arr.BP.U.le(1024, We.xv(p, n))), hb))
  +e = Equal.trans(Nat, U32.to_nat(1024), Arr.AR.P2(10n), 1024n, Wh.e1024(), E1K())
  +h2 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(We.xv(p, n)), 1024n), Nat.is_lt(U32.to_nat(We.xv(p, n)), U32.to_nat(1024)), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(U32.to_nat(We.xv(p, n)), x), 1024n, U32.to_nat(1024), Equal.sym(Nat, U32.to_nat(1024), 1024n, e)), h1)
  We.LOW(p, n, P, N, hp, hn, h2)

# the input short at the header: the slice stops (PIn); at the input's end
# the drive ends not done, else the drive goes on from the same state
def SLHS.m(eof: Bool, +q: Nat, +p: Nat, +z: List<&2, U32>, +k: Nat, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +hzk: {Nat.is_lt(Nat.add(Pk.lenn(z), k), U64.up(64n, 1n)) == True{} : Bool}, +Q: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +cin: U32, +lim: U32, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +w: Bool, +I: Nat, +N: Nat, +n: U32, +inb: U64.U64, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Wd.Wv>, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +L: Nat, j: J.JW<z, k, d, cin, lim, w, Q, I, N, n, inb, eof, os, pos, Ws.SH{r, o, fs, ps, False{}}, Ws.KL{}>, +hL: {Nat.is_lt(Pk.lenn(os), 1n+L) == True{} : Bool}, rec: @I2: Nat -> @N2: Nat -> @n2: U32 -> @inb2: U64.U64 -> @eof2: Bool -> @ss2: List<&2, U32> -> @base2: U64.U64 -> @acc2: List<&2, Wd.Wv> -> @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I2, N2, n2, inb2, eof2, os2, pos2, s2, Ws.KL{}> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.DQ{Ws.wz(d, Wp.win(z, I2, N2), n2, e, os2, pos2, s2, Ws.KL{}), inb2, eof2, ss2, base2, acc2}, z, zn, cin, lim)) == True{} : Bool} -> J.RTS(z, k, zn, Q, I2, L2, s2), ih: @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @kk2: Ws.Sk -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I, N, n, inb, eof, os2, pos2, s2, kk2> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.dw_after(W.run(q, Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, kk2), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool} -> (@I2: Nat -> @N2: Nat -> @n2: U32 -> @inb2: U64.U64 -> @eof2: Bool -> @ss2: List<&2, U32> -> @base2: U64.U64 -> @acc2: List<&2, Wd.Wv> -> @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I2, N2, n2, inb2, eof2, os2, pos2, s2, Ws.KL{}> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.DQ{Ws.wz(d, Wp.win(z, I2, N2), n2, e, os2, pos2, s2, Ws.KL{}), inb2, eof2, ss2, base2, acc2}, z, zn, cin, lim)) == True{} : Bool} -> J.RTS(z, k, zn, Q, I2, L2, s2)) -> J.RTS(z, k, zn, Q, I, L2, s2), +hb: {U32.is_le(D.pick(eof, 1, 1024), Wh.bud(eof, Hb.rpos(r), n)) == False{} : Bool}, +hv1: {J.dd(Wd.drive(p, Wd.dw_after(W.run(q, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, Ws.SH{r, o, fs, ps, False{}}, Ws.KI{}), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool}, +hv2: {J.dd(Wd.drive(p, Wd.dw_after(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, Ws.SH{r, o, fs, ps, False{}}, Ws.KI{}), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool}) -> J.RTS(z, k, zn, Q, I, L, Ws.SH{r, o, fs, ps, False{}}):
  match eof:
    case True{}:
      J.DNO(J.RTS(z, k, zn, Q, I, L, Ws.SH{r, o, fs, ps, False{}}), p, acc, U64.zero(), z, zn, cin, lim, hv2)
    case False{}:
      match j:
        case J.JW{+hn, +hi, +hzI, +hE, +hNB, +mf, +hr, +hat, +hO, +hC8, +hPw, +hx, +hk}:
          ih(os, pos, Ws.SH{r, o, fs, ps, False{}}, Ws.KI{}, L, J.JW{hn, hi, hzI, hE, hNB, mf, hr, hat, hO, hC8, hPw, {==}, BSH(Hb.rpos(r), n, Hb.rP(r), N, Hb.ri.P(r, hr), hn, hb)}, hL, hv1, rec)

# Exported: the input short at the header
def SLHS(+q: Nat, +p: Nat, +z: List<&2, U32>, +k: Nat, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +hzk: {Nat.is_lt(Nat.add(Pk.lenn(z), k), U64.up(64n, 1n)) == True{} : Bool}, +Q: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +cin: U32, +lim: U32, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +w: Bool, +I: Nat, +N: Nat, +n: U32, +inb: U64.U64, +eof: Bool, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Wd.Wv>, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +L: Nat, j: J.JW<z, k, d, cin, lim, w, Q, I, N, n, inb, eof, os, pos, Ws.SH{r, o, fs, ps, False{}}, Ws.KL{}>, +hL: {Nat.is_lt(Pk.lenn(os), 1n+L) == True{} : Bool}, +hv: {J.dd(Wd.drive(p, Wd.dw_after(W.run(q, W.slice(True{}, Ws.sph(Ws.SH{r, o, fs, ps, False{}}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SH{r, o, fs, ps, False{}})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SH{r, o, fs, ps, False{}}), lim, eof, 0), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool}, rec: @I2: Nat -> @N2: Nat -> @n2: U32 -> @inb2: U64.U64 -> @eof2: Bool -> @ss2: List<&2, U32> -> @base2: U64.U64 -> @acc2: List<&2, Wd.Wv> -> @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I2, N2, n2, inb2, eof2, os2, pos2, s2, Ws.KL{}> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.DQ{Ws.wz(d, Wp.win(z, I2, N2), n2, e, os2, pos2, s2, Ws.KL{}), inb2, eof2, ss2, base2, acc2}, z, zn, cin, lim)) == True{} : Bool} -> J.RTS(z, k, zn, Q, I2, L2, s2), ih: @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @kk2: Ws.Sk -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I, N, n, inb, eof, os2, pos2, s2, kk2> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.dw_after(W.run(q, Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, kk2), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool} -> (@I2: Nat -> @N2: Nat -> @n2: U32 -> @inb2: U64.U64 -> @eof2: Bool -> @ss2: List<&2, U32> -> @base2: U64.U64 -> @acc2: List<&2, Wd.Wv> -> @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @L2: Nat -> J.JW<z, k, d, cin, lim, w, Q, I2, N2, n2, inb2, eof2, os2, pos2, s2, Ws.KL{}> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {J.dd(Wd.drive(p, Wd.DQ{Ws.wz(d, Wp.win(z, I2, N2), n2, e, os2, pos2, s2, Ws.KL{}), inb2, eof2, ss2, base2, acc2}, z, zn, cin, lim)) == True{} : Bool} -> J.RTS(z, k, zn, Q, I2, L2, s2)) -> J.RTS(z, k, zn, Q, I, L2, s2), +hb: {U32.is_le(D.pick(eof, 1, 1024), Wh.bud(eof, Hb.rpos(r), n)) == False{} : Bool}) -> J.RTS(z, k, zn, Q, I, L, Ws.SH{r, o, fs, ps, False{}}):
  +e1 = Equal.cong(Bool, W.Wz, c => W.sl_head(c, Hb.BR(d, Wp.win(z, I, N), n, r), Arr.AR.toArr(Pk.packr(e, os)), pos), U32.is_le(D.pick(eof, 1, 1024), Wh.bud(eof, Hb.rpos(r), n)), False{}, hb)
  +e2 = Equal.trans(W.Wz, W.run(q, W.slice(True{}, Ws.sph(Ws.SH{r, o, fs, ps, False{}}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SH{r, o, fs, ps, False{}})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SH{r, o, fs, ps, False{}}), lim, eof, 0), lim, eof, 0), W.run(q, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, Ws.SH{r, o, fs, ps, False{}}, Ws.KI{}), lim, eof, 0), Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, Ws.SH{r, o, fs, ps, False{}}, Ws.KI{}), Equal.cong(W.Wz, W.Wz, x => W.run(q, x, lim, eof, 0), W.slice(True{}, Ws.sph(Ws.SH{r, o, fs, ps, False{}}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SH{r, o, fs, ps, False{}})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SH{r, o, fs, ps, False{}}), lim, eof, 0), Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, Ws.SH{r, o, fs, ps, False{}}, Ws.KI{}), e1), RSTOP(q, Hb.BR(d, Wp.win(z, I, N), n, r), Arr.AR.toArr(Pk.packr(e, os)), pos, W.PHead{}, False{}, lim, eof, 0))
  +hv1 = J.DDE(p, Wd.dw_after(W.run(q, W.slice(True{}, Ws.sph(Ws.SH{r, o, fs, ps, False{}}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SH{r, o, fs, ps, False{}})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SH{r, o, fs, ps, False{}}), lim, eof, 0), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), Wd.dw_after(W.run(q, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, Ws.SH{r, o, fs, ps, False{}}, Ws.KI{}), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), Equal.cong(W.Wz, Wd.Ds, y => Wd.dw_after(W.run(q, y, lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), W.slice(True{}, Ws.sph(Ws.SH{r, o, fs, ps, False{}}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SH{r, o, fs, ps, False{}})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SH{r, o, fs, ps, False{}}), lim, eof, 0), Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, Ws.SH{r, o, fs, ps, False{}}, Ws.KI{}), e1), z, zn, cin, lim, hv)
  +hv2 = J.DDE(p, Wd.dw_after(W.run(q, W.slice(True{}, Ws.sph(Ws.SH{r, o, fs, ps, False{}}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SH{r, o, fs, ps, False{}})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SH{r, o, fs, ps, False{}}), lim, eof, 0), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc), Wd.dw_after(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, Ws.SH{r, o, fs, ps, False{}}, Ws.KI{}), inb, eof, z, zn, cin, ss, base, acc), Equal.cong(W.Wz, Wd.Ds, y => Wd.dw_after(y, inb, eof, z, zn, cin, ss, base, acc), W.run(q, W.slice(True{}, Ws.sph(Ws.SH{r, o, fs, ps, False{}}), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(Ws.SH{r, o, fs, ps, False{}})), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(Ws.SH{r, o, fs, ps, False{}}), lim, eof, 0), lim, eof, 0), Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, Ws.SH{r, o, fs, ps, False{}}, Ws.KI{}), e2), z, zn, cin, lim, hv)
  SLHS.m(eof, q, p, z, k, zn, hzn, hzk, Q, d, hd, h2, e, he, h2e, cin, lim, hlim, w, I, N, n, inb, ss, base, acc, os, pos, r, o, fs, ps, L, j, hL, rec, ih, hb, hv1, hv2)
