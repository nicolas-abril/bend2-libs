# ja_loop and ch_res over a run of regions from the first (PAR-PLAN.md
# 10, item 2; written by gen_lrg.py): lrun1's RUNB (no jobs before: rs0 =
# []) and lrun2's ACX joined by JLL: from a chain s0 at the first
# region's key with its member's bytes, when ch_res's chain is lac's
# sta(s0, oc) (hcb), ch_res takes over every region of the run in turn
# and ends at the last one's end (lhit2's fin), the views after it the
# rest.
import Base
import ../../../deflate/proof/hblock.bend as Hb
import ../../../deflate/proof/stream.bend as St
import ../../../deflate/proof/wout.bend as Wo
import ../../../deflate/proof/wstep.bend as Ws
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/packed.bend as Pk
import ../chain.bend as C
import ./lgr.bend as Lg1
import ./ltab.bend as Tb
import ./lrep.bend as Rep
import ./lres.bend as Rs
import ./lacc.bend as Lacc
import ./lja.bend as Lj
import ./lfin.bend as Lfin
import ./lac.bend as La
import ./lhit1.bend as Lh1
import ./lhit2.bend as Lh2
import ./ljr1.bend as Ljr
import ./ljr3.bend as Ljr3
import ./lar.bend as Lar
import ./lrs.bend as Lrs
import ./lrs2.bend as Lrs2
import ./lrg.bend as Lrg
import ../../../deflate/proof/spec.bend as S
import ./lput.bend as Lput
import ./lrun1.bend as Lrn1
import ./lrun2.bend as Lrn2

# Exported: the run's outcome: the last region's end and resolved array,
# BI at the chain it leaves and its reader's invariant (lrun2's CE)
type CF<-K: R4.Km, -out: List<&2, U32>, -Q: Nat, -lim: U32, -Wb: List<&2, U32>, -z: List<&2, U32>, -ee: Nat, -fuel: Nat, -lc: U32, -oc: List<&1, C.Oc>, -lhs: C.Cr, -rest: List<&1, C.Sx>, -lh: Ljr.Hr> is Data:
  CF{x: Lg1.Xd, y: Arr.D.BT, Dz: List<&2, U32>, s: La.Sm, eof: Bool, I: Nat, N: Nat, n: U32, d: Nat, inb: U32, vs: U32, os: List<&2, U32>, e1: Nat, G: List<&2, U32>, done: List<&2, U32>,
     hy: {Bool.and(Arr.AR.perf(e1, y), Rs.BA(e1, y, os)) == True{} : Bool},
     hOx: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, h2x: {Nat.is_lt(2n+e1, 32n) == True{} : Bool}, hBx: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(e1)) == True{} : Bool}, svx: Ws.SFX(St.onto(out, []), Lk.lapp(os, G)),
     eq: {lhs == C.cr_of(C.ac_list([], Lh2.fin(s, oc, Lh2.crx(x, y, Dz, s, eof, z, I, N, n, d), inb), ee, False{}, fuel, lc, vs), rest) : C.Cr},
     bi: Lput.BI(Ljr3.snx(x, y, Dz, s, eof, z, I, N, n, d, inb), oc, out, Wb, Lk.lapp(os, G)),
     ax: Lacc.AX<K, out, z, I, N, n, d, Q, lim, ee, eof, Lh2.stot(Ljr3.snx(x, y, Dz, s, eof, z, I, N, n, d, inb)), x, os, G, done, Dz>,
     ks: List<&2, Lg1.Cr>, ms: List<&2, C.Mk>, kk: U32, hlh: {lh == Ljr.Hr{x, I, N, n, d, ks, ms, n, inb, eof, vs, kk} : Ljr.Hr}}

def RUNC.q(-K: R4.Km, -out: List<&2, U32>, -z: List<&2, U32>, -Q: Nat, -lim: U32, -e0: Nat, -m: Nat, -P: Nat, -Q6: Nat, -T0: Arr.D.BT, -W0: List<&2, U32>, -G0: List<&2, U32>, -done0: List<&2, U32>, -D0: List<&2, U32>, -kc: U32, -vds: List<&2, Lrg.Vd>, +r: Lrg.RN<K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds>, -c: C.Ch, +base: U32, +fuel: Nat, +lc: U32, +ee: Nat, +s0: La.Sm, -oc: List<&1, C.Oc>, +hcb: {C.Cb{c, base} == La.sta(s0, oc) : C.Cb}, -cev: C.Ce,
    +eq: {C.ac_list(Lrn2.rjf(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r, []), La.sta(s0, oc), ee, True{}, fuel, lc, Lrn1.rkey(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r)) == cev : C.Ce}) -> {C.cr_of(C.ac_list(Ljr.jalln(z, Lrn1.rjobs(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r, []), []), C.Cb{c, base}, ee, True{}, fuel, lc, Lrn1.rkey(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r)), Lrg.vsxs(z, Lrn1.rvt(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r), m, e0)) == C.cr_of(cev, Lrg.vsxs(z, Lrn1.rvt(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r), m, e0)) : C.Cr}:
  %Equal.sym(List<&1, C.Jr>, Ljr.jalln(z, Lrn1.rjobs(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r, []), []), Ljr.jalln(z, [], Lrn2.rjf(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r, [])), Lrn2.JLL(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r, [], [])) : {C.cr_of(C.ac_list(_, C.Cb{c, base}, ee, True{}, fuel, lc, Lrn1.rkey(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r)), Lrg.vsxs(z, Lrn1.rvt(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r), m, e0)) == C.cr_of(cev, Lrg.vsxs(z, Lrn1.rvt(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r), m, e0)) : C.Cr}
  %Equal.sym(C.Cb, C.Cb{c, base}, La.sta(s0, oc), hcb) : {C.cr_of(C.ac_list(Lrn2.rjf(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r, []), _, ee, True{}, fuel, lc, Lrn1.rkey(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r)), Lrg.vsxs(z, Lrn1.rvt(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r), m, e0)) == C.cr_of(cev, Lrg.vsxs(z, Lrn1.rvt(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r), m, e0)) : C.Cr}
  Equal.cong(C.Ce, C.Cr, w => C.cr_of(w, Lrg.vsxs(z, Lrn1.rvt(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r), m, e0)), C.ac_list(Lrn2.rjf(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r, []), La.sta(s0, oc), ee, True{}, fuel, lc, Lrn1.rkey(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r)), cev, eq)

def RUNC.e(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +kc: U32, +vds: List<&2, Lrg.Vd>, +Wb: List<&2, U32>, +r: Lrg.RN<K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds>, -c: C.Ch, +base: U32, +fuel: Nat, +lc: U32, +ee: Nat, +s0: La.Sm, -oc: List<&1, C.Oc>, +hcb: {C.Cb{c, base} == La.sta(s0, oc) : C.Cb},
    +h1: {C.ch_res(C.ja_loop(Lrg.vsxs(z, vds, m, e0), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc([]))), Arr.AR.toArr(T0), kc, True{}, []}), c, base, fuel, lc, ee) == C.cr_of(C.ac_list(Ljr.jalln(z, Lrn1.rjobs(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r, []), []), C.Cb{c, base}, ee, True{}, fuel, lc, Lrn1.rkey(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r)), Lrg.vsxs(z, Lrn1.rvt(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r), m, e0)) : C.Cr},
    ce: Lrn2.CE<K, out, Q, lim, Wb, z, ee, fuel, lc, oc, s0, True{}, Lrn1.rkey(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r), [], Lrn2.rjf(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r, []), Lrn1.rlh(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r)>) -> CF<K, out, Q, lim, Wb, z, ee, fuel, lc, oc, C.ch_res(C.ja_loop(Lrg.vsxs(z, vds, m, e0), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc([]))), Arr.AR.toArr(T0), kc, True{}, []}), c, base, fuel, lc, ee), Lrg.vsxs(z, Lrn1.rvt(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r), m, e0), Lrn1.rlh(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r)>:
  match ce:
    case Lrn2.CE{+x, +y, +Dz, +s, +eof, +I, +N, +n, +d, +inb, +vs, +os, +e1, +G, +done, +hy, +hOx, +h2x, +hBx, +svx, +eq, +bi, +ax, +ks, +ms, +kk, +hlh}:
      CF{x, y, Dz, s, eof, I, N, n, d, inb, vs, os, e1, G, done, hy, hOx, h2x, hBx, svx,
        Equal.trans(C.Cr, C.ch_res(C.ja_loop(Lrg.vsxs(z, vds, m, e0), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc([]))), Arr.AR.toArr(T0), kc, True{}, []}), c, base, fuel, lc, ee), C.cr_of(C.ac_list(Ljr.jalln(z, Lrn1.rjobs(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r, []), []), C.Cb{c, base}, ee, True{}, fuel, lc, Lrn1.rkey(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r)), Lrg.vsxs(z, Lrn1.rvt(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r), m, e0)), C.cr_of(C.ac_list([], Lh2.fin(s, oc, Lh2.crx(x, y, Dz, s, eof, z, I, N, n, d), inb), ee, False{}, fuel, lc, vs), Lrg.vsxs(z, Lrn1.rvt(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r), m, e0)), h1,
          RUNC.q(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, vds, r, c, base, fuel, lc, ee, s0, oc, hcb, C.ac_list([], Lh2.fin(s, oc, Lh2.crx(x, y, Dz, s, eof, z, I, N, n, d), inb), ee, False{}, fuel, lc, vs), eq)), bi, ax, ks, ms, kk, hlh}

# Exported: the run from its first region (no jobs before) in ch_res:
# every region taken over in turn from s0 (at the first key: hq0, with
# its member's bytes: hD0), ending at the last one's end (the job count
# below 2^32: hn)
def RUNC(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +kc: U32, +vds: List<&2, Lrg.Vd>, +r: Lrg.RN<K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds>, -c: C.Ch, +base: U32, +fuel: Nat, +lc: U32, +ee: Nat, +e32: Nat, +h32: {e32 == 32n : Nat},
    +hn: {Nat.is_lt(Lj.lnm(Lj.ones(Lh1.rvo(Ljr.acc(Lrn1.rjobs(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r, [])), []))), 1n+Arr.AR.P2(e32)) == True{} : Bool},
    +s0: La.Sm, +hq0: {kc == La.sq(s0) : U32}, +hD0: {D0 == La.sD(s0) : List<&2, U32>}, -oc: List<&1, C.Oc>, +hcb: {C.Cb{c, base} == La.sta(s0, oc) : C.Cb},
    +hw: U32, +ehw: {C.hist() == hw : U32}, +hQw: {U32.to_nat(hw) == Q : Nat}, +e15: Nat, +h15: {e15 == 15n : Nat}, +hQ: {S.p2(e15) == Q : Nat}, +Wb: List<&2, U32>, +bi0: Lput.BI(s0, oc, out, Wb, Lk.lapp(W0, G0))) -> CF<K, out, Q, lim, Wb, z, ee, fuel, lc, oc, C.ch_res(C.ja_loop(Lrg.vsxs(z, vds, m, e0), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc([]))), Arr.AR.toArr(T0), kc, True{}, []}), c, base, fuel, lc, ee), Lrg.vsxs(z, Lrn1.rvt(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r), m, e0), Lrn1.rlh(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r)>:
  RUNC.e(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, vds, Wb, r, c, base, fuel, lc, ee, s0, oc, hcb,
    Lrn1.RUNB(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r, c, base, fuel, lc, ee, e32, h32, hn),
    Lrn2.ACX(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r, s0, hq0, hD0, oc, [], ee, True{}, fuel, lc, Lrn1.rkey(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r), hw, ehw, hQw, e15, h15, hQ, Wb, bi0))
