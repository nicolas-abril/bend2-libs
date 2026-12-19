# The first region of a run, glued (PAR-PLAN.md 10, the rest's item 1;
# written by gen_lrg.py). ch_full's True branch hands ch_res the chain of
# lful2's FULT, which stands at a block head at its member's floor
# AMem{seen}: lmt2's SM0 reads it as lac's sm0, whose jobs are taken
# over the same, given the first job's key (KHR, from the run's first
# region's JL by lkh's KHX). RUNF is lrun3's RUNC for that chain; KQS
# turns the chain's key 8 inb + ck_q into sq(sm0) = 8 (bp + inb) - cnt;
# FRR builds the run from lrs3's FRJ (lrg's RNR); FWV reads ch_win's list
# Con{SGot{..}, t} as the views' vsxs; FIRST joins them.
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
import ../../../crc32/crc32.bend as Crc32
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../deflate/proof/reader.bend as Rd
import ../../../gzip-frame/reader.bend as Rr
import ../../chk.bend as CK
import ./lkey.bend as Lky
import ./lmt2.bend as Lm2
import ./lkh.bend as Lkh
import ./lrun1.bend as Lrn1
import ./lrun2.bend as Lrn2
import ./lrun3.bend as Lrn3
import ./lrs3.bend as Lrs3
import ./lput.bend as Lput
import ../../../byte-words/lists.bend as BL
import ../../../deflate/SPEC.bend as Sp
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/wput.bend as Wp
import ../../../deflate/proof/wrun.bend as Wr
import ../../../gzip-frame/proof/gsb.bend as Gb
import ../../../gzip-frame/proof/gsj.bend as Gj
import ./lround.bend as Lr
import ./lchk.bend as Lck

# The first job's key
# -------------------

# Exported: the first of the run's jobs stands at the key kc it starts
# from (lmt2's KH)
def KHR(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +kc: U32, +rs0: List<&2, Ljr.Rg>, +vds: List<&2, Lrg.Vd>, +r: Lrg.RN<K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, rs0, vds>, -tail: List<&1, C.Jr>, +q: U32, +hq: {kc == q : U32}) -> Lm2.KH(Lrn2.rjf(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, rs0, vds, r, tail), q):
  match r:
    case Lrg.RS{+I, +N, +n, +d, +ok, +k, +inb, +eof, +vs, +stop, +vt, +evd, +x, +ks, +ms, +kk, +hs, +hk, +hW0, +ev, +T, +W, +G, +os, +done1, +D1, +done, +Dz, +cs, +hT, +hr, +hO, +hB, +hat, +ps, +jl, +key, +T2, +hT2, +jr, +es, +xm, +xa, +en}:
      Lkh.KHX(z, e0, lim, Q, T0, W0, G0, done0, D0, kk, inb, eof, vs, jl, T, W, G, done1, D1, key, jr, x, ms, I, N, n, d, tail, q, Equal.trans(U32, kk, kc, q, hk, hq))
    case Lrg.RX{+I, +N, +n, +d, +ok, +k, +inb, +eof, +vs, +stop, +vt, +evd, +x, +ks, +ms, +kk, +hs, +hk, +hW0, +ev, +T, +W, +G, +os, +done1, +D1, +done, +Dz, +cs, +hT, +hr, +hO, +hB, +hat, +ps, +jl, +key, +T2, +hT2, +jr, +es, +xm, +xa, +hb, +pv}:
      Lkh.KHX(z, e0, lim, Q, T0, W0, G0, done0, D0, kk, inb, eof, vs, jl, T, W, G, done1, D1, key, jr, x, ms, I, N, n, d, Lrn2.rjf(K, out, z, Q, lim, e0, m, P, Q6, T2, Lk.lapp(Wo.tk(Q, os), []), Lk.lapp(Wo.dp(Q, os), G), done, Dz, Lfin.xq(x, inb), Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}, vt, pv, tail), q, Equal.trans(U32, kk, kc, q, hk, hq))

# The run from FULT's chain
# -------------------------

def RUNF.q(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +kc: U32, +vds: List<&2, Lrg.Vd>, +r: Lrg.RN<K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds>, +seen: U32, +bp: U32, +nn: U32, +buf: U32, +bc: U32, +w: Arr.D.BT, +pos: U32, +crc: U32, +cnt: U32, +Dm: List<&2, U32>, +total: U32, +from: U32, +eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, +inb: U32, +fuel: Nat, +lc: U32, +ee: Nat, +hk: {kc == La.sq(Lm2.sm0(bp, nn, buf, bc, w, pos, Dm, total, from, eofr, em, inb)) : U32}, +hc: {crc == Crc32.list(0, Dm) : U32}, +hcn: {cnt == U32.from_nat(List.length(&2, U32, Dm)) : U32}, -cev: C.Ce,
    +eq: {C.ac_list(Lrn2.rjf(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r, []), La.sta(Lm2.sm0(bp, nn, buf, bc, w, pos, Dm, total, from, eofr, em, inb), oc), ee, True{}, fuel, lc, Lrn1.rkey(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r)) == cev : C.Ce}) -> {C.cr_of(C.ac_list(Ljr.jalln(z, Lrn1.rjobs(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r, []), []), C.Cb{C.Ch{Rr.Rd{W.Wz{D.Br{Array.new(U32, 0n, 0), bp, nn, buf, bc}, Arr.AR.toArr(w), pos, W.PHead{}, False{}}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, oc}, inb}, ee, True{}, fuel, lc, Lrn1.rkey(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r)), Lrg.vsxs(z, Lrn1.rvt(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r), m, e0)) == C.cr_of(cev, Lrg.vsxs(z, Lrn1.rvt(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r), m, e0)) : C.Cr}:
  %Equal.sym(List<&1, C.Jr>, Ljr.jalln(z, Lrn1.rjobs(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r, []), []), Ljr.jalln(z, [], Lrn2.rjf(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r, [])), Lrn2.JLL(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r, [], [])) : {C.cr_of(C.ac_list(_, C.Cb{C.Ch{Rr.Rd{W.Wz{D.Br{Array.new(U32, 0n, 0), bp, nn, buf, bc}, Arr.AR.toArr(w), pos, W.PHead{}, False{}}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, oc}, inb}, ee, True{}, fuel, lc, Lrn1.rkey(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r)), Lrg.vsxs(z, Lrn1.rvt(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r), m, e0)) == C.cr_of(cev, Lrg.vsxs(z, Lrn1.rvt(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r), m, e0)) : C.Cr}
  Equal.cong(C.Ce, C.Cr, v => C.cr_of(v, Lrg.vsxs(z, Lrn1.rvt(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r), m, e0)), C.ac_list(Lrn2.rjf(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r, []), C.Cb{C.Ch{Rr.Rd{W.Wz{D.Br{Array.new(U32, 0n, 0), bp, nn, buf, bc}, Arr.AR.toArr(w), pos, W.PHead{}, False{}}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, oc}, inb}, ee, True{}, fuel, lc, Lrn1.rkey(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r)), cev,
    Equal.trans(C.Ce, C.ac_list(Lrn2.rjf(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r, []), C.Cb{C.Ch{Rr.Rd{W.Wz{D.Br{Array.new(U32, 0n, 0), bp, nn, buf, bc}, Arr.AR.toArr(w), pos, W.PHead{}, False{}}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, oc}, inb}, ee, True{}, fuel, lc, Lrn1.rkey(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r)), C.ac_list(Lrn2.rjf(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r, []), La.sta(Lm2.sm0(bp, nn, buf, bc, w, pos, Dm, total, from, eofr, em, inb), oc), ee, True{}, fuel, lc, Lrn1.rkey(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r)), cev,
      Lm2.SM0(seen, bp, nn, buf, bc, w, pos, crc, cnt, Dm, total, from, eofr, em, oc, inb, Lrn2.rjf(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r, []), ee, True{}, fuel, lc, Lrn1.rkey(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r), hc, hcn, KHR(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r, [], La.sq(Lm2.sm0(bp, nn, buf, bc, w, pos, Dm, total, from, eofr, em, inb)), hk)), eq))

def RUNF.e(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +kc: U32, +vds: List<&2, Lrg.Vd>, +Wb: List<&2, U32>, +r: Lrg.RN<K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds>, +seen: U32, +bp: U32, +nn: U32, +buf: U32, +bc: U32, +w: Arr.D.BT, +pos: U32, +crc: U32, +cnt: U32, +Dm: List<&2, U32>, +total: U32, +from: U32, +eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, +inb: U32, +fuel: Nat, +lc: U32, +ee: Nat, +hk: {kc == La.sq(Lm2.sm0(bp, nn, buf, bc, w, pos, Dm, total, from, eofr, em, inb)) : U32}, +hc: {crc == Crc32.list(0, Dm) : U32}, +hcn: {cnt == U32.from_nat(List.length(&2, U32, Dm)) : U32},
    +h1: {C.ch_res(C.ja_loop(Lrg.vsxs(z, vds, m, e0), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc([]))), Arr.AR.toArr(T0), kc, True{}, []}), C.Ch{Rr.Rd{W.Wz{D.Br{Array.new(U32, 0n, 0), bp, nn, buf, bc}, Arr.AR.toArr(w), pos, W.PHead{}, False{}}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, oc}, inb, fuel, lc, ee) == C.cr_of(C.ac_list(Ljr.jalln(z, Lrn1.rjobs(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r, []), []), C.Cb{C.Ch{Rr.Rd{W.Wz{D.Br{Array.new(U32, 0n, 0), bp, nn, buf, bc}, Arr.AR.toArr(w), pos, W.PHead{}, False{}}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, oc}, inb}, ee, True{}, fuel, lc, Lrn1.rkey(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r)), Lrg.vsxs(z, Lrn1.rvt(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r), m, e0)) : C.Cr},
    ce: Lrn2.CE<K, out, Q, lim, Wb, z, ee, fuel, lc, oc, Lm2.sm0(bp, nn, buf, bc, w, pos, Dm, total, from, eofr, em, inb), True{}, Lrn1.rkey(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r), [], Lrn2.rjf(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r, []), Lrn1.rlh(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r)>) -> Lrn3.CF<K, out, Q, lim, Wb, z, ee, fuel, lc, oc, C.ch_res(C.ja_loop(Lrg.vsxs(z, vds, m, e0), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc([]))), Arr.AR.toArr(T0), kc, True{}, []}), C.Ch{Rr.Rd{W.Wz{D.Br{Array.new(U32, 0n, 0), bp, nn, buf, bc}, Arr.AR.toArr(w), pos, W.PHead{}, False{}}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, oc}, inb, fuel, lc, ee), Lrg.vsxs(z, Lrn1.rvt(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r), m, e0), Lrn1.rlh(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r)>:
  match ce:
    case Lrn2.CE{+x, +y, +Dz, +s, +eof, +I, +N, +n, +d, +inb2, +vs, +os, +e1, +G, +done, +hy, +hOx, +h2x, +hBx, +svx, +eq, +bi, +ax, +ks, +ms, +kk, +hlh}:
      Lrn3.CF{x, y, Dz, s, eof, I, N, n, d, inb2, vs, os, e1, G, done, hy, hOx, h2x, hBx, svx,
        Equal.trans(C.Cr, C.ch_res(C.ja_loop(Lrg.vsxs(z, vds, m, e0), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc([]))), Arr.AR.toArr(T0), kc, True{}, []}), C.Ch{Rr.Rd{W.Wz{D.Br{Array.new(U32, 0n, 0), bp, nn, buf, bc}, Arr.AR.toArr(w), pos, W.PHead{}, False{}}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, oc}, inb, fuel, lc, ee), C.cr_of(C.ac_list(Ljr.jalln(z, Lrn1.rjobs(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r, []), []), C.Cb{C.Ch{Rr.Rd{W.Wz{D.Br{Array.new(U32, 0n, 0), bp, nn, buf, bc}, Arr.AR.toArr(w), pos, W.PHead{}, False{}}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, oc}, inb}, ee, True{}, fuel, lc, Lrn1.rkey(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r)), Lrg.vsxs(z, Lrn1.rvt(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r), m, e0)), C.cr_of(C.ac_list([], Lh2.fin(s, oc, Lh2.crx(x, y, Dz, s, eof, z, I, N, n, d), inb2), ee, False{}, fuel, lc, vs), Lrg.vsxs(z, Lrn1.rvt(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r), m, e0)), h1,
          RUNF.q(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, vds, r, seen, bp, nn, buf, bc, w, pos, crc, cnt, Dm, total, from, eofr, em, oc, inb, fuel, lc, ee, hk, hc, hcn, C.ac_list([], Lh2.fin(s, oc, Lh2.crx(x, y, Dz, s, eof, z, I, N, n, d), inb2), ee, False{}, fuel, lc, vs), eq)), bi, ax, ks, ms, kk, hlh}

# Exported: lrun3's RUNC for the chain FULT hands to ch_res (lmt2's sm0
# with its member's CRC and count: hc, hcn), standing at the run's key
# (hk, hD0)
def RUNF(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +kc: U32, +vds: List<&2, Lrg.Vd>, +r: Lrg.RN<K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds>, +seen: U32, +bp: U32, +nn: U32, +buf: U32, +bc: U32, +w: Arr.D.BT, +pos: U32, +crc: U32, +cnt: U32, +Dm: List<&2, U32>, +total: U32, +from: U32, +eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, +inb: U32, +fuel: Nat, +lc: U32, +ee: Nat, +e32: Nat, +h32: {e32 == 32n : Nat},
    +hn: {Nat.is_lt(Lj.lnm(Lj.ones(Lh1.rvo(Ljr.acc(Lrn1.rjobs(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r, [])), []))), 1n+Arr.AR.P2(e32)) == True{} : Bool},
    +hk: {kc == La.sq(Lm2.sm0(bp, nn, buf, bc, w, pos, Dm, total, from, eofr, em, inb)) : U32}, +hD0: {D0 == La.sD(Lm2.sm0(bp, nn, buf, bc, w, pos, Dm, total, from, eofr, em, inb)) : List<&2, U32>}, +hc: {crc == Crc32.list(0, Dm) : U32}, +hcn: {cnt == U32.from_nat(List.length(&2, U32, Dm)) : U32},
    +hw: U32, +ehw: {C.hist() == hw : U32}, +hQw: {U32.to_nat(hw) == Q : Nat}, +e15: Nat, +h15: {e15 == 15n : Nat}, +hQ: {S.p2(e15) == Q : Nat}, +Wb: List<&2, U32>, +bi0: Lput.BI(Lm2.sm0(bp, nn, buf, bc, w, pos, Dm, total, from, eofr, em, inb), oc, out, Wb, Lk.lapp(W0, G0))) -> Lrn3.CF<K, out, Q, lim, Wb, z, ee, fuel, lc, oc, C.ch_res(C.ja_loop(Lrg.vsxs(z, vds, m, e0), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc([]))), Arr.AR.toArr(T0), kc, True{}, []}), C.Ch{Rr.Rd{W.Wz{D.Br{Array.new(U32, 0n, 0), bp, nn, buf, bc}, Arr.AR.toArr(w), pos, W.PHead{}, False{}}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, oc}, inb, fuel, lc, ee), Lrg.vsxs(z, Lrn1.rvt(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r), m, e0), Lrn1.rlh(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r)>:
  RUNF.e(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, vds, Wb, r, seen, bp, nn, buf, bc, w, pos, crc, cnt, Dm, total, from, eofr, em, oc, inb, fuel, lc, ee, hk, hc, hcn,
    Lrn1.RUNB(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r, C.Ch{Rr.Rd{W.Wz{D.Br{Array.new(U32, 0n, 0), bp, nn, buf, bc}, Arr.AR.toArr(w), pos, W.PHead{}, False{}}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, oc}, inb, fuel, lc, ee, e32, h32, hn),
    Lrn2.ACX(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r, Lm2.sm0(bp, nn, buf, bc, w, pos, Dm, total, from, eofr, em, inb), hk, hD0, oc, [], ee, True{}, fuel, lc, Lrn1.rkey(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r), hw, ehw, hQw, e15, h15, hQ, Wb, bi0))

# The key
# -------

def KQS.m(+inb: U32, +bp: U32, +cnt: U32, +S8: Nat, +Qn: Nat, +e32: Nat, +h32e: {e32 == 32n : Nat}, +s8: {U32.to_nat(U32.shln(inb, 3n)) == S8 : Nat}, +hq: {U32.to_nat(CK.ck_q(bp, cnt)) == Qn : Nat}, +ht: {Nat.is_lt(Nat.add(S8, Qn), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    u: Sigma<&2, &2, Bool, k => {Nat.add(U32.to_nat(U32.add(U32.shln(inb, 3n), CK.ck_q(bp, cnt))), Arr.C4.Nat.up(32n, Arr.C4.Bit(k))) == Nat.add(U32.to_nat(U32.shln(inb, 3n)), U32.to_nat(CK.ck_q(bp, cnt))) : Nat}>)
    -> {U32.to_nat(U32.add(U32.shln(inb, 3n), CK.ck_q(bp, cnt))) == Nat.add(S8, Qn) : Nat}:
  match u:
    case (+kb, +e):
      Arr.V.Fits(32n, U32.to_nat(U32.add(U32.shln(inb, 3n), CK.ck_q(bp, cnt))), Nat.add(S8, Qn), Arr.C4.Bit(kb),
        Equal.trans(Nat, Nat.add(U32.to_nat(U32.add(U32.shln(inb, 3n), CK.ck_q(bp, cnt))), Arr.C4.Nat.up(32n, Arr.C4.Bit(kb))), Nat.add(U32.to_nat(U32.shln(inb, 3n)), U32.to_nat(CK.ck_q(bp, cnt))), Nat.add(S8, Qn), e,
          Equal.trans(Nat, Nat.add(U32.to_nat(U32.shln(inb, 3n)), U32.to_nat(CK.ck_q(bp, cnt))), Nat.add(S8, U32.to_nat(CK.ck_q(bp, cnt))), Nat.add(S8, Qn),
            Equal.cong(Nat, Nat, v => Nat.add(v, U32.to_nat(CK.ck_q(bp, cnt))), U32.to_nat(U32.shln(inb, 3n)), S8, s8),
            Equal.cong(Nat, Nat, v => Nat.add(S8, v), U32.to_nat(CK.ck_q(bp, cnt)), Qn, hq))), (%h32e : {Nat.is_lt(Nat.add(S8, Qn), Arr.C4.Nat.up(_, 1n)) == True{} : Bool}; ht))

# Exported: the chain's key 8 inb + ck_q is sq's 8 (bp + inb) - cnt, when
# 8 (bp + inb) does not wrap (hX) and ck_q + cnt = 8 bp (hQC)
def KQS(+inb: U32, +bp: U32, +bc: U32, +e32: Nat, +h32e: {e32 == 32n : Nat}, +hX: {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(bp), U32.to_nat(inb))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}, +hQC: {Nat.add(U32.to_nat(CK.ck_q(bp, bc)), U32.to_nat(bc)) == Rd.e8(U32.to_nat(bp)) : Nat})
    -> {(U32.shln(inb, 3n) + CK.ck_q(bp, bc) : U32) == (((bp + inb) << 3n) - bc : U32) : U32}:
  +Bn = U32.to_nat(bp)
  +In = U32.to_nat(inb)
  +Qn = U32.to_nat(CK.ck_q(bp, bc))
  +R = (((bp + inb) << 3n) - bc : U32)
  +eA = Equal.trans(Nat, Rd.e8(Nat.add(Bn, In)), Nat.add(Rd.e8(Bn), Rd.e8(In)), Nat.add(Rd.e8(In), Rd.e8(Bn)), Lky.E8A(Bn, In), Nt.add.comm(Rd.e8(Bn), Rd.e8(In)))
  +hX2 = Equal.trans(Bool, Nat.is_lt(Nat.add(Rd.e8(In), Rd.e8(Bn)), Arr.C4.Nat.up(e32, 1n)), Nat.is_lt(Rd.e8(Nat.add(Bn, In)), Arr.C4.Nat.up(e32, 1n)), True{},
    Equal.cong(Nat, Bool, v => Nat.is_lt(v, Arr.C4.Nat.up(e32, 1n)), Nat.add(Rd.e8(In), Rd.e8(Bn)), Rd.e8(Nat.add(Bn, In)), Equal.sym(Nat, Rd.e8(Nat.add(Bn, In)), Nat.add(Rd.e8(In), Rd.e8(Bn)), eA)), hX)
  +hI8 = Arr.V.Lt.mono(Rd.e8(In), Rd.e8(Bn), Arr.C4.Nat.up(e32, 1n), hX2)
  +s8 = Lky.SHL3(inb, In, {==}, e32, h32e, hI8)
  +kq = Lky.KQ(inb, bp, bc, e32, h32e, hX, hQC)
  +kq2 = Equal.trans(Nat, U32.to_nat(R), Nat.add(Qn, Rd.e8(In)), Nat.add(Rd.e8(In), Qn), kq, Nt.add.comm(Qn, Rd.e8(In)))
  +ht = Equal.trans(Bool, Nat.is_lt(Nat.add(Rd.e8(In), Qn), Arr.C4.Nat.up(e32, 1n)), Nat.is_lt(U32.to_nat(R), Arr.C4.Nat.up(e32, 1n)), True{},
    Equal.cong(Nat, Bool, v => Nat.is_lt(v, Arr.C4.Nat.up(e32, 1n)), Nat.add(Rd.e8(In), Qn), U32.to_nat(R), Equal.sym(Nat, U32.to_nat(R), Nat.add(Rd.e8(In), Qn), kq2)),
      (%Equal.sym(Nat, e32, 32n, h32e) : {Nat.is_lt(U32.to_nat(R), Arr.C4.Nat.up(_, 1n)) == True{} : Bool}; Nt.u.val(R)))
  +fs = KQS.m(inb, bp, bc, Rd.e8(In), Qn, e32, h32e, s8, {==}, ht, Lky.UADD(U32.shln(inb, 3n), CK.ck_q(bp, bc)))
  Nt.uinj((U32.shln(inb, 3n) + CK.ck_q(bp, bc) : U32), R, Equal.trans(Nat, U32.to_nat((U32.shln(inb, 3n) + CK.ck_q(bp, bc) : U32)), Nat.add(Rd.e8(In), Qn), U32.to_nat(R), fs, Equal.sym(Nat, U32.to_nat(R), Nat.add(Rd.e8(In), Qn), kq2)))

# ch_win's list
# -------------

# Exported: ch_win's ja_loop from the region at the key (lful2's FULT
# form) is lrun3's, when its list is the views' regions (hx) and its key
# the run's (hk)
def FWV(-a: Array<U32>, +nv: U32, +inb: U32, +eofv: Bool, +stop: U32, -xs: C.Xs, +key: U32, -t: List<&1, C.Sx>, +z: List<&2, U32>, +vds: List<&2, Lrg.Vd>, +m: Nat, +e0: Nat, -T0: Arr.D.BT, +kc: U32, -c: C.Ch, +base: U32, +fuel: Nat, +lc: U32, +ee: Nat,
    +hx: {Con{C.SGot{C.Vw{a, nv, inb, eofv, stop}, xs, key}, t} == Lrg.vsxs(z, vds, m, e0) : List<&1, C.Sx>}, +hk: {key == kc : U32})
    -> {C.ch_res(C.ja_loop(Con{C.SGot{C.Vw{a, nv, inb, eofv, stop}, xs, key}, t}, C.Ja{[], Arr.AR.toArr(T0), key, True{}, []}), c, base, fuel, lc, ee) == C.ch_res(C.ja_loop(Lrg.vsxs(z, vds, m, e0), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc([]))), Arr.AR.toArr(T0), kc, True{}, []}), c, base, fuel, lc, ee) : C.Cr}:
  Equal.trans(C.Cr, C.ch_res(C.ja_loop(Con{C.SGot{C.Vw{a, nv, inb, eofv, stop}, xs, key}, t}, C.Ja{[], Arr.AR.toArr(T0), key, True{}, []}), c, base, fuel, lc, ee), C.ch_res(C.ja_loop(Lrg.vsxs(z, vds, m, e0), C.Ja{[], Arr.AR.toArr(T0), key, True{}, []}), c, base, fuel, lc, ee), C.ch_res(C.ja_loop(Lrg.vsxs(z, vds, m, e0), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc([]))), Arr.AR.toArr(T0), kc, True{}, []}), c, base, fuel, lc, ee),
    Equal.cong(List<&1, C.Sx>, C.Cr, v => C.ch_res(C.ja_loop(v, C.Ja{[], Arr.AR.toArr(T0), key, True{}, []}), c, base, fuel, lc, ee), Con{C.SGot{C.Vw{a, nv, inb, eofv, stop}, xs, key}, t}, Lrg.vsxs(z, vds, m, e0), hx),
    Equal.cong(U32, C.Cr, v => C.ch_res(C.ja_loop(Lrg.vsxs(z, vds, m, e0), C.Ja{[], Arr.AR.toArr(T0), v, True{}, []}), c, base, fuel, lc, ee), key, kc, hk))

# The run from FRJ
# ----------------

# Exported: the run from the first region's records (lrs3's FRJ, at the
# view's key ck_q of the reader r, the window os ++ J) and the views
# after it (vc); hEdF, hV0: lrg's view facts of this view
def FRR(+K: R4.Km, +hok: {R4.isok(K) == True{} : Bool}, +out: List<&2, U32>, +z: List<&2, U32>, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +h1: {Nat.is_lt(e0, 2n) == False{} : Bool}, +e15: Nat, +h15: {e15 == 15n : Nat}, +hQ: {S.p2(e15) == Q : Nat}, +p: U32, +hp: {U32.to_nat(p) == Q : Nat}, +hp32: {p == 32768 : U32}, +e32: Nat, +h32e: {e32 == 32n : Nat}, +I: Nat, +N: Nat, +n: U32, +d: Nat, +T0: Arr.D.BT, +ev: Lg1.EV<z, I, N, n, d, Q, lim, e0, m, P, Q6>, +stop: U32, +inb: U32, +veof: Bool, +vs: U32, +mfl: U32, +eof: Bool, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +oN: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +done: List<&2, U32>, +D: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +pad: List<&2, Bool>, +B: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h6: {Nat.is_lt(6n+d, 32n) == True{} : Bool}, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hEd: {Nat.is_lt(Wr.ew(8n, eof, N), Lk.Bd(d)) == True{} : Bool}, +hI: Ws.INV(mfl, 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os, pos, Ws.SH{r, oN, fs, ps, False{}}), +hpd: {Nat.is_lt(S.blen(pad), 8n) == True{} : Bool}, +hT: {Nat.is_lt(S.blen(Gb.TM(pad, List.drop(&2, U32, z, B), z)), 128n) == False{} : Bool}, +hBz: {Nat.is_lt(Pk.lenn(z), B) == False{} : Bool}, +hIB: {Nat.is_lt(B, I) == False{} : Bool}, +htl: {List.drop(&2, U32, z, B) == BL.app(Gj.T8(R4.tc(K, tl, o), R4.ts(K, tl, o)), tl) : List<&2, U32>}, +hob: {Sp.is_bytes(o) == True{} : Bool}, +hD: {Lk.lapp(os, G) == St.onto(D, St.onto(done, [])) : List<&2, U32>}, +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, +gz: R4.NX(K, o, tl, o2), +hbn: {Nat.is_lt(U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), N) == True{} : Bool}, +hck: {Lck.okb(Pk.packr(d, Wp.win(z, I, N)), Hb.rpos(r), Hb.rbuf(r), Hb.rcnt(r)) == True{} : Bool}, +J: List<&2, U32>, +hl: {Nat.add(Pk.lenn(os), Pk.lenn(J)) == Q : Nat}, +hT0: {Tb.TW(T0, Lk.lapp(os, J)) == True{} : Bool}, -sx: C.Sx, +hs: {C.spec_go(True{}, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), CK.ck_q(Hb.rpos(r), Hb.rcnt(r)), n, inb, veof, vs, stop, m, e0) == sx : C.Sx}, +vt: List<&2, Lrg.Vd>, +hEdF: {Nat.is_lt(Wr.ew(8n, False{}, N), Lk.Bd(d)) == True{} : Bool}, +hV0: {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(inb), N)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +vc: Lrg.VC<z, Q, lim, e0, m, P, Q6, e32, I, N, n, d, inb, vt>) -> Lrg.RN<K, List.append(&2, U32, Lk.rev_onto(J, []), out), z, Q, lim, e0, m, P, Q6, T0, Lk.lapp(os, J), G, List.append(&2, U32, Lk.rev_onto(J, []), done), D, (U32.shln(inb, 3n) + CK.ck_q(Hb.rpos(r), Hb.rcnt(r)) : U32), [], Con{Lrg.Vd{I, N, n, d, True{}, CK.ck_q(Hb.rpos(r), Hb.rcnt(r)), inb, veof, vs, stop}, vt}>:
  Lrg.RNR(K, hok, List.append(&2, U32, Lk.rev_onto(J, []), out), z, Q, lim, e0, m, P, Q6, h1, e15, h15, hQ, p, hp, hp32, e32, h32e, I, N, n, d, True{}, CK.ck_q(Hb.rpos(r), Hb.rcnt(r)), inb, veof, vs, stop, vt, T0, Lk.lapp(os, J), G, List.append(&2, U32, Lk.rev_onto(J, []), done), D, (U32.shln(inb, 3n) + CK.ck_q(Hb.rpos(r), Hb.rcnt(r)) : U32), [], sx, (U32.shln(inb, 3n) + CK.ck_q(Hb.rpos(r), Hb.rcnt(r)) : U32), hs, {==},
    Equal.trans(Nat, Pk.lenn(Lk.lapp(os, J)), Nat.add(Pk.lenn(os), Pk.lenn(J)), Q, Lr.LLEN(os, J), hl), ev, h6, hEdF, hV0, vc,
    Lrs3.FRJ(K, hok, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, ev, h1, stop, inb, veof, vs, mfl, eof, G, os, pos, r, oN, fs, ps, done, D, o, tl, o2, pad, B, hd, h2, h6, hn, hzI, hE, hEd, e15, h15, hQ, hI, hpd, hT, hBz, hIB, htl, hob, hD, hout, gz, hbn, hck, J, hl, hT0, p, hp, hp32, sx, hs))

# The first region glued
# ----------------------

def FIRST.e(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +vds: List<&2, Lrg.Vd>, +seen: U32, +bp: U32, +nn: U32, +buf: U32, +bc: U32, +w: Arr.D.BT, +pos: U32, +crc: U32, +cnt: U32, +Dm: List<&2, U32>, +total: U32, +from: U32, +eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, +inb: U32, +Wb: List<&2, U32>, +r: Lrg.RN<K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, (U32.shln(inb, 3n) + CK.ck_q(bp, bc) : U32), [], vds>, -a: Array<U32>, +nv: U32, +eofv: Bool, +stop: U32, -xs: C.Xs, +key: U32, -t: List<&1, C.Sx>, +fuel: Nat, +lc: U32, +ee: Nat,
    +hwv: {C.ch_res(C.ja_loop(Con{C.SGot{C.Vw{a, nv, inb, eofv, stop}, xs, key}, t}, C.Ja{[], Arr.AR.toArr(T0), key, True{}, []}), C.Ch{Rr.Rd{W.Wz{D.Br{Array.new(U32, 0n, 0), bp, nn, buf, bc}, Arr.AR.toArr(w), pos, W.PHead{}, False{}}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, oc}, inb, fuel, lc, ee) == C.ch_res(C.ja_loop(Lrg.vsxs(z, vds, m, e0), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc([]))), Arr.AR.toArr(T0), (U32.shln(inb, 3n) + CK.ck_q(bp, bc) : U32), True{}, []}), C.Ch{Rr.Rd{W.Wz{D.Br{Array.new(U32, 0n, 0), bp, nn, buf, bc}, Arr.AR.toArr(w), pos, W.PHead{}, False{}}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, oc}, inb, fuel, lc, ee) : C.Cr}, cf: Lrn3.CF<K, out, Q, lim, Wb, z, ee, fuel, lc, oc, C.ch_res(C.ja_loop(Lrg.vsxs(z, vds, m, e0), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc([]))), Arr.AR.toArr(T0), (U32.shln(inb, 3n) + CK.ck_q(bp, bc) : U32), True{}, []}), C.Ch{Rr.Rd{W.Wz{D.Br{Array.new(U32, 0n, 0), bp, nn, buf, bc}, Arr.AR.toArr(w), pos, W.PHead{}, False{}}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, oc}, inb, fuel, lc, ee), Lrg.vsxs(z, Lrn1.rvt(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, (U32.shln(inb, 3n) + CK.ck_q(bp, bc) : U32), [], vds, r), m, e0), Lrn1.rlh(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, (U32.shln(inb, 3n) + CK.ck_q(bp, bc) : U32), [], vds, r)>) -> Lrn3.CF<K, out, Q, lim, Wb, z, ee, fuel, lc, oc, C.ch_res(C.ja_loop(Con{C.SGot{C.Vw{a, nv, inb, eofv, stop}, xs, key}, t}, C.Ja{[], Arr.AR.toArr(T0), key, True{}, []}), C.Ch{Rr.Rd{W.Wz{D.Br{Array.new(U32, 0n, 0), bp, nn, buf, bc}, Arr.AR.toArr(w), pos, W.PHead{}, False{}}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, oc}, inb, fuel, lc, ee), Lrg.vsxs(z, Lrn1.rvt(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, (U32.shln(inb, 3n) + CK.ck_q(bp, bc) : U32), [], vds, r), m, e0), Lrn1.rlh(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, (U32.shln(inb, 3n) + CK.ck_q(bp, bc) : U32), [], vds, r)>:
  match cf:
    case Lrn3.CF{+x, +y, +Dz, +s, +eof, +I, +N, +n, +d, +inb2, +vs, +os, +e1, +G, +done, +hy, +hOx, +h2x, +hBx, +svx, +eq, +bi, +ax, +ks, +ms, +kk, +hlh}:
      Lrn3.CF{x, y, Dz, s, eof, I, N, n, d, inb2, vs, os, e1, G, done, hy, hOx, h2x, hBx, svx, Equal.trans(C.Cr, C.ch_res(C.ja_loop(Con{C.SGot{C.Vw{a, nv, inb, eofv, stop}, xs, key}, t}, C.Ja{[], Arr.AR.toArr(T0), key, True{}, []}), C.Ch{Rr.Rd{W.Wz{D.Br{Array.new(U32, 0n, 0), bp, nn, buf, bc}, Arr.AR.toArr(w), pos, W.PHead{}, False{}}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, oc}, inb, fuel, lc, ee), C.ch_res(C.ja_loop(Lrg.vsxs(z, vds, m, e0), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc([]))), Arr.AR.toArr(T0), (U32.shln(inb, 3n) + CK.ck_q(bp, bc) : U32), True{}, []}), C.Ch{Rr.Rd{W.Wz{D.Br{Array.new(U32, 0n, 0), bp, nn, buf, bc}, Arr.AR.toArr(w), pos, W.PHead{}, False{}}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, oc}, inb, fuel, lc, ee), C.cr_of(C.ac_list([], Lh2.fin(s, oc, Lh2.crx(x, y, Dz, s, eof, z, I, N, n, d), inb2), ee, False{}, fuel, lc, vs), Lrg.vsxs(z, Lrn1.rvt(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, (U32.shln(inb, 3n) + CK.ck_q(bp, bc) : U32), [], vds, r), m, e0)), hwv, eq), bi, ax, ks, ms, kk, hlh}

# Exported: ch_full's True branch from FULT's chain (lmt2's sm0 with its
# member's CRC and count, at 8 inb + ck_q(bp, bc): hX, hQC) and ch_win's
# list the views' regions (hx) with the run r's first key (hkey): ch_res
# takes over every region of r in turn and ends at the last one's end
def FIRST(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +vds: List<&2, Lrg.Vd>, +seen: U32, +bp: U32, +nn: U32, +buf: U32, +bc: U32, +w: Arr.D.BT, +pos: U32, +crc: U32, +cnt: U32, +Dm: List<&2, U32>, +total: U32, +from: U32, +eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, +inb: U32, +r: Lrg.RN<K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, (U32.shln(inb, 3n) + CK.ck_q(bp, bc) : U32), [], vds>, -a: Array<U32>, +nv: U32, +eofv: Bool, +stop: U32, -xs: C.Xs, +key: U32, -t: List<&1, C.Sx>, +fuel: Nat, +lc: U32, +ee: Nat, +e32: Nat, +h32: {e32 == 32n : Nat},
    +hn: {Nat.is_lt(Lj.lnm(Lj.ones(Lh1.rvo(Ljr.acc(Lrn1.rjobs(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, (U32.shln(inb, 3n) + CK.ck_q(bp, bc) : U32), [], vds, r, [])), []))), 1n+Arr.AR.P2(e32)) == True{} : Bool},
    +hX: {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(bp), U32.to_nat(inb))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}, +hQC: {Nat.add(U32.to_nat(CK.ck_q(bp, bc)), U32.to_nat(bc)) == Rd.e8(U32.to_nat(bp)) : Nat}, +hD0: {D0 == La.sD(Lm2.sm0(bp, nn, buf, bc, w, pos, Dm, total, from, eofr, em, inb)) : List<&2, U32>}, +hc: {crc == Crc32.list(0, Dm) : U32}, +hcn: {cnt == U32.from_nat(List.length(&2, U32, Dm)) : U32},
    +hw: U32, +ehw: {C.hist() == hw : U32}, +hQw: {U32.to_nat(hw) == Q : Nat}, +e15: Nat, +h15: {e15 == 15n : Nat}, +hQ: {S.p2(e15) == Q : Nat}, +Wb: List<&2, U32>, +bi0: Lput.BI(Lm2.sm0(bp, nn, buf, bc, w, pos, Dm, total, from, eofr, em, inb), oc, out, Wb, Lk.lapp(W0, G0)),
    +hx: {Con{C.SGot{C.Vw{a, nv, inb, eofv, stop}, xs, key}, t} == Lrg.vsxs(z, vds, m, e0) : List<&1, C.Sx>}, +hkey: {key == (U32.shln(inb, 3n) + CK.ck_q(bp, bc) : U32) : U32}) -> Lrn3.CF<K, out, Q, lim, Wb, z, ee, fuel, lc, oc, C.ch_res(C.ja_loop(Con{C.SGot{C.Vw{a, nv, inb, eofv, stop}, xs, key}, t}, C.Ja{[], Arr.AR.toArr(T0), key, True{}, []}), C.Ch{Rr.Rd{W.Wz{D.Br{Array.new(U32, 0n, 0), bp, nn, buf, bc}, Arr.AR.toArr(w), pos, W.PHead{}, False{}}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, oc}, inb, fuel, lc, ee), Lrg.vsxs(z, Lrn1.rvt(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, (U32.shln(inb, 3n) + CK.ck_q(bp, bc) : U32), [], vds, r), m, e0), Lrn1.rlh(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, (U32.shln(inb, 3n) + CK.ck_q(bp, bc) : U32), [], vds, r)>:
  FIRST.e(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, vds, seen, bp, nn, buf, bc, w, pos, crc, cnt, Dm, total, from, eofr, em, oc, inb, Wb, r, a, nv, eofv, stop, xs, key, t, fuel, lc, ee,
    FWV(a, nv, inb, eofv, stop, xs, key, t, z, vds, m, e0, T0, (U32.shln(inb, 3n) + CK.ck_q(bp, bc) : U32), C.Ch{Rr.Rd{W.Wz{D.Br{Array.new(U32, 0n, 0), bp, nn, buf, bc}, Arr.AR.toArr(w), pos, W.PHead{}, False{}}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, oc}, inb, fuel, lc, ee, hx, hkey),
    RUNF(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, (U32.shln(inb, 3n) + CK.ck_q(bp, bc) : U32), vds, r, seen, bp, nn, buf, bc, w, pos, crc, cnt, Dm, total, from, eofr, em, oc, inb, fuel, lc, ee, e32, h32, hn, KQS(inb, bp, bc, e32, h32, hX, hQC), hD0, hc, hcn, hw, ehw, hQw, e15, h15, hQ, Wb, bi0))
