# The region loop (chain.bend's seg_gr) and a region from its key (spec_go):
# from any 32 KiB W0 before the key whose table is T0, a region's lanes stand
# for the member's bytes (GE: lgr's RG), or the region met the bad trailer
# (GX). Written by gen_lreg.py from lspec.in.
import Base
import ../../../byte-words/words.bend as Words
import ../../../byte-words/lists.bend as BL
import ../../../deflate/SPEC.bend as Sp
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../deflate/proof/cr2.bend as Cr2
import ../../../deflate/proof/cs5.bend as C5
import ../../../deflate/proof/cs1.bend as C1
import ../../../deflate/proof/decoder.bend as Dc
import ../../../deflate/proof/hblock.bend as Hb
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/stream.bend as St
import ../../../deflate/proof/whuf.bend as Wh
import ../../../deflate/proof/wfill.bend as Wf
import ../../../deflate/proof/wput.bend as Wp
import ../../../deflate/proof/wstep.bend as Ws
import ../../../gzip-frame/SPEC.bend as G
import ../../../gzip-frame/gzip.bend as Gz
import ../../../gzip-frame/proof/gsz.bend as Gsz
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/proof/gb1.bend as Gb1
import ../../../gzip-frame/proof/gch2.bend as H2
import ../../../gzip-frame/proof/gs2.bend as Gs2
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../gzip-frame/proof/gs6.bend as Gs6
import ../../../gzip-frame/proof/gs7.bend as R7
import ../../../gzip-frame/proof/gs8.bend as G8
import ../../../gzip-frame/proof/gsa.bend as Ga
import ../../../gzip-frame/proof/gsb.bend as Gb
import ../../../gzip-frame/proof/gsh.bend as Gh
import ../../../gzip-frame/proof/gch4.bend as Gh4
import ../../../deflate/proof/hft.bend as Hf
import ../../../gzip-frame/proof/gsi.bend as Gi
import ../../../gzip-frame/proof/gsj.bend as Gj
import ../../../gzip-frame/proof/gsk.bend as Gk
import ../../../gzip-frame/proof/gsl.bend as Gl
import ../../../gzip-frame/proof/gsn.bend as Gn
import ../../../gzip-frame/proof/gsp.bend as Gp
import ../../../gzip-frame/proof/gsq.bend as Gq
import ../../../gzip-frame/proof/gs9.bend as Gs9
import ../../../gzip-frame/proof/gsr.bend as Gr
import ../../../gzip-frame/proof/gzw7.bend as Z7
import ../../../gzip-frame/proof/gzwf.bend as Gwf
import ../../../gzip-frame/proof/gzwi.bend as Gwi
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/gget.bend as Gg
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/packed.bend as Pk
import ../chain.bend as C
import ./lgr.bend as Lg1
import ./lseg.bend as Lg

import ./lmb.bend as Lmb
import ./lstart.bend as Lst
import ./ltab.bend as Tb
import ./lrep.bend as R
import ../seg.bend as P
import ../../proof/seg.bend as Sg
import ../../seg.bend as SG
import ../../proof/aseg.bend as As
import ../mark.bend as Ml
import ./lnext.bend as Ln
import ./lchunk.bend as Lc


def EVQ(+z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, ev: Lg1.EV<z, I, N, n, d, Q, lim, e0, m, P, Q6>) -> {S.p2(15n) == Q : Nat}:
  match ev:
    case Lg1.EV{+hd, +h2, +hn, +hzI, +hN15, +hNd, +hN64, +hNU, +hK, +hlim, +h3, +hQ, +hQl, +em, +hm, +hh32, +hQ6, +hP, +hme, +hq, +hqp, +hPb, +hlE, +dF1, +FL, +lf, +ef, +dF2, +FD, +ld, +ed, +hh, +hF1, +hF2}:
      hQ

# gr_of where a segment stops
def STP.k(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +ev: Lg1.EV<z, I, N, n, d, Q, lim, e0, m, P, Q6>, +stop: U32, +s1: U32, k: Ws.Sk, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, +t: Arr.D.BT, +T: Arr.D.BT, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +done: List<&2, U32>, +D: List<&2, U32>, +hf: {Sg.fin(k, s, d, Wp.win(z, I, N), n, s1, False{}, pos, lim, N) == True{} : Bool}, cu: Lg1.CU<e0, lim, Q, T0, W0, G0, done0, D0, ks, ms, t, T, G, os, done, D>, mt: Lg1.MT<K, out, z, I, N, Q, G, os, pos, s, done, D>) -> Lmb.PX<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, stop, C.gr_of(Lg.lwz(d, Wp.win(z, I, N), n, t, pos, s, k), stop, Lg1.arrs(ks), ms, m, e0)>:
  match k:
    case Ws.KL{}:
      Lmb.PEND(K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, ev, ks, ms, t, T, G, os, pos, stop, done, D, cu, s, hf, EVQ(z, I, N, n, d, Q, lim, e0, m, P, Q6, ev), mt)
    case Ws.KF{}:
      Lmb.PW{Lg1.GOF(K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, Ws.KF{}, {==}, ev, ks, ms, t, T, G, os, pos, s, stop, done, D, cu, mt)}
    case Ws.KI{}:
      Lmb.PW{Lg1.GOF(K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, Ws.KI{}, {==}, ev, ks, ms, t, T, G, os, pos, s, stop, done, D, cu, mt)}

def PXT(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +stop: U32, -g: C.Gw, -g2: C.Gw, +e: {g == g2 : C.Gw}, h: Lmb.PX<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, stop, g2>) -> Lmb.PX<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, stop, g>:
  %Equal.sym(C.Gw, g, g2, e) : Lmb.PX<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, stop, _>
  h

# a segment, then gr_of
def STP.s(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +ev: Lg1.EV<z, I, N, n, d, Q, lim, e0, m, P, Q6>, +stop: U32, +s1: U32, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, +t: Arr.D.BT, +T: Arr.D.BT, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +done: List<&2, U32>, +D: List<&2, U32>, +W1: List<&2, U32>, +done1: List<&2, U32>, +D1: List<&2, U32>, +cs: Lg1.CS<e0, lim, Q, T0, W0, G0, done0, D0, ks, T, W1, G, done1, D1>, +hT: {Tb.TW(T, W1) == True{} : Bool}, +ps: Lg1.PS<W1, done1, D1, ms, os, done, D>, sg: Lg1.SGO<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, P.seg(Rr.fuel(n, lim), Lg.lwz(d, Wp.win(z, I, N), n, t, pos, s, Ws.KL{}), lim, False{}, s1), T, G, os, s1, done, D>) -> Lmb.PX<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, stop, C.gr_of(P.seg(Rr.fuel(n, lim), Lg.lwz(d, Wp.win(z, I, N), n, t, pos, s, Ws.KL{}), lim, False{}, s1), stop, Lg1.arrs(ks), ms, m, e0)>:
  match sg:
    case Lg1.SGO{+Y, +t2, +pos2, +s2, +k, +hx, +hr, +hO, +hB, +hf, +mt}:
      PXT(K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, stop, C.gr_of(P.seg(Rr.fuel(n, lim), Lg.lwz(d, Wp.win(z, I, N), n, t, pos, s, Ws.KL{}), lim, False{}, s1), stop, Lg1.arrs(ks), ms, m, e0), C.gr_of(Lg.lwz(d, Wp.win(z, I, N), n, t2, pos2, s2, k), stop, Lg1.arrs(ks), ms, m, e0), Equal.cong(W.Wz, C.Gw, x => C.gr_of(x, stop, Lg1.arrs(ks), ms, m, e0), P.seg(Rr.fuel(n, lim), Lg.lwz(d, Wp.win(z, I, N), n, t, pos, s, Ws.KL{}), lim, False{}, s1), Lg.lwz(d, Wp.win(z, I, N), n, t2, pos2, s2, k), hx),
        STP.k(K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, ev, stop, s1, k, ks, ms, t2, T, G, Lk.lapp(Y, os), pos2, s2, done, List.append(&2, U32, D, Lk.rev_onto(Y, [])), hf, Lg1.CU{W1, done1, D1, cs, hT, hr, hO, hB, Lg1.PG{Y, os, D, ps, {==}, {==}}}, mt))

# Exported: a step of a live region
def STP(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +ev: Lg1.EV<z, I, N, n, d, Q, lim, e0, m, P, Q6>, +stop: U32, +s1: U32, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, +t: Arr.D.BT, +T: Arr.D.BT, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +done: List<&2, U32>, +D: List<&2, U32>, cu: Lg1.CU<e0, lim, Q, T0, W0, G0, done0, D0, ks, ms, t, T, G, os, done, D>, mt: Lg1.MT<K, out, z, I, N, Q, G, os, pos, s, done, D>) -> Lmb.PX<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, stop, C.gr_of(P.seg(Rr.fuel(n, lim), Lg.lwz(d, Wp.win(z, I, N), n, t, pos, s, Ws.KL{}), lim, False{}, s1), stop, Lg1.arrs(ks), ms, m, e0)>:
  match cu:
    case Lg1.CU{+W1, +done1, +D1, +cs, +hT, +hr, +hO, +hB, +ps}:
      STP.s(K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, ev, stop, s1, ks, ms, t, T, G, os, pos, s, done, D, W1, done1, D1, cs, hT, ps, Lg1.SEGM(K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, ev, T, W1, hT, G, os, pos, s, s1, done, D, t, hr, hO, hB, mt))

# The loop
# --------


# Exported: a region's end: its reader (lgr's RG); or the trailer at p is the
# bad one, and what is after it was decoded from there
type GE<-K: R4.Km, -out: List<&2, U32>, -z: List<&2, U32>, -I: Nat, -N: Nat, -n: U32, -d: Nat, -Q: Nat, -lim: U32, -e0: Nat, -m: Nat, -P: Nat, -Q6: Nat, -T0: Arr.D.BT, -W0: List<&2, U32>, -G0: List<&2, U32>, -done0: List<&2, U32>, -D0: List<&2, U32>, -stop: U32, -y: C.Ge> is Data:
  GR{x: Lg1.Xd, ks: List<&2, Lg1.Cr>, ms: List<&2, C.Mk>, hy: {y == C.Ge{Lg1.xw(x, z, I, N, n, d), Lg1.arrs(ks), ms} : C.Ge}, rg: Lg1.RG<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, x, ks, ms>}
  GX{ks: List<&2, Lg1.Cr>, ms: List<&2, C.Mk>, t: Arr.D.BT, T: Arr.D.BT, G: List<&2, U32>, os: List<&2, U32>, pos: U32, p: U32, done: List<&2, U32>, D: List<&2, U32>, tl: List<&2, U32>, cu: Lg1.CU<e0, lim, Q, T0, W0, G0, done0, D0, ks, ms, t, T, G, os, done, D>, me: Lg1.ME<K, out, z, I, N, Q, G, os, pos, p, done, D, tl>, hg: {R4.tg(K, tl) == True{} : Bool},
     g1: Nat, rm: U32, full: Bool, hy: {y == C.seg_gr(g1, n, C.mb_crc(Words.le32_at(H2.AZ(d, Gj.ZW(z, I, N)), p), p, n, stop, Arr.AR.toArr(t), pos, Lg1.arrs(ks), ms), stop, rm, full, m, e0) : C.Ge}}

def EVL(+z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, ev: Lg1.EV<z, I, N, n, d, Q, lim, e0, m, P, Q6>) -> {C.pl_lim(e0) == lim : U32}:
  match ev:
    case Lg1.EV{+hd, +h2, +hn, +hzI, +hN15, +hNd, +hN64, +hNU, +hK, +hlim, +h3, +hQ, +hQl, +em, +hm, +hh32, +hQ6, +hP, +hme, +hq, +hqp, +hPb, +hlE, +dF1, +FL, +lf, +ef, +dF2, +FD, +ld, +ed, +hh, +hF1, +hF2}:
      hlE

# STP with the program's own limit
def STL(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +ev: Lg1.EV<z, I, N, n, d, Q, lim, e0, m, P, Q6>, +stop: U32, +s1: U32, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, +t: Arr.D.BT, +T: Arr.D.BT, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +done: List<&2, U32>, +D: List<&2, U32>, cu: Lg1.CU<e0, lim, Q, T0, W0, G0, done0, D0, ks, ms, t, T, G, os, done, D>, mt: Lg1.MT<K, out, z, I, N, Q, G, os, pos, s, done, D>) -> Lmb.PX<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, stop, C.gr_of(P.seg(Rr.fuel(n, C.pl_lim(e0)), Lg.lwz(d, Wp.win(z, I, N), n, t, pos, s, Ws.KL{}), C.pl_lim(e0), False{}, s1), stop, Lg1.arrs(ks), ms, m, e0)>:
  PXT(K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, stop, C.gr_of(P.seg(Rr.fuel(n, C.pl_lim(e0)), Lg.lwz(d, Wp.win(z, I, N), n, t, pos, s, Ws.KL{}), C.pl_lim(e0), False{}, s1), stop, Lg1.arrs(ks), ms, m, e0), C.gr_of(P.seg(Rr.fuel(n, lim), Lg.lwz(d, Wp.win(z, I, N), n, t, pos, s, Ws.KL{}), lim, False{}, s1), stop, Lg1.arrs(ks), ms, m, e0), Equal.cong(U32, C.Gw, l => C.gr_of(P.seg(Rr.fuel(n, l), Lg.lwz(d, Wp.win(z, I, N), n, t, pos, s, Ws.KL{}), l, False{}, s1), stop, Lg1.arrs(ks), ms, m, e0), C.pl_lim(e0), lim, EVL(z, I, N, n, d, Q, lim, e0, m, P, Q6, ev)), STP(K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, ev, stop, s1, ks, ms, t, T, G, os, pos, s, done, D, cu, mt))

def GET(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +stop: U32, -y: C.Ge, -y2: C.Ge, +e: {y == y2 : C.Ge}, h: GE<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, stop, y2>) -> GE<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, stop, y>:
  %Equal.sym(C.Ge, y, y2, e) : GE<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, stop, _>
  h

def LOOP(g: Nat, +K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +ev: Lg1.EV<z, I, N, n, d, Q, lim, e0, m, P, Q6>, +stop: U32, -g0: C.Gw, px: Lmb.PX<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, stop, g0>, +room: U32, full: Bool) -> GE<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, stop, C.seg_gr(g, n, g0, stop, room, full, m, e0)>:
  match g:
    case 0n:
      match px:
        case Lmb.PB{+ks, +ms, +t, +T, +G, +os, +pos, +p, +done, +D, +tl, +cu, +me, +hg, +h}:
          GX{ks, ms, t, T, G, os, pos, p, done, D, tl, cu, me, hg, 0n, room, full, Equal.cong(C.Gw, C.Ge, x => C.seg_gr(0n, n, x, stop, room, full, m, e0), g0, C.mb_crc(Words.le32_at(H2.AZ(d, Gj.ZW(z, I, N)), p), p, n, stop, Arr.AR.toArr(t), pos, Lg1.arrs(ks), ms), h)}
        case Lmb.PW{w}:
          match w:
            case Lg1.GD{+act, +q, +ks, +ms, +x, +hg, +rg}:
              GR{x, ks, ms, Equal.cong(C.Gw, C.Ge, g => C.seg_gr(0n, n, g, stop, room, full, m, e0), g0, C.Gw{Lg1.xw(x, z, I, N, n, d), act, q, True{}, Lg1.arrs(ks), ms}, hg), rg}
            case Lg1.GL{+act, +q, +ks, +ms, +t, +T, +G, +os, +pos, +s, +done, +D, +hg, +cu, +mt}:
              GR{Lg1.XL{t, pos, s, Ws.KL{}}, ks, ms, Equal.cong(C.Gw, C.Ge, g => C.seg_gr(0n, n, g, stop, room, full, m, e0), g0, C.Gw{Lg.lwz(d, Wp.win(z, I, N), n, t, pos, s, Ws.KL{}), act, q, False{}, Lg1.arrs(ks), ms}, hg), Lg1.RL{t, T, G, os, pos, s, Ws.KL{}, done, D, {==}, cu, mt}}
    case 1n+g1:
      match px:
        case Lmb.PB{+ks, +ms, +t, +T, +G, +os, +pos, +p, +done, +D, +tl, +cu, +me, +hg, +h}:
          GX{ks, ms, t, T, G, os, pos, p, done, D, tl, cu, me, hg, 1n+g1, room, full, Equal.cong(C.Gw, C.Ge, x => C.seg_gr(1n+g1, n, x, stop, room, full, m, e0), g0, C.mb_crc(Words.le32_at(H2.AZ(d, Gj.ZW(z, I, N)), p), p, n, stop, Arr.AR.toArr(t), pos, Lg1.arrs(ks), ms), h)}
        case Lmb.PW{w}:
          match w:
            case Lg1.GD{+act, +q, +ks, +ms, +x, +hg, +rg}:
              GR{x, ks, ms, Equal.cong(C.Gw, C.Ge, g => C.seg_gr(1n+g1, n, g, stop, room, full, m, e0), g0, C.Gw{Lg1.xw(x, z, I, N, n, d), act, q, True{}, Lg1.arrs(ks), ms}, hg), rg}
            case Lg1.GL{+act, +q, +ks, +ms, +t, +T, +G, +os, +pos, +s, +done, +D, +hg, +cu, +mt}:
              match full:
                case True{}:
                  GR{Lg1.XL{t, pos, s, Ws.KL{}}, ks, ms, Equal.cong(C.Gw, C.Ge, g => C.seg_gr(1n+g1, n, g, stop, room, True{}, m, e0), g0, C.Gw{Lg.lwz(d, Wp.win(z, I, N), n, t, pos, s, Ws.KL{}), act, q, False{}, Lg1.arrs(ks), ms}, hg), Lg1.RL{t, T, G, os, pos, s, Ws.KL{}, done, D, {==}, cu, mt}}
                case False{}:
                  +s1 = D.pick(U32.is_eq(act, 2), (q + 1 : U32), stop)
                  +m1 = (room - D.pick(U32.is_eq(act, 1), 1, 0) : U32)
                  GET(K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, stop, C.seg_gr(1n+g1, n, g0, stop, room, False{}, m, e0), C.seg_gr(g1, n, C.gr_of(P.seg(Rr.fuel(n, C.pl_lim(e0)), Lg.lwz(d, Wp.win(z, I, N), n, t, pos, s, Ws.KL{}), C.pl_lim(e0), False{}, s1), stop, Lg1.arrs(ks), ms, m, e0), stop, m1, U32.is_eq(m1, 0), m, e0),
                    Equal.cong(C.Gw, C.Ge, g => C.seg_gr(1n+g1, n, g, stop, room, False{}, m, e0), g0, C.Gw{Lg.lwz(d, Wp.win(z, I, N), n, t, pos, s, Ws.KL{}), act, q, False{}, Lg1.arrs(ks), ms}, hg),
                    LOOP(g1, K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, ev, stop, C.gr_of(P.seg(Rr.fuel(n, C.pl_lim(e0)), Lg.lwz(d, Wp.win(z, I, N), n, t, pos, s, Ws.KL{}), C.pl_lim(e0), False{}, s1), stop, Lg1.arrs(ks), ms, m, e0), STL(K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, ev, stop, s1, ks, ms, t, T, G, os, pos, s, done, D, cu, mt), m1, U32.is_eq(m1, 0)))

# A region from its key
# ---------------------


# its first reader, over the fresh markers t0
def STA0(+z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, ev: Lg1.EV<z, I, N, n, d, Q, lim, e0, m, P, Q6>, +b: U32, +j: U32, +hbn: {Nat.is_lt(U32.to_nat(b), N) == True{} : Bool}, +oN: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +t0: Arr.D.BT, +er: {Ml.mk_arr(m, e0) == Arr.AR.toArr(t0) : Array<U32>}) -> {SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ml.mk_arr(m, e0), C.hist()) == Lg.lwz(d, Wp.win(z, I, N), n, t0, 32768, Ws.SH{As.r0(b, U32.to_nat(b), j, U32.to_nat((8 - j : U32)), Pk.Sp(Wp.win(z, I, N), U32.to_nat(b))), oN, fs, ps, False{}}, Ws.KL{}) : W.Wz}:
  match ev:
    case Lg1.EV{+hd, +h2, +hn, +hzI, +hN15, +hNd, +hN64, +hNU, +hK, +hlim, +h3, +hQ, +hQl, +em, +hm, +hh32, +hQ6, +hP, +hme, +hq, +hqp, +hPb, +hlE, +dF1, +FL, +lf, +ef, +dF2, +FD, +ld, +ed, +hh, +hF1, +hF2}:
      Equal.trans(W.Wz, SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ml.mk_arr(m, e0), C.hist()), SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Arr.AR.toArr(t0), 32768), Lg.lwz(d, Wp.win(z, I, N), n, t0, 32768, Ws.SH{As.r0(b, U32.to_nat(b), j, U32.to_nat((8 - j : U32)), Pk.Sp(Wp.win(z, I, N), U32.to_nat(b))), oN, fs, ps, False{}}, Ws.KL{}),
        Equal.cong(Array<U32>, W.Wz, a => SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, a, 32768), Ml.mk_arr(m, e0), Arr.AR.toArr(t0), er),
        Lst.STAL(z, I, N, n, d, hd, hNd, t0, 32768, b, hbn, j, oN, fs, ps))

# the fresh markers stand for W0
def CU0(+z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, ev: Lg1.EV<z, I, N, n, d, Q, lim, e0, m, P, Q6>, +hW0: {Pk.lenn(W0) == Q : Nat}, +hT0: {Tb.TW(T0, W0) == True{} : Bool}, +t0: Arr.D.BT, +hmk: {Bool.and(Arr.AR.perf(1n+e0, t0), Ln.MK(1n+e0, t0, Nat.double(m))) == True{} : Bool}) -> Lg1.CU<e0, lim, Q, T0, W0, G0, done0, D0, [], [], t0, T0, G0, W0, done0, D0>:
  match ev:
    case Lg1.EV{+hd, +h2, +hn, +hzI, +hN15, +hNd, +hN64, +hNU, +hK, +hlim, +h3, +hQ, +hQl, +em, +hm, +hh32, +hQ6, +hP, +hme, +hq, +hqp, +hPb, +hlE, +dF1, +FL, +lf, +ef, +dF2, +FD, +ld, +ed, +hh, +hF1, +hF2}:
      Lg1.CU{W0, done0, D0, Lg1.C0{{==}, {==}, {==}, {==}, {==}, {==}}, hT0, Lc.FRESH(T0, W0, hT0, 1n+e0, t0, m, Equal.trans(Nat, Nat.double(m), Q, Pk.lenn(W0), hm, Equal.sym(Nat, Pk.lenn(W0), Q, hW0)), hmk),
        Equal.trans(Bool, Nat.is_lt(Pk.lenn(W0), 1n+U32.to_nat(lim)), Nat.is_lt(Q, 1n+U32.to_nat(lim)), True{}, Equal.cong(Nat, Bool, v => Nat.is_lt(v, 1n+U32.to_nat(lim)), Pk.lenn(W0), Q, hW0), hQl),
        Equal.trans(Bool, Nat.is_lt(Pk.lenn(W0), Q), Nat.is_lt(Q, Q), False{}, Equal.cong(Nat, Bool, v => Nat.is_lt(v, Q), Pk.lenn(W0), Q, hW0), Pk.lt.irrefl(Q)),
        Lg1.P0{{==}, {==}, {==}, {==}}}

def REGN.m(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +ev: Lg1.EV<z, I, N, n, d, Q, lim, e0, m, P, Q6>, +stop: U32, +hW0: {Pk.lenn(W0) == Q : Nat}, +hT0: {Tb.TW(T0, W0) == True{} : Bool}, +b: U32, +j: U32, +hbn: {Nat.is_lt(U32.to_nat(b), N) == True{} : Bool}, +oN: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, mt: Lg1.MT<K, out, z, I, N, Q, G0, W0, 32768, Ws.SH{As.r0(b, U32.to_nat(b), j, U32.to_nat((8 - j : U32)), Pk.Sp(Wp.win(z, I, N), U32.to_nat(b))), oN, fs, ps, False{}}, done0, D0>, ma: Ln.MA(1n+e0, Nat.double(m), Ml.mk_arr(m, e0))) -> GE<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, stop, C.seg_gr(U32.to_nat(n), n, C.gr_of(P.seg(Rr.fuel(n, C.pl_lim(e0)), SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ml.mk_arr(m, e0), C.hist()), C.pl_lim(e0), False{}, stop), stop, [], [], m, e0), stop, C.CMAX(), False{}, m, e0)>:
  match ma:
    case (+t0, +pr):
      match pr:
        case (+er, +hmk):
          LOOP(U32.to_nat(n), K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, ev, stop, C.gr_of(P.seg(Rr.fuel(n, C.pl_lim(e0)), SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ml.mk_arr(m, e0), C.hist()), C.pl_lim(e0), False{}, stop), stop, [], [], m, e0),
            PXT(K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, stop, C.gr_of(P.seg(Rr.fuel(n, C.pl_lim(e0)), SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ml.mk_arr(m, e0), C.hist()), C.pl_lim(e0), False{}, stop), stop, [], [], m, e0), C.gr_of(P.seg(Rr.fuel(n, C.pl_lim(e0)), Lg.lwz(d, Wp.win(z, I, N), n, t0, 32768, Ws.SH{As.r0(b, U32.to_nat(b), j, U32.to_nat((8 - j : U32)), Pk.Sp(Wp.win(z, I, N), U32.to_nat(b))), oN, fs, ps, False{}}, Ws.KL{}), C.pl_lim(e0), False{}, stop), stop, [], [], m, e0),
              Equal.cong(W.Wz, C.Gw, x => C.gr_of(P.seg(Rr.fuel(n, C.pl_lim(e0)), x, C.pl_lim(e0), False{}, stop), stop, [], [], m, e0), SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ml.mk_arr(m, e0), C.hist()), Lg.lwz(d, Wp.win(z, I, N), n, t0, 32768, Ws.SH{As.r0(b, U32.to_nat(b), j, U32.to_nat((8 - j : U32)), Pk.Sp(Wp.win(z, I, N), U32.to_nat(b))), oN, fs, ps, False{}}, Ws.KL{}), STA0(z, I, N, n, d, Q, lim, e0, m, P, Q6, ev, b, j, hbn, oN, fs, ps, t0, er)),
              STL(K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, ev, stop, stop, [], [], t0, T0, G0, W0, 32768, Ws.SH{As.r0(b, U32.to_nat(b), j, U32.to_nat((8 - j : U32)), Pk.Sp(Wp.win(z, I, N), U32.to_nat(b))), oN, fs, ps, False{}}, done0, D0, CU0(z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, ev, hW0, hT0, t0, hmk), mt)), C.CMAX(), False{})

# Exported: the region spec_go decodes from its key (byte b, bit j), for any
# 32 KiB W0 the chain may have there (table T0)
def REGN(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +ev: Lg1.EV<z, I, N, n, d, Q, lim, e0, m, P, Q6>, +stop: U32, +hW0: {Pk.lenn(W0) == Q : Nat}, +hT0: {Tb.TW(T0, W0) == True{} : Bool}, +b: U32, +j: U32, +hbn: {Nat.is_lt(U32.to_nat(b), N) == True{} : Bool}, +oN: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, mt: Lg1.MT<K, out, z, I, N, Q, G0, W0, 32768, Ws.SH{As.r0(b, U32.to_nat(b), j, U32.to_nat((8 - j : U32)), Pk.Sp(Wp.win(z, I, N), U32.to_nat(b))), oN, fs, ps, False{}}, done0, D0>) -> GE<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, stop, C.seg_gr(U32.to_nat(n), n, C.gr_of(P.seg(Rr.fuel(n, C.pl_lim(e0)), SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ml.mk_arr(m, e0), C.hist()), C.pl_lim(e0), False{}, stop), stop, [], [], m, e0), stop, C.CMAX(), False{}, m, e0)>:
  REGN.m(K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, ev, stop, hW0, hT0, b, j, hbn, oN, fs, ps, mt, Lg1.MARR(z, I, N, n, d, Q, lim, e0, m, P, Q6, ev))
