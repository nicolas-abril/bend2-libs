# The chain takes a region over (chain.bend's accept): its reader at the
# region's end, with the CRC and count joined, satisfies the sequential
# reader's invariant (gs4's RI) for the window os that the region's bytes
# are. The window array stays abstract (O): it is what res1 resolved.
# Written by gen_lreg.py from lacc.in.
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
import ../../../gzip-frame/proof/gmf.bend as Mf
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

import ../../../crc32/crc32.bend as Crc32
import ../comb.bend as Cm
import ./lmb.bend as Lmb
import ./lpk.bend as Lpk
import ./lpc.bend as Pc
import ../../../u64/proof/word.bend as Uw

# INV before the input's end holds at it
def INVE(eof: Bool, +z: List<&2, U32>, +I: Nat, +N: Nat, +T: List<&2, Bool>, +Q: Nat, +F: List<&2, U32>, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, h: Ws.INV(0, 8n, z, I, N, False{}, T, Q, F, G, os, pos, s)) -> Ws.INV(0, 8n, z, I, N, eof, T, Q, F, G, os, pos, s):
  match eof:
    case False{}:
      h
    case True{}:
      match h:
        case (gi, h1):
          match gi:
            case (+a, g1):
              match g1:
                case (+b, +g2):
                  ((a, ({==}, g2)), h1)

# The reader at a region's end x over the window array O
def crd(+x: Lg1.Xd, O: Array<U32>, +crc: U32, +cnt: U32, +total: U32, +eof: Bool, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat) -> Rr.Rd:
  match x:
    case Lg1.XL{+t, +pos, +s, +k}:
      Rr.Rd{W.Wz{Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), O, pos, Ws.sph(s), Ws.slast(s)}, crc, cnt, total, pos, Rr.AMem{32768}, eof, Rr.RGo{}}
    case Lg1.XE{+t, +pos, +p}:
      Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, O, pos), crc, cnt, total, pos, Rr.ATrl{}, eof, Rr.RGo{}}


def RIL(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +e: Nat, +lim: U32, +G: List<&2, U32>, +os: List<&2, U32>, +done: List<&2, U32>, +D: List<&2, U32>, +eof: Bool, +crc: U32, +cnt: U32, +total: U32, +hcr: {crc == Crc32.list(0, D) : U32}, +hcn: {cnt == U32.from_nat(List.length(&2, U32, D)) : U32}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +hQ: {S.p2(15n) == Q : Nat}, +t: Arr.D.BT, +pos: U32, +s: Ws.Sp, +k: Ws.Sk, mt: Lg1.MT<K, out, z, I, N, Q, G, os, pos, s, done, D>)
    -> Sigma<&2, &2, Nat, m => R4.RI(K, crd(Lg1.XL{t, pos, s, k}, Arr.AR.toArr(Pk.packr(e, os)), crc, cnt, total, eof, z, I, N, n, d), d, z, I, N, n, eof, e, lim, Q, G, out, m)>:
  match mt:
    case Lg1.MT{+o, +tl, +o2, +pad, +B, +inv, +hpd, +hT, +hBz, +hIB, +htl, +hob, +hD, +hout, +gz, +hxm}:
      +TT = Gb.TM(pad, List.drop(&2, U32, z, B), z)
      +F = St.onto(o, St.onto(done, []))
      (Nat.add(1n, Nat.sub(N, Nat.sub(B, I))), ({==}, ({==}, (os, (pos, (s, (done, (D, (o, (tl, (o2, (pad, (B, (Ws.KL{}, ({==}, ({==}, ({==}, ((Ga.IAT(0, z, I, N, False{}, TT, Q, F, G, os, pos, s, inv), (hO, R7.INV.K(0, 8n, z, I, N, False{}, TT, Q, F, G, os, pos, s, inv))), (Mf.INV.re(0, Rr.mem_floor(pos, 32768), 8n, z, I, N, eof, TT, Q, F, G, os, pos, s, INVE(eof, z, I, N, TT, Q, F, G, os, pos, s, inv), Mf.SATM(Ws.smod(s), os, pos, 32768, Q, Equal.trans(Nat, U32.to_nat(32768), S.p2(15n), Q, Mf.U15(), hQ), hQ, Ga.IAT(0, z, I, N, False{}, TT, Q, F, G, os, pos, s, inv), Mf.INV.m(0, 8n, z, I, N, eof, TT, Q, F, G, os, pos, s, INVE(eof, z, I, N, TT, Q, F, G, os, pos, s, inv)))), (hpd, (hT, (hBz, (hIB, (htl, (hob, (hD, (hcr, (hcn, (hout, (gz, {==}))))))))))))))))))))))))))))))

def RIE(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +e: Nat, +lim: U32, +G: List<&2, U32>, +os: List<&2, U32>, +done: List<&2, U32>, +D: List<&2, U32>, +eof: Bool, +crc: U32, +cnt: U32, +total: U32, +hcr: {crc == Crc32.list(0, D) : U32}, +hcn: {cnt == U32.from_nat(List.length(&2, U32, D)) : U32}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +hQ: {S.p2(15n) == Q : Nat}, +t: Arr.D.BT, +pos: U32, +p: U32, +tl: List<&2, U32>, me: Lg1.ME<K, out, z, I, N, Q, G, os, pos, p, done, D, tl>)
    -> Sigma<&2, &2, Nat, m => R4.RI(K, crd(Lg1.XE{t, pos, p}, Arr.AR.toArr(Pk.packr(e, os)), crc, cnt, total, eof, z, I, N, n, d), d, z, I, N, n, eof, e, lim, Q, G, out, m)>:
  match me:
    case Lg1.ME{+o2, +M, +hp, +hPN, +hat, +hgk, +hD, +htl, +hob, +hout, +gz}:
      (Nat.sub(N, M), ({==}, ({==}, (M, (p, (os, (pos, (done, (D, (tl, (o2, ({==}, ({==}, (hp, (hPN, ((hat, (hO, hgk)), (hD, (hcr, (hcn, (htl, (hob, (hout, (gz, {==})))))))))))))))))))))))

# Where the chain's reader stands: at the trailer if the region stopped at
# its member's end
def nxs(s: Ws.Sp, +t: Arr.D.BT, +pos: U32) -> Lg1.Xd:
  match s:
    case Ws.SH{+r, +o, +fs, +ps, +last}:
      Lg1.XL{t, pos, Ws.SH{r, o, fs, ps, last}, Ws.KL{}}
    case Ws.SU{+r, +l1, +l2, +ts, +fin, +o, +fs, +ps, +dl1, +Lt1, +nU1, +dl2, +Lt2, +nU2}:
      Lg1.XL{t, pos, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KL{}}
    case Ws.SS{+p, +P, +bs, +fin, +o, +fs, +ps, +left}:
      Lg1.XL{t, pos, Ws.SS{p, P, bs, fin, o, fs, ps, left}, Ws.KL{}}
    case Ws.SE{+r, +o, +ps}:
      Lg1.XE{t, pos, Gsz.TB(r)}

def nxk(k: Ws.Sk, +s: Ws.Sp, +t: Arr.D.BT, +pos: U32) -> Lg1.Xd:
  match k:
    case Ws.KL{}:
      nxs(s, t, pos)
    case Ws.KF{}:
      Lg1.XL{t, pos, s, Ws.KF{}}
    case Ws.KI{}:
      Lg1.XL{t, pos, s, Ws.KI{}}

def nx(x: Lg1.Xd) -> Lg1.Xd:
  match x:
    case Lg1.XL{+t, +pos, +s, +k}:
      nxk(k, s, t, pos)
    case Lg1.XE{+t, +pos, +p}:
      Lg1.XE{t, pos, p}

def xpos(x: Lg1.Xd) -> U32:
  match x:
    case Lg1.XL{+t, +pos, +s, +k}:
      pos
    case Lg1.XE{+t, +pos, +p}:
      pos

# a region's end with its lanes resolved: the window array is O
def xo(x: Lg1.Xd, O: Array<U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat) -> W.Wz:
  match x:
    case Lg1.XL{+t, +pos, +s, +k}:
      W.Wz{Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), O, pos, Ws.wrap(k, Ws.sph(s)), Ws.slast(s)}
    case Lg1.XE{+t, +pos, +p}:
      Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, O, pos)

# acc_rd from the joined CRC and count
def ard(y: W.Wz, +cj: U32, +nj: U32, +total: U32, +eof: Bool) -> Rr.Rd:
  match y:
    case W.Wz{br, o, +pos, ph, last}:
      C.alive(Rr.mem_ph(C.ph_full(ph), br, o, pos, last, cj, nj, (total + (pos - C.hist()) : U32), eof, 32768))

def ARD.y(y: W.Wz, +c2: U32, +k: U32, +crc: U32, +cnt: U32, +total: U32, +eof: Bool) -> {C.acc_rd(y, c2, k, crc, cnt, total, eof) == ard(y, Cm.comb(crc, c2, k), (cnt + k : U32), total, eof) : Rr.Rd}:
  match y:
    case W.Wz{br, o, +pos, ph, last}:
      {==}

def ARD(y: W.Wz, +c2: U32, +k: U32, +crc: U32, +cnt: U32, +total: U32, +eof: Bool, +cj: U32, +nj: U32, +h1: {Cm.comb(crc, c2, k) == cj : U32}, +h2: {(cnt + k : U32) == nj : U32}) -> {C.acc_rd(y, c2, k, crc, cnt, total, eof) == ard(y, cj, nj, total, eof) : Rr.Rd}:
  %h1 : {C.acc_rd(y, c2, k, crc, cnt, total, eof) == ard(y, _, nj, total, eof) : Rr.Rd}
  %h2 : {C.acc_rd(y, c2, k, crc, cnt, total, eof) == ard(y, Cm.comb(crc, c2, k), _, total, eof) : Rr.Rd}
  ARD.y(y, c2, k, crc, cnt, total, eof)

def ACQ.s(s: Ws.Sp, +t: Arr.D.BT, +pos: U32, -O: Array<U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +cj: U32, +nj: U32, +total: U32, +eof: Bool)
    -> {ard(xo(Lg1.XL{t, pos, s, Ws.KL{}}, O, z, I, N, n, d), cj, nj, total, eof) == crd(nxs(s, t, pos), O, cj, nj, (total + (pos - C.hist()) : U32), eof, z, I, N, n, d) : Rr.Rd}:
  match s:
    case Ws.SH{+r, +o, +fs, +ps, +last}:
      {==}
    case Ws.SU{+r, +l1, +l2, +ts, +fin, +o, +fs, +ps, +dl1, +Lt1, +nU1, +dl2, +Lt2, +nU2}:
      {==}
    case Ws.SS{+p, +P, +bs, +fin, +o, +fs, +ps, +left}:
      {==}
    case Ws.SE{+r, +o, +ps}:
      {==}

def ACQ.r(s: Ws.Sp, +t: Arr.D.BT, +pos: U32, -O: Array<U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +cj: U32, +nj: U32, +total: U32, +eof: Bool)
    -> {ard(xo(Lg1.XL{t, pos, s, Ws.KF{}}, O, z, I, N, n, d), cj, nj, total, eof) == crd(Lg1.XL{t, pos, s, Ws.KF{}}, O, cj, nj, (total + (pos - C.hist()) : U32), eof, z, I, N, n, d) : Rr.Rd}:
  {==}

def ACQ.k(k: Ws.Sk, +s: Ws.Sp, +t: Arr.D.BT, +pos: U32, -O: Array<U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +cj: U32, +nj: U32, +total: U32, +eof: Bool)
    -> {ard(xo(Lg1.XL{t, pos, s, k}, O, z, I, N, n, d), cj, nj, total, eof) == crd(nxk(k, s, t, pos), O, cj, nj, (total + (pos - C.hist()) : U32), eof, z, I, N, n, d) : Rr.Rd}:
  match k:
    case Ws.KL{}:
      ACQ.s(s, t, pos, O, z, I, N, n, d, cj, nj, total, eof)
    case Ws.KF{}:
      ACQ.r(s, t, pos, O, z, I, N, n, d, cj, nj, total, eof)
    case Ws.KI{}:
      ACQ.r(s, t, pos, O, z, I, N, n, d, cj, nj, total, eof)

# the reader goes on from the region's end
def ACQ(x: Lg1.Xd, -O: Array<U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +cj: U32, +nj: U32, +total: U32, +eof: Bool)
    -> {ard(xo(x, O, z, I, N, n, d), cj, nj, total, eof) == crd(nx(x), O, cj, nj, (total + (xpos(x) - C.hist()) : U32), eof, z, I, N, n, d) : Rr.Rd}:
  match x:
    case Lg1.XL{+t, +pos, +s, +k}:
      ACQ.k(k, s, t, pos, O, z, I, N, n, d, cj, nj, total, eof)
    case Lg1.XE{+t, +pos, +p}:
      +total2 = (total + (pos - C.hist()) : U32)
      Equal.cong(U32, Rr.Rd, q => Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), q, n, O, pos), cj, nj, total2, pos, Rr.ATrl{}, eof, Rr.RGo{}}, (p - 0 : U32), p, Uw.sub0(p))

# Exported: the chain takes the region over: the reader at its end, its
# CRC and count those of the member's bytes D so far
def ACC(+x: Lg1.Xd, O: Array<U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +total: U32, +eof: Bool, +D1: List<&2, U32>, +qs: List<&2, C.Pc>, +D2: List<&2, U32>, +tp: List<&2, U32>, +D: List<&2, U32>, +hU: {Nat.is_lt(Pk.lenn(tp), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +eD: {D == List.append(&2, U32, D2, Lk.rev_onto(tp, [])) : List<&2, U32>}, +epk: {C.pk_loop(List.reverse(&2, C.Pc, qs), C.POk{Crc32.list(0, D1), U32.from_nat(List.length(&2, U32, D1))}) == C.POk{Crc32.list(0, D2), U32.from_nat(List.length(&2, U32, D2))} : C.Pk})
    -> {C.acc_pk(C.pk_loop(List.reverse(&2, C.Pc, qs), C.POk{Crc32.list(0, D1), U32.from_nat(List.length(&2, U32, D1))}), xo(x, O, z, I, N, n, d), Crc32.list(0, Lk.rev_onto(tp, [])), U32.from_nat(Pk.lenn(tp)), total, eof) == crd(nx(x), O, Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), (total + (xpos(x) - C.hist()) : U32), eof, z, I, N, n, d) : Rr.Rd}:
  +DT = List.append(&2, U32, D2, Lk.rev_onto(tp, []))
  %Equal.sym(C.Pk, C.pk_loop(List.reverse(&2, C.Pc, qs), C.POk{Crc32.list(0, D1), U32.from_nat(List.length(&2, U32, D1))}), C.POk{Crc32.list(0, D2), U32.from_nat(List.length(&2, U32, D2))}, epk) : {C.acc_pk(_, xo(x, O, z, I, N, n, d), Crc32.list(0, Lk.rev_onto(tp, [])), U32.from_nat(Pk.lenn(tp)), total, eof) == crd(nx(x), O, Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), (total + (xpos(x) - C.hist()) : U32), eof, z, I, N, n, d) : Rr.Rd}
  %Equal.sym(List<&2, U32>, D, DT, eD) : {C.acc_pk(C.POk{Crc32.list(0, D2), U32.from_nat(List.length(&2, U32, D2))}, xo(x, O, z, I, N, n, d), Crc32.list(0, Lk.rev_onto(tp, [])), U32.from_nat(Pk.lenn(tp)), total, eof) == crd(nx(x), O, Crc32.list(0, _), U32.from_nat(List.length(&2, U32, _)), (total + (xpos(x) - C.hist()) : U32), eof, z, I, N, n, d) : Rr.Rd}
  %ACQ(x, O, z, I, N, n, d, Crc32.list(0, DT), U32.from_nat(List.length(&2, U32, DT)), total, eof) : {C.acc_pk(C.POk{Crc32.list(0, D2), U32.from_nat(List.length(&2, U32, D2))}, xo(x, O, z, I, N, n, d), Crc32.list(0, Lk.rev_onto(tp, [])), U32.from_nat(Pk.lenn(tp)), total, eof) == _ : Rr.Rd}
  ARD(xo(x, O, z, I, N, n, d), Crc32.list(0, Lk.rev_onto(tp, [])), U32.from_nat(Pk.lenn(tp)), Crc32.list(0, D2), U32.from_nat(List.length(&2, U32, D2)), total, eof, Crc32.list(0, DT), U32.from_nat(List.length(&2, U32, DT)), Lpk.JC(D2, tp, hU), Lpk.JN(D2, tp, hU))

# the state facts at the region's end, at nx's place
def RIM(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +e: Nat, +lim: U32, +G: List<&2, U32>, +os: List<&2, U32>, +done: List<&2, U32>, +D: List<&2, U32>, +eof: Bool, +crc: U32, +cnt: U32, +total: U32, +hcr: {crc == Crc32.list(0, D) : U32}, +hcn: {cnt == U32.from_nat(List.length(&2, U32, D)) : U32}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +hQ: {S.p2(15n) == Q : Nat}, +t: Arr.D.BT, +pos: U32, +p: U32, me: Lmb.MEX<K, out, z, I, N, Q, G, os, pos, p, done, D>)
    -> Sigma<&2, &2, Nat, m => R4.RI(K, crd(Lg1.XE{t, pos, p}, Arr.AR.toArr(Pk.packr(e, os)), crc, cnt, total, eof, z, I, N, n, d), d, z, I, N, n, eof, e, lim, Q, G, out, m)>:
  match me:
    case Lmb.MEX{+tl, +m1}:
      RIE(K, out, z, I, N, n, d, Q, e, lim, G, os, done, D, eof, crc, cnt, total, hcr, hcn, hO, hQ, t, pos, p, tl, m1)

def RIN.s(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +e: Nat, +lim: U32, +G: List<&2, U32>, +os: List<&2, U32>, +done: List<&2, U32>, +D: List<&2, U32>, +eof: Bool, +crc: U32, +cnt: U32, +total: U32, +hcr: {crc == Crc32.list(0, D) : U32}, +hcn: {cnt == U32.from_nat(List.length(&2, U32, D)) : U32}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +hQ: {S.p2(15n) == Q : Nat}, +t: Arr.D.BT, +pos: U32, s: Ws.Sp, mt: Lg1.MT<K, out, z, I, N, Q, G, os, pos, s, done, D>)
    -> Sigma<&2, &2, Nat, m => R4.RI(K, crd(nxs(s, t, pos), Arr.AR.toArr(Pk.packr(e, os)), crc, cnt, total, eof, z, I, N, n, d), d, z, I, N, n, eof, e, lim, Q, G, out, m)>:
  match s:
    case Ws.SH{+r, +o, +fs, +ps, +last}:
      RIL(K, out, z, I, N, n, d, Q, e, lim, G, os, done, D, eof, crc, cnt, total, hcr, hcn, hO, hQ, t, pos, Ws.SH{r, o, fs, ps, last}, Ws.KL{}, mt)
    case Ws.SU{+r, +l1, +l2, +ts, +fin, +o, +fs, +ps, +dl1, +Lt1, +nU1, +dl2, +Lt2, +nU2}:
      RIL(K, out, z, I, N, n, d, Q, e, lim, G, os, done, D, eof, crc, cnt, total, hcr, hcn, hO, hQ, t, pos, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, Ws.KL{}, mt)
    case Ws.SS{+p, +P, +bs, +fin, +o, +fs, +ps, +left}:
      RIL(K, out, z, I, N, n, d, Q, e, lim, G, os, done, D, eof, crc, cnt, total, hcr, hcn, hO, hQ, t, pos, Ws.SS{p, P, bs, fin, o, fs, ps, left}, Ws.KL{}, mt)
    case Ws.SE{+r, +o, +ps}:
      RIM(K, out, z, I, N, n, d, Q, e, lim, G, os, done, D, eof, crc, cnt, total, hcr, hcn, hO, hQ, t, pos, Gsz.TB(r), Lmb.PEM(K, out, z, I, N, Q, G, os, pos, r, o, ps, done, D, mt))

def RIN.k(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +e: Nat, +lim: U32, +G: List<&2, U32>, +os: List<&2, U32>, +done: List<&2, U32>, +D: List<&2, U32>, +eof: Bool, +crc: U32, +cnt: U32, +total: U32, +hcr: {crc == Crc32.list(0, D) : U32}, +hcn: {cnt == U32.from_nat(List.length(&2, U32, D)) : U32}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +hQ: {S.p2(15n) == Q : Nat}, +t: Arr.D.BT, +pos: U32, +s: Ws.Sp, k: Ws.Sk, mt: Lg1.MT<K, out, z, I, N, Q, G, os, pos, s, done, D>)
    -> Sigma<&2, &2, Nat, m => R4.RI(K, crd(nxk(k, s, t, pos), Arr.AR.toArr(Pk.packr(e, os)), crc, cnt, total, eof, z, I, N, n, d), d, z, I, N, n, eof, e, lim, Q, G, out, m)>:
  match k:
    case Ws.KL{}:
      RIN.s(K, out, z, I, N, n, d, Q, e, lim, G, os, done, D, eof, crc, cnt, total, hcr, hcn, hO, hQ, t, pos, s, mt)
    case Ws.KF{}:
      RIL(K, out, z, I, N, n, d, Q, e, lim, G, os, done, D, eof, crc, cnt, total, hcr, hcn, hO, hQ, t, pos, s, Ws.KF{}, mt)
    case Ws.KI{}:
      RIL(K, out, z, I, N, n, d, Q, e, lim, G, os, done, D, eof, crc, cnt, total, hcr, hcn, hO, hQ, t, pos, s, Ws.KI{}, mt)

# A region's last chunk as the chain needs it: its pieces (qs, the bytes
# tp after the last end) for its trailers and res1, the window os it
# started over W, and the reader's invariant where it ends, in any array
# with room (2^e words) and at any total
type AX<-K: R4.Km, -out: List<&2, U32>, -z: List<&2, U32>, -I: Nat, -N: Nat, -n: U32, -d: Nat, -Q: Nat, -lim: U32, -e: Nat, -eof: Bool, -total: U32, -x: Lg1.Xd, -os: List<&2, U32>, -G: List<&2, U32>, -done: List<&2, U32>, -D: List<&2, U32>> is Data:
  AX{hat: {U32.to_nat(xpos(x)) == Pk.lenn(os) : Nat}, ri: Sigma<&2, &2, Nat, m => R4.RI(K, crd(nx(x), Arr.AR.toArr(Pk.packr(e, os)), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, eof, z, I, N, n, d), d, z, I, N, n, eof, e, lim, Q, G, out, m)>}

# Exported: a live region's end
def AXL(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +e: Nat, +lim: U32, +G: List<&2, U32>, +os: List<&2, U32>, +done: List<&2, U32>, +D: List<&2, U32>, +eof: Bool, +total: U32, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +hQ: {S.p2(15n) == Q : Nat}, +x: Lg1.Xd, +t: Arr.D.BT, +pos: U32, +s: Ws.Sp, +k: Ws.Sk, +hx: {x == Lg1.XL{t, pos, s, k} : Lg1.Xd}, +mt: Lg1.MT<K, out, z, I, N, Q, G, os, pos, s, done, D>) -> AX<K, out, z, I, N, n, d, Q, lim, e, eof, total, x, os, G, done, D>:
  %Equal.sym(Lg1.Xd, x, Lg1.XL{t, pos, s, k}, hx) : AX<K, out, z, I, N, n, d, Q, lim, e, eof, total, _, os, G, done, D>
  AX{Lg1.MTP(K, out, z, I, N, Q, G, os, pos, s, done, D, mt), RIN.k(K, out, z, I, N, n, d, Q, e, lim, G, os, done, D, eof, Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, {==}, {==}, hO, hQ, t, pos, s, k, mt)}

def MEP(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +Q: Nat, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +p: U32, +done: List<&2, U32>, +D: List<&2, U32>, +tl: List<&2, U32>, me: Lg1.ME<K, out, z, I, N, Q, G, os, pos, p, done, D, tl>) -> {U32.to_nat(pos) == Pk.lenn(os) : Nat}:
  match me:
    case Lg1.ME{+o2, +M, +hp, +hPN, +hat, +hgk, +hD, +htl, +hob, +hout, +gz}:
      hat

# Exported: a region's end at a trailer
def AXF(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +e: Nat, +lim: U32, +G: List<&2, U32>, +os: List<&2, U32>, +done: List<&2, U32>, +D: List<&2, U32>, +eof: Bool, +total: U32, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +hQ: {S.p2(15n) == Q : Nat}, +x: Lg1.Xd, +t: Arr.D.BT, +pos: U32, +p: U32, +tl: List<&2, U32>, +hx: {x == Lg1.XE{t, pos, p} : Lg1.Xd}, +me: Lg1.ME<K, out, z, I, N, Q, G, os, pos, p, done, D, tl>) -> AX<K, out, z, I, N, n, d, Q, lim, e, eof, total, x, os, G, done, D>:
  %Equal.sym(Lg1.Xd, x, Lg1.XE{t, pos, p}, hx) : AX<K, out, z, I, N, n, d, Q, lim, e, eof, total, _, os, G, done, D>
  AX{MEP(K, out, z, I, N, Q, G, os, pos, p, done, D, tl, me), RIE(K, out, z, I, N, n, d, Q, e, lim, G, os, done, D, eof, Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, {==}, {==}, hO, hQ, t, pos, p, tl, me)}

# A chunk before the region's last
# --------------------------------
# Its job has a reader of no input (ja_ck's): the chain stands there at a
# block boundary, the bit its next chunk is keyed by
def ckr(+bp: U32) -> D.Br:
  D.Br{Array.new(U32, 0n, 0), bp, bp, 0, 0}

def ckd(+bp: U32, O: Array<U32>, +pos: U32, +crc: U32, +cnt: U32, +total: U32, +eof: Bool) -> Rr.Rd:
  Rr.Rd{W.Wz{ckr(bp), O, pos, W.PHead{}, False{}}, crc, cnt, total, pos, Rr.AMem{32768}, eof, Rr.RGo{}}

# Exported: the chain takes it over: the CRC and count are those of the
# member's bytes D at its end
def ACK(+bp: U32, O: Array<U32>, +pos: U32, +total: U32, +eof: Bool, +D1: List<&2, U32>, +qs: List<&2, C.Pc>, +D2: List<&2, U32>, +tp: List<&2, U32>, +D: List<&2, U32>, +hU: {Nat.is_lt(Pk.lenn(tp), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +eD: {D == List.append(&2, U32, D2, Lk.rev_onto(tp, [])) : List<&2, U32>}, +epk: {C.pk_loop(List.reverse(&2, C.Pc, qs), C.POk{Crc32.list(0, D1), U32.from_nat(List.length(&2, U32, D1))}) == C.POk{Crc32.list(0, D2), U32.from_nat(List.length(&2, U32, D2))} : C.Pk})
    -> {C.acc_pk(C.pk_loop(List.reverse(&2, C.Pc, qs), C.POk{Crc32.list(0, D1), U32.from_nat(List.length(&2, U32, D1))}), W.Wz{ckr(bp), O, pos, W.PHead{}, False{}}, Crc32.list(0, Lk.rev_onto(tp, [])), U32.from_nat(Pk.lenn(tp)), total, eof) == ckd(bp, O, pos, Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), (total + (pos - C.hist()) : U32), eof) : Rr.Rd}:
  +DT = List.append(&2, U32, D2, Lk.rev_onto(tp, []))
  %Equal.sym(C.Pk, C.pk_loop(List.reverse(&2, C.Pc, qs), C.POk{Crc32.list(0, D1), U32.from_nat(List.length(&2, U32, D1))}), C.POk{Crc32.list(0, D2), U32.from_nat(List.length(&2, U32, D2))}, epk) : {C.acc_pk(_, W.Wz{ckr(bp), O, pos, W.PHead{}, False{}}, Crc32.list(0, Lk.rev_onto(tp, [])), U32.from_nat(Pk.lenn(tp)), total, eof) == ckd(bp, O, pos, Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), (total + (pos - C.hist()) : U32), eof) : Rr.Rd}
  %Equal.sym(List<&2, U32>, D, DT, eD) : {C.acc_pk(C.POk{Crc32.list(0, D2), U32.from_nat(List.length(&2, U32, D2))}, W.Wz{ckr(bp), O, pos, W.PHead{}, False{}}, Crc32.list(0, Lk.rev_onto(tp, [])), U32.from_nat(Pk.lenn(tp)), total, eof) == ckd(bp, O, pos, Crc32.list(0, _), U32.from_nat(List.length(&2, U32, _)), (total + (pos - C.hist()) : U32), eof) : Rr.Rd}
  ARD(W.Wz{ckr(bp), O, pos, W.PHead{}, False{}}, Crc32.list(0, Lk.rev_onto(tp, [])), U32.from_nat(Pk.lenn(tp)), Crc32.list(0, D2), U32.from_nat(List.length(&2, U32, D2)), total, eof, Crc32.list(0, DT), U32.from_nat(List.length(&2, U32, DT)), Lpk.JC(D2, tp, hU), Lpk.JN(D2, tp, hU))
