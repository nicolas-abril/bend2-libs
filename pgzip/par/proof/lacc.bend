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

# INV before the input's end holds at it
def INVE(eof: Bool, +z: List<&2, U32>, +I: Nat, +N: Nat, +T: List<&2, Bool>, +Q: Nat, +F: List<&2, U32>, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, h: Ws.INV(8n, z, I, N, False{}, T, Q, F, G, os, pos, s)) -> Ws.INV(8n, z, I, N, eof, T, Q, F, G, os, pos, s):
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
      Rr.Rd{W.Wz{Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), O, pos, Ws.sph(s), Ws.slast(s)}, crc, cnt, total, pos, Rr.AMem{}, eof, Rr.RGo{}}
    case Lg1.XE{+t, +pos, +p}:
      Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, O, pos), crc, cnt, total, pos, Rr.ATrl{}, eof, Rr.RGo{}}


def RIL(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +e: Nat, +lim: U32, +G: List<&2, U32>, +os: List<&2, U32>, +done: List<&2, U32>, +D: List<&2, U32>, +eof: Bool, +crc: U32, +cnt: U32, +total: U32, +hcr: {crc == Crc32.list(0, D) : U32}, +hcn: {cnt == U32.from_nat(List.length(&2, U32, D)) : U32}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +t: Arr.D.BT, +pos: U32, +s: Ws.Sp, +k: Ws.Sk, mt: Lg1.MT<K, out, z, I, N, Q, G, os, pos, s, done, D>)
    -> Sigma<&2, &2, Nat, m => R4.RI(K, crd(Lg1.XL{t, pos, s, k}, Arr.AR.toArr(Pk.packr(e, os)), crc, cnt, total, eof, z, I, N, n, d), d, z, I, N, n, eof, e, lim, Q, G, out, m)>:
  match mt:
    case Lg1.MT{+o, +tl, +o2, +pad, +B, +inv, +hpd, +hT, +hBz, +hIB, +htl, +hob, +hD, +hout, +gz}:
      +TT = Gb.TM(pad, List.drop(&2, U32, z, B), z)
      +F = St.onto(o, St.onto(done, []))
      (Nat.add(1n, Nat.sub(N, Nat.sub(B, I))), ({==}, ({==}, (os, (pos, (s, (done, (D, (o, (tl, (o2, (pad, (B, (Ws.KL{}, ({==}, ({==}, ({==}, ((Ga.IAT(z, I, N, False{}, TT, Q, F, G, os, pos, s, inv), (hO, R7.INV.K(8n, z, I, N, False{}, TT, Q, F, G, os, pos, s, inv))), (INVE(eof, z, I, N, TT, Q, F, G, os, pos, s, inv), (hpd, (hT, (hBz, (hIB, (htl, (hob, (hD, (hcr, (hcn, (hout, (gz, {==}))))))))))))))))))))))))))))))

def RIE(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +e: Nat, +lim: U32, +G: List<&2, U32>, +os: List<&2, U32>, +done: List<&2, U32>, +D: List<&2, U32>, +eof: Bool, +crc: U32, +cnt: U32, +total: U32, +hcr: {crc == Crc32.list(0, D) : U32}, +hcn: {cnt == U32.from_nat(List.length(&2, U32, D)) : U32}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +t: Arr.D.BT, +pos: U32, +p: U32, +tl: List<&2, U32>, me: Lg1.ME<K, out, z, I, N, Q, G, os, pos, p, done, D, tl>)
    -> Sigma<&2, &2, Nat, m => R4.RI(K, crd(Lg1.XE{t, pos, p}, Arr.AR.toArr(Pk.packr(e, os)), crc, cnt, total, eof, z, I, N, n, d), d, z, I, N, n, eof, e, lim, Q, G, out, m)>:
  match me:
    case Lg1.ME{+o2, +M, +hp, +hPN, +hat, +hgk, +hD, +htl, +hob, +hout, +gz}:
      (Nat.sub(N, M), ({==}, ({==}, (M, (p, (os, (pos, (done, (D, (tl, (o2, ({==}, ({==}, (hp, (hPN, ((hat, (hO, hgk)), (hD, (hcr, (hcn, (htl, (hob, (hout, (gz, {==})))))))))))))))))))))))
