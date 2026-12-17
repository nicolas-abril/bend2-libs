# On a valid file (PAR-PLAN.md 10, item 2: the GB case excluded). lft's
# SPGK gives a region spec_go found at a true key: good (GS) or with the
# bad trailer noted (GB, from lspec's GX). GX holds R4.tg(K, tl), false in
# the mode KOk of a gzip file, so there every such region is good: GO, the
# fields of GS. SPGO is SPGK so; NXO and MTSO are lnx3's NXS and lmt4's
# MTSP over it (the next region, the first region).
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
import ../../../crc32/crc32.bend as Crc32
import ../../../gzip-frame/proof/gs5.bend as G5
import ./lpc.bend as Pc
import ./lpk.bend as Lpk
import ./lspec.bend as Lsp
import ./lres.bend as Rs
import ./lfl.bend as Fl
import ./lfg.bend as Fg
import ./lfm.bend as Fm
import ./lfx.bend as Fx
import ../resw.bend as Rw
import ./lgx.bend as Gx
import ./lres1.bend as Lr1
import ./lft.bend as Lft
import ./lbad.bend as Lb

# Exported: a good region, as lft's GS
type GO<-K: R4.Km, -out: List<&2, U32>, -z: List<&2, U32>, -I: Nat, -N: Nat, -n: U32, -d: Nat, -Q: Nat, -lim: U32, -e0: Nat, -m: Nat, -P: Nat, -Q6: Nat, -T0: Arr.D.BT, -W0: List<&2, U32>, -G0: List<&2, U32>, -done0: List<&2, U32>, -D0: List<&2, U32>, -vn: U32, -inb: U32, -eof: Bool, -vs: U32, -key: U32, -s: C.Sx> is Data:
  GO{x: Lg1.Xd, ks: List<&2, Lg1.Cr>, ms: List<&2, C.Mk>, hs: {s == Lft.gsx(Lg1.xw(x, z, I, N, n, d), ks, ms, vn, inb, eof, vs, key) : C.Sx}, rg: Lg1.RG<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, x, ks, ms>}

# the bad trailer's mode is not KOk
def NOTG(-A: Type, +K: R4.Km, +tl: List<&2, U32>, +hk: {R4.isok(K) == True{} : Bool}, +hg: {R4.tg(K, tl) == True{} : Bool}) -> A:
  match K:
    case R4.KOk{}:
      Nt.clash.ft(A, hg)
    case R4.KNo{}:
      Nt.clash.ft(A, hk)
    case R4.KDm{}:
      Nt.clash.ft(A, hk)
    case R4.KBad{+n, +c, +s}:
      Nt.clash.ft(A, hk)
    case R4.KHc{}:
      Nt.clash.ft(A, hk)

# Exported: lspec's GE in the mode KOk is a good region
def REGO(+K: R4.Km, +hk: {R4.isok(K) == True{} : Bool}, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +stop: U32, -y: C.Ge, +vn: U32, +inb: U32, +eof: Bool, +vs: U32, +key: U32, h: Lsp.GE<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, stop, y>) -> GO<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, vn, inb, eof, vs, key, C.sx_of(C.unview(y), vn, inb, eof, vs, key, lim)>:
  match h:
    case Lsp.GR{+x, +ks, +ms, +hy, +rg}:
      %Equal.sym(C.Ge, y, C.Ge{Lg1.xw(x, z, I, N, n, d), Lg1.arrs(ks), ms}, hy) : GO<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, vn, inb, eof, vs, key, C.sx_of(C.unview(_), vn, inb, eof, vs, key, lim)>
      GO{x, ks, ms, Lft.rgfit(K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, x, ks, ms, vn, inb, eof, vs, key, rg), rg}
    case Lsp.GX{+ks, +ms, +t, +T, +G, +os, +pos, +p, +done, +D, +tl, +cu, +me, +hg, +g1, +rm, +full, +hy}:
      NOTG(GO<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, vn, inb, eof, vs, key, C.sx_of(C.unview(y), vn, inb, eof, vs, key, lim)>, K, tl, hk, hg)

# Exported: lft's SPGK in the mode KOk: the region is good
def SPGO(+K: R4.Km, +hk: {R4.isok(K) == True{} : Bool}, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +ev: Lg1.EV<z, I, N, n, d, Q, lim, e0, m, P, Q6>, +h1: {Nat.is_lt(e0, 2n) == False{} : Bool}, +stop: U32, +k: U32, +inb: U32, +eof: Bool, +vs: U32, +hW0: {Pk.lenn(W0) == Q : Nat}, +hT0: {Tb.TW(T0, W0) == True{} : Bool}, +b: U32, +j: U32, +hkb: {U32.shrn(k, 3n) == b : U32}, +hkj: {U32.and(k, 7) == j : U32}, +hbn: {Nat.is_lt(U32.to_nat(b), N) == True{} : Bool}, +oN: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, mt: Lg1.MT<K, out, z, I, N, Q, G0, W0, 32768, Ws.SH{As.r0(b, U32.to_nat(b), j, U32.to_nat((8 - j : U32)), Pk.Sp(Wp.win(z, I, N), U32.to_nat(b))), oN, fs, ps, False{}}, done0, D0>) -> GO<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, n, inb, eof, vs, (U32.shln(inb, 3n) + k : U32), C.spec_go(True{}, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), k, n, inb, eof, vs, stop, m, e0)>:
  %Equal.sym(U32, U32.shrn(k, 3n), b, hkb) : GO<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, n, inb, eof, vs, (U32.shln(inb, 3n) + k : U32), C.sx_of(C.unview(C.seg_gr(U32.to_nat(n), n, C.gr_of(P.seg(Rr.fuel(n, C.pl_lim(e0)), SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), _, U32.and(k, 7), n, Ml.mk_arr(m, e0), C.hist()), C.pl_lim(e0), False{}, stop), stop, [], [], m, e0), stop, C.CMAX(), False{}, m, e0)), n, inb, eof, vs, (U32.shln(inb, 3n) + k : U32), C.pl_lim(e0))>
  %Equal.sym(U32, U32.and(k, 7), j, hkj) : GO<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, n, inb, eof, vs, (U32.shln(inb, 3n) + k : U32), C.sx_of(C.unview(C.seg_gr(U32.to_nat(n), n, C.gr_of(P.seg(Rr.fuel(n, C.pl_lim(e0)), SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, _, n, Ml.mk_arr(m, e0), C.hist()), C.pl_lim(e0), False{}, stop), stop, [], [], m, e0), stop, C.CMAX(), False{}, m, e0)), n, inb, eof, vs, (U32.shln(inb, 3n) + k : U32), C.pl_lim(e0))>
  %Equal.sym(U32, C.pl_lim(e0), lim, Lsp.EVL(z, I, N, n, d, Q, lim, e0, m, P, Q6, ev)) : GO<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, n, inb, eof, vs, (U32.shln(inb, 3n) + k : U32), C.sx_of(C.unview(C.seg_gr(U32.to_nat(n), n, C.gr_of(P.seg(Rr.fuel(n, C.pl_lim(e0)), SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ml.mk_arr(m, e0), C.hist()), C.pl_lim(e0), False{}, stop), stop, [], [], m, e0), stop, C.CMAX(), False{}, m, e0)), n, inb, eof, vs, (U32.shln(inb, 3n) + k : U32), _)>
  REGO(K, hk, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, stop, C.seg_gr(U32.to_nat(n), n, C.gr_of(P.seg(Rr.fuel(n, C.pl_lim(e0)), SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ml.mk_arr(m, e0), C.hist()), C.pl_lim(e0), False{}, stop), stop, [], [], m, e0), stop, C.CMAX(), False{}, m, e0), n, inb, eof, vs, (U32.shln(inb, 3n) + k : U32), Lsp.REGN(K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, ev, stop, hW0, hT0, b, j, hbn, oN, fs, ps, mt))
