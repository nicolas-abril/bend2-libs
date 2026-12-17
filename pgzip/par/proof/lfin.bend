# A region's last job (chain.bend's ja_fin): where its reader stands is the
# key the next region is taken at, and the next one's table stands for the
# region's last 32 KiB; the flag says a region may follow there, which
# needs the end reader's buffer check (chain.bend's en_ck) to pass. Written
# by gen_lreg.py from lfin.in.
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

import ./ltab.bend as Tb
import ./lacc.bend as Lac
import ./lrep.bend as Rep
import ../../../deflate/proof/wout.bend as Wo
import ../resw.bend as Rw

import ./lja.bend as Lj
import ./lnext.bend as Ln
import ./lchk.bend as Lc
import ../chk.bend as CK

# whether a phase is a block's start (en's hd)
def hdf(ph: W.Ph) -> Bool:
  match ph:
    case W.PFull{q}:
      match q:
        case W.PHead{}:
          True{}
        case r:
          False{}
    case W.PHead{}:
      True{}
    case r:
      False{}

def INM(ph: W.Ph) -> {C.in_mem(True{}, ph) == (ph, hdf(ph)) : W.Ph & Bool}:
  match ph:
    case W.PFull{q}:
      match q:
        case W.PFull{r}:
          {==}
        case W.PIn{r}:
          {==}
        case W.PEnd{}:
          {==}
        case W.PHead{}:
          {==}
        case W.PHuf{h}:
          {==}
        case W.PSto{l}:
          {==}
    case W.PIn{q}:
      {==}
    case W.PEnd{}:
      {==}
    case W.PHead{}:
      {==}
    case W.PHuf{h}:
      {==}
    case W.PSto{l}:
      {==}

def FIN(-a: Array<U32>, +bp: U32, +n: U32, +buf: U32, +cnt: U32, -o: Array<U32>, +pos: U32, ph: W.Ph, +last: Bool, +ms: List<&2, C.Mk>, -js: List<&1, C.Jt>, -w: Array<U32>, -w2: Array<U32>, +key: U32, +hd: Bool, -rest: List<&1, C.Sx>, +inb: U32, +eof: Bool, +vs: U32,
    +ok: Bool, +hc: {CK.bits_check(D.Br{a, bp, n, buf, cnt}) == (D.Br{a, bp, n, buf, cnt}, ok) : D.Br & Bool}, +nx: {Rw.next(o, pos, w, Rw.blank()) == Rw.Nt{o, w, w2} : Rw.Nt})
    -> {C.ja_fin(W.Wz{D.Br{a, bp, n, buf, cnt}, o, pos, ph, last}, Rw.blank(), ms, C.Ja{js, w, key, hd, rest}, inb, eof, vs) == C.Ja{Con{C.JOne{C.Jb{W.Wz{D.Br{a, bp, n, buf, cnt}, o, pos, ph, last}, ms, w, inb, eof, vs, key}}, js}, w2, (((bp + inb) << 3n) - cnt : U32), Bool.and(Bool.and(hdf(ph), Bool.not(last)), ok), rest} : C.Ja}:
  %nx : {C.ja_fin(W.Wz{D.Br{a, bp, n, buf, cnt}, o, pos, ph, last}, Rw.blank(), ms, C.Ja{js, w, key, hd, rest}, inb, eof, vs) == C.ja_w(C.nw_of(_, D.Br{a, bp, n, buf, cnt}, pos, ph, last), ms, js, inb, eof, vs, key, (((bp + inb) << 3n) - cnt : U32), Bool.and(Bool.and(hdf(ph), Bool.not(last)), ok), rest) : C.Ja}
  Equal.trans(C.Ja, C.ja_en(C.en_br(CK.bits_check(D.Br{a, bp, n, buf, cnt}), o, pos, ph, last, inb), Rw.blank(), ms, w, js, inb, eof, vs, key, rest), C.ja_en(C.en_br((D.Br{a, bp, n, buf, cnt}, ok), o, pos, ph, last, inb), Rw.blank(), ms, w, js, inb, eof, vs, key, rest), C.ja_w(C.nw_of(Rw.next(o, pos, w, Rw.blank()), D.Br{a, bp, n, buf, cnt}, pos, ph, last), ms, js, inb, eof, vs, key, (((bp + inb) << 3n) - cnt : U32), Bool.and(Bool.and(hdf(ph), Bool.not(last)), ok), rest),
    Equal.cong(D.Br & Bool, C.Ja, r => C.ja_en(C.en_br(r, o, pos, ph, last, inb), Rw.blank(), ms, w, js, inb, eof, vs, key, rest), CK.bits_check(D.Br{a, bp, n, buf, cnt}), (D.Br{a, bp, n, buf, cnt}, ok), hc),
    Equal.cong(W.Ph & Bool, C.Ja, p => C.ja_en(C.en_ok(C.en_hd(p, D.Br{a, bp, n, buf, cnt}, o, pos, last, inb), ok), Rw.blank(), ms, w, js, inb, eof, vs, key, rest), C.in_mem(True{}, ph), (ph, hdf(ph)), INM(ph)))

# the key after a region's end x, and whether a region may follow
def xq(+x: Lg1.Xd, +inb: U32) -> U32:
  match x:
    case Lg1.XL{+t, +pos, +s, +k}:
      (((Hb.rpos(Ws.srd(s)) + inb) << 3n) - Hb.rcnt(Ws.srd(s)) : U32)
    case Lg1.XE{+t, +pos, +p}:
      (((p + inb) << 3n) - 0 : U32)

def xh(+x: Lg1.Xd) -> Bool:
  match x:
    case Lg1.XL{+t, +pos, +s, +k}:
      Bool.and(hdf(Ws.wrap(k, Ws.sph(s))), Bool.not(Ws.slast(s)))
    case Lg1.XE{+t, +pos, +p}:
      False{}

# the buffer check at the end reader (chain.bend's en_ck): lchk's okb over
# the region's array
def xok(+x: Lg1.Xd, +z: List<&2, U32>, +I: Nat, +N: Nat, +d: Nat) -> Bool:
  match x:
    case Lg1.XL{+t, +pos, +s, +k}:
      Lc.okb(Pk.packr(d, Wp.win(z, I, N)), Hb.rpos(Ws.srd(s)), Hb.rbuf(Ws.srd(s)), Hb.rcnt(Ws.srd(s)))
    case Lg1.XE{+t, +pos, +p}:
      Lc.okb(Pk.packr(d, Lk.rev_onto(Gj.ZW(z, I, N), [])), p, 0, 0)

# the flag ja_fin leaves: a region may follow, and the check passed
# (Arr.BP.and.l / .r split it)
def xk(+x: Lg1.Xd, +z: List<&2, U32>, +I: Nat, +N: Nat, +d: Nat) -> Bool:
  Bool.and(xh(x), xok(x, z, I, N, d))

def xt(+x: Lg1.Xd) -> Arr.D.BT:
  match x:
    case Lg1.XL{+t, +pos, +s, +k}:
      t
    case Lg1.XE{+t, +pos, +p}:
      t

def FINX(x: Lg1.Xd, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +ms: List<&2, C.Mk>, +js: List<&2, Lj.Jm>, +T: Arr.D.BT, +T2: Arr.D.BT, +key: U32, +hd: Bool, -rest: List<&1, C.Sx>, +inb: U32, +eof: Bool, +vs: U32,
    +nx: {Rw.next(Arr.AR.toArr(xt(x)), Lac.xpos(x), Arr.AR.toArr(T), Rw.blank()) == Rw.Nt{Arr.AR.toArr(xt(x)), Arr.AR.toArr(T), Arr.AR.toArr(T2)} : Rw.Nt}) -> {C.ja_fin(Lg1.xw(x, z, I, N, n, d), Rw.blank(), ms, C.Ja{Lj.jts(z, Lj.ones(js)), Arr.AR.toArr(T), key, hd, rest}, inb, eof, vs) == C.Ja{Lj.jts(z, Lj.ones(Con{Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}, js})), Arr.AR.toArr(T2), xq(x, inb), xk(x, z, I, N, d), rest} : C.Ja}:
  match x:
    case Lg1.XL{+t, +pos, +s, +k}:
      FIN(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), Hb.rpos(Ws.srd(s)), n, Hb.rbuf(Ws.srd(s)), Hb.rcnt(Ws.srd(s)), Arr.AR.toArr(t), pos, Ws.wrap(k, Ws.sph(s)), Ws.slast(s), ms, Lj.jts(z, Lj.ones(js)), Arr.AR.toArr(T), Arr.AR.toArr(T2), key, hd, rest, inb, eof, vs, Lc.okb(Pk.packr(d, Wp.win(z, I, N)), Hb.rpos(Ws.srd(s)), Hb.rbuf(Ws.srd(s)), Hb.rcnt(Ws.srd(s))), Lc.BACK(Pk.packr(d, Wp.win(z, I, N)), Hb.rpos(Ws.srd(s)), n, Hb.rbuf(Ws.srd(s)), Hb.rcnt(Ws.srd(s))), nx)
    case Lg1.XE{+t, +pos, +p}:
      FIN(H2.AZ(d, Gj.ZW(z, I, N)), p, n, 0, 0, Arr.AR.toArr(t), pos, W.PEnd{}, True{}, ms, Lj.jts(z, Lj.ones(js)), Arr.AR.toArr(T), Arr.AR.toArr(T2), key, hd, rest, inb, eof, vs, Lc.okb(Pk.packr(d, Lk.rev_onto(Gj.ZW(z, I, N), [])), p, 0, 0), Lc.BACK(Pk.packr(d, Lk.rev_onto(Gj.ZW(z, I, N), [])), p, n, 0, 0), nx)

# the table of the region's last 32 KiB
def NXE(+z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, ev: Lg1.EV<z, I, N, n, d, Q, lim, e0, m, P, Q6>, +t: Arr.D.BT, +T: Arr.D.BT, +Wc: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +hTw: {Tb.TW(T, Wc) == True{} : Bool}, +hr: {Bool.and(Arr.AR.perf(1n+e0, t), Rep.rep(T, 1n+e0, t, os)) == True{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +hB: {Nat.is_lt(Pk.lenn(os), Q) == False{} : Bool}, +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}) -> Ln.NX(Wo.tk(Q, os), Arr.AR.toArr(t), Arr.AR.toArr(T), Rw.next(Arr.AR.toArr(t), pos, Arr.AR.toArr(T), Rw.blank())):
  match ev:
    case Lg1.EV{+hd, +h2, +hn, +hzI, +hN15, +hNd, +hN64, +hNU, +hK, +hlim, +h3, +hQ, +hQl, +em, +hm, +hh32, +hQ6, +hP, +hme, +hq, +hqp, +hPb, +hlE, +dF1, +FL, +lf, +ef, +dF2, +FD, +ld, +ed, +hh, +hF1, +hF2}:
      +a = Wo.tk(Q, os)
      +eL = Wo.tk.len(Q, os, hB)
      +hme2 = Equal.trans(Nat, Nat.double(m), Q, Pk.lenn(a), hm, Equal.sym(Nat, Pk.lenn(a), Q, eL))
      Lg1.NXT.b(P, hP, T, Wc, hTw, 1n+e0, h3, t, os, Q, hr, Lg1.BND(Pk.lenn(os), U32.to_nat(lim), Nat.double(Arr.AR.P2(1n+e0)), hO, hlim), m, em, hme2, hqp, pos, Lg1.OLD(Q, hh32, os, hB, pos, hat), Tb.BLANK(P, hP, hPb))

# the job, the next region's table T2 (for its window), key and flag
type FX<-x: Lg1.Xd, -z: List<&2, U32>, -I: Nat, -N: Nat, -n: U32, -d: Nat, -ms: List<&2, C.Mk>, -js: List<&2, Lj.Jm>, -T: Arr.D.BT, -key: U32, -hd: Bool, -rest: List<&1, C.Sx>, -inb: U32, -eof: Bool, -vs: U32, -W2: List<&2, U32>> is Data:
  FX{T2: Arr.D.BT, hT2: {Tb.TW(T2, W2) == True{} : Bool}, ef: {C.ja_fin(Lg1.xw(x, z, I, N, n, d), Rw.blank(), ms, C.Ja{Lj.jts(z, Lj.ones(js)), Arr.AR.toArr(T), key, hd, rest}, inb, eof, vs) == C.Ja{Lj.jts(z, Lj.ones(Con{Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}, js})), Arr.AR.toArr(T2), xq(x, inb), xk(x, z, I, N, d), rest} : C.Ja}}

def LAST.n(+x: Lg1.Xd, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +ms: List<&2, C.Mk>, +js: List<&2, Lj.Jm>, +T: Arr.D.BT, +key: U32, +hd: Bool, -rest: List<&1, C.Sx>, +inb: U32, +eof: Bool, +vs: U32, +W2: List<&2, U32>,
    nx: Ln.NX(W2, Arr.AR.toArr(xt(x)), Arr.AR.toArr(T), Rw.next(Arr.AR.toArr(xt(x)), Lac.xpos(x), Arr.AR.toArr(T), Rw.blank()))) -> FX<x, z, I, N, n, d, ms, js, T, key, hd, rest, inb, eof, vs, W2>:
  match nx:
    case (+T2, p2):
      match p2:
        case (+en, +hT2):
          FX{T2, hT2, FINX(x, z, I, N, n, d, ms, js, T, T2, key, hd, rest, inb, eof, vs, en)}

# Exported: the last job of a region that ends at x with window os
def LAST(+z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, ev: Lg1.EV<z, I, N, n, d, Q, lim, e0, m, P, Q6>, +x: Lg1.Xd, +ms: List<&2, C.Mk>, +js: List<&2, Lj.Jm>, +T: Arr.D.BT, +Wc: List<&2, U32>, +os: List<&2, U32>, +key: U32, +hd: Bool, -rest: List<&1, C.Sx>, +inb: U32, +eof: Bool, +vs: U32,
    +hTw: {Tb.TW(T, Wc) == True{} : Bool}, +hr: {Bool.and(Arr.AR.perf(1n+e0, xt(x)), Rep.rep(T, 1n+e0, xt(x), os)) == True{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +hB: {Nat.is_lt(Pk.lenn(os), Q) == False{} : Bool}, +hat: {U32.to_nat(Lac.xpos(x)) == Pk.lenn(os) : Nat})
    -> FX<x, z, I, N, n, d, ms, js, T, key, hd, rest, inb, eof, vs, Wo.tk(Q, os)>:
  LAST.n(x, z, I, N, n, d, ms, js, T, key, hd, rest, inb, eof, vs, Wo.tk(Q, os), NXE(z, I, N, n, d, Q, lim, e0, m, P, Q6, ev, xt(x), T, Wc, os, Lac.xpos(x), hTw, hr, hO, hB, hat))
