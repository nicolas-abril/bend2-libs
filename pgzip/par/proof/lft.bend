# What spec_go keeps of a region (chain.bend's sx_of, its check that no
# chunk ended past the limit), and the job of a chunk with the bad trailer.
# Written by gen_lreg.py from lft.in.
# - GOODF: a good region's chunks all fit: it counts (SGot).
# - BADF: a region with the bad trailer noted is none (SNone), or counts with
#   the chunk that holds that trailer whole.
# - BJOB: that chunk's job, resolved: pieces that pk_loop refuses; BACC:
#   accept of it is damage.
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
import ./lbad.bend as Lb


# The check
# ---------

def fitk(ks: List<&2, Lg1.Cr>, +lim: U32) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{Lg1.Cr{+t, +pos, +bp, +ms}, r}:
      Bool.and(U32.is_le(pos, lim), fitk(r, lim))

def FITC(ks: List<&2, Lg1.Cr>, +lim: U32) -> {C.fit_cs(Lg1.arrs(ks), lim) == (Lg1.arrs(ks), fitk(ks, lim)) : List<&1, C.Ck> & Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{Lg1.Cr{+t, +pos, +bp, +ms}, +r}:
      %Equal.sym(List<&1, C.Ck> & Bool, C.fit_cs(Lg1.arrs(r), lim), (Lg1.arrs(r), fitk(r, lim)), FITC(r, lim)) : {C.fit_con(_, Arr.AR.toArr(t), Rw.blank(), pos, bp, ms, lim) == (Con{C.Ck{Arr.AR.toArr(t), Rw.blank(), pos, bp, ms}, Lg1.arrs(r)}, Bool.and(U32.is_le(pos, lim), fitk(r, lim))) : List<&1, C.Ck> & Bool}
      {==}

def le.t(+pos: U32, +lim: U32, +h: {Nat.is_lt(U32.to_nat(pos), 1n+U32.to_nat(lim)) == True{} : Bool}) -> {U32.is_le(pos, lim) == True{} : Bool}:
  Equal.trans(Bool, U32.is_le(pos, lim), Bool.not(Nat.is_lt(U32.to_nat(lim), U32.to_nat(pos))), True{}, Arr.BP.U.le(pos, lim), Equal.cong(Bool, Bool, b => Bool.not(b), Nat.is_lt(U32.to_nat(lim), U32.to_nat(pos)), False{}, Nt.le.nlt(U32.to_nat(pos), U32.to_nat(lim), h)))

def le.f(+pos: U32, +lim: U32, +h: {Nat.is_lt(U32.to_nat(lim), U32.to_nat(pos)) == True{} : Bool}) -> {U32.is_le(pos, lim) == False{} : Bool}:
  Equal.trans(Bool, U32.is_le(pos, lim), Bool.not(Nat.is_lt(U32.to_nat(lim), U32.to_nat(pos))), False{}, Arr.BP.U.le(pos, lim), Equal.cong(Bool, Bool, b => Bool.not(b), Nat.is_lt(U32.to_nat(lim), U32.to_nat(pos)), True{}, h))

def and.f(b: Bool, +c: Bool, +h: {c == False{} : Bool}) -> {Bool.and(b, c) == False{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      {==}

# a chunk past the limit anywhere among them
def fit.no(J: List<&2, Lg1.Cr>, +t1: Arr.D.BT, +p1: U32, +b1: U32, +ms1: List<&2, C.Mk>, +ks: List<&2, Lg1.Cr>, +lim: U32, +h: {Nat.is_lt(U32.to_nat(lim), U32.to_nat(p1)) == True{} : Bool}) -> {fitk(Fx.app(J, Con{Lg1.Cr{t1, p1, b1, ms1}, ks}), lim) == False{} : Bool}:
  match J:
    case Nil{}:
      Equal.cong(Bool, Bool, b => Bool.and(b, fitk(ks, lim)), U32.is_le(p1, lim), False{}, le.f(p1, lim, h))
    case Con{Lg1.Cr{+t, +pos, +bp, +ms}, +r}:
      and.f(U32.is_le(pos, lim), fitk(Fx.app(r, Con{Lg1.Cr{t1, p1, b1, ms1}, ks}), lim), fit.no(r, t1, p1, b1, ms1, ks, lim, h))

# a good region's chunks
def CSF(+e0: Nat, +lim: U32, -Q: Nat, -T0: Arr.D.BT, -W0: List<&2, U32>, -G0: List<&2, U32>, -done0: List<&2, U32>, -D0: List<&2, U32>, -ks: List<&2, Lg1.Cr>, -T: Arr.D.BT, -W: List<&2, U32>, -G: List<&2, U32>, -done: List<&2, U32>, -D: List<&2, U32>, cs: Lg1.CS<e0, lim, Q, T0, W0, G0, done0, D0, ks, T, W, G, done, D>) -> {fitk(ks, lim) == True{} : Bool}:
  match cs:
    case Lg1.C0{+e1, +e2, +e3, +e4, +e5, +e6}:
      %Equal.sym(List<&2, Lg1.Cr>, ks, [], e1) : {fitk(_, lim) == True{} : Bool}
      {==}
    case Lg1.C1{+k1, +T1, +W1, +G1, +done1, +D1, +pv, +t, +pos, +bp, +ms, +os, +e1, +hr, +hat, +hO, +hB, +hT1, +ps, +nx, +e3, +e4}:
      %Equal.sym(List<&2, Lg1.Cr>, ks, Con{Lg1.Cr{t, pos, bp, ms}, k1}, e1) : {fitk(_, lim) == True{} : Bool}
      Arr.BP.and.mk(U32.is_le(pos, lim), fitk(k1, lim), le.t(pos, lim, Nt.le.rw(U32.to_nat(pos), Pk.lenn(os), U32.to_nat(lim), hat, hO)), CSF(e0, lim, Q, T0, W0, G0, done0, D0, k1, T1, W1, G1, done1, D1, pv))

# sx_of after its check
# ---------------------

def SXE(+lim: U32, +ta: Arr.D.BT, +bp: U32, +n: U32, +buf: U32, +cnt: U32, +to: Arr.D.BT, +pos: U32, +ph: Fg.Pd, +last: Bool, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, +vn: U32, +inb: U32, +eof: Bool, +vs: U32, +key: U32, +b: Bool, +h: {Bool.and(U32.is_le(pos, lim), fitk(ks, lim)) == b : Bool}) -> {C.sx_of(C.unview(C.Ge{Fg.wz(Fg.Zd{ta, bp, n, buf, cnt, to, pos, ph, last}), Lg1.arrs(ks), ms}), vn, inb, eof, vs, key, lim) == C.sx_if(b, C.Vw{Arr.AR.toArr(ta), vn, inb, eof, vs}, C.Xs{W.Wz{D.Br{Array.new(U32, 0n, 0), bp, n, buf, cnt}, Arr.AR.toArr(to), pos, Fg.phd(ph), last}, Rw.blank(), Lg1.arrs(ks), ms}, key) : C.Sx}:
  %h : {C.sx_of(C.unview(C.Ge{Fg.wz(Fg.Zd{ta, bp, n, buf, cnt, to, pos, ph, last}), Lg1.arrs(ks), ms}), vn, inb, eof, vs, key, lim) == C.sx_if(_, C.Vw{Arr.AR.toArr(ta), vn, inb, eof, vs}, C.Xs{W.Wz{D.Br{Array.new(U32, 0n, 0), bp, n, buf, cnt}, Arr.AR.toArr(to), pos, Fg.phd(ph), last}, Rw.blank(), Lg1.arrs(ks), ms}, key) : C.Sx}
  %Equal.sym(List<&1, C.Ck> & Bool, C.fit_cs(Lg1.arrs(ks), lim), (Lg1.arrs(ks), fitk(ks, lim)), FITC(ks, lim)) : {C.sx_fit(_, D.Br{Array.new(U32, 0n, 0), bp, n, buf, cnt}, Arr.AR.toArr(to), pos, Fg.phd(ph), last, Rw.blank(), ms, C.Vw{Arr.AR.toArr(ta), vn, inb, eof, vs}, key, lim) == C.sx_if(Bool.and(U32.is_le(pos, lim), fitk(ks, lim)), C.Vw{Arr.AR.toArr(ta), vn, inb, eof, vs}, C.Xs{W.Wz{D.Br{Array.new(U32, 0n, 0), bp, n, buf, cnt}, Arr.AR.toArr(to), pos, Fg.phd(ph), last}, Rw.blank(), Lg1.arrs(ks), ms}, key) : C.Sx}
  {==}

# the chunk that holds the bad trailer, whole
type DW<-T: Arr.D.BT, -e: Nat, -lim: U32, -W: List<&2, U32>, -st: C.Pk, -pb: U32, -sz: Bool, -ms: List<&2, C.Mk>, -t: Arr.D.BT, -pos: U32> is Data:
  DW{os: List<&2, U32>, k: Fx.KB<W, st, pb, sz, ms, os>, hp: {Arr.AR.perf(e, t) == True{} : Bool}, hr: {R.rep(T, e, t, os) == True{} : Bool}, hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}}

type SB<-T: Arr.D.BT, -e: Nat, -lim: U32, -W: List<&2, U32>, -st: C.Pk, -pb: U32, -sz: Bool, -ks: List<&2, Lg1.Cr>, -vn: U32, -inb: U32, -eof: Bool, -vs: U32, -key: U32, -s: C.Sx> is Data:
  SN{ta: Arr.D.BT, hs: {s == C.SNone{C.Vw{Arr.AR.toArr(ta), vn, inb, eof, vs}} : C.Sx}}
  SC{ta: Arr.D.BT, bp: U32, n: U32, buf: U32, cnt: U32, to: Arr.D.BT, pos: U32, ph: Fg.Pd, last: Bool, ms: List<&2, C.Mk>, hs: {s == C.SGot{C.Vw{Arr.AR.toArr(ta), vn, inb, eof, vs}, C.Xs{W.Wz{D.Br{Array.new(U32, 0n, 0), bp, n, buf, cnt}, Arr.AR.toArr(to), pos, Fg.phd(ph), last}, Rw.blank(), Lg1.arrs(ks), ms}, key} : C.Sx}, d: DW<T, e, lim, W, st, pb, sz, ms, to, pos>}
  SA{ta: Arr.D.BT, bp: U32, n: U32, buf: U32, cnt: U32, to: Arr.D.BT, pos: U32, ph: Fg.Pd, last: Bool, ms: List<&2, C.Mk>, J: List<&2, Lg1.Cr>, t1: Arr.D.BT, p1: U32, b1: U32, ms1: List<&2, C.Mk>, hs: {s == C.SGot{C.Vw{Arr.AR.toArr(ta), vn, inb, eof, vs}, C.Xs{W.Wz{D.Br{Array.new(U32, 0n, 0), bp, n, buf, cnt}, Arr.AR.toArr(to), pos, Fg.phd(ph), last}, Rw.blank(), Lg1.arrs(Fx.app(J, Con{Lg1.Cr{t1, p1, b1, ms1}, ks})), ms}, key} : C.Sx}, d: DW<T, e, lim, W, st, pb, sz, ms1, t1, p1>}

def bfc(b: Bool, +T: Arr.D.BT, +e: Nat, +lim: U32, +W: List<&2, U32>, +st: C.Pk, +pb: U32, +sz: Bool, +ks: List<&2, Lg1.Cr>, +ta: Arr.D.BT, +bp: U32, +n: U32, +buf: U32, +cnt: U32, +to: Arr.D.BT, +pos: U32, +ph: Fg.Pd, +last: Bool, +ms: List<&2, C.Mk>, +vn: U32, +inb: U32, +eof: Bool, +vs: U32, +key: U32, +hb: {Bool.and(U32.is_le(pos, lim), fitk(ks, lim)) == b : Bool}, d: DW<T, e, lim, W, st, pb, sz, ms, to, pos>) -> SB<T, e, lim, W, st, pb, sz, ks, vn, inb, eof, vs, key, C.sx_of(C.unview(C.Ge{Fg.wz(Fg.Zd{ta, bp, n, buf, cnt, to, pos, ph, last}), Lg1.arrs(ks), ms}), vn, inb, eof, vs, key, lim)>:
  match b:
    case True{}:
      SC{ta, bp, n, buf, cnt, to, pos, ph, last, ms, SXE(lim, ta, bp, n, buf, cnt, to, pos, ph, last, ks, ms, vn, inb, eof, vs, key, True{}, hb), d}
    case False{}:
      SN{ta, SXE(lim, ta, bp, n, buf, cnt, to, pos, ph, last, ks, ms, vn, inb, eof, vs, key, False{}, hb)}

def bfa(b: Bool, +T: Arr.D.BT, +e: Nat, +lim: U32, +W: List<&2, U32>, +st: C.Pk, +pb: U32, +sz: Bool, +ks: List<&2, Lg1.Cr>, +ta: Arr.D.BT, +bp: U32, +n: U32, +buf: U32, +cnt: U32, +to: Arr.D.BT, +pos: U32, +ph: Fg.Pd, +last: Bool, +ms: List<&2, C.Mk>, +J: List<&2, Lg1.Cr>, +t1: Arr.D.BT, +p1: U32, +b1: U32, +ms1: List<&2, C.Mk>, +vn: U32, +inb: U32, +eof: Bool, +vs: U32, +key: U32, +hb: {Bool.and(U32.is_le(pos, lim), fitk(Fx.app(J, Con{Lg1.Cr{t1, p1, b1, ms1}, ks}), lim)) == b : Bool}, d: DW<T, e, lim, W, st, pb, sz, ms1, t1, p1>) -> SB<T, e, lim, W, st, pb, sz, ks, vn, inb, eof, vs, key, C.sx_of(C.unview(C.Ge{Fg.wz(Fg.Zd{ta, bp, n, buf, cnt, to, pos, ph, last}), Lg1.arrs(Fx.app(J, Con{Lg1.Cr{t1, p1, b1, ms1}, ks})), ms}), vn, inb, eof, vs, key, lim)>:
  match b:
    case True{}:
      SA{ta, bp, n, buf, cnt, to, pos, ph, last, ms, J, t1, p1, b1, ms1, SXE(lim, ta, bp, n, buf, cnt, to, pos, ph, last, Fx.app(J, Con{Lg1.Cr{t1, p1, b1, ms1}, ks}), ms, vn, inb, eof, vs, key, True{}, hb), d}
    case False{}:
      SN{ta, SXE(lim, ta, bp, n, buf, cnt, to, pos, ph, last, Fx.app(J, Con{Lg1.Cr{t1, p1, b1, ms1}, ks}), ms, vn, inb, eof, vs, key, False{}, hb)}

# Exported: a region with the bad trailer noted
def BADF(+T: Arr.D.BT, +e: Nat, +lim: U32, +W: List<&2, U32>, +st: C.Pk, +pb: U32, +sz: Bool, +ks: List<&2, Lg1.Cr>, -y: C.Ge, +vn: U32, +inb: U32, +eof: Bool, +vs: U32, +key: U32, h: Fx.KE<T, e, lim, W, st, pb, sz, ks, y>) -> SB<T, e, lim, W, st, pb, sz, ks, vn, inb, eof, vs, key, C.sx_of(C.unview(y), vn, inb, eof, vs, key, lim)>:
  match h:
    case Fx.EC{+ta, +bp, +n, +buf, +cnt, +to, +pos, +ph, +last, +ms, +hy, Fx.DG{+os, +k, +hp, +hr, +hat, +hO}}:
      %Equal.sym(C.Ge, y, C.Ge{Fg.wz(Fg.Zd{ta, bp, n, buf, cnt, to, pos, ph, last}), Lg1.arrs(ks), ms}, hy) : SB<T, e, lim, W, st, pb, sz, ks, vn, inb, eof, vs, key, C.sx_of(C.unview(_), vn, inb, eof, vs, key, lim)>
      bfc(Bool.and(U32.is_le(pos, lim), fitk(ks, lim)), T, e, lim, W, st, pb, sz, ks, ta, bp, n, buf, cnt, to, pos, ph, last, ms, vn, inb, eof, vs, key, {==}, DW{os, k, hp, hr, hat, hO})
    case Fx.EC{+ta, +bp, +n, +buf, +cnt, +to, +pos, +ph, +last, +ms, +hy, Fx.DF{+hm}}:
      %Equal.sym(C.Ge, y, C.Ge{Fg.wz(Fg.Zd{ta, bp, n, buf, cnt, to, pos, ph, last}), Lg1.arrs(ks), ms}, hy) : SB<T, e, lim, W, st, pb, sz, ks, vn, inb, eof, vs, key, C.sx_of(C.unview(_), vn, inb, eof, vs, key, lim)>
      SN{ta, SXE(lim, ta, bp, n, buf, cnt, to, pos, ph, last, ks, ms, vn, inb, eof, vs, key, False{}, Equal.cong(Bool, Bool, b => Bool.and(b, fitk(ks, lim)), U32.is_le(pos, lim), False{}, le.f(pos, lim, hm)))}
    case Fx.EA{+ta, +bp, +n, +buf, +cnt, +to, +pos, +ph, +last, +ms, +J, +t1, +p1, +b1, +ms1, +hy, Fx.DG{+os, +k, +hp, +hr, +hat, +hO}}:
      %Equal.sym(C.Ge, y, C.Ge{Fg.wz(Fg.Zd{ta, bp, n, buf, cnt, to, pos, ph, last}), Lg1.arrs(Fx.app(J, Con{Lg1.Cr{t1, p1, b1, ms1}, ks})), ms}, hy) : SB<T, e, lim, W, st, pb, sz, ks, vn, inb, eof, vs, key, C.sx_of(C.unview(_), vn, inb, eof, vs, key, lim)>
      bfa(Bool.and(U32.is_le(pos, lim), fitk(Fx.app(J, Con{Lg1.Cr{t1, p1, b1, ms1}, ks}), lim)), T, e, lim, W, st, pb, sz, ks, ta, bp, n, buf, cnt, to, pos, ph, last, ms, J, t1, p1, b1, ms1, vn, inb, eof, vs, key, {==}, DW{os, k, hp, hr, hat, hO})
    case Fx.EA{+ta, +bp, +n, +buf, +cnt, +to, +pos, +ph, +last, +ms, +J, +t1, +p1, +b1, +ms1, +hy, Fx.DF{+hm}}:
      %Equal.sym(C.Ge, y, C.Ge{Fg.wz(Fg.Zd{ta, bp, n, buf, cnt, to, pos, ph, last}), Lg1.arrs(Fx.app(J, Con{Lg1.Cr{t1, p1, b1, ms1}, ks})), ms}, hy) : SB<T, e, lim, W, st, pb, sz, ks, vn, inb, eof, vs, key, C.sx_of(C.unview(_), vn, inb, eof, vs, key, lim)>
      SN{ta, SXE(lim, ta, bp, n, buf, cnt, to, pos, ph, last, Fx.app(J, Con{Lg1.Cr{t1, p1, b1, ms1}, ks}), ms, vn, inb, eof, vs, key, False{}, and.f(U32.is_le(pos, lim), fitk(Fx.app(J, Con{Lg1.Cr{t1, p1, b1, ms1}, ks}), lim), fit.no(J, t1, p1, b1, ms1, ks, lim, hm)))}

# A good region
# -------------

# sx_of on any live reader that stands within the limit
def GOT(+lim: U32, -a: Array<U32>, +bp: U32, +n: U32, +buf: U32, +cnt: U32, -o: Array<U32>, +pos: U32, -ph: W.Ph, +last: Bool, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, +vn: U32, +inb: U32, +eof: Bool, +vs: U32, +key: U32, +h1: {U32.is_le(pos, lim) == True{} : Bool}, +h2: {fitk(ks, lim) == True{} : Bool}) -> {C.sx_of(C.unview(C.Ge{W.Wz{D.Br{a, bp, n, buf, cnt}, o, pos, ph, last}, Lg1.arrs(ks), ms}), vn, inb, eof, vs, key, lim) == C.SGot{C.Vw{a, vn, inb, eof, vs}, C.Xs{W.Wz{D.Br{Array.new(U32, 0n, 0), bp, n, buf, cnt}, o, pos, ph, last}, Rw.blank(), Lg1.arrs(ks), ms}, key} : C.Sx}:
  %Arr.BP.and.mk(U32.is_le(pos, lim), fitk(ks, lim), h1, h2) : {C.sx_of(C.unview(C.Ge{W.Wz{D.Br{a, bp, n, buf, cnt}, o, pos, ph, last}, Lg1.arrs(ks), ms}), vn, inb, eof, vs, key, lim) == C.sx_if(_, C.Vw{a, vn, inb, eof, vs}, C.Xs{W.Wz{D.Br{Array.new(U32, 0n, 0), bp, n, buf, cnt}, o, pos, ph, last}, Rw.blank(), Lg1.arrs(ks), ms}, key) : C.Sx}
  %Equal.sym(List<&1, C.Ck> & Bool, C.fit_cs(Lg1.arrs(ks), lim), (Lg1.arrs(ks), fitk(ks, lim)), FITC(ks, lim)) : {C.sx_fit(_, D.Br{Array.new(U32, 0n, 0), bp, n, buf, cnt}, o, pos, ph, last, Rw.blank(), ms, C.Vw{a, vn, inb, eof, vs}, key, lim) == C.sx_if(Bool.and(U32.is_le(pos, lim), fitk(ks, lim)), C.Vw{a, vn, inb, eof, vs}, C.Xs{W.Wz{D.Br{Array.new(U32, 0n, 0), bp, n, buf, cnt}, o, pos, ph, last}, Rw.blank(), Lg1.arrs(ks), ms}, key) : C.Sx}
  {==}

# The bad chunk's job
# -------------------

type BJ<-st: C.Pk, -pb: U32, -sz: Bool, -j: C.Jr, -br: D.Br, -pos: U32, -ph: W.Ph, -last: Bool, -inb: U32, -eof: Bool, -vs: U32, -key: U32> is Data:
  BJ{y: Arr.D.BT, ps: List<&2, C.Pc>, c2: U32, k: U32, hj: {j == C.Jr{W.Wz{br, Arr.AR.toArr(y), pos, ph, last}, ps, c2, k, inb, eof, vs, key} : C.Jr}, hb: {C.pk_loop(ps, st) == C.PBad{pb, sz} : C.Pk}}

def bj1(-st: C.Pk, -pb: U32, -sz: Bool, +e: Nat, +os: List<&2, U32>, +qs: List<&2, C.Pc>, +tp: List<&2, U32>, +pos: U32, -br: D.Br, -ph: W.Ph, -last: Bool, +inb: U32, -eof: Bool, +vs: U32, +key: U32, -r: C.Jr, +hb: {C.pk_loop(List.reverse(&2, C.Pc, qs), st) == C.PBad{pb, sz} : C.Pk}, h: Lr1.RES(e, os, qs, tp, pos, br, ph, last, inb, eof, vs, key, r)) -> BJ<st, pb, sz, r, br, pos, ph, last, inb, eof, vs, key>:
  match h:
    case (+y, h1):
      match h1:
        case (+hy, +hj):
          BJ{y, List.reverse(&2, C.Pc, qs), Crc32.list(0, Lk.rev_onto(tp, [])), U32.from_nat(Pk.lenn(tp)), hj, hb}

# Exported: it is resolved to pieces that pk_loop refuses
def BJOB(+T: Arr.D.BT, +e: Nat, +lim: U32, +W: List<&2, U32>, +st: C.Pk, +pb: U32, +sz: Bool, +ms: List<&2, C.Mk>, +t: Arr.D.BT, +pos: U32, -br: D.Br, -ph: W.Ph, -last: Bool, +inb: U32, -eof: Bool, +vs: U32, +key: U32, +hT: {Tb.TW(T, W) == True{} : Bool}, +hW: {U32.to_nat(C.hist()) == Pk.lenn(W) : Nat}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hL: {Nat.add(16n, U32.to_nat(lim)) == Nat.double(Arr.AR.P2(e)) : Nat}, d: DW<T, e, lim, W, st, pb, sz, ms, t, pos>) -> BJ<st, pb, sz, C.res1(C.Jb{W.Wz{br, Arr.AR.toArr(t), pos, ph, last}, ms, Arr.AR.toArr(T), inb, eof, vs, key}), br, pos, ph, last, inb, eof, vs, key>:
  match d:
    case DW{+os, Fx.KB{+qs, +tp, +pc, +hb}, +hp, +hr, +hat, +hO}:
      +hl : {Nat.is_lt(3n+Pk.lenn(os), Nat.double(Arr.AR.P2(e))) == True{} : Bool} = Nt.lelt(3n+Pk.lenn(os), 3n+U32.to_nat(lim), Nat.double(Arr.AR.P2(e)), hO, Equal.trans(Bool, Nat.is_lt(3n+U32.to_nat(lim), Nat.double(Arr.AR.P2(e))), Nat.is_lt(3n+U32.to_nat(lim), Nat.add(16n, U32.to_nat(lim))), True{}, Equal.cong(Nat, Bool, v => Nat.is_lt(3n+U32.to_nat(lim), v), Nat.double(Arr.AR.P2(e)), Nat.add(16n, U32.to_nat(lim)), Equal.sym(Nat, Nat.add(16n, U32.to_nat(lim)), Nat.double(Arr.AR.P2(e)), hL)), Nt.le.addl(12n, 4n+U32.to_nat(lim))))
      bj1(st, pb, sz, e, os, qs, tp, pos, br, ph, last, inb, eof, vs, key, C.res1(C.Jb{W.Wz{br, Arr.AR.toArr(t), pos, ph, last}, ms, Arr.AR.toArr(T), inb, eof, vs, key}), hb,
        Lr1.RES1(T, Tb.gt.p(T, 256n, W, Pk.lenn(W), hT), Tb.gt.b(T, 256n, W, Pk.lenn(W), hT), W, ms, qs, os, tp, hW, pc, e, h2, t, Arr.BP.and.mk(Arr.AR.perf(e, t), R.rep(T, e, t, os), hp, hr), hl, pos, hat, br, ph, last, inb, eof, vs, key))

# the chain at the region's key: its member's CRC and count are st's
def CC(c: C.Ch, +st: C.Pk) -> Data:
  match c:
    case C.Ch{Rr.Rd{z, crc, cnt, total, from, at, eof0, s}, em, out}:
      {C.POk{crc, cnt} == st : C.Pk}

# Exported: that job taken over is damage, for whatever jobs follow (ACLB)
def BACC(c: C.Ch, +st: C.Pk, +pb: U32, +sz: Bool, y: W.Wz, +ps: List<&2, C.Pc>, +c2: U32, +k: U32, +inb: U32, +eof: Bool, +base: U32, +e: Nat, +hc: CC(c, st), +hb: {C.pk_loop(ps, st) == C.PBad{pb, sz} : C.Pk}) -> Lb.VP(C.Cb, Lb.BB, C.ac_hit(True{}, c, y, ps, c2, k, inb, eof, base, e)):
  match c:
    case C.Ch{Rr.Rd{W.Wz{br, o, +pos, ph, +last}, +crc, +cnt, +total, +from, at, +eof0, s}, +em, out}:
      +h = Equal.trans(C.Pk, C.pk_loop(ps, C.POk{crc, cnt}), C.pk_loop(ps, st), C.PBad{pb, sz}, Equal.cong(C.Pk, C.Pk, p => C.pk_loop(ps, p), C.POk{crc, cnt}, st, hc), hb)
      Lb.cbof(C.accept(C.Ch{Rr.Rd{W.Wz{br, Array.new(U32, 0n, 0), C.hist(), ph, last}, crc, cnt, total, C.hist(), at, eof0, s}, C.hist(), Con{C.Oc{o, em, (pos - em : U32)}, out}}, y, ps, c2, k, eof), Lb.ABAD(C.Ch{Rr.Rd{W.Wz{br, Array.new(U32, 0n, 0), C.hist(), ph, last}, crc, cnt, total, C.hist(), at, eof0, s}, C.hist(), Con{C.Oc{o, em, (pos - em : U32)}, out}}, y, ps, c2, k, eof, pb, sz, h), inb)

# The region of a true key
# ------------------------

# what a region that fits counts as
def gsx(x: W.Wz, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, +vn: U32, +inb: U32, +eof: Bool, +vs: U32, +key: U32) -> C.Sx:
  match x:
    case W.Wz{D.Br{a, bp, n, buf, cnt}, o, pos, ph, last}:
      C.SGot{C.Vw{a, vn, inb, eof, vs}, C.Xs{W.Wz{D.Br{Array.new(U32, 0n, 0), bp, n, buf, cnt}, o, pos, ph, last}, Rw.blank(), Lg1.arrs(ks), ms}, key}

# Exported: a good region (GS), it counts; or one with the bad trailer (GB)
type SG<-K: R4.Km, -out: List<&2, U32>, -z: List<&2, U32>, -I: Nat, -N: Nat, -n: U32, -d: Nat, -Q: Nat, -lim: U32, -e0: Nat, -m: Nat, -P: Nat, -Q6: Nat, -T0: Arr.D.BT, -W0: List<&2, U32>, -G0: List<&2, U32>, -done0: List<&2, U32>, -D0: List<&2, U32>, -vn: U32, -inb: U32, -eof: Bool, -vs: U32, -key: U32, -s: C.Sx> is Data:
  GS{x: Lg1.Xd, ks: List<&2, Lg1.Cr>, ms: List<&2, C.Mk>, hs: {s == gsx(Lg1.xw(x, z, I, N, n, d), ks, ms, vn, inb, eof, vs, key) : C.Sx}, rg: Lg1.RG<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, x, ks, ms>}
  GB{ks: List<&2, Lg1.Cr>, T: Arr.D.BT, W: List<&2, U32>, G: List<&2, U32>, done1: List<&2, U32>, D1: List<&2, U32>, cs: Lg1.CS<e0, lim, Q, T0, W0, G0, done0, D0, ks, T, W, G, done1, D1>, hT: {Tb.TW(T, W) == True{} : Bool}, pb: U32, sz: Bool, sb: SB<T, 1n+e0, lim, W, C.POk{Crc32.list(0, D1), U32.from_nat(List.length(&2, U32, D1))}, pb, sz, ks, vn, inb, eof, vs, key, s>}

def rgfit(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +x: Lg1.Xd, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, +vn: U32, +inb: U32, +eof: Bool, +vs: U32, +key: U32, rg: Lg1.RG<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, x, ks, ms>) -> {C.sx_of(C.unview(C.Ge{Lg1.xw(x, z, I, N, n, d), Lg1.arrs(ks), ms}), vn, inb, eof, vs, key, lim) == gsx(Lg1.xw(x, z, I, N, n, d), ks, ms, vn, inb, eof, vs, key) : C.Sx}:
  match rg:
    case Lg1.RL{+t, +T, +G, +os, +pos, +s, +k, +done, +D, +hx, Lg1.CU{+W, +done1, +D1, +cs, +hT, +hr, +hO, +hB, +ps}, Lg1.MT{+o, +tl, +o2, +pad, +B, +hI, +hpd, +hTT, +hBz, +hIB, +htl, +hob, +hD, +hout, +gz, +hxm}}:
      %Equal.sym(Lg1.Xd, x, Lg1.XL{t, pos, s, k}, hx) : {C.sx_of(C.unview(C.Ge{Lg1.xw(_, z, I, N, n, d), Lg1.arrs(ks), ms}), vn, inb, eof, vs, key, lim) == gsx(Lg1.xw(_, z, I, N, n, d), ks, ms, vn, inb, eof, vs, key) : C.Sx}
      GOT(lim, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), Hb.rpos(Ws.srd(s)), n, Hb.rbuf(Ws.srd(s)), Hb.rcnt(Ws.srd(s)), Arr.AR.toArr(t), pos, Ws.wrap(k, Ws.sph(s)), Ws.slast(s), ks, ms, vn, inb, eof, vs, key,
        le.t(pos, lim, Nt.le.rw(U32.to_nat(pos), Pk.lenn(os), U32.to_nat(lim), Ga.IAT(0, z, I, N, False{}, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os, pos, s, hI), hO)), CSF(e0, lim, Q, T0, W0, G0, done0, D0, ks, T, W, G, done1, D1, cs))
    case Lg1.RE{+t, +T, +G, +os, +pos, +p, +done, +D, +tl, +hx, Lg1.CU{+W, +done1, +D1, +cs, +hT, +hr, +hO, +hB, +ps}, Lg1.ME{+o2, +M, +hp, +hPN, +hat, +hgk, +hD, +htl, +hob, +hout, +gz}}:
      %Equal.sym(Lg1.Xd, x, Lg1.XE{t, pos, p}, hx) : {C.sx_of(C.unview(C.Ge{Lg1.xw(_, z, I, N, n, d), Lg1.arrs(ks), ms}), vn, inb, eof, vs, key, lim) == gsx(Lg1.xw(_, z, I, N, n, d), ks, ms, vn, inb, eof, vs, key) : C.Sx}
      GOT(lim, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), p, n, 0, 0, Arr.AR.toArr(t), pos, W.PEnd{}, True{}, ks, ms, vn, inb, eof, vs, key, le.t(pos, lim, Nt.le.rw(U32.to_nat(pos), Pk.lenn(os), U32.to_nat(lim), hat, hO)), CSF(e0, lim, Q, T0, W0, G0, done0, D0, ks, T, W, G, done1, D1, cs))

def REGS(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, -y: C.Ge, +vn: U32, +inb: U32, +eof: Bool, +vs: U32, +key: U32, h: Gx.GB<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, y>) -> SG<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, vn, inb, eof, vs, key, C.sx_of(C.unview(y), vn, inb, eof, vs, key, lim)>:
  match h:
    case Gx.BR{+x, +ks, +ms, +hy, +rg}:
      %Equal.sym(C.Ge, y, C.Ge{Lg1.xw(x, z, I, N, n, d), Lg1.arrs(ks), ms}, hy) : SG<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, vn, inb, eof, vs, key, C.sx_of(C.unview(_), vn, inb, eof, vs, key, lim)>
      GS{x, ks, ms, rgfit(K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, x, ks, ms, vn, inb, eof, vs, key, rg), rg}
    case Gx.BX{+ks, +T, +W, +G, +done1, +D1, +cs, +hT, +pb, +sz, +ke}:
      GB{ks, T, W, G, done1, D1, cs, hT, pb, sz, BADF(T, 1n+e0, lim, W, C.POk{Crc32.list(0, D1), U32.from_nat(List.length(&2, U32, D1))}, pb, sz, ks, y, vn, inb, eof, vs, key, ke)}

# Exported: what spec_go gives at a true key (bit k of the view)
def SPGK(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +ev: Lg1.EV<z, I, N, n, d, Q, lim, e0, m, P, Q6>, +h1: {Nat.is_lt(e0, 2n) == False{} : Bool}, +stop: U32, +k: U32, +inb: U32, +eof: Bool, +vs: U32, +hW0: {Pk.lenn(W0) == Q : Nat}, +hT0: {Tb.TW(T0, W0) == True{} : Bool}, +b: U32, +j: U32, +hkb: {U32.shrn(k, 3n) == b : U32}, +hkj: {U32.and(k, 7) == j : U32}, +hbn: {Nat.is_lt(U32.to_nat(b), N) == True{} : Bool}, +oN: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, mt: Lg1.MT<K, out, z, I, N, Q, G0, W0, 32768, Ws.SH{As.r0(b, U32.to_nat(b), j, U32.to_nat((8 - j : U32)), Pk.Sp(Wp.win(z, I, N), U32.to_nat(b))), oN, fs, ps, False{}}, done0, D0>) -> SG<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, n, inb, eof, vs, (U32.shln(inb, 3n) + k : U32), C.spec_go(True{}, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), k, n, inb, eof, vs, stop, m, e0)>:
  %Equal.sym(U32, U32.shrn(k, 3n), b, hkb) : SG<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, n, inb, eof, vs, (U32.shln(inb, 3n) + k : U32), C.sx_of(C.unview(C.seg_gr(U32.to_nat(n), n, C.gr_of(P.seg(Rr.fuel(n, C.pl_lim(e0)), SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), _, U32.and(k, 7), n, Ml.mk_arr(m, e0), C.hist()), C.pl_lim(e0), False{}, stop), stop, [], [], m, e0), stop, C.CMAX(), False{}, m, e0)), n, inb, eof, vs, (U32.shln(inb, 3n) + k : U32), C.pl_lim(e0))>
  %Equal.sym(U32, U32.and(k, 7), j, hkj) : SG<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, n, inb, eof, vs, (U32.shln(inb, 3n) + k : U32), C.sx_of(C.unview(C.seg_gr(U32.to_nat(n), n, C.gr_of(P.seg(Rr.fuel(n, C.pl_lim(e0)), SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, _, n, Ml.mk_arr(m, e0), C.hist()), C.pl_lim(e0), False{}, stop), stop, [], [], m, e0), stop, C.CMAX(), False{}, m, e0)), n, inb, eof, vs, (U32.shln(inb, 3n) + k : U32), C.pl_lim(e0))>
  %Equal.sym(U32, C.pl_lim(e0), lim, Lsp.EVL(z, I, N, n, d, Q, lim, e0, m, P, Q6, ev)) : SG<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, n, inb, eof, vs, (U32.shln(inb, 3n) + k : U32), C.sx_of(C.unview(C.seg_gr(U32.to_nat(n), n, C.gr_of(P.seg(Rr.fuel(n, C.pl_lim(e0)), SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ml.mk_arr(m, e0), C.hist()), C.pl_lim(e0), False{}, stop), stop, [], [], m, e0), stop, C.CMAX(), False{}, m, e0)), n, inb, eof, vs, (U32.shln(inb, 3n) + k : U32), _)>
  REGS(K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, C.seg_gr(U32.to_nat(n), n, C.gr_of(P.seg(Rr.fuel(n, C.pl_lim(e0)), SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ml.mk_arr(m, e0), C.hist()), C.pl_lim(e0), False{}, stop), stop, [], [], m, e0), stop, C.CMAX(), False{}, m, e0), n, inb, eof, vs, (U32.shln(inb, 3n) + k : U32), Gx.REGB(K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, ev, h1, stop, C.seg_gr(U32.to_nat(n), n, C.gr_of(P.seg(Rr.fuel(n, C.pl_lim(e0)), SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ml.mk_arr(m, e0), C.hist()), C.pl_lim(e0), False{}, stop), stop, [], [], m, e0), stop, C.CMAX(), False{}, m, e0), Lsp.REGN(K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, ev, stop, hW0, hT0, b, j, hbn, oN, fs, ps, mt)))
