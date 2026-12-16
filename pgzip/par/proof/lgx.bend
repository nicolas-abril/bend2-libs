# A region that met the bad trailer (lspec's GX): either its reader stopped
# at that trailer, as at any member's end (BR), or the region's last chunks
# hold the member with it and the pieces of that chunk are refused (BX: lfx's
# KE), or a chunk went past its limit (sx_of then refuses the region).
# Written by gen_lreg.py from lgx.in.
# - BADT: the bad trailer's numbers are not the data's; KB0: so the pieces
#   are refused; LHL: the limit's value; REGB: the region.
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


# Exported: the region a chain finds at its key
type GB<-K: R4.Km, -out: List<&2, U32>, -z: List<&2, U32>, -I: Nat, -N: Nat, -n: U32, -d: Nat, -Q: Nat, -lim: U32, -e0: Nat, -m: Nat, -P: Nat, -Q6: Nat, -T0: Arr.D.BT, -W0: List<&2, U32>, -G0: List<&2, U32>, -done0: List<&2, U32>, -D0: List<&2, U32>, -y: C.Ge> is Data:
  BR{x: Lg1.Xd, ks: List<&2, Lg1.Cr>, ms: List<&2, C.Mk>, hy: {y == C.Ge{Lg1.xw(x, z, I, N, n, d), Lg1.arrs(ks), ms} : C.Ge}, rg: Lg1.RG<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, x, ks, ms>}
  BX{ks: List<&2, Lg1.Cr>, T: Arr.D.BT, W: List<&2, U32>, G: List<&2, U32>, done1: List<&2, U32>, D1: List<&2, U32>, cs: Lg1.CS<e0, lim, Q, T0, W0, G0, done0, D0, ks, T, W, G, done1, D1>, hT: {Tb.TW(T, W) == True{} : Bool}, pb: U32, sz: Bool, ke: Fx.KE<T, 1n+e0, lim, W, C.POk{Crc32.list(0, D1), U32.from_nat(List.length(&2, U32, D1))}, pb, sz, ks, y>}

# The bad trailer
# ---------------

def eqf(b: Bool, +a: U32, +b1: U32, +c: U32, +d: U32, +hb: {Bool.and(U32.is_eq(d, c), U32.is_eq(b1, a)) == b : Bool}, +h: {Bool.and(U32.is_eq(a, b1), U32.is_eq(c, d)) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      +e1 = Nt.ueq(d, c, Arr.BP.and.l(U32.is_eq(d, c), U32.is_eq(b1, a), hb))
      +e2 = Nt.ueq(b1, a, Arr.BP.and.r(U32.is_eq(d, c), U32.is_eq(b1, a), hb))
      +h2 = Arr.BP.and.mk(U32.is_eq(a, b1), U32.is_eq(c, d), Lpk.UEQ(a, b1, Equal.sym(U32, b1, a, e2)), Lpk.UEQ(c, d, Equal.sym(U32, d, c, e1)))
      Equal.trans(Bool, True{}, Bool.and(U32.is_eq(a, b1), U32.is_eq(c, d)), False{}, Equal.sym(Bool, Bool.and(U32.is_eq(a, b1), U32.is_eq(c, d)), True{}, h2), h)

def badt(b: Bool, +n: Nat, +c: U32, +s: U32, +D: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +hob: {Sp.is_bytes(D) == True{} : Bool}, +hb: {b == True{} : Bool}, x: R4.NXB(b, n, c, s, D, tl, o2)) -> {Bool.and(U32.is_eq(U32.from_nat(List.length(&2, U32, D)), Rr.pick(b, s, U32.from_nat(List.length(&2, U32, D)))), U32.is_eq(Crc32.list(0, D), Rr.pick(b, c, G.crc32(D)))) == False{} : Bool}:
  match b:
    case True{}:
      %G5.CRE(D, hob) : {Bool.and(U32.is_eq(U32.from_nat(List.length(&2, U32, D)), s), U32.is_eq(_, c)) == False{} : Bool}
      eqf(Bool.and(U32.is_eq(U32.from_nat(List.length(&2, U32, D)), s), U32.is_eq(G.crc32(D), c)), c, G.crc32(D), s, U32.from_nat(List.length(&2, U32, D)), {==}, x)
    case False{}:
      Nt.clash.ft({Bool.and(U32.is_eq(U32.from_nat(List.length(&2, U32, D)), U32.from_nat(List.length(&2, U32, D))), U32.is_eq(Crc32.list(0, D), G.crc32(D))) == False{} : Bool}, hb)

def BADT(+K: R4.Km, +D: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +hob: {Sp.is_bytes(D) == True{} : Bool}, +hg: {R4.tg(K, tl) == True{} : Bool}, x: R4.NX(K, D, tl, o2)) -> {Bool.and(U32.is_eq(U32.from_nat(List.length(&2, U32, D)), R4.ts(K, tl, D)), U32.is_eq(Crc32.list(0, D), R4.tc(K, tl, D))) == False{} : Bool}:
  match K:
    case R4.KBad{+n, +c, +s}:
      badt(Nat.is_eq(Pk.lenn(tl), n), n, c, s, D, tl, o2, hob, hg, x)
    case R4.KOk{}:
      Nt.clash.ft({Bool.and(U32.is_eq(U32.from_nat(List.length(&2, U32, D)), U32.from_nat(List.length(&2, U32, D))), U32.is_eq(Crc32.list(0, D), G.crc32(D))) == False{} : Bool}, hg)
    case R4.KNo{}:
      Nt.clash.ft({Bool.and(U32.is_eq(U32.from_nat(List.length(&2, U32, D)), U32.from_nat(List.length(&2, U32, D))), U32.is_eq(Crc32.list(0, D), G.crc32(D))) == False{} : Bool}, hg)
    case R4.KDm{}:
      Nt.clash.ft({Bool.and(U32.is_eq(U32.from_nat(List.length(&2, U32, D)), U32.from_nat(List.length(&2, U32, D))), U32.is_eq(Crc32.list(0, D), G.crc32(D))) == False{} : Bool}, hg)
    case R4.KHc{}:
      Nt.clash.ft({Bool.and(U32.is_eq(U32.from_nat(List.length(&2, U32, D)), U32.from_nat(List.length(&2, U32, D))), U32.is_eq(Crc32.list(0, D), G.crc32(D))) == False{} : Bool}, hg)

# the pieces up to it are refused
def kb0(+W: List<&2, U32>, +D1: List<&2, U32>, +ms: List<&2, C.Mk>, +os: List<&2, U32>, +D: List<&2, U32>, +pos: U32, +c: U32, +s: U32, +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hU: {Nat.is_lt(Pk.lenn(os), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +h: {Bool.and(U32.is_eq(U32.from_nat(List.length(&2, U32, D)), s), U32.is_eq(Crc32.list(0, D), c)) == False{} : Bool}, k: Lpk.PKR<W, D1, ms, os, D>) -> Fx.KB<W, C.POk{Crc32.list(0, D1), U32.from_nat(List.length(&2, U32, D1))}, pos, Bool.not(U32.is_eq(U32.from_nat(List.length(&2, U32, D)), s)), Con{C.Mk{pos, c, s}, ms}, os>:
  match k:
    case Lpk.PKR{+qs, +tp, +D2, +pc, +eD, +epk}:
      +q : C.Pc = C.Pc{pos, Crc32.list(0, Lk.rev_onto(tp, [])), U32.from_nat(Pk.lenn(tp)), c, s}
      +hu2 = Nt.lelt(Pk.lenn(tp), Pk.lenn(os), Arr.C4.Nat.up(32n, 1n), Lpk.PLE(W, ms, qs, os, tp, pc), hU)
      Fx.KB{Con{q, qs}, [], Pc.R1{ms, qs, os, tp, pc, pos, c, s, hat, {==}, {==}, {==}},
        Equal.trans(C.Pk, C.pk_loop(List.reverse(&2, C.Pc, Con{q, qs}), C.POk{Crc32.list(0, D1), U32.from_nat(List.length(&2, U32, D1))}), C.pk_loop([q], C.pk_loop(List.reverse(&2, C.Pc, qs), C.POk{Crc32.list(0, D1), U32.from_nat(List.length(&2, U32, D1))})), C.PBad{pos, Bool.not(U32.is_eq(U32.from_nat(List.length(&2, U32, D)), s))}, Lpk.pk1(q, qs, C.POk{Crc32.list(0, D1), U32.from_nat(List.length(&2, U32, D1))}),
          Equal.trans(C.Pk, C.pk_loop([q], C.pk_loop(List.reverse(&2, C.Pc, qs), C.POk{Crc32.list(0, D1), U32.from_nat(List.length(&2, U32, D1))})), C.pk_loop([q], C.POk{Crc32.list(0, D2), U32.from_nat(List.length(&2, U32, D2))}), C.PBad{pos, Bool.not(U32.is_eq(U32.from_nat(List.length(&2, U32, D)), s))}, Equal.cong(C.Pk, C.Pk, p => C.pk_loop([q], p), C.pk_loop(List.reverse(&2, C.Pc, qs), C.POk{Crc32.list(0, D1), U32.from_nat(List.length(&2, U32, D1))}), C.POk{Crc32.list(0, D2), U32.from_nat(List.length(&2, U32, D2))}, epk), Lpk.PKW(pos, D2, tp, D, hu2, eD, c, s, [], h)))}

# The limit
# ---------
def s4(j: Nat) -> {U32.shln(4, j) == Arr.AR.A.pow(2n+j) : U32}:
  match j:
    case 0n:
      {==}
    case 1n+i:
      Equal.cong(U32, U32, w => U32.shl(w), U32.shln(4, i), Arr.AR.A.pow(2n+i), s4(i))

def s4n(+j: Nat, +h: {Nat.is_lt(2n+j, 32n) == True{} : Bool}) -> {U32.to_nat(U32.shln(4, j)) == Arr.AR.P2(2n+j) : Nat}:
  Equal.trans(Nat, U32.to_nat(U32.shln(4, j)), U32.to_nat(Arr.AR.A.pow(2n+j)), Arr.AR.P2(2n+j), Equal.cong(U32, Nat, w => U32.to_nat(w), U32.shln(4, j), Arr.AR.A.pow(2n+j), s4(j)), Arr.AR.pow.val(2n+j, h))

# 16 is at most 2^(2 + j) for j past 1
def p16b(+i: Nat) -> {Nat.is_lt(Arr.AR.P2(4n+i), 16n) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Arr.C4.Nat.up(4n, Arr.AR.P2(i)), Arr.C4.Nat.up(4n, 1n)), Nat.is_lt(Arr.AR.P2(i), 1n), False{}, Nt.upLt(4n, Arr.AR.P2(i), 1n), Nt.le.nlt(1n, Arr.AR.P2(i), Arr.AR.p2.pos(i)))

def p16(j: Nat, +h: {Nat.is_lt(j, 2n) == False{} : Bool}) -> {Nat.is_lt(Arr.AR.P2(2n+j), 16n) == False{} : Bool}:
  match j:
    case 0n:
      Nt.clash.ft({Nat.is_lt(Arr.AR.P2(2n), 16n) == False{} : Bool}, Equal.sym(Bool, True{}, False{}, h))
    case 1n+k:
      match k:
        case 0n:
          Nt.clash.ft({Nat.is_lt(Arr.AR.P2(3n), 16n) == False{} : Bool}, Equal.sym(Bool, True{}, False{}, h))
        case 1n+(+i):
          p16b(i)

# Exported: what 16 and the limit make
def LHL(+e0: Nat, +lim: U32, +h2: {Nat.is_lt(2n+e0, 32n) == True{} : Bool}, +h1: {Nat.is_lt(e0, 2n) == False{} : Bool}, +hlE: {C.pl_lim(e0) == lim : U32}) -> {Nat.add(16n, U32.to_nat(lim)) == Nat.double(Arr.AR.P2(1n+e0)) : Nat}:
  +X = U32.shln(4, e0)
  +ex = s4n(e0, h2)
  +h16 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(X), 16n), Nat.is_lt(Arr.AR.P2(2n+e0), 16n), False{}, Equal.cong(Nat, Bool, v => Nat.is_lt(v, 16n), U32.to_nat(X), Arr.AR.P2(2n+e0), ex), p16(e0, h1))
  %hlE : {Nat.add(16n, U32.to_nat(_)) == Nat.double(Arr.AR.P2(1n+e0)) : Nat}
  Equal.trans(Nat, Nat.add(16n, U32.to_nat(U32.sub(X, 16))), Nat.add(16n, Nat.sub(U32.to_nat(X), 16n)), Arr.AR.P2(2n+e0), Equal.cong(Nat, Nat, v => Nat.add(16n, v), U32.to_nat(U32.sub(X, 16)), Nat.sub(U32.to_nat(X), 16n), Arr.BP.U.sub(X, 16, h16)),
    Equal.trans(Nat, Nat.add(16n, Nat.sub(U32.to_nat(X), 16n)), U32.to_nat(X), Arr.AR.P2(2n+e0), Arr.V.Sub.back(U32.to_nat(X), 16n, h16), ex))

# The trailer noted
# -----------------

# the chunk with the bad end
def kc0(+K: R4.Km, +e0: Nat, +lim: U32, +T: Arr.D.BT, +W: List<&2, U32>, +done1: List<&2, U32>, +D1: List<&2, U32>, +ms: List<&2, C.Mk>, +t: Arr.D.BT, +os: List<&2, U32>, +pos: U32, +done: List<&2, U32>, +D: List<&2, U32>, +tl: List<&2, U32>, +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hr: {Bool.and(Arr.AR.perf(1n+e0, t), R.rep(T, 1n+e0, t, os)) == True{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +hU: {Nat.is_lt(Pk.lenn(os), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +h: {Bool.and(U32.is_eq(U32.from_nat(List.length(&2, U32, D)), R4.ts(K, tl, D)), U32.is_eq(Crc32.list(0, D), R4.tc(K, tl, D))) == False{} : Bool}, ps: Lg1.PS<W, done1, D1, ms, os, done, D>) -> Fx.KC<T, 1n+e0, lim, W, C.POk{Crc32.list(0, D1), U32.from_nat(List.length(&2, U32, D1))}, pos, Bool.not(U32.is_eq(U32.from_nat(List.length(&2, U32, D)), R4.ts(K, tl, D))), Con{C.Mk{pos, R4.tc(K, tl, D), R4.ts(K, tl, D)}, ms}, t, pos>:
  Fx.CG{os, kb0(W, D1, ms, os, D, pos, R4.tc(K, tl, D), R4.ts(K, tl, D), hat, hU, h, Lpk.PK(W, done1, D1, ms, os, done, D, ps)), Arr.BP.and.l(Arr.AR.perf(1n+e0, t), R.rep(T, 1n+e0, t, os), hr), Arr.BP.and.r(Arr.AR.perf(1n+e0, t), R.rep(T, 1n+e0, t, os), hr),
    Nt.le.rwb(Pk.lenn(os), Pk.lenn(os), U32.to_nat(pos), Equal.sym(Nat, U32.to_nat(pos), Pk.lenn(os), hat), Nt.le.refl(Pk.lenn(os))), Nt.le.rw(U32.to_nat(pos), Pk.lenn(os), U32.to_nat(lim), hat, hO)}

def kg0(+K: R4.Km, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +lim: U32, +e0: Nat, +T: Arr.D.BT, +W: List<&2, U32>, +D1: List<&2, U32>, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, +t: Arr.D.BT, +pos: U32, +D: List<&2, U32>, +tl: List<&2, U32>, +q: U32, e: Bool, -g: C.Gw, +hg: {g == C.Gw{W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(Gj.ZW(z, I, N), []))), q, n, 0, 0}, Arr.AR.toArr(t), pos, C.mb_ph(e), False{}}, 3, U32.shln(q, 3n), e, Lg1.arrs(ks), Con{C.Mk{pos, R4.tc(K, tl, D), R4.ts(K, tl, D)}, ms}} : C.Gw}, kc: Fx.KC<T, 1n+e0, lim, W, C.POk{Crc32.list(0, D1), U32.from_nat(List.length(&2, U32, D1))}, pos, Bool.not(U32.is_eq(U32.from_nat(List.length(&2, U32, D)), R4.ts(K, tl, D))), Con{C.Mk{pos, R4.tc(K, tl, D), R4.ts(K, tl, D)}, ms}, t, pos>) -> Fx.KG<T, 1n+e0, lim, W, C.POk{Crc32.list(0, D1), U32.from_nat(List.length(&2, U32, D1))}, pos, Bool.not(U32.is_eq(U32.from_nat(List.length(&2, U32, D)), R4.ts(K, tl, D))), ks, g>:
  match e:
    case True{}:
      Fx.GC{Pk.packr(d, Lk.rev_onto(Gj.ZW(z, I, N), [])), q, n, 0, 0, t, pos, Fg.QF{Fg.QH{}}, False{}, 3, U32.shln(q, 3n), True{}, Con{C.Mk{pos, R4.tc(K, tl, D), R4.ts(K, tl, D)}, ms}, hg, {==}, kc}
    case False{}:
      Fx.GC{Pk.packr(d, Lk.rev_onto(Gj.ZW(z, I, N), [])), q, n, 0, 0, t, pos, Fg.QH{}, False{}, 3, U32.shln(q, 3n), False{}, Con{C.Mk{pos, R4.tc(K, tl, D), R4.ts(K, tl, D)}, ms}, hg, {==}, kc}

# The region
# ----------

# a region done stays as it is
def sdn(g: Nat, +n: U32, -x: W.Wz, +act: U32, +q: U32, -cs: List<&1, C.Ck>, +ms: List<&2, C.Mk>, +stop: U32, +room: U32, +full: Bool, +l: Nat, +e: Nat) -> {C.seg_gr(g, n, C.Gw{x, act, q, True{}, cs, ms}, stop, room, full, l, e) == C.Ge{x, cs, ms} : C.Ge}:
  match g:
    case 0n:
      {==}
    case 1n+p:
      {==}


# the region stops at the trailer
def stp(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +ev: Lg1.EV<z, I, N, n, d, Q, lim, e0, m, P, Q6>, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, +t: Arr.D.BT, +T: Arr.D.BT, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +stop: U32, +done: List<&2, U32>, +D: List<&2, U32>, cu: Lg1.CU<e0, lim, Q, T0, W0, G0, done0, D0, ks, ms, t, T, G, os, done, D>, +tl: List<&2, U32>, +p: U32, me: Lg1.ME<K, out, z, I, N, Q, G, os, pos, p, done, D, tl>, +g1: Nat, +rm: U32, +full: Bool, -y: C.Ge, +hy: {y == C.seg_gr(g1, n, C.mb_crc(Words.le32_at(H2.AZ(d, Gj.ZW(z, I, N)), p), p, n, stop, Arr.AR.toArr(t), pos, Lg1.arrs(ks), ms), stop, rm, full, m, e0) : C.Ge}, +h: {C.mb_crc(Words.le32_at(H2.AZ(d, Gj.ZW(z, I, N)), p), p, n, stop, Arr.AR.toArr(t), pos, Lg1.arrs(ks), ms) == C.mb_no(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(t), pos, Lg1.arrs(ks), ms) : C.Gw}) -> GB<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, y>:
  BR{Lg1.XE{t, pos, p}, ks, ms, Equal.trans(C.Ge, y, C.seg_gr(g1, n, C.mb_crc(Words.le32_at(H2.AZ(d, Gj.ZW(z, I, N)), p), p, n, stop, Arr.AR.toArr(t), pos, Lg1.arrs(ks), ms), stop, rm, full, m, e0), C.Ge{Lg1.xw(Lg1.XE{t, pos, p}, z, I, N, n, d), Lg1.arrs(ks), ms}, hy,
      Equal.trans(C.Ge, C.seg_gr(g1, n, C.mb_crc(Words.le32_at(H2.AZ(d, Gj.ZW(z, I, N)), p), p, n, stop, Arr.AR.toArr(t), pos, Lg1.arrs(ks), ms), stop, rm, full, m, e0), C.seg_gr(g1, n, C.mb_no(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(t), pos, Lg1.arrs(ks), ms), stop, rm, full, m, e0), C.Ge{Lg1.xw(Lg1.XE{t, pos, p}, z, I, N, n, d), Lg1.arrs(ks), ms}, Equal.cong(C.Gw, C.Ge, x => C.seg_gr(g1, n, x, stop, rm, full, m, e0), C.mb_crc(Words.le32_at(H2.AZ(d, Gj.ZW(z, I, N)), p), p, n, stop, Arr.AR.toArr(t), pos, Lg1.arrs(ks), ms), C.mb_no(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(t), pos, Lg1.arrs(ks), ms), h),
        sdn(g1, n, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(t), pos), 0, (p << 3n : U32), Lg1.arrs(ks), ms, stop, rm, full, m, e0))),
    Lg1.RE{t, T, G, os, pos, p, done, D, tl, {==}, cu, me}}

def ng(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +ev: Lg1.EV<z, I, N, n, d, Q, lim, e0, m, P, Q6>, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, +t: Arr.D.BT, +T: Arr.D.BT, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +stop: U32, +done: List<&2, U32>, +D: List<&2, U32>, cu: Lg1.CU<e0, lim, Q, T0, W0, G0, done0, D0, ks, ms, t, T, G, os, done, D>, +tl: List<&2, U32>, +p: U32, me: Lg1.ME<K, out, z, I, N, Q, G, os, pos, p, done, D, tl>, +g1: Nat, +rm: U32, +full: Bool, -y: C.Ge, +hy: {y == C.seg_gr(g1, n, C.mb_crc(Words.le32_at(H2.AZ(d, Gj.ZW(z, I, N)), p), p, n, stop, Arr.AR.toArr(t), pos, Lg1.arrs(ks), ms), stop, rm, full, m, e0) : C.Ge}, +M: Nat, +hn: {U32.to_nat(n) == N : Nat}, +hp8: {U32.to_nat((p + 8 : U32)) == Nat.add(M, 8n) : Nat}, +hr: {Nat.is_lt(N, Nat.add(Nat.add(M, 8n), 4n)) == True{} : Bool}, +hU: {Nat.is_lt(Nat.add(Nat.add(M, 8n), 4n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, a: Sigma<&2, &2, U32, v => {Words.le32_at(H2.AZ(d, Gj.ZW(z, I, N)), p) == (H2.AZ(d, Gj.ZW(z, I, N)), v) : Array<U32> & U32}>, b: Sigma<&2, &2, U32, v => {Words.le32_at(H2.AZ(d, Gj.ZW(z, I, N)), (p + 4 : U32)) == (H2.AZ(d, Gj.ZW(z, I, N)), v) : Array<U32> & U32}>) -> GB<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, y>:
  match a:
    case (+crc, +hc):
      match b:
        case (+size, +hs):
          stp(K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, ev, ks, ms, t, T, G, os, pos, stop, done, D, cu, tl, p, me, g1, rm, full, y, hy, Equal.trans(C.Gw, C.mb_crc(Words.le32_at(H2.AZ(d, Gj.ZW(z, I, N)), p), p, n, stop, Arr.AR.toArr(t), pos, Lg1.arrs(ks), ms), C.mb_rd(Lmb.HRD(d, z, I, N, n, (p + 8 : U32), t, pos), p, stop, crc, size, Lg1.arrs(ks), ms), C.mb_no(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(t), pos, Lg1.arrs(ks), ms), Lmb.RDW(d, z, I, N, n, t, pos, p, stop, Lg1.arrs(ks), ms, crc, size, hc, hs),
            Equal.cong(Rr.Rd, C.Gw, r => C.mb_rd(r, p, stop, crc, size, Lg1.arrs(ks), ms), Lmb.HRD(d, z, I, N, n, (p + 8 : U32), t, pos), Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), (p + 8 : U32), n, Arr.AR.toArr(t), pos), 0, 0, 0, pos, Rr.AHdr{}, False{}, Rr.RIn{}},
              Gk.HSI.r(H2.AZ(d, Gj.ZW(z, I, N)), (p + 8 : U32), n, Nat.add(M, 8n), N, hp8, hn, hr, hU, Arr.AR.toArr(t), pos, 0, Rr.AHdr{}, Rr.RDone{}))))

def nh(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +ev: Lg1.EV<z, I, N, n, d, Q, lim, e0, m, P, Q6>, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, +t: Arr.D.BT, +T: Arr.D.BT, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +stop: U32, +done: List<&2, U32>, +D: List<&2, U32>, cu: Lg1.CU<e0, lim, Q, T0, W0, G0, done0, D0, ks, ms, t, T, G, os, done, D>, +tl: List<&2, U32>, +p: U32, me: Lg1.ME<K, out, z, I, N, Q, G, os, pos, p, done, D, tl>, +g1: Nat, +rm: U32, +full: Bool, -y: C.Ge, +hy: {y == C.seg_gr(g1, n, C.mb_crc(Words.le32_at(H2.AZ(d, Gj.ZW(z, I, N)), p), p, n, stop, Arr.AR.toArr(t), pos, Lg1.arrs(ks), ms), stop, rm, full, m, e0) : C.Ge}, +eh: Lmb.EH<z, I, N, n, d>, +M: Nat, +hp: {U32.to_nat(p) == M : Nat}, +hPN: {Nat.is_lt(N, M) == False{} : Bool}, +hr: {Nat.is_lt(N, Nat.add(Nat.add(M, 8n), 4n)) == True{} : Bool}) -> GB<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, y>:
  match eh:
    case Lmb.EH{+hd, +h2, +hn, +hzI, +hN15, +hNU, +hK}:
      ng(K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, ev, ks, ms, t, T, G, os, pos, stop, done, D, cu, tl, p, me, g1, rm, full, y, hy, M, hn, Gj.TS.p8(d, h2, N, M, Nt.lelt(Nat.add(N, 8n), Nat.add(N, 15n), Lk.Bd(d), Nt.add.le.r(N, 8n, 15n, {==}), hN15), hPN, p, hp), hr,
        Nt.lelt(Nat.add(Nat.add(M, 8n), 4n), Nat.add(N, 1536n), Arr.C4.Nat.up(32n, 1n), Lmb.HU12(N, M, hPN), hNU), Lmb.LE(Pk.packr(d, Lk.rev_onto(Gj.ZW(z, I, N), [])), p), Lmb.LE(Pk.packr(d, Lk.rev_onto(Gj.ZW(z, I, N), [])), (p + 4 : U32)))

# the region goes on after it, or not
def gon(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +ev: Lg1.EV<z, I, N, n, d, Q, lim, e0, m, P, Q6>, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, +t: Arr.D.BT, +T: Arr.D.BT, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +stop: U32, +done: List<&2, U32>, +D: List<&2, U32>, cu: Lg1.CU<e0, lim, Q, T0, W0, G0, done0, D0, ks, ms, t, T, G, os, done, D>, +tl: List<&2, U32>, +p: U32, me: Lg1.ME<K, out, z, I, N, Q, G, os, pos, p, done, D, tl>, +g1: Nat, +rm: U32, +full: Bool, -y: C.Ge, +hy: {y == C.seg_gr(g1, n, C.mb_crc(Words.le32_at(H2.AZ(d, Gj.ZW(z, I, N)), p), p, n, stop, Arr.AR.toArr(t), pos, Lg1.arrs(ks), ms), stop, rm, full, m, e0) : C.Ge}, +cc: Fl.CT<1n+e0, lim, Nat.double(Nat.double(U32.to_nat(lim))), Fg.MM()>, +he: {Nat.is_lt(1n+e0, 32n) == True{} : Bool}, +h3: {Nat.is_lt(3n+e0, 32n) == True{} : Bool}, +hL: {Nat.add(16n, U32.to_nat(lim)) == Nat.double(Arr.AR.P2(1n+e0)) : Nat}, +hlE: {C.pl_lim(e0) == lim : U32}, +W: List<&2, U32>, +done1: List<&2, U32>, +D1: List<&2, U32>, cs: Lg1.CS<e0, lim, Q, T0, W0, G0, done0, D0, ks, T, W, G, done1, D1>, +hT: {Tb.TW(T, W) == True{} : Bool}, kc: Fx.KC<T, 1n+e0, lim, W, C.POk{Crc32.list(0, D1), U32.from_nat(List.length(&2, U32, D1))}, pos, Bool.not(U32.is_eq(U32.from_nat(List.length(&2, U32, D)), R4.ts(K, tl, D))), Con{C.Mk{pos, R4.tc(K, tl, D), R4.ts(K, tl, D)}, ms}, t, pos>, +e1: {C.mb_crc(Words.le32_at(H2.AZ(d, Gj.ZW(z, I, N)), p), p, n, stop, Arr.AR.toArr(t), pos, Lg1.arrs(ks), ms) == C.mb_rd(Lmb.HRD(d, z, I, N, n, (p + 8 : U32), t, pos), p, stop, R4.tc(K, tl, D), R4.ts(K, tl, D), Lg1.arrs(ks), ms) : C.Gw}, mo: Fm.MO<Pk.packr(d, Lk.rev_onto(Gj.ZW(z, I, N), [])), t, pos, p, n, R4.tc(K, tl, D), R4.ts(K, tl, D), ks, ms, C.mb_rd(Lmb.HRD(d, z, I, N, n, (p + 8 : U32), t, pos), p, stop, R4.tc(K, tl, D), R4.ts(K, tl, D), Lg1.arrs(ks), ms)>) -> GB<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, y>:
  match mo:
    case Fm.M2{+hg}:
      stp(K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, ev, ks, ms, t, T, G, os, pos, stop, done, D, cu, tl, p, me, g1, rm, full, y, hy, Equal.trans(C.Gw, C.mb_crc(Words.le32_at(H2.AZ(d, Gj.ZW(z, I, N)), p), p, n, stop, Arr.AR.toArr(t), pos, Lg1.arrs(ks), ms), C.mb_rd(Lmb.HRD(d, z, I, N, n, (p + 8 : U32), t, pos), p, stop, R4.tc(K, tl, D), R4.ts(K, tl, D), Lg1.arrs(ks), ms), C.mb_no(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(t), pos, Lg1.arrs(ks), ms), e1, hg))
    case Fm.M1{+q, +e, +hg}:
      BX{ks, T, W, G, done1, D1, cs, hT, pos, Bool.not(U32.is_eq(U32.from_nat(List.length(&2, U32, D)), R4.ts(K, tl, D))), Fx.KET(T, 1n+e0, lim, W, C.POk{Crc32.list(0, D1), U32.from_nat(List.length(&2, U32, D1))}, pos, Bool.not(U32.is_eq(U32.from_nat(List.length(&2, U32, D)), R4.ts(K, tl, D))), ks, y, C.seg_gr(g1, n, C.mb_rd(Lmb.HRD(d, z, I, N, n, (p + 8 : U32), t, pos), p, stop, R4.tc(K, tl, D), R4.ts(K, tl, D), Lg1.arrs(ks), ms), stop, rm, full, m, e0),
        Equal.trans(C.Ge, y, C.seg_gr(g1, n, C.mb_crc(Words.le32_at(H2.AZ(d, Gj.ZW(z, I, N)), p), p, n, stop, Arr.AR.toArr(t), pos, Lg1.arrs(ks), ms), stop, rm, full, m, e0), C.seg_gr(g1, n, C.mb_rd(Lmb.HRD(d, z, I, N, n, (p + 8 : U32), t, pos), p, stop, R4.tc(K, tl, D), R4.ts(K, tl, D), Lg1.arrs(ks), ms), stop, rm, full, m, e0), hy, Equal.cong(C.Gw, C.Ge, x => C.seg_gr(g1, n, x, stop, rm, full, m, e0), C.mb_crc(Words.le32_at(H2.AZ(d, Gj.ZW(z, I, N)), p), p, n, stop, Arr.AR.toArr(t), pos, Lg1.arrs(ks), ms), C.mb_rd(Lmb.HRD(d, z, I, N, n, (p + 8 : U32), t, pos), p, stop, R4.tc(K, tl, D), R4.ts(K, tl, D), Lg1.arrs(ks), ms), e1)),
        Fx.LOOPB(g1, T, 1n+e0, lim, W, C.POk{Crc32.list(0, D1), U32.from_nat(List.length(&2, U32, D1))}, pos, Bool.not(U32.is_eq(U32.from_nat(List.length(&2, U32, D)), R4.ts(K, tl, D))), Tb.gt.b(T, 256n, W, Pk.lenn(W), hT), cc, he, h3, hL, e0, hlE, ks, n, C.mb_rd(Lmb.HRD(d, z, I, N, n, (p + 8 : U32), t, pos), p, stop, R4.tc(K, tl, D), R4.ts(K, tl, D), Lg1.arrs(ks), ms), kg0(K, z, I, N, n, d, lim, e0, T, W, D1, ks, ms, t, pos, D, tl, q, e, C.mb_rd(Lmb.HRD(d, z, I, N, n, (p + 8 : U32), t, pos), p, stop, R4.tc(K, tl, D), R4.ts(K, tl, D), Lg1.arrs(ks), ms), hg, kc), stop, rm, full, m))}

def room(b: Bool, +K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +ev: Lg1.EV<z, I, N, n, d, Q, lim, e0, m, P, Q6>, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, +t: Arr.D.BT, +T: Arr.D.BT, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +stop: U32, +done: List<&2, U32>, +D: List<&2, U32>, cu: Lg1.CU<e0, lim, Q, T0, W0, G0, done0, D0, ks, ms, t, T, G, os, done, D>, +tl: List<&2, U32>, +p: U32, me: Lg1.ME<K, out, z, I, N, Q, G, os, pos, p, done, D, tl>, +g1: Nat, +rm: U32, +full: Bool, -y: C.Ge, +hy: {y == C.seg_gr(g1, n, C.mb_crc(Words.le32_at(H2.AZ(d, Gj.ZW(z, I, N)), p), p, n, stop, Arr.AR.toArr(t), pos, Lg1.arrs(ks), ms), stop, rm, full, m, e0) : C.Ge}, +cc: Fl.CT<1n+e0, lim, Nat.double(Nat.double(U32.to_nat(lim))), Fg.MM()>, +he: {Nat.is_lt(1n+e0, 32n) == True{} : Bool}, +h3: {Nat.is_lt(3n+e0, 32n) == True{} : Bool}, +hL: {Nat.add(16n, U32.to_nat(lim)) == Nat.double(Arr.AR.P2(1n+e0)) : Nat}, +hlE: {C.pl_lim(e0) == lim : U32}, +eh: Lmb.EH<z, I, N, n, d>, +hU: {Nat.is_lt(Pk.lenn(os), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +hg: {R4.tg(K, tl) == True{} : Bool}, +o2: List<&2, U32>, +M: Nat, +hp: {U32.to_nat(p) == M : Nat}, +hPN: {Nat.is_lt(N, M) == False{} : Bool}, +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +htl: {List.drop(&2, U32, z, Nat.add(I, M)) == BL.app(Gj.T8(R4.tc(K, tl, D), R4.ts(K, tl, D)), tl) : List<&2, U32>}, +hob: {Sp.is_bytes(D) == True{} : Bool}, +gz: R4.NX(K, D, tl, o2),
    +W: List<&2, U32>, +done1: List<&2, U32>, +D1: List<&2, U32>, cs: Lg1.CS<e0, lim, Q, T0, W0, G0, done0, D0, ks, T, W, G, done1, D1>, +hT: {Tb.TW(T, W) == True{} : Bool}, +hr: {Bool.and(Arr.AR.perf(1n+e0, t), R.rep(T, 1n+e0, t, os)) == True{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, ps: Lg1.PS<W, done1, D1, ms, os, done, D>, +hb: {Nat.is_lt(N, Nat.add(Nat.add(M, 8n), 4n)) == b : Bool}) -> GB<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, y>:
  match b:
    case True{}:
      nh(K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, ev, ks, ms, t, T, G, os, pos, stop, done, D, cu, tl, p, me, g1, rm, full, y, hy, eh, M, hp, hPN, hb)
    case False{}:
      gon(K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, ev, ks, ms, t, T, G, os, pos, stop, done, D, cu, tl, p, me, g1, rm, full, y, hy, cc, he, h3, hL, hlE, W, done1, D1, cs, hT, kc0(K, e0, lim, T, W, done1, D1, ms, t, os, pos, done, D, tl, hat, hr, hO, hU, BADT(K, D, tl, o2, hob, hg, gz), ps),
        Lmb.PRD(K, z, I, N, n, d, Q, lim, e0, m, P, Q6, eh, t, pos, p, stop, Lg1.arrs(ks), ms, D, tl, M, hp, htl, hb), Fm.MBRD(Pk.packr(d, Lk.rev_onto(Gj.ZW(z, I, N), [])), t, pos, p, n, R4.tc(K, tl, D), R4.ts(K, tl, D), ks, ms, stop))

def p32(+x: U32) -> {Nat.is_lt(U32.to_nat(x), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  Nt.u.val(x)

def gxc(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +ev: Lg1.EV<z, I, N, n, d, Q, lim, e0, m, P, Q6>, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, +t: Arr.D.BT, +T: Arr.D.BT, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +stop: U32, +done: List<&2, U32>, +D: List<&2, U32>, cu: Lg1.CU<e0, lim, Q, T0, W0, G0, done0, D0, ks, ms, t, T, G, os, done, D>, +tl: List<&2, U32>, +p: U32, me: Lg1.ME<K, out, z, I, N, Q, G, os, pos, p, done, D, tl>, +g1: Nat, +rm: U32, +full: Bool, -y: C.Ge, +hy: {y == C.seg_gr(g1, n, C.mb_crc(Words.le32_at(H2.AZ(d, Gj.ZW(z, I, N)), p), p, n, stop, Arr.AR.toArr(t), pos, Lg1.arrs(ks), ms), stop, rm, full, m, e0) : C.Ge}, +h1: {Nat.is_lt(e0, 2n) == False{} : Bool}, +hg: {R4.tg(K, tl) == True{} : Bool}, +h3: {Nat.is_lt(3n+e0, 32n) == True{} : Bool}, +hlE: {C.pl_lim(e0) == lim : U32}, cu2: Lg1.CU<e0, lim, Q, T0, W0, G0, done0, D0, ks, ms, t, T, G, os, done, D>, me2: Lg1.ME<K, out, z, I, N, Q, G, os, pos, p, done, D, tl>) -> GB<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, y>:
  match cu2, me2:
    case Lg1.CU{+W, +done1, +D1, +cs, +hT, +hr, +hO, +hB, +ps}, Lg1.ME{+o2, +M, +hp, +hPN, +hat, +hgk, +hD, +htl, +hob, +hout, +gz}:
      +hL = LHL(e0, lim, Nt.lt.k(1n, 2n+e0, 32n, h3), h1, hlE)
      +he = Nt.lt.k(2n, 1n+e0, 32n, h3)
      room(Nat.is_lt(N, Nat.add(Nat.add(M, 8n), 4n)), K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, ev, ks, ms, t, T, G, os, pos, stop, done, D, cu, tl, p, me, g1, rm, full, y, hy, Fg.MKCT(1n+e0, lim, he, h3, hL), he, h3, hL, hlE, Lmb.EHE(z, I, N, n, d, Q, lim, e0, m, P, Q6, ev),
        Equal.trans(Bool, Nat.is_lt(Pk.lenn(os), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(U32.to_nat(pos), Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, v => Nat.is_lt(v, Arr.C4.Nat.up(32n, 1n)), Pk.lenn(os), U32.to_nat(pos), Equal.sym(Nat, U32.to_nat(pos), Pk.lenn(os), hat)), p32(pos)),
        hg, o2, M, hp, hPN, hat, htl, hob, gz, W, done1, D1, cs, hT, hr, hO, ps, {==})

def EV3(+z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, ev: Lg1.EV<z, I, N, n, d, Q, lim, e0, m, P, Q6>) -> {Nat.is_lt(3n+e0, 32n) == True{} : Bool}:
  match ev:
    case Lg1.EV{+hd, +h2, +hn, +hzI, +hN15, +hNd, +hN64, +hNU, +hK, +hlim, +h3, +hQ, +hQl, +em, +hm, +hh32, +hQ6, +hP, +hme, +hq, +hqp, +hPb, +hlE, +dF1, +FL, +lf, +ef, +dF2, +FD, +ld, +ed, +hh, +hF1, +hF2}:
      h3

# Exported: the region, whatever it met
def REGB(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +ev: Lg1.EV<z, I, N, n, d, Q, lim, e0, m, P, Q6>, +h1: {Nat.is_lt(e0, 2n) == False{} : Bool}, +stop: U32, -y: C.Ge, h: Lsp.GE<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, stop, y>) -> GB<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, y>:
  match h:
    case Lsp.GR{+x, +ks, +ms, +hy, +rg}:
      BR{x, ks, ms, hy, rg}
    case Lsp.GX{+ks, +ms, +t, +T, +G, +os, +pos, +p, +done, +D, +tl, +cu, +me, +hg, +g1, +rm, +full, +hy}:
      gxc(K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, ev, ks, ms, t, T, G, os, pos, stop, done, D, cu, tl, p, me, g1, rm, full, y, hy, h1, hg, EV3(z, I, N, n, d, Q, lim, e0, m, P, Q6, ev), Lsp.EVL(z, I, N, n, d, Q, lim, e0, m, P, Q6, ev), cu, me)
