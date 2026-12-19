# A region made of chunks (chain.bend's seg_gr and what it calls): the model
# of its state and one segment of it. Written by gen_lreg.py from lgr.in.
# - EV: the facts that stay the same all through a region.
# - MT: where the reader is in a member's data (gs4's RM without the CRC
#   register and count): wstep's INV at a snapshot s, the member's data so
#   far D after the members before, done.
# - PS: the members' ends (Mk) inside one chunk and the bytes between them.
# - CS: the chunks put aside, each on lanes that stand for its bytes through
#   the table resw.bend's next makes of the chunk before.
# - CU: the chunk being written. RG: a region's state: in a member's data,
#   or at a trailer the view or the header after it ended the region at.
import Base
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/stream.bend as St
import ../../../deflate/SPEC.bend as Sp
import ../../../deflate/proof/hblock.bend as Hb
import ../../../deflate/proof/wput.bend as Wp
import ../../../deflate/proof/wrun.bend as Wr
import ../../../deflate/proof/wout.bend as Wo
import ../../../deflate/proof/wvb.bend as Wv
import ../../../deflate/proof/wstep.bend as Ws
import ../../../deflate/proof/whuf.bend as Wh
import ../../../deflate/wdrive.bend as Wd
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/SPEC.bend as G
import ../../../gzip-frame/proof/gsb.bend as Gb
import ../../../gzip-frame/proof/gsj.bend as Gj
import ../../../gzip-frame/proof/gch2.bend as H2
import ../../../gzip-frame/proof/gsx.bend as Gx
import ../../../gzip-frame/proof/gd6.bend as Gd6
import ../../../gzip-frame/proof/gmf.bend as Mf
import ../../../gzip-frame/proof/gsa.bend as Ga
import ../../../deflate/proof/dfsc.bend as Df
import ../find.bend as Fd
import ../../../proof-kit/gget.bend as Gg
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/array.bend as Arr
import ../../../byte-words/lists.bend as BL
import ../../../proof-kit/nat.bend as Nt
import ../../proof/seg.bend as Sg
import ../chain.bend as C
import ../seg.bend as P
import ../mark.bend as Mk
import ../resw.bend as Rw
import ./lrep.bend as R
import ./lloop.bend as Ll
import ./ltab.bend as Tb
import ./lnext.bend as Ln
import ./lseg.bend as Lg
import ./lchunk.bend as Lc
import ./lmk.bend as Lmk
import ./lmsegl.bend as Lml

# The model
# ---------

type EV<-z: List<&2, U32>, -I: Nat, -N: Nat, -n: U32, -d: Nat, -Q: Nat, -lim: U32, -e0: Nat, -m: Nat, -P: Nat, -Q6: Nat> is Data:
  EV{hd: {Nat.is_lt(d, 32n) == True{} : Bool}, h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, hn: {U32.to_nat(n) == N : Nat}, hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool},
     hN15: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, hNd: {Nat.is_lt(N, Lk.Bd(d)) == True{} : Bool}, hN64: {Nat.is_lt(Nat.add(N, 64n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, hNU: {Nat.is_lt(Nat.add(N, 1536n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, hK: {Nat.is_lt(Nat.add(N, 131072n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool},
     hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Nat.double(Arr.AR.P2(1n+e0))) == True{} : Bool}, h3: {Nat.is_lt(3n+e0, 32n) == True{} : Bool}, hQ: {S.p2(15n) == Q : Nat}, hQl: {Nat.is_lt(Q, 1n+U32.to_nat(lim)) == True{} : Bool},
     em: {16384n == m : Nat}, hm: {Nat.double(m) == Q : Nat}, hh32: {U32.to_nat(32768) == Q : Nat}, hQ6: {S.p2(16n) == Q6 : Nat}, hP: {Arr.AR.P2(16n) == P : Nat},
     hme: {Nat.is_lt(m, 1n+Arr.AR.P2(1n+e0)) == True{} : Bool}, hq: {Nat.is_lt(256n+Nat.double(m), 1n+Q6) == True{} : Bool}, hqp: {Nat.is_lt(256n+Nat.double(m), 1n+P) == True{} : Bool}, hPb: {Nat.is_lt(256n, 1n+P) == True{} : Bool}, hlE: {C.pl_lim(e0) == lim : U32},
     dF1: Nat, FL: Arr.D.BT, lf: List<&2, Nat>, ef: {St.fixlit() == lf : List<&2, Nat>}, dF2: Nat, FD: Arr.D.BT, ld: List<&2, Nat>, ed: {St.fixdst() == ld : List<&2, Nat>},
     hh: {D.fixed_rich() == D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})} : D.Hs}, hF1: {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}, hF2: {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool}}

type MT<-K: R4.Km, -out: List<&2, U32>, -z: List<&2, U32>, -I: Nat, -N: Nat, -Q: Nat, -G: List<&2, U32>, -os: List<&2, U32>, -pos: U32, -s: Ws.Sp, -done: List<&2, U32>, -D: List<&2, U32>> is Data:
  MT{o: List<&2, U32>, tl: List<&2, U32>, o2: List<&2, U32>, pad: List<&2, Bool>, B: Nat,
     hI: Ws.INV(0, 8n, z, I, N, False{}, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os, pos, s),
     hpd: {Nat.is_lt(S.blen(pad), 8n) == True{} : Bool}, hT: {Nat.is_lt(S.blen(Gb.TM(pad, List.drop(&2, U32, z, B), z)), 128n) == False{} : Bool}, hBz: {Nat.is_lt(Pk.lenn(z), B) == False{} : Bool}, hIB: {Nat.is_lt(B, I) == False{} : Bool},
     htl: {List.drop(&2, U32, z, B) == BL.app(Gj.T8(R4.tc(K, tl, o), R4.ts(K, tl, o)), tl) : List<&2, U32>}, hob: {Sp.is_bytes(o) == True{} : Bool}, hD: {Lk.lapp(os, G) == St.onto(D, St.onto(done, [])) : List<&2, U32>},
     hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, gz: R4.NX(K, o, tl, o2), hxm: {Lmk.mid(Ws.srd(s)) == False{} : Bool}}

# the members that end in a chunk (latest first), from the bytes os0 (of the
# member done0, D0) to os (done, D): bytes more, or a member's end
type PS<-os0: List<&2, U32>, -done0: List<&2, U32>, -D0: List<&2, U32>, -ms: List<&2, C.Mk>, -os: List<&2, U32>, -done: List<&2, U32>, -D: List<&2, U32>> is Data:
  P0{e1: {ms == [] : List<&2, C.Mk>}, e2: {os == os0 : List<&2, U32>}, e3: {done == done0 : List<&2, U32>}, e4: {D == D0 : List<&2, U32>}}
  PG{Y: List<&2, U32>, os1: List<&2, U32>, D1: List<&2, U32>, pv: PS<os0, done0, D0, ms, os1, done, D1>, e2: {os == Lk.lapp(Y, os1) : List<&2, U32>}, e4: {D == List.append(&2, U32, D1, Lk.rev_onto(Y, [])) : List<&2, U32>}}
  PM{ms1: List<&2, C.Mk>, pos: U32, done1: List<&2, U32>, o: List<&2, U32>, pv: PS<os0, done0, D0, ms1, os, done1, o>, hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, hob: {Sp.is_bytes(o) == True{} : Bool}, e1: {ms == Con{C.Mk{pos, G.crc32(o), U32.from_nat(List.length(&2, U32, o))}, ms1} : List<&2, C.Mk>}, e3: {done == List.append(&2, U32, done1, o) : List<&2, U32>}, e4: {D == [] : List<&2, U32>}}

type Cr is Data:
  Cr{t: Arr.D.BT, pos: U32, bp: U32, ms: List<&2, C.Mk>}

# Exported: the chunks put aside
def arrs(ks: List<&2, Cr>) -> List<&1, C.Ck>:
  match ks:
    case Nil{}:
      []
    case Con{Cr{+t, +pos, +bp, +ms}, r}:
      Con{C.Ck{Arr.AR.toArr(t), Rw.blank(), pos, bp, ms}, arrs(r)}

# the chunks ks (latest first) from the window W0 (table T0, older bytes G0)
# on; the next one is over W, table T, older bytes G
type CS<-e0: Nat, -lim: U32, -Q: Nat, -T0: Arr.D.BT, -W0: List<&2, U32>, -G0: List<&2, U32>, -done0: List<&2, U32>, -D0: List<&2, U32>, -ks: List<&2, Cr>, -T: Arr.D.BT, -W: List<&2, U32>, -G: List<&2, U32>, -done: List<&2, U32>, -D: List<&2, U32>> is Data:
  C0{e1: {ks == [] : List<&2, Cr>}, e2: {T == T0 : Arr.D.BT}, e3: {W == W0 : List<&2, U32>}, e4: {G == G0 : List<&2, U32>}, e5: {done == done0 : List<&2, U32>}, e6: {D == D0 : List<&2, U32>}}
  C1{k1: List<&2, Cr>, T1: Arr.D.BT, W1: List<&2, U32>, G1: List<&2, U32>, done1: List<&2, U32>, D1: List<&2, U32>, pv: CS<e0, lim, Q, T0, W0, G0, done0, D0, k1, T1, W1, G1, done1, D1>,
     t: Arr.D.BT, pos: U32, bp: U32, ms: List<&2, C.Mk>, os: List<&2, U32>, e1: {ks == Con{Cr{t, pos, bp, ms}, k1} : List<&2, Cr>}, hr: {Bool.and(Arr.AR.perf(1n+e0, t), R.rep(T1, 1n+e0, t, os)) == True{} : Bool}, hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, hB: {Nat.is_lt(Pk.lenn(os), Q) == False{} : Bool}, hT1: {Tb.TW(T1, W1) == True{} : Bool},
     ps: PS<W1, done1, D1, ms, os, done, D>, nx: {Rw.next(Arr.AR.toArr(t), pos, Arr.AR.toArr(T1), Rw.blank()) == Rw.Nt{Arr.AR.toArr(t), Arr.AR.toArr(T1), Arr.AR.toArr(T)} : Rw.Nt}, e3: {W == Wo.tk(Q, os) : List<&2, U32>}, e4: {G == Lk.lapp(Wo.dp(Q, os), G1) : List<&2, U32>}}

# the chunk being written: lanes t for the bytes os
type CU<-e0: Nat, -lim: U32, -Q: Nat, -T0: Arr.D.BT, -W0: List<&2, U32>, -G0: List<&2, U32>, -done0: List<&2, U32>, -D0: List<&2, U32>, -ks: List<&2, Cr>, -ms: List<&2, C.Mk>, -t: Arr.D.BT, -T: Arr.D.BT, -G: List<&2, U32>, -os: List<&2, U32>, -done: List<&2, U32>, -D: List<&2, U32>> is Data:
  CU{W: List<&2, U32>, done1: List<&2, U32>, D1: List<&2, U32>, cs: CS<e0, lim, Q, T0, W0, G0, done0, D0, ks, T, W, G, done1, D1>, hT: {Tb.TW(T, W) == True{} : Bool}, hr: {Bool.and(Arr.AR.perf(1n+e0, t), R.rep(T, 1n+e0, t, os)) == True{} : Bool}, hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, hB: {Nat.is_lt(Pk.lenn(os), Q) == False{} : Bool}, ps: PS<W, done1, D1, ms, os, done, D>}

# at a member's end: its data done, the trailer at byte p of the view
type ME<-K: R4.Km, -out: List<&2, U32>, -z: List<&2, U32>, -I: Nat, -N: Nat, -Q: Nat, -G: List<&2, U32>, -os: List<&2, U32>, -pos: U32, -p: U32, -done: List<&2, U32>, -D: List<&2, U32>, -tl: List<&2, U32>> is Data:
  ME{o2: List<&2, U32>, M: Nat, hp: {U32.to_nat(p) == M : Nat}, hPN: {Nat.is_lt(N, M) == False{} : Bool}, hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, hgk: {Wh.gok(os, G, Q) == False{} : Bool}, hD: {Lk.lapp(os, G) == St.onto(D, St.onto(done, [])) : List<&2, U32>},
     htl: {List.drop(&2, U32, z, Nat.add(I, M)) == BL.app(Gj.T8(R4.tc(K, tl, D), R4.ts(K, tl, D)), tl) : List<&2, U32>}, hob: {Sp.is_bytes(D) == True{} : Bool}, hout: {out == List.append(&2, U32, done, List.append(&2, U32, D, o2)) : List<&2, U32>}, gz: R4.NX(K, D, tl, o2)}

# a region's reader: stopped (k) at a snapshot, or at byte p after a member
type Xd is Data:
  XL{t: Arr.D.BT, pos: U32, s: Ws.Sp, k: Ws.Sk}
  XE{t: Arr.D.BT, pos: U32, p: U32}

# Exported: that reader
def xw(+x: Xd, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat) -> W.Wz:
  match x:
    case XL{+t, +pos, +s, +k}:
      Lg.lwz(d, Wp.win(z, I, N), n, t, pos, s, k)
    case XE{+t, +pos, +p}:
      Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(t), pos)

# Exported: a region's state: its reader x, the chunks ks and members ms
type RG<-K: R4.Km, -out: List<&2, U32>, -z: List<&2, U32>, -I: Nat, -N: Nat, -n: U32, -d: Nat, -Q: Nat, -lim: U32, -e0: Nat, -m: Nat, -P: Nat, -Q6: Nat, -T0: Arr.D.BT, -W0: List<&2, U32>, -G0: List<&2, U32>, -done0: List<&2, U32>, -D0: List<&2, U32>, -x: Xd, -ks: List<&2, Cr>, -ms: List<&2, C.Mk>> is Data:
  RL{t: Arr.D.BT, T: Arr.D.BT, G: List<&2, U32>, os: List<&2, U32>, pos: U32, s: Ws.Sp, k: Ws.Sk, done: List<&2, U32>, D: List<&2, U32>, hx: {x == XL{t, pos, s, k} : Xd}, cu: CU<e0, lim, Q, T0, W0, G0, done0, D0, ks, ms, t, T, G, os, done, D>, mt: MT<K, out, z, I, N, Q, G, os, pos, s, done, D>}
  RE{t: Arr.D.BT, T: Arr.D.BT, G: List<&2, U32>, os: List<&2, U32>, pos: U32, p: U32, done: List<&2, U32>, D: List<&2, U32>, tl: List<&2, U32>, hx: {x == XE{t, pos, p} : Xd}, cu: CU<e0, lim, Q, T0, W0, G0, done0, D0, ks, ms, t, T, G, os, done, D>, me: ME<K, out, z, I, N, Q, G, os, pos, p, done, D, tl>}

# a step's outcome: done, or live (the reader to be run on)
type GW<-K: R4.Km, -out: List<&2, U32>, -z: List<&2, U32>, -I: Nat, -N: Nat, -n: U32, -d: Nat, -Q: Nat, -lim: U32, -e0: Nat, -m: Nat, -P: Nat, -Q6: Nat, -T0: Arr.D.BT, -W0: List<&2, U32>, -G0: List<&2, U32>, -done0: List<&2, U32>, -D0: List<&2, U32>, -g: C.Gw> is Data:
  GD{act: U32, q: U32, ks: List<&2, Cr>, ms: List<&2, C.Mk>, x: Xd, hg: {g == C.Gw{xw(x, z, I, N, n, d), act, q, True{}, arrs(ks), ms} : C.Gw}, rg: RG<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, x, ks, ms>}
  GL{act: U32, q: U32, ks: List<&2, Cr>, ms: List<&2, C.Mk>, t: Arr.D.BT, T: Arr.D.BT, G: List<&2, U32>, os: List<&2, U32>, pos: U32, s: Ws.Sp, done: List<&2, U32>, D: List<&2, U32>, hg: {g == C.Gw{Lg.lwz(d, Wp.win(z, I, N), n, t, pos, s, Ws.KL{}), act, q, False{}, arrs(ks), ms} : C.Gw}, cu: CU<e0, lim, Q, T0, W0, G0, done0, D0, ks, ms, t, T, G, os, done, D>, mt: MT<K, out, z, I, N, Q, G, os, pos, s, done, D>}

# A segment
# ---------

def INV.o(+z: List<&2, U32>, +I: Nat, +N: Nat, +T: List<&2, Bool>, +Q: Nat, +F: List<&2, U32>, +G: List<&2, U32>, +a: List<&2, U32>, +b: List<&2, U32>, +q: {a == b : List<&2, U32>}, +pos: U32, +s: Ws.Sp, h: Ws.INV(0, 8n, z, I, N, False{}, T, Q, F, G, a, pos, s)) -> Ws.INV(0, 8n, z, I, N, False{}, T, Q, F, G, b, pos, s):
  %q : Ws.INV(0, 8n, z, I, N, False{}, T, Q, F, G, _, pos, s)
  h

def rep.o(+T: Arr.D.BT, +e: Nat, +t: Arr.D.BT, +a: List<&2, U32>, +b: List<&2, U32>, +q: {a == b : List<&2, U32>}, +h: {Bool.and(Arr.AR.perf(e, t), R.rep(T, e, t, a)) == True{} : Bool}) -> {Bool.and(Arr.AR.perf(e, t), R.rep(T, e, t, b)) == True{} : Bool}:
  %q : {Bool.and(Arr.AR.perf(e, t), R.rep(T, e, t, _)) == True{} : Bool}
  h

def le.o(+a: List<&2, U32>, +b: List<&2, U32>, +q: {a == b : List<&2, U32>}, +B: Nat, +h: {Nat.is_lt(Pk.lenn(a), B) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(b), B) == True{} : Bool}:
  %q : {Nat.is_lt(Pk.lenn(_), B) == True{} : Bool}
  h

# a segment's outcome: the bytes Y more, stopped
type SGO<-K: R4.Km, -out: List<&2, U32>, -z: List<&2, U32>, -I: Nat, -N: Nat, -n: U32, -d: Nat, -Q: Nat, -lim: U32, -e0: Nat, -m: Nat, -P: Nat, -Q6: Nat, -x: W.Wz, -T: Arr.D.BT, -G: List<&2, U32>, -os: List<&2, U32>, -stop: U32, -done: List<&2, U32>, -D: List<&2, U32>> is Data:
  SGO{Y: List<&2, U32>, t: Arr.D.BT, pos: U32, s: Ws.Sp, k: Ws.Sk, hx: {x == Lg.lwz(d, Wp.win(z, I, N), n, t, pos, s, k) : W.Wz}, hr: {Bool.and(Arr.AR.perf(1n+e0, t), R.rep(T, 1n+e0, t, Lk.lapp(Y, os))) == True{} : Bool}, hO: {Nat.is_lt(Pk.lenn(Lk.lapp(Y, os)), 1n+U32.to_nat(lim)) == True{} : Bool}, hB: {Nat.is_lt(Pk.lenn(Lk.lapp(Y, os)), Q) == False{} : Bool},
      hf: {Sg.fin(k, s, d, Wp.win(z, I, N), n, stop, False{}, pos, lim, N) == True{} : Bool}, mt: MT<K, out, z, I, N, Q, G, Lk.lapp(Y, os), pos, s, done, List.append(&2, U32, D, Lk.rev_onto(Y, []))>}

def SEGM.k(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, -x: W.Wz, +T: Arr.D.BT, +G: List<&2, U32>, +os: List<&2, U32>, +stop: U32, +done: List<&2, U32>, +D: List<&2, U32>, +hB: {Nat.is_lt(Pk.lenn(os), Q) == False{} : Bool}, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +pad: List<&2, Bool>, +B: Nat,
    +hpd: {Nat.is_lt(S.blen(pad), 8n) == True{} : Bool}, +hT: {Nat.is_lt(S.blen(Gb.TM(pad, List.drop(&2, U32, z, B), z)), 128n) == False{} : Bool}, +hBz: {Nat.is_lt(Pk.lenn(z), B) == False{} : Bool}, +hIB: {Nat.is_lt(B, I) == False{} : Bool},
    +htl: {List.drop(&2, U32, z, B) == BL.app(Gj.T8(R4.tc(K, tl, o), R4.ts(K, tl, o)), tl) : List<&2, U32>}, +hob: {Sp.is_bytes(o) == True{} : Bool}, +hD: {Lk.lapp(os, G) == St.onto(D, St.onto(done, [])) : List<&2, U32>},
    +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, +gz: R4.NX(K, o, tl, o2), +s0: Ws.Sp, +hxm: {Lmk.mid(Ws.srd(s0)) == False{} : Bool}, +hA: {Nat.is_lt(Hb.rP(Ws.srd(s0)), 1n+N) == True{} : Bool},
    r: Sigma<&2, &2, Ws.Rr, y => Lml.RQM(8n, x, z, I, N, n, d, False{}, 1n+e0, T, Q, Gb.TM(pad, List.drop(&2, U32, z, B), z), St.onto(o, St.onto(done, [])), G, lim, stop, os, s0, y)>) -> SGO<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, x, T, G, os, stop, done, D>:
  match r:
    case (Ws.Rr{+os2, +pos2, +s2, +k}, ry):
      match ry:
        case (((+t, (+hx, +hr)), (+inv, (+hf, (+hO, (+Y, +eY))))), +hle):
          +hB2 = Nt.nlt.le(Hb.rP(Ws.srd(s2)), N, Ws.INV.P(0, 8n, z, I, N, False{}, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), os2, G, pos2, s2, inv))
          SGO{Y, t, pos2, s2, k, hx, rep.o(T, 1n+e0, t, os2, Lk.lapp(Y, os), eY, hr), le.o(os2, Lk.lapp(Y, os), eY, 1n+U32.to_nat(lim), hO), Lg.app.hB(Y, os, Q, hB), hf,
            MT{o, tl, o2, pad, B, INV.o(z, I, N, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os2, Lk.lapp(Y, os), eY, pos2, s2, inv), hpd, hT, hBz, hIB, htl, hob,
              Gx.MD(os, G, D, St.onto(done, []), hD, Y, Lk.lapp(Y, os), {==}), hout, gz, Lmk.MONO(Wp.win(z, I, N), N, Ws.srd(s0), Ws.srd(s2), hle, hxm, hA, hB2)}}

# Exported: a segment on lanes that stand for os
def SEGM(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, ev: EV<z, I, N, n, d, Q, lim, e0, m, P, Q6>, +T: Arr.D.BT, +W: List<&2, U32>, +hTW: {Tb.TW(T, W) == True{} : Bool}, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +stop: U32, +done: List<&2, U32>, +D: List<&2, U32>, +t: Arr.D.BT, +hr: {Bool.and(Arr.AR.perf(1n+e0, t), R.rep(T, 1n+e0, t, os)) == True{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +hB: {Nat.is_lt(Pk.lenn(os), Q) == False{} : Bool}, mt: MT<K, out, z, I, N, Q, G, os, pos, s, done, D>)
    -> SGO<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, P.seg(Rr.fuel(n, lim), Lg.lwz(d, Wp.win(z, I, N), n, t, pos, s, Ws.KL{}), lim, False{}, stop), T, G, os, stop, done, D>:
  match ev mt:
    case EV{+hd, +h2, +hn, +hzI, +hN15, +hNd, +hN64, +hNU, +hK, +hlim, +h3, +hQ, +hQl, +em, +hm, +hh32, +hQ6, +hP, +hme, +hq, +hqp, +hPb, +hlE, +dF1, +FL, +lf, +ef, +dF2, +FD, +ld, +ed, +hh, +hF1, +hF2} MT{+o, +tl, +o2, +pad, +B, +hI, +hpd, +hT, +hBz, +hIB, +htl, +hob, +hD, +hout, +gz, +hxm}:
      +TT = Gb.TM(pad, List.drop(&2, U32, z, B), z)
      +F = St.onto(o, St.onto(done, []))
      SEGM.k(K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, P.seg(Rr.fuel(n, lim), Lg.lwz(d, Wp.win(z, I, N), n, t, pos, s, Ws.KL{}), lim, False{}, stop), T, G, os, stop, done, D, hB, o, tl, o2, pad, B, hpd, hT, hBz, hIB, htl, hob, hD, hout, gz, s, hxm,
        Nt.nlt.le(Hb.rP(Ws.srd(s)), N, Ws.INV.P(0, 8n, z, I, N, False{}, TT, Q, F, os, G, pos, s, hI)),
        Lml.SEG(Wd.wfuel(n, lim), 8n, {==}, z, I, N, n, d, False{}, 1n+e0, lim, Q, TT, F, G, hd, h2, hn, hzI, {==}, hNd, Pk.lt.pred(1n+e0, 32n, Pk.lt.pred(2n+e0, 32n, h3)), h3, hlim, hQ, hT, T, Lc.TW.ids(T, W, hTW), dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, hN64, stop, os, pos, t, hr, hB, s, hI, hO,
          Wv.VB(8n, {==}, z, I, N, False{}, n, hn, lim, Ws.srd(s), Ws.INV.R(0, 8n, z, I, N, False{}, TT, Q, F, os, G, pos, s, hI))))

# The next chunk
# --------------

def lapp.len(xs: List<&2, U32>, +ys: List<&2, U32>) -> {Pk.lenn(Lk.lapp(xs, ys)) == Nat.add(Pk.lenn(xs), Pk.lenn(ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.cong(Nat, Nat, v => 1n+v, Pk.lenn(Lk.lapp(t, ys)), Nat.add(Pk.lenn(t), Pk.lenn(ys)), lapp.len(t, ys))

# the older lanes, from the end
def OLD(+Q: Nat, +hh: {U32.to_nat(32768) == Q : Nat}, +os: List<&2, U32>, +hB: {Nat.is_lt(Pk.lenn(os), Q) == False{} : Bool}, +pos: U32, +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}) -> {U32.to_nat((pos - 32768 : U32)) == Pk.lenn(Wo.dp(Q, os)) : Nat}:
  +a = Pk.lenn(Wo.tk(Q, os))
  +b = Pk.lenn(Wo.dp(Q, os))
  +e1 = Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), os, Lk.lapp(Wo.tk(Q, os), Wo.dp(Q, os)), Equal.sym(List<&2, U32>, Lk.lapp(Wo.tk(Q, os), Wo.dp(Q, os)), os, Wo.tk.dp(Q, os)))
  +e2 = Equal.trans(Nat, Pk.lenn(os), Pk.lenn(Lk.lapp(Wo.tk(Q, os), Wo.dp(Q, os))), Nat.add(a, b), e1, lapp.len(Wo.tk(Q, os), Wo.dp(Q, os)))
  +e3 = Equal.trans(Nat, Pk.lenn(os), Nat.add(a, b), Nat.add(b, a), e2, Arr.C4.Nat.add_comm(a, b))
  +e4 = Equal.trans(Nat, a, Q, U32.to_nat(32768), Wo.tk.len(Q, os, hB), Equal.sym(Nat, U32.to_nat(32768), Q, hh))
  Df.SUBB(pos, 32768, b, Equal.trans(Nat, U32.to_nat(pos), Pk.lenn(os), Nat.add(b, U32.to_nat(32768)), hat, Equal.trans(Nat, Pk.lenn(os), Nat.add(b, a), Nat.add(b, U32.to_nat(32768)), e3, Equal.cong(Nat, Nat, v => Nat.add(b, v), a, U32.to_nat(32768), e4))))

# the table for the next chunk: next's from a blank one
def NXT.k(+W: List<&2, U32>, -o: Array<U32>, -t: Array<U32>, +pos: U32, -b: Array<U32>, -b2: Array<U32>, +q: {b == b2 : Array<U32>}, h: Ln.NX(W, o, t, Rw.next(o, pos, t, b2))) -> Ln.NX(W, o, t, Rw.next(o, pos, t, b)):
  %Equal.sym(Array<U32>, b, b2, q) : Ln.NX(W, o, t, Rw.next(o, pos, t, _))
  h

def NXT.b(+P: Nat, +hP: {Arr.AR.P2(16n) == P : Nat}, +T: Arr.D.BT, +W0: List<&2, U32>, +hT: {Tb.TW(T, W0) == True{} : Bool}, +e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +o: Arr.D.BT, +os: List<&2, U32>, +k: Nat, +ho: {Bool.and(Arr.AR.perf(e, o), R.rep(T, e, o, os)) == True{} : Bool}, +hb: {Nat.is_lt(3n+Pk.lenn(os), Nat.double(Arr.AR.P2(e))) == True{} : Bool}, +m: Nat, +em: {16384n == m : Nat}, +hm: {Nat.double(m) == Pk.lenn(Wo.tk(k, os)) : Nat}, +hq: {Nat.is_lt(256n+Nat.double(m), 1n+P) == True{} : Bool}, +pos: U32, +hs: {U32.to_nat((pos - 32768 : U32)) == Pk.lenn(Wo.dp(k, os)) : Nat}, b: Tb.IT(256n, Rw.blank()))
    -> Ln.NX(Wo.tk(k, os), Arr.AR.toArr(o), Arr.AR.toArr(T), Rw.next(Arr.AR.toArr(o), pos, Arr.AR.toArr(T), Rw.blank())):
  match b:
    case (+n, bb):
      match bb:
        case (+eb, +hn):
          NXT.k(Wo.tk(k, os), Arr.AR.toArr(o), Arr.AR.toArr(T), pos, Rw.blank(), Arr.AR.toArr(n), eb, Lc.CARRY(P, hP, T, W0, hT, e, h2, o, os, k, ho, hb, m, em, hm, hq, n, hn, pos, hs))

# 3 + |os| below the lanes
def BND(+x: Nat, +l: Nat, +B: Nat, +h: {Nat.is_lt(x, 1n+l) == True{} : Bool}, +hl: {Nat.is_lt(Nat.add(l, 15n), B) == True{} : Bool}) -> {Nat.is_lt(3n+x, B) == True{} : Bool}:
  +h1 = Nt.add.le.r(3n, x, l, h)
  +h2 = Equal.trans(Bool, Nat.is_lt(3n+l, 1n+Nat.add(l, 15n)), Nat.is_lt(Nat.add(l, 3n), 1n+Nat.add(l, 15n)), True{}, Equal.cong(Nat, Bool, v => Nat.is_lt(v, 1n+Nat.add(l, 15n)), 3n+l, Nat.add(l, 3n), Arr.C4.Nat.add_comm(3n, l)), Nt.add.le.r(l, 3n, 15n, {==}))
  Nt.lelt(3n+x, Nat.add(l, 15n), B, Nt.le.trans(3n+x, 3n+l, Nat.add(l, 15n), h1, h2), hl)

def mk.eq(-g: C.Gw, +f: U32, +q: U32, +kk: List<&2, Cr>, -br: D.Br, -ph: W.Ph, +last: Bool, -a1: Array<U32>, -a2: Array<U32>, +e: {a1 == a2 : Array<U32>}, +h: {g == C.Gw{W.Wz{br, a1, 32768, ph, last}, f, q, False{}, arrs(kk), []} : C.Gw}) -> {g == C.Gw{W.Wz{br, a2, 32768, ph, last}, f, q, False{}, arrs(kk), []} : C.Gw}:
  %e : {g == C.Gw{W.Wz{br, _, 32768, ph, last}, f, q, False{}, arrs(kk), []} : C.Gw}
  h

# a fresh chunk's markers
def MARR(+z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, ev: EV<z, I, N, n, d, Q, lim, e0, m, P, Q6>) -> Ln.MA(1n+e0, Nat.double(m), Mk.mk_arr(m, e0)):
  match ev:
    case EV{+hd, +h2, +hn, +hzI, +hN15, +hNd, +hN64, +hNU, +hK, +hlim, +h3, +hQ, +hQl, +em, +hm, +hh32, +hQ6, +hP, +hme, +hq, +hqp, +hPb, +hlE, +dF1, +FL, +lf, +ef, +dF2, +FD, +ld, +ed, +hh, +hF1, +hF2}:
      Ln.MARR(m, Q6, hQ6, P, hP, e0, h3, m, {==}, hme, hq, hqp)

def MTN(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +Q: Nat, +hh: {U32.to_nat(32768) == Q : Nat}, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +done: List<&2, U32>, +D: List<&2, U32>, +hB: {Nat.is_lt(Pk.lenn(os), Q) == False{} : Bool}, mt: MT<K, out, z, I, N, Q, G, os, pos, s, done, D>)
    -> MT<K, out, z, I, N, Q, Lk.lapp(Wo.dp(Q, os), G), Wo.tk(Q, os), 32768, s, done, D>:
  match mt:
    case MT{+o, +tl, +o2, +pad, +B, +hI, +hpd, +hT, +hBz, +hIB, +htl, +hob, +hD, +hout, +gz, +hxm}:
      +a = Wo.tk(Q, os)
      +b = Wo.dp(Q, os)
      +eL = Wo.tk.len(Q, os, hB)
      +hB2 = Equal.trans(Bool, Nat.is_lt(Pk.lenn(a), Q), Nat.is_lt(Q, Q), False{}, Equal.cong(Nat, Bool, v => Nat.is_lt(v, Q), Pk.lenn(a), Q, eL), Pk.lt.irrefl(Q))
      MT{o, tl, o2, pad, B, Gd6.OSLX(0, 0, 8n, z, I, N, False{}, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os, pos, s, hI, Q, 32768, Equal.trans(Nat, U32.to_nat(32768), Q, Pk.lenn(a), hh, Equal.sym(Nat, Pk.lenn(a), Q, eL)), hB2, Mf.MWZ.dn(Ws.smod(s), os, a, Q, Mf.P15(Q, hh), hB2, Mf.INV.m(0, 8n, z, I, N, False{}, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os, pos, s, hI))),
        hpd, hT, hBz, hIB, htl, hob, 
        Equal.trans(List<&2, U32>, Lk.lapp(a, Lk.lapp(b, G)), Lk.lapp(Lk.lapp(a, b), G), St.onto(D, St.onto(done, [])), Equal.sym(List<&2, U32>, Lk.lapp(Lk.lapp(a, b), G), Lk.lapp(a, Lk.lapp(b, G)), Lk.lapp.assoc(a, b, G)),
          Equal.trans(List<&2, U32>, Lk.lapp(Lk.lapp(a, b), G), Lk.lapp(os, G), St.onto(D, St.onto(done, [])), Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.lapp(l, G), Lk.lapp(a, b), os, Wo.tk.dp(Q, os)), hD)), hout, gz, hxm}

def MTP(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +Q: Nat, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +done: List<&2, U32>, +D: List<&2, U32>, mt: MT<K, out, z, I, N, Q, G, os, pos, s, done, D>) -> {U32.to_nat(pos) == Pk.lenn(os) : Nat}:
  match mt:
    case MT{+o, +tl, +o2, +pad, +B, +hI, +hpd, +hT, +hBz, +hIB, +htl, +hob, +hD, +hout, +gz, +hxm}:
      Ga.IAT(0, z, I, N, False{}, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os, pos, s, hI)

def NCH.n(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +ks: List<&2, Cr>, +ms: List<&2, C.Mk>, +q: U32, +t: Arr.D.BT, +T: Arr.D.BT, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +done: List<&2, U32>, +D: List<&2, U32>, +Wc: List<&2, U32>, +done1: List<&2, U32>, +D1: List<&2, U32>, cs: CS<e0, lim, Q, T0, W0, G0, done0, D0, ks, T, Wc, G, done1, D1>, +hTw: {Tb.TW(T, Wc) == True{} : Bool}, +hr: {Bool.and(Arr.AR.perf(1n+e0, t), R.rep(T, 1n+e0, t, os)) == True{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +hB: {Nat.is_lt(Pk.lenn(os), Q) == False{} : Bool}, +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, ps: PS<Wc, done1, D1, ms, os, done, D>,
    mt2: MT<K, out, z, I, N, Q, Lk.lapp(Wo.dp(Q, os), G), Wo.tk(Q, os), 32768, s, done, D>, -g: C.Gw, +t2: Arr.D.BT, +hg: {g == C.Gw{W.Wz{Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), Arr.AR.toArr(t2), 32768, Ws.sph(s), Ws.slast(s)}, 1, q, False{}, arrs(Con{Cr{t, pos, (q >> 3n : U32), ms}, ks}), []} : C.Gw},
    +hme2: {Nat.double(m) == Pk.lenn(Wo.tk(Q, os)) : Nat}, +hmk: {Bool.and(Arr.AR.perf(1n+e0, t2), Ln.MK(1n+e0, t2, Nat.double(m))) == True{} : Bool}, +eL: {Pk.lenn(Wo.tk(Q, os)) == Q : Nat}, +hQl: {Nat.is_lt(Q, 1n+U32.to_nat(lim)) == True{} : Bool}, nx: Ln.NX(Wo.tk(Q, os), Arr.AR.toArr(t), Arr.AR.toArr(T), Rw.next(Arr.AR.toArr(t), pos, Arr.AR.toArr(T), Rw.blank()))) -> GW<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, g>:
  match nx:
    case (+T2, p2):
      match p2:
        case (+en, +hT2):
          +a = Wo.tk(Q, os)
          GL{1, q, Con{Cr{t, pos, (q >> 3n : U32), ms}, ks}, [], t2, T2, Lk.lapp(Wo.dp(Q, os), G), a, 32768, s, done, D, hg,
            CU{a, done, D, C1{ks, T, Wc, G, done1, D1, cs, t, pos, (q >> 3n : U32), ms, os, {==}, hr, hat, hO, hB, hTw, ps, en, {==}, {==}}, hT2, Lc.FRESH(T2, a, hT2, 1n+e0, t2, m, hme2, hmk),
              Equal.trans(Bool, Nat.is_lt(Pk.lenn(a), 1n+U32.to_nat(lim)), Nat.is_lt(Q, 1n+U32.to_nat(lim)), True{}, Equal.cong(Nat, Bool, v => Nat.is_lt(v, 1n+U32.to_nat(lim)), Pk.lenn(a), Q, eL), hQl),
              Equal.trans(Bool, Nat.is_lt(Pk.lenn(a), Q), Nat.is_lt(Q, Q), False{}, Equal.cong(Nat, Bool, v => Nat.is_lt(v, Q), Pk.lenn(a), Q, eL), Pk.lt.irrefl(Q)),
              P0{{==}, {==}, {==}, {==}}}, mt2}

# Exported: a full chunk put aside, the next one over its markers
def NCH(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, ma: Ln.MA(1n+e0, Nat.double(m), Mk.mk_arr(m, e0)), ev: EV<z, I, N, n, d, Q, lim, e0, m, P, Q6>, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +ks: List<&2, Cr>, +ms: List<&2, C.Mk>, +q: U32, +t: Arr.D.BT, +T: Arr.D.BT, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +done: List<&2, U32>, +D: List<&2, U32>, cu: CU<e0, lim, Q, T0, W0, G0, done0, D0, ks, ms, t, T, G, os, done, D>, +mt: MT<K, out, z, I, N, Q, G, os, pos, s, done, D>,
    -g: C.Gw, +hg: {g == C.Gw{W.Wz{Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), Mk.mk_arr(m, e0), 32768, Ws.sph(s), Ws.slast(s)}, 1, q, False{}, Con{C.Ck{Arr.AR.toArr(t), Rw.blank(), pos, (q >> 3n : U32), ms}, arrs(ks)}, []} : C.Gw})
    -> GW<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, g>:
  match ma:
    case (+t2, +pr):
      match pr:
        case (+er, +hmk):
          match ev cu:
            case EV{+hd, +h2, +hn, +hzI, +hN15, +hNd, +hN64, +hNU, +hK, +hlim, +h3, +hQ, +hQl, +em, +hm, +hh32, +hQ6, +hP, +hme, +hq, +hqp, +hPb, +hlE, +dF1, +FL, +lf, +ef, +dF2, +FD, +ld, +ed, +hh, +hF1, +hF2} CU{+Wc, +done1, +D1, +cs, +hTw, +hr, +hO, +hB, +ps}:
              +a = Wo.tk(Q, os)
              +eL = Wo.tk.len(Q, os, hB)
              +hat = MTP(K, out, z, I, N, Q, G, os, pos, s, done, D, mt)
              +hme2 = Equal.trans(Nat, Nat.double(m), Q, Pk.lenn(a), hm, Equal.sym(Nat, Pk.lenn(a), Q, eL))
              NCH.n(K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, ks, ms, q, t, T, G, os, pos, s, done, D, Wc, done1, D1, cs, hTw, hr, hO, hB, hat, ps, MTN(K, out, z, I, N, Q, hh32, G, os, pos, s, done, D, hB, mt), g, t2,
                mk.eq(g, 1, q, Con{Cr{t, pos, (q >> 3n : U32), ms}, ks}, Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), Ws.sph(s), Ws.slast(s), Mk.mk_arr(m, e0), Arr.AR.toArr(t2), er, hg), hme2, hmk, eL, hQl,
                NXT.b(P, hP, T, Wc, hTw, 1n+e0, h3, t, os, Q, hr, BND(Pk.lenn(os), U32.to_nat(lim), Nat.double(Arr.AR.P2(1n+e0)), hO, hlim), m, em, hme2, hqp, pos, OLD(Q, hh32, os, hB, pos, hat), Tb.BLANK(P, hP, hPb)))

# After a segment that stopped for room, at its stop, or short of input
# ----------------------------------------------------------------------

def BV(-a: Array<U32>, +q: U32) -> Data:
  Sigma<&2, &2, U32, v => {Fd.bits32(a, q) == (a, v) : Array<U32> & U32}>

# bits32 gives its array back
def BITS(+t: Arr.D.BT, +q: U32) -> BV(Arr.AR.toArr(t), q):
  -PP = Array<U32> & U32
  -A = Arr.AR.toArr(t)
  +i = (q >> 5n : U32)
  +j = ((q >> 5n) + 1 : U32)
  +lo = Arr.D.bt.get(t, i)
  +hi = Arr.D.bt.get(t, j)
  ((U32.shrn(lo, U32.to_nat((q .&. 31 : U32))) .|. U32.shln((hi << 1n : U32), U32.to_nat((31 - (q .&. 31) : U32))) : U32),
    Equal.trans(PP, Fd.bits32(A, q), Fd.b32_hi(Array.get(U32, A, j), lo, (q .&. 31 : U32)), Fd.b32_hi((A, hi), lo, (q .&. 31 : U32)),
      Equal.cong(PP, PP, r => Fd.b32_lo(r, q), Array.get(U32, A, i), (A, lo), Gg.gget(t, i)),
      Equal.cong(PP, PP, r => Fd.b32_hi(r, lo, (q .&. 31 : U32)), Array.get(U32, A, j), (A, hi), Gg.gget(t, j))))

# Exported: GW moved along an equation
def GWT(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, -g: C.Gw, -g2: C.Gw, +e: {g == g2 : C.Gw}, h: GW<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, g2>) -> GW<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, g>:
  %Equal.sym(C.Gw, g, g2, e) : GW<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, _>
  h

# at a block's header: go on past the stop (more), or the region's end
def GHD(b: Bool, +K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +ks: List<&2, Cr>, +ms: List<&2, C.Mk>, +q: U32, +t: Arr.D.BT, +T: Arr.D.BT, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +oN: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +last: Bool, +done: List<&2, U32>, +D: List<&2, U32>, cu: CU<e0, lim, Q, T0, W0, G0, done0, D0, ks, ms, t, T, G, os, done, D>, mt: MT<K, out, z, I, N, Q, G, os, pos, Ws.SH{r, oN, fs, ps, last}, done, D>)
    -> GW<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, C.gr_go0(C.gr_hd(b), Hb.BR(d, Wp.win(z, I, N), n, r), Arr.AR.toArr(t), pos, last, q, arrs(ks), ms, m, e0)>:
  match b:
    case True{}:
      GL{2, q, ks, ms, t, T, G, os, pos, Ws.SH{r, oN, fs, ps, last}, done, D, {==}, cu, mt}
    case False{}:
      GD{0, q, ks, ms, XL{t, pos, Ws.SH{r, oN, fs, ps, last}, Ws.KF{}}, {==}, RL{t, T, G, os, pos, Ws.SH{r, oN, fs, ps, last}, Ws.KF{}, done, D, {==}, cu, mt}}

def GKF.s(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, ma: Ln.MA(1n+e0, Nat.double(m), Mk.mk_arr(m, e0)), ev: EV<z, I, N, n, d, Q, lim, e0, m, P, Q6>, s: Ws.Sp, +b: Bool, +ks: List<&2, Cr>, +ms: List<&2, C.Mk>, +q: U32, +t: Arr.D.BT, +T: Arr.D.BT, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +done: List<&2, U32>, +D: List<&2, U32>, cu: CU<e0, lim, Q, T0, W0, G0, done0, D0, ks, ms, t, T, G, os, done, D>, mt: MT<K, out, z, I, N, Q, G, os, pos, s, done, D>)
    -> GW<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, C.gr_go0(C.gr_ph(W.PFull{Ws.sph(s)}, b), Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), Arr.AR.toArr(t), pos, Ws.slast(s), q, arrs(ks), ms, m, e0)>:
  match s:
    case Ws.SH{+r, +o, +fs, +ps, +last}:
      GHD(b, K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, ks, ms, q, t, T, G, os, pos, r, o, fs, ps, last, done, D, cu, mt)
    case Ws.SU{+r, +l1, +l2, +ts, +fin, +o, +fs, +ps, +dl1, +Lt1, +nU1, +dl2, +Lt2, +nU2}:
      NCH(K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, ma, ev, T0, W0, G0, done0, D0, ks, ms, q, t, T, G, os, pos, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, done, D, cu, mt, C.gr_go0(C.gr_ph(W.PFull{Ws.sph(Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2})}, b), Hb.BR(d, Wp.win(z, I, N), n, r), Arr.AR.toArr(t), pos, fin, q, arrs(ks), ms, m, e0), {==})
    case Ws.SS{+p, +PP, +bs, +fin, +o, +fs, +ps, +left}:
      NCH(K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, ma, ev, T0, W0, G0, done0, D0, ks, ms, q, t, T, G, os, pos, Ws.SS{p, PP, bs, fin, o, fs, ps, left}, done, D, cu, mt, C.gr_go0(C.gr_ph(W.PFull{Ws.sph(Ws.SS{p, PP, bs, fin, o, fs, ps, left})}, b), Hb.BR(d, Wp.win(z, I, N), n, Hb.RS{p, 0, 0, PP, 0n}), Arr.AR.toArr(t), pos, fin, q, arrs(ks), ms, m, e0), {==})
    case Ws.SE{+r, +o, +ps}:
      NCH(K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, ma, ev, T0, W0, G0, done0, D0, ks, ms, q, t, T, G, os, pos, Ws.SE{r, o, ps}, done, D, cu, mt, C.gr_go0(C.gr_ph(W.PFull{Ws.sph(Ws.SE{r, o, ps})}, b), Hb.BR(d, Wp.win(z, I, N), n, r), Arr.AR.toArr(t), pos, True{}, q, arrs(ks), ms, m, e0), {==})

# short of input: the region's end
def GKI(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +s: Ws.Sp, +b: Bool, +ks: List<&2, Cr>, +ms: List<&2, C.Mk>, +q: U32, +t: Arr.D.BT, +T: Arr.D.BT, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +done: List<&2, U32>, +D: List<&2, U32>, cu: CU<e0, lim, Q, T0, W0, G0, done0, D0, ks, ms, t, T, G, os, done, D>, mt: MT<K, out, z, I, N, Q, G, os, pos, s, done, D>)
    -> GW<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, C.gr_go0(C.gr_ph(W.PIn{Ws.sph(s)}, b), Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), Arr.AR.toArr(t), pos, Ws.slast(s), q, arrs(ks), ms, m, e0)>:
  GD{0, q, ks, ms, XL{t, pos, s, Ws.KI{}}, {==}, RL{t, T, G, os, pos, s, Ws.KI{}, done, D, {==}, cu, mt}}

# gr_of where the reader is not at a stream's end: the header's bits, v
def GBE(+z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +ks: List<&2, Cr>, +ms: List<&2, C.Mk>, +t: Arr.D.BT, +pos: U32, +r: Hb.RS, +last: Bool, -ph: W.Ph, +q: U32, b: BV(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), q))
    -> Sigma<&2, &2, Bool, v => {C.gr_bits(Fd.bits32(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), q), Hb.rpos(r), n, Hb.rbuf(r), Hb.rcnt(r), Arr.AR.toArr(t), pos, ph, last, q, arrs(ks), ms, m, e0) == C.gr_go0(C.gr_ph(ph, v), Hb.BR(d, Wp.win(z, I, N), n, r), Arr.AR.toArr(t), pos, last, q, arrs(ks), ms, m, e0) : C.Gw}>:
  match b:
    case (+v, +e):
      (U32.is_ne((v .&. 7 : U32), 4), Equal.cong(Array<U32> & U32, C.Gw, x => C.gr_bits(x, Hb.rpos(r), n, Hb.rbuf(r), Hb.rcnt(r), Arr.AR.toArr(t), pos, ph, last, q, arrs(ks), ms, m, e0), Fd.bits32(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), q), (Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), v), e))

def isl(k: Ws.Sk) -> Bool:
  match k:
    case Ws.KL{}:
      True{}
    case Ws.KF{}:
      False{}
    case Ws.KI{}:
      False{}

def GOF.f(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +ev: EV<z, I, N, n, d, Q, lim, e0, m, P, Q6>, +ks: List<&2, Cr>, +ms: List<&2, C.Mk>, +t: Arr.D.BT, +T: Arr.D.BT, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +stop: U32, +done: List<&2, U32>, +D: List<&2, U32>, cu: CU<e0, lim, Q, T0, W0, G0, done0, D0, ks, ms, t, T, G, os, done, D>, mt: MT<K, out, z, I, N, Q, G, os, pos, s, done, D>, +q: U32,
    b: Sigma<&2, &2, Bool, v => {C.gr_of(Lg.lwz(d, Wp.win(z, I, N), n, t, pos, s, Ws.KF{}), stop, arrs(ks), ms, m, e0) == C.gr_go0(C.gr_ph(W.PFull{Ws.sph(s)}, v), Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), Arr.AR.toArr(t), pos, Ws.slast(s), q, arrs(ks), ms, m, e0) : C.Gw}>)
    -> GW<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, C.gr_of(Lg.lwz(d, Wp.win(z, I, N), n, t, pos, s, Ws.KF{}), stop, arrs(ks), ms, m, e0)>:
  match b:
    case (+v, +e):
      GWT(K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, C.gr_of(Lg.lwz(d, Wp.win(z, I, N), n, t, pos, s, Ws.KF{}), stop, arrs(ks), ms, m, e0), C.gr_go0(C.gr_ph(W.PFull{Ws.sph(s)}, v), Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), Arr.AR.toArr(t), pos, Ws.slast(s), q, arrs(ks), ms, m, e0), e,
        GKF.s(K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, MARR(z, I, N, n, d, Q, lim, e0, m, P, Q6, ev), ev, s, v, ks, ms, q, t, T, G, os, pos, done, D, cu, mt))

def GOF.i(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +ev: EV<z, I, N, n, d, Q, lim, e0, m, P, Q6>, +ks: List<&2, Cr>, +ms: List<&2, C.Mk>, +t: Arr.D.BT, +T: Arr.D.BT, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +stop: U32, +done: List<&2, U32>, +D: List<&2, U32>, cu: CU<e0, lim, Q, T0, W0, G0, done0, D0, ks, ms, t, T, G, os, done, D>, mt: MT<K, out, z, I, N, Q, G, os, pos, s, done, D>, +q: U32,
    b: Sigma<&2, &2, Bool, v => {C.gr_of(Lg.lwz(d, Wp.win(z, I, N), n, t, pos, s, Ws.KI{}), stop, arrs(ks), ms, m, e0) == C.gr_go0(C.gr_ph(W.PIn{Ws.sph(s)}, v), Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), Arr.AR.toArr(t), pos, Ws.slast(s), q, arrs(ks), ms, m, e0) : C.Gw}>)
    -> GW<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, C.gr_of(Lg.lwz(d, Wp.win(z, I, N), n, t, pos, s, Ws.KI{}), stop, arrs(ks), ms, m, e0)>:
  match b:
    case (+v, +e):
      GWT(K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, C.gr_of(Lg.lwz(d, Wp.win(z, I, N), n, t, pos, s, Ws.KI{}), stop, arrs(ks), ms, m, e0), C.gr_go0(C.gr_ph(W.PIn{Ws.sph(s)}, v), Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), Arr.AR.toArr(t), pos, Ws.slast(s), q, arrs(ks), ms, m, e0), e,
        GKI(K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, s, v, ks, ms, q, t, T, G, os, pos, done, D, cu, mt))

# Exported: gr_of on a state stopped short of its stream's end
def GOF(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, k: Ws.Sk, +hk: {isl(k) == False{} : Bool}, +ev: EV<z, I, N, n, d, Q, lim, e0, m, P, Q6>, +ks: List<&2, Cr>, +ms: List<&2, C.Mk>, +t: Arr.D.BT, +T: Arr.D.BT, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +stop: U32, +done: List<&2, U32>, +D: List<&2, U32>, cu: CU<e0, lim, Q, T0, W0, G0, done0, D0, ks, ms, t, T, G, os, done, D>, mt: MT<K, out, z, I, N, Q, G, os, pos, s, done, D>)
    -> GW<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, C.gr_of(Lg.lwz(d, Wp.win(z, I, N), n, t, pos, s, k), stop, arrs(ks), ms, m, e0)>:
  match k:
    case Ws.KL{}:
      Nt.clash.ft(GW<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, C.gr_of(Lg.lwz(d, Wp.win(z, I, N), n, t, pos, s, Ws.KL{}), stop, arrs(ks), ms, m, e0)>, Equal.sym(Bool, True{}, False{}, hk))
    case Ws.KF{}:
      +r = Ws.srd(s)
      +q = ((Hb.rpos(r) << 3n) - Hb.rcnt(r) : U32)
      GOF.f(K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, ev, ks, ms, t, T, G, os, pos, s, stop, done, D, cu, mt, q, GBE(z, I, N, n, d, Q, lim, e0, m, P, Q6, ks, ms, t, pos, r, Ws.slast(s), W.PFull{Ws.sph(s)}, q, BITS(Pk.packr(d, Wp.win(z, I, N)), q)))
    case Ws.KI{}:
      +r = Ws.srd(s)
      +q = ((Hb.rpos(r) << 3n) - Hb.rcnt(r) : U32)
      GOF.i(K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, ev, ks, ms, t, T, G, os, pos, s, stop, done, D, cu, mt, q, GBE(z, I, N, n, d, Q, lim, e0, m, P, Q6, ks, ms, t, pos, r, Ws.slast(s), W.PIn{Ws.sph(s)}, q, BITS(Pk.packr(d, Wp.win(z, I, N)), q)))
