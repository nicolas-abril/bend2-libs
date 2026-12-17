# A region's next chunk: a segment stopped in the middle of a block for want
# of room goes on over fresh marker lanes (mark.bend), the window cut to its
# last 32 KiB W. The new lanes stand for W through any table for it (the one
# lnext.bend's NEXT makes of the chunk before), so the segment goes on with
# the invariant, for the same model and output. Written by gen_lchunk.py.
import Base
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/stream.bend as St
import ../../../deflate/proof/hblock.bend as Hb
import ../../../deflate/proof/wput.bend as Wp
import ../../../deflate/proof/wrun.bend as Wr
import ../../../deflate/proof/wout.bend as Wo
import ../../../deflate/proof/wstep.bend as Ws
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../gzip-frame/proof/gd6.bend as Gw
import ../../../gzip-frame/proof/gmf.bend as Mf
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/nat.bend as Nt
import ../seg.bend as P
import ../mark.bend as Mk
import ../resw.bend as Rw
import ./lrep.bend as R
import ./lloop.bend as Ll
import ./ltab.bend as Tb
import ./lnext.bend as Ln
import ./lseg.bend as Lg

def TW.ids(+T: Arr.D.BT, +W: List<&2, U32>, +h: {Tb.TW(T, W) == True{} : Bool}) -> {Ll.ids(T, 256n) == True{} : Bool}:
  Tb.gt.i(T, 256n, W, Pk.lenn(W), h)

def TW.tp(+T: Arr.D.BT, +W: List<&2, U32>, +h: {Tb.TW(T, W) == True{} : Bool}) -> {Tb.TP(T, W, Pk.lenn(W)) == True{} : Bool}:
  Tb.gt.w(T, 256n, W, Pk.lenn(W), h)

def mk.at(+e: Nat, +t: Arr.D.BT, +a: Nat, +b: Nat, +q: {a == b : Nat}, +h: {Ln.MK(e, t, a) == True{} : Bool}) -> {Ln.MK(e, t, b) == True{} : Bool}:
  %q : {Ln.MK(e, t, _) == True{} : Bool}
  h

def cut.r(+T: Arr.D.BT, +e: Nat, +o: Arr.D.BT, +a: List<&2, U32>, +b: List<&2, U32>, +q: {a == b : List<&2, U32>}, +h: {Bool.and(Arr.AR.perf(e, o), R.rep(T, e, o, a)) == True{} : Bool}) -> {Bool.and(Arr.AR.perf(e, o), R.rep(T, e, o, b)) == True{} : Bool}:
  %q : {Bool.and(Arr.AR.perf(e, o), R.rep(T, e, o, _)) == True{} : Bool}
  h

def cut.b(+a: List<&2, U32>, +b: List<&2, U32>, +B: Nat, +q: {a == b : List<&2, U32>}, +h: {Nat.is_lt(3n+Pk.lenn(a), B) == True{} : Bool}) -> {Nat.is_lt(3n+Pk.lenn(b), B) == True{} : Bool}:
  %q : {Nat.is_lt(3n+Pk.lenn(_), B) == True{} : Bool}
  h

# marker lanes stand for any window through its table
def FRESH(+Tw: Arr.D.BT, +W: List<&2, U32>, +hTw: {Tb.TW(Tw, W) == True{} : Bool}, +e: Nat, +t: Arr.D.BT, +m: Nat, +hm: {Nat.double(m) == Pk.lenn(W) : Nat}, +h: {Bool.and(Arr.AR.perf(e, t), Ln.MK(e, t, Nat.double(m))) == True{} : Bool}) -> {Bool.and(Arr.AR.perf(e, t), R.rep(Tw, e, t, W)) == True{} : Bool}:
  Arr.BP.and.mk(Arr.AR.perf(e, t), R.rep(Tw, e, t, W), Arr.BP.and.l(Arr.AR.perf(e, t), Ln.MK(e, t, Nat.double(m)), h),
    Ln.MARKS(Tw, W, e, t, Pk.lenn(W), Nt.le.refl(Pk.lenn(W)), TW.tp(Tw, W, hTw), mk.at(e, t, Nat.double(m), Pk.lenn(W), hm, Arr.BP.and.r(Arr.AR.perf(e, t), Ln.MK(e, t, Nat.double(m)), h))))

def CHUNK.go(+fuel: Nat, +xb: Nat, +hxb: {Nat.is_lt(16n, xb) == False{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e0: Nat, +lim: U32, +Q: Nat, +T: List<&2, Bool>, +F: List<&2, U32>, +G: List<&2, U32>, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hEd: {Nat.is_lt(Wr.ew(xb, eof, N), Lk.Bd(d)) == True{} : Bool}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Nat.double(Arr.AR.P2(1n+e0))) == True{} : Bool}, +hQ: {S.p2(15n) == Q : Nat}, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool}, +dF1: Nat, +FL: Arr.D.BT, +lf: List<&2, Nat>, +ef: {St.fixlit() == lf : List<&2, Nat>}, +dF2: Nat, +FD: Arr.D.BT, +ld: List<&2, Nat>, +ed: {St.fixdst() == ld : List<&2, Nat>}, +hh: {D.fixed_rich() == D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})} : D.Hs}, +hF1: {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}, +hF2: {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool}, +hN64: {Nat.is_lt(Nat.add(N, 64n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +stop: U32, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +hI: Ws.INV(0, xb, z, I, N, eof, T, Q, F, G, os, pos, s), +hf: {Nat.is_lt(S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(s))), fuel) == True{} : Bool}, +h3: {Nat.is_lt(3n+e0, 32n) == True{} : Bool}, +c: Nat, +m: Nat, +em: {c == m : Nat}, +Q6: Nat, +hQ6: {S.p2(16n) == Q6 : Nat}, +P: Nat, +hP: {Arr.AR.P2(16n) == P : Nat}, +hme: {Nat.is_lt(m, 1n+Arr.AR.P2(1n+e0)) == True{} : Bool}, +hq: {Nat.is_lt(256n+Nat.double(m), 1n+Q6) == True{} : Bool}, +hqp: {Nat.is_lt(256n+Nat.double(m), 1n+P) == True{} : Bool}, +k: Nat, +pos2: U32, +hm: {Nat.double(m) == Pk.lenn(Wo.tk(k, os)) : Nat}, +hp2: {U32.to_nat(pos2) == Pk.lenn(Wo.tk(k, os)) : Nat}, +hB: {Nat.is_lt(Pk.lenn(Wo.tk(k, os)), Q) == False{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(Wo.tk(k, os)), 1n+U32.to_nat(lim)) == True{} : Bool}, +Tw: Arr.D.BT, +hTw: {Tb.TW(Tw, Wo.tk(k, os)) == True{} : Bool}, ma: Ln.MA(1n+e0, Nat.double(m), Mk.mk_arr(c, e0)))
    -> Sigma<&2, &2, Ws.Rr, y => Lg.RQS(xb, P.seg(fuel, W.Wz{Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), Mk.mk_arr(c, e0), pos2, Ws.sph(s), Ws.slast(s)}, lim, eof, stop), z, I, N, n, d, eof, 1n+e0, Tw, Q, T, F, Lk.lapp(Wo.dp(k, os), G), lim, stop, Wo.tk(k, os), y)>:
  match ma:
    case (+t, +p):
      match p:
        case (+er, +ht):
          +hG = FRESH(Tw, Wo.tk(k, os), hTw, 1n+e0, t, m, hm, ht)
          +i2 = Gw.OSLX(0, 0, xb, z, I, N, eof, T, Q, F, G, os, pos, s, hI, k, pos2, hp2, hB, Mf.MWZ.dn(Ws.smod(s), os, Wo.tk(k, os), Q, hQ, hB, Mf.INV.m(0, xb, z, I, N, eof, T, Q, F, G, os, pos, s, hI)))
          Lg.RQT(xb, P.seg(fuel, W.Wz{Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), Mk.mk_arr(c, e0), pos2, Ws.sph(s), Ws.slast(s)}, lim, eof, stop), P.seg(fuel, W.Wz{Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), Arr.AR.toArr(t), pos2, Ws.sph(s), Ws.slast(s)}, lim, eof, stop),
            Equal.cong(Array<U32>, W.Wz, a => P.seg(fuel, W.Wz{Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), a, pos2, Ws.sph(s), Ws.slast(s)}, lim, eof, stop), Mk.mk_arr(c, e0), Arr.AR.toArr(t), er),
            z, I, N, n, d, eof, 1n+e0, Tw, Q, T, F, Lk.lapp(Wo.dp(k, os), G), lim, stop, Wo.tk(k, os), Wo.tk(k, os), ([], {==}),
            Lg.SEG(fuel, xb, hxb, z, I, N, n, d, eof, 1n+e0, lim, Q, T, F, Lk.lapp(Wo.dp(k, os), G), hd, h2, hn, hzI, hE, hEd, Pk.lt.pred(1n+e0, 32n, Pk.lt.pred(2n+e0, 32n, h3)), h3, hlim, hQ, hT, Tw, TW.ids(Tw, Wo.tk(k, os), hTw), dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, hN64, stop, Wo.tk(k, os), pos2, t, hG, hB, s, i2, hO, hf))

# Exported
def CHUNK(+fuel: Nat, +xb: Nat, +hxb: {Nat.is_lt(16n, xb) == False{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e0: Nat, +lim: U32, +Q: Nat, +T: List<&2, Bool>, +F: List<&2, U32>, +G: List<&2, U32>, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hEd: {Nat.is_lt(Wr.ew(xb, eof, N), Lk.Bd(d)) == True{} : Bool}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Nat.double(Arr.AR.P2(1n+e0))) == True{} : Bool}, +hQ: {S.p2(15n) == Q : Nat}, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool}, +dF1: Nat, +FL: Arr.D.BT, +lf: List<&2, Nat>, +ef: {St.fixlit() == lf : List<&2, Nat>}, +dF2: Nat, +FD: Arr.D.BT, +ld: List<&2, Nat>, +ed: {St.fixdst() == ld : List<&2, Nat>}, +hh: {D.fixed_rich() == D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})} : D.Hs}, +hF1: {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}, +hF2: {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool}, +hN64: {Nat.is_lt(Nat.add(N, 64n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +stop: U32, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +hI: Ws.INV(0, xb, z, I, N, eof, T, Q, F, G, os, pos, s), +hf: {Nat.is_lt(S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), Ws.srd(s))), fuel) == True{} : Bool}, +h3: {Nat.is_lt(3n+e0, 32n) == True{} : Bool}, +c: Nat, +m: Nat, +em: {c == m : Nat}, +Q6: Nat, +hQ6: {S.p2(16n) == Q6 : Nat}, +P: Nat, +hP: {Arr.AR.P2(16n) == P : Nat}, +hme: {Nat.is_lt(m, 1n+Arr.AR.P2(1n+e0)) == True{} : Bool}, +hq: {Nat.is_lt(256n+Nat.double(m), 1n+Q6) == True{} : Bool}, +hqp: {Nat.is_lt(256n+Nat.double(m), 1n+P) == True{} : Bool}, +k: Nat, +pos2: U32, +hm: {Nat.double(m) == Pk.lenn(Wo.tk(k, os)) : Nat}, +hp2: {U32.to_nat(pos2) == Pk.lenn(Wo.tk(k, os)) : Nat}, +hB: {Nat.is_lt(Pk.lenn(Wo.tk(k, os)), Q) == False{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(Wo.tk(k, os)), 1n+U32.to_nat(lim)) == True{} : Bool}, +Tw: Arr.D.BT, +hTw: {Tb.TW(Tw, Wo.tk(k, os)) == True{} : Bool})
    -> Sigma<&2, &2, Ws.Rr, y => Lg.RQS(xb, P.seg(fuel, W.Wz{Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), Mk.mk_arr(c, e0), pos2, Ws.sph(s), Ws.slast(s)}, lim, eof, stop), z, I, N, n, d, eof, 1n+e0, Tw, Q, T, F, Lk.lapp(Wo.dp(k, os), G), lim, stop, Wo.tk(k, os), y)>:
  CHUNK.go(fuel, xb, hxb, z, I, N, n, d, eof, e0, lim, Q, T, F, G, hd, h2, hn, hzI, hE, hEd, hlim, hQ, hT, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, hN64, stop, os, pos, s, hI, hf, h3, c, m, em, Q6, hQ6, P, hP, hme, hq, hqp, k, pos2, hm, hp2, hB, hO, Tw, hTw, Ln.MARR(c, Q6, hQ6, P, hP, e0, h3, m, em, hme, hq, hqp))

# Exported: the table CHUNK asks for is the one next makes of the chunk
# before (its lanes o stand for os through T) and a blank table n
def CARRY(+P: Nat, +hP: {Arr.AR.P2(16n) == P : Nat}, +T: Arr.D.BT, +W0: List<&2, U32>, +hT: {Tb.TW(T, W0) == True{} : Bool}, +e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +o: Arr.D.BT, +os: List<&2, U32>, +k: Nat, +ho: {Bool.and(Arr.AR.perf(e, o), R.rep(T, e, o, os)) == True{} : Bool}, +hb: {Nat.is_lt(3n+Pk.lenn(os), Nat.double(Arr.AR.P2(e))) == True{} : Bool}, +m: Nat, +em: {16384n == m : Nat}, +hm: {Nat.double(m) == Pk.lenn(Wo.tk(k, os)) : Nat}, +hq: {Nat.is_lt(256n+Nat.double(m), 1n+P) == True{} : Bool}, +n: Arr.D.BT, +hn: {Tb.GT(n, 256n, [], 0n) == True{} : Bool}, +pos: U32, +hs: {U32.to_nat((pos - 32768 : U32)) == Pk.lenn(Wo.dp(k, os)) : Nat}) -> Ln.NX(Wo.tk(k, os), Arr.AR.toArr(o), Arr.AR.toArr(T), Rw.next(Arr.AR.toArr(o), pos, Arr.AR.toArr(T), Arr.AR.toArr(n))):
  Ln.NEXT(P, hP, T, Wo.tk(k, os), W0, hT, e, h2, o, Wo.dp(k, os), cut.r(T, e, o, os, Lk.lapp(Wo.tk(k, os), Wo.dp(k, os)), Equal.sym(List<&2, U32>, Lk.lapp(Wo.tk(k, os), Wo.dp(k, os)), os, Wo.tk.dp(k, os)), ho), cut.b(os, Lk.lapp(Wo.tk(k, os), Wo.dp(k, os)), Nat.double(Arr.AR.P2(e)), Equal.sym(List<&2, U32>, Lk.lapp(Wo.tk(k, os), Wo.dp(k, os)), os, Wo.tk.dp(k, os)), hb), m, em, hm, hq, n, hn, pos, hs)
