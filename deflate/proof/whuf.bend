# Step 5 of PROOF-PLAN.md's "Streaming": W.run's slices against the model
# (wmodel.bend), over one input window (wrun.bend's view). GI is the run
# invariant's part common to every phase: for the reader r, the output
# window os (the history is os then the older G, kept only once os holds
# 2^15 bytes), the output position pos and the model place m, the
# whole input's view from the reader is m's bits then the tail T, m is
# well formed after the history and the stream's output F is m's bytes
# after it. HSK: a Huffman slice of k symbols within the block.
import Base
import ./spec.bend as S
import ./stream.bend as St
import ./reader.bend as Rd
import ./rbits.bend as RB
import ./hft.bend as Hf
import ./hblock.bend as Hb
import ./wcodes.bend as Wc
import ./wbud.bend as Wb
import ./wloc.bend as Wl
import ./enhist.bend as Eh
import ./wslice.bend as Ws
import ./wmodel.bend as Wm
import ./wview.bend as Wv
import ./wput.bend as Wp
import ./wrun.bend as Wr
import ./decoder.bend as Dc
import ../deflate.bend as D
import ../window.bend as W
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

# The invariant
# -------------

# the older history G is kept only once os has Q bytes: False when so
def gok(+os: List<&2, U32>, +G: List<&2, U32>, +Q: Nat) -> Bool:
  match G:
    case Nil{}:
      False{}
    case Con{+g, +q}:
      Nat.is_lt(Pk.lenn(os), Q)

# Exported: the run invariant's common part
def GI(+z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +T: List<&2, Bool>, +Q: Nat, +F: List<&2, U32>, +m: Wm.Mp, +r: Hb.RS, +os: List<&2, U32>, +G: List<&2, U32>, +pos: U32) -> Data:
  Sigma<&2, &2, {Hb.rinv(r) == True{} : Bool}, _ =>
  Sigma<&2, &2, {Bool.and(Bool.not(eof), Nat.is_lt(N, Hb.rP(r))) == False{} : Bool}, _ =>
  Sigma<&2, &2, {Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), 16n), Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r)) == S.app(Wm.menc(m), T) : List<&2, Bool>}, _ =>
  Sigma<&2, &2, {U32.to_nat(pos) == Pk.lenn(os) : Nat}, _ =>
  Sigma<&2, &2, {gok(os, G, Q) == False{} : Bool}, _ =>
  Sigma<&2, &2, {Wm.mwf(m, Lk.lapp(os, G), Q) == True{} : Bool}, _ =>
  {Wm.msem(m, Lk.lapp(os, G)) == F : List<&2, U32>}>>>>>>

# avail's budget
def bud(+eof: Bool, +p: U32, +n: U32) -> U32:
  D.pick(eof, D.pick(U32.is_lt((n + 8 : U32), p), 0, (D.pick(U32.is_lt(p, n), (n - p : U32), 0) + 64 : U32)), D.pick(U32.is_lt(p, n), (n - p : U32), 0))

# sl_huf's symbol counts: by the room, by the budget b, the slice's
def kr(+pos: U32, +lim: U32) -> U32:
  (W.room(pos, lim) / 258 : U32)

def ki(+b: U32) -> U32:
  D.pick(U32.is_lt(16, b), ((b - 16 : U32) / 6 : U32), 0)

def kk(+eof: Bool, +r: Hb.RS, +n: U32, +pos: U32, +lim: U32) -> U32:
  W.min(kr(pos, lim), ki(bud(eof, Hb.rpos(r), n)))

# Small facts
# -----------

def ewle(eof: Bool, +N: Nat) -> {Nat.is_lt(N, 1n+Wr.ew(eof, N)) == True{} : Bool}:
  match eof:
    case True{}:
      Nt.le.addr(N, 16n)
    case False{}:
      Nt.le.refl(N)

# the window's bytes are below its bound
def HL(+z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +d: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hEd: {Nat.is_lt(Wr.ew(eof, N), Lk.Bd(d)) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(Wp.win(z, I, N)), Lk.Bd(d)) == True{} : Bool}:
  Nt.lt.rw(Pk.lenn(Wp.win(z, I, N)), N, Lk.Bd(d), Wr.wlen(z, I, N, hzI), Nt.lelt(N, Wr.ew(eof, N), Lk.Bd(d), ewle(eof, N), hEd))

# tokens fitting the history fit the window
def GSH(+us: List<&2, St.Tk>, +l1: List<&2, Nat>, +l2: List<&2, Nat>, +os: List<&2, U32>, G: List<&2, U32>, +Q: Nat, +eQ: {S.p2(15n) == Q : Nat}, +hg: {gok(os, G, Q) == False{} : Bool}, +hw: {Wc.tswl(us, l1, l2, Lk.lapp(os, G)) == True{} : Bool}) -> {Wc.tswl(us, l1, l2, os) == True{} : Bool}:
  match G:
    case Nil{}:
      Equal.trans(Bool, Wc.tswl(us, l1, l2, os), Wc.tswl(us, l1, l2, Lk.lapp(os, [])), True{},
        Equal.cong(List<&2, U32>, Bool, x => Wc.tswl(us, l1, l2, x), os, Lk.lapp(os, []), Equal.sym(List<&2, U32>, Lk.lapp(os, []), os, Lk.lapp.nil(os))), hw)
    case Con{+g, +q}:
      Wl.tswl.shrink(us, l1, l2, os, Con{g, q}, Q, eQ, hg, hw)

# the window only grows
def GOK(+os: List<&2, U32>, +os2: List<&2, U32>, G: List<&2, U32>, +Q: Nat, +hge: {Nat.is_lt(Pk.lenn(os), 1n+Pk.lenn(os2)) == True{} : Bool}, +hg: {gok(os, G, Q) == False{} : Bool}) -> {gok(os2, G, Q) == False{} : Bool}:
  match G:
    case Nil{}:
      {==}
    case Con{+g, +q}:
      Nt.le.nlt(Q, Pk.lenn(os2), Nt.le.trans(Q, Pk.lenn(os), Pk.lenn(os2), Nt.nlt.le(Q, Pk.lenn(os), hg), hge))

# a slice's bits fit the window's view with 128 to spare: at the input's
# end always, mid-stream by the budget
def FITX(eof: Bool, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +r: Hb.RS, +hi: {Hb.rinv(r) == True{} : Bool}, +enc: List<&2, Bool>, +M: List<&2, Bool>, +T: List<&2, Bool>, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool},
    +e1: {Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), 16n), Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r)) == S.app(Hb.rview(Wp.win(z, I, N), Wr.ew(eof, N), r), Wr.wy(eof, z, I, N)) : List<&2, Bool>},
    +e2: {Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), 16n), Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r)) == S.app(S.app(enc, M), T) : List<&2, Bool>},
    +K: Nat, +hE48: {Nat.is_lt(S.blen(enc), 1n+Nat.mul(K, 48n)) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(Nat.mul(K, 6n), 16n), 1n+U32.to_nat(bud(eof, Hb.rpos(r), n))) == True{} : Bool})
    -> {Nat.is_lt(S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(eof, N), r)), Nat.add(S.blen(enc), 128n)) == False{} : Bool}:
  match eof:
    case True{}:
      Wr.FIT.e(Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), 16n), Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r)), Hb.rview(Wp.win(z, I, N), Nat.add(N, 16n), r), enc, M, T, e1, e2, hT)
    case False{}:
      +p = Hb.rpos(r)
      +av = D.pick(U32.is_lt(p, n), (n - p : U32), 0)
      +eS = Equal.trans(Nat, Nat.sub(U32.to_nat(n), U32.to_nat(p)), Nat.sub(N, U32.to_nat(p)), Nat.sub(N, Hb.rP(r)),
        Equal.cong(Nat, Nat, y => Nat.sub(y, U32.to_nat(p)), U32.to_nat(n), N, hn),
        Equal.cong(Nat, Nat, y => Nat.sub(N, y), U32.to_nat(p), Hb.rP(r), Hb.ri.P(r, hi)))
      +hB = Nt.le.rwb(U32.to_nat(av), Nat.sub(U32.to_nat(n), U32.to_nat(p)), Nat.sub(N, Hb.rP(r)), eS, Wr.BUD(p, n))
      Wr.FIT.h(Wp.win(z, I, N), N, Hb.rP(r), Hb.rC(r), Hb.rbuf(r), enc, K, U32.to_nat(av), hE48, hb, hB)

# after a slice the reader is still within the window (mid-stream)
def PNX(eof: Bool, +rs: List<&2, U32>, +N: Nat, +r: Hb.RS, +hi: {Hb.rinv(r) == True{} : Bool}, +R: List<&2, Bool>, +hR: {Nat.is_lt(S.blen(R), 128n) == False{} : Bool}, +hv: {Hb.rview(rs, Wr.ew(eof, N), r) == R : List<&2, Bool>}) -> {Bool.and(Bool.not(eof), Nat.is_lt(N, Hb.rP(r))) == False{} : Bool}:
  match eof:
    case True{}:
      {==}
    case False{}:
      +h = Equal.trans(Bool, Nat.is_lt(S.blen(Hb.rview(rs, N, r)), 128n), Nat.is_lt(S.blen(R), 128n), False{},
        Equal.cong(List<&2, Bool>, Bool, x => Nat.is_lt(S.blen(x), 128n), Hb.rview(rs, N, r), R, hv), hR)
      Wr.PIN(rs, N, Hb.rP(r), Hb.rC(r), Hb.rbuf(r), Hb.ri.c33(r, hi), h)

# The Huffman step within a block
# -------------------------------

# Exported: in a Huffman block (model MU, tables of l1, l2), a slice with
# room (kr != 0) and symbols (k != 0) within the block's tokens (k <=
# lent ts) reads the first k tokens: the reader past them, their bytes on
# the output window, still in the block; the invariant holds for the
# model past them
def HSK(+z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +T: List<&2, Bool>, +F: List<&2, U32>,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == eof : Bool}, +hEd: {Nat.is_lt(Wr.ew(eof, N), Lk.Bd(d)) == True{} : Bool},
    +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hlim: {Nat.is_lt(U32.to_nat(lim), Lk.Bd(e)) == True{} : Bool}, +hQ: {S.p2(15n) == Q : Nat}, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool},
    +l1: List<&2, Nat>, +l2: List<&2, Nat>, +ts: List<&2, St.Tk>, +fin: Bool, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>,
    +dl1: Nat, +Lt1: Arr.D.BT, +nU1: U32, +dl2: Nat, +Lt2: Arr.D.BT, +nU2: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool},
    +r: Hb.RS, +os: List<&2, U32>, +G: List<&2, U32>, +pos: U32,
    +hi: {Hb.rinv(r) == True{} : Bool}, +hP: {Bool.and(Bool.not(eof), Nat.is_lt(N, Hb.rP(r))) == False{} : Bool},
    +hV: {Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), 16n), Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r)) == S.app(Wm.menc(Wm.MU{l1, l2, ts, fin, o, fs, ps}), T) : List<&2, Bool>},
    +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hg: {gok(os, G, Q) == False{} : Bool},
    +hw: {Wm.mwf(Wm.MU{l1, l2, ts, fin, o, fs, ps}, Lk.lapp(os, G), Q) == True{} : Bool}, +hs: {Wm.msem(Wm.MU{l1, l2, ts, fin, o, fs, ps}, Lk.lapp(os, G)) == F : List<&2, U32>},
    +hkr: {U32.is_eq(kr(pos, lim), 0) == False{} : Bool}, +hk0: {U32.is_eq(kk(eof, r, n, pos, lim), 0) == False{} : Bool}, +hK: {Nat.is_lt(Hb.lent(ts), U32.to_nat(kk(eof, r, n, pos, lim))) == False{} : Bool})
    -> Sigma<&2, &2, {W.slice(W.PHuf{D.Hs{Hb.HF(Lt1, l1, nU1), Hb.HF(Lt2, l2, nU2)}}, W.avail(Hb.BR(d, Wp.win(z, I, N), n, r), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, fin, lim, eof)
         == W.Wz{Hb.BR(d, Wp.win(z, I, N), n, Wc.tsrl(Wb.ttk(U32.to_nat(kk(eof, r, n, pos, lim)), ts), Wp.win(z, I, N), l1, l2, r)), Arr.AR.toArr(Pk.packr(e, St.tsem(Wb.ttk(U32.to_nat(kk(eof, r, n, pos, lim)), ts), os))), Hb.tsa(Wb.ttk(U32.to_nat(kk(eof, r, n, pos, lim)), ts), pos), W.PHuf{D.Hs{Hb.HF(Lt1, l1, nU1), Hb.HF(Lt2, l2, nU2)}}, fin} : W.Wz}, _ =>
       GI(z, I, N, eof, T, Q, F, Wm.MU{l1, l2, Wb.tdp(U32.to_nat(kk(eof, r, n, pos, lim)), ts), fin, o, fs, ps}, Wc.tsrl(Wb.ttk(U32.to_nat(kk(eof, r, n, pos, lim)), ts), Wp.win(z, I, N), l1, l2, r), St.tsem(Wb.ttk(U32.to_nat(kk(eof, r, n, pos, lim)), ts), os), G, Hb.tsa(Wb.ttk(U32.to_nat(kk(eof, r, n, pos, lim)), ts), pos))>:
  +rs = Wp.win(z, I, N)
  +E = Wr.ew(eof, N)
  +b = bud(eof, Hb.rpos(r), n)
  +k = kk(eof, r, n, pos, lim)
  +K = U32.to_nat(k)
  +us = Wb.ttk(K, ts)
  +H = Lk.lapp(os, G)
  +enc = Wc.enctl(l1, l2, us)
  +M = Wm.menc(Wm.MU{l1, l2, Wb.tdp(K, ts), fin, o, fs, ps})
  +Wh = Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), 16n), Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r))
  +V = Hb.rview(rs, E, r)
  +Y = Wr.wy(eof, z, I, N)
  +os2 = St.tsem(us, os)
  +hl = HL(z, I, N, eof, d, hzI, hEd)
  +hn2 = Equal.trans(Nat, U32.to_nat(n), N, Pk.lenn(rs), hn, Equal.sym(Nat, Pk.lenn(rs), N, Wr.wlen(z, I, N, hzI)))
  +hkl = Wb.ttk.len(K, ts, hK)
  +hk = Equal.sym(Nat, Hb.lent(us), K, hkl)
  +e1 = Wr.WX(eof, z, I, N, hE, hzI, Hb.rP(r), Hb.rC(r), Hb.rbuf(r), hP)
  +e2 = Equal.trans(List<&2, Bool>, Wh, S.app(Wm.menc(Wm.MU{l1, l2, ts, fin, o, fs, ps}), T), S.app(S.app(enc, M), T), hV,
    Equal.cong(List<&2, Bool>, List<&2, Bool>, x => S.app(x, T), Wm.menc(Wm.MU{l1, l2, ts, fin, o, fs, ps}), S.app(enc, M), Wm.MU.enc(K, l1, l2, ts, fin, o, fs, ps)))
  +hwo = GSH(us, l1, l2, os, G, Q, hQ, hg, Wm.MU.wk(K, l1, l2, ts, fin, o, fs, ps, H, Q, hw))
  +hE48 = Nt.le.rwb(S.blen(enc), Nat.mul(Hb.lent(us), 48n), Nat.mul(K, 48n), Equal.cong(Nat, Nat, x => Nat.mul(x, 48n), Hb.lent(us), K, hkl),
    Wb.enctl.le(us, l1, l2, Wb.tbv.l15(dl1, Lt1, l1, nU1, Q, ht1), Wb.tbv.l15(dl2, Lt2, l2, nU2, Q, ht2), os, hwo))
  +hb = Ws.SLi(b, k, Ws.min.r(kr(pos, lim), ki(b)), hk0)
  +hfit = FITX(eof, z, I, N, n, hn, r, hi, enc, M, T, hT, e1, e2, K, hE48, hb)
  +R = Wv.bdrop(S.blen(enc), V)
  +hR = Wr.VT.b(V, enc, hfit)
  +hv = Wr.VT.a(Wh, V, Y, enc, M, T, e1, e2, hfit)
  +t1 = Wb.tsem.le(us, l1, l2, os, hwo)
  +eT = Equal.trans(Nat, Nat.add(Nat.mul(Hb.lent(us), 258n), Pk.lenn(os)), Nat.add(Nat.mul(K, 258n), Pk.lenn(os)), Nat.add(Nat.mul(K, 258n), U32.to_nat(pos)),
    Equal.cong(Nat, Nat, x => Nat.add(Nat.mul(x, 258n), Pk.lenn(os)), Hb.lent(us), K, hkl),
    Equal.cong(Nat, Nat, x => Nat.add(Nat.mul(K, 258n), x), Pk.lenn(os), U32.to_nat(pos), Equal.sym(Nat, U32.to_nat(pos), Pk.lenn(os), hat)))
  +t2 = Nt.le.rwb(Pk.lenn(os2), Nat.add(Nat.mul(Hb.lent(us), 258n), Pk.lenn(os)), Nat.add(Nat.mul(K, 258n), U32.to_nat(pos)), eT, t1)
  +t3 = Ws.SLo(pos, lim, k, Ws.min.l(kr(pos, lim), ki(b)), hkr)
  +hO = Nt.lelt(Pk.lenn(os2), U32.to_nat(lim), Lk.Bd(e), Nt.le.trans(Pk.lenn(os2), Nat.add(Nat.mul(K, 258n), U32.to_nat(pos)), U32.to_nat(lim), t2, t3), hlim)
  +eq = Equal.trans(W.Wz, W.sl_huf((Hb.BR(d, rs, n, r), b), Arr.AR.toArr(Pk.packr(e, os)), pos, D.Hs{Hb.HF(Lt1, l1, nU1), Hb.HF(Lt2, l2, nU2)}, fin, lim),
    W.wc_run(False{}, False{}, k, Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), pos, D.Hs{Hb.HF(Lt1, l1, nU1), Hb.HF(Lt2, l2, nU2)}, fin),
    W.Wz{Hb.BR(d, rs, n, Wc.tsrl(us, rs, l1, l2, r)), Arr.AR.toArr(Pk.packr(e, os2)), Hb.tsa(us, pos), W.PHuf{D.Hs{Hb.HF(Lt1, l1, nU1), Hb.HF(Lt2, l2, nU2)}}, fin},
    Ws.SLH(Hb.BR(d, rs, n, r), b, Arr.AR.toArr(Pk.packr(e, os)), pos, D.Hs{Hb.HF(Lt1, l1, nU1), Hb.HF(Lt2, l2, nU2)}, fin, lim, hkr, hk0),
    Ws.WCK(us, dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, Q, hQ, ht1, ht2, d, hd, h2, rs, hl, n, hn2, E, hEd, r, hi, e, he, h2e, os, pos, hat, fin, R, hR, hv, hwo, hO, k, hk))
  +r2 = Wc.tsrl(us, rs, l1, l2, r)
  +hi2 = Wc.CP.i(us, dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, Q, hQ, ht1, ht2, d, hd, h2, rs, hl, n, hn2, E, hEd, r, hi, e, he, h2e, os, pos, hat, k, fin, R, hR, hv, hwo, hO)
  +hv2 = Wc.CP.v(us, dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, Q, hQ, ht1, ht2, d, hd, h2, rs, hl, n, hn2, E, hEd, r, hi, e, he, h2e, os, pos, hat, k, fin, R, hR, hv, hwo, hO)
  +hat2 = Wc.CP.a(us, dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, Q, hQ, ht1, ht2, d, hd, h2, rs, hl, n, hn2, E, hEd, r, hi, e, he, h2e, os, pos, hat, k, fin, R, hR, hv, hwo, hO)
  +hP2 = PNX(eof, rs, N, r2, hi2, R, hR, hv2)
  +V2 = Hb.rview(rs, E, r2)
  +hV2 = Equal.trans(List<&2, Bool>, Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), 16n), Nat.add(I, Hb.rP(r2)), Hb.rC(r2), Hb.rbuf(r2)), S.app(V2, Y), S.app(M, T),
    Wr.WX(eof, z, I, N, hE, hzI, Hb.rP(r2), Hb.rC(r2), Hb.rbuf(r2), hP2),
    Wr.VT.c(Wh, V, Y, enc, M, T, e1, e2, hfit, V2, hv2))
  +hg2 = GOK(os, os2, G, Q, Dc.tsem.ge(us, os), hg)
  +ext = Wl.tswl.ext(us, l1, l2, os, G, hwo)
  +hw2 = Equal.trans(Bool, Wm.mwf(Wm.MU{l1, l2, Wb.tdp(K, ts), fin, o, fs, ps}, Lk.lapp(os2, G), Q), Wm.mwf(Wm.MU{l1, l2, Wb.tdp(K, ts), fin, o, fs, ps}, St.tsem(us, H), Q), True{},
    Equal.cong(List<&2, U32>, Bool, x => Wm.mwf(Wm.MU{l1, l2, Wb.tdp(K, ts), fin, o, fs, ps}, x, Q), Lk.lapp(os2, G), St.tsem(us, H), Equal.sym(List<&2, U32>, St.tsem(us, H), Lk.lapp(os2, G), ext)),
    Wm.MU.wf(K, l1, l2, ts, fin, o, fs, ps, H, Q, hw))
  +hs2 = Equal.trans(List<&2, U32>, Wm.msem(Wm.MU{l1, l2, Wb.tdp(K, ts), fin, o, fs, ps}, Lk.lapp(os2, G)), Wm.msem(Wm.MU{l1, l2, Wb.tdp(K, ts), fin, o, fs, ps}, St.tsem(us, H)), F,
    Equal.cong(List<&2, U32>, List<&2, U32>, x => Wm.msem(Wm.MU{l1, l2, Wb.tdp(K, ts), fin, o, fs, ps}, x), Lk.lapp(os2, G), St.tsem(us, H), Equal.sym(List<&2, U32>, St.tsem(us, H), Lk.lapp(os2, G), ext)),
    Equal.trans(List<&2, U32>, Wm.msem(Wm.MU{l1, l2, Wb.tdp(K, ts), fin, o, fs, ps}, St.tsem(us, H)), Wm.msem(Wm.MU{l1, l2, ts, fin, o, fs, ps}, H), F, Equal.sym(List<&2, U32>, Wm.msem(Wm.MU{l1, l2, ts, fin, o, fs, ps}, H), Wm.msem(Wm.MU{l1, l2, Wb.tdp(K, ts), fin, o, fs, ps}, St.tsem(us, H)), Wm.MU.sem(K, l1, l2, ts, fin, o, fs, ps, H)), hs))
  (eq, (hi2, (hP2, (hV2, (hat2, (hg2, (hw2, hs2)))))))

# The Huffman block's end
# -----------------------

# Exported: k past the block's tokens, the first k of them are all
def ttk.all(n: Nat, +ts: List<&2, St.Tk>, +h: {Nat.is_lt(Hb.lent(ts), n) == True{} : Bool}) -> {Wb.ttk(n, ts) == ts : List<&2, St.Tk>}:
  match n ts:
    case 0n ts:
      Nt.nolt0({Wb.ttk(0n, ts) == ts : List<&2, St.Tk>}, Hb.lent(ts), h)
    case 1n+(+p) Nil{}:
      {==}
    case 1n+(+p) Con{+t, +q}:
      Equal.cong(List<&2, St.Tk>, List<&2, St.Tk>, x => Con{t, x}, Wb.ttk(p, q), q, ttk.all(p, q, h))

# Exported: a block's tokens and end of block are at most 48 bits each
def ENC.le(K: Nat, +ts: List<&2, St.Tk>, +l1: List<&2, Nat>, +l2: List<&2, Nat>, +h1: {S.all_le15(l1) == True{} : Bool}, +h2: {S.all_le15(l2) == True{} : Bool}, +h: List<&2, U32>, +hw: {Hb.tsw(ts, l1, l2, h) == True{} : Bool}, +hK: {Nat.is_lt(Hb.lent(ts), K) == True{} : Bool}) -> {Nat.is_lt(S.blen(St.encts(l1, l2, ts)), 1n+Nat.mul(K, 48n)) == True{} : Bool}:
  match K ts:
    case 0n ts:
      Nt.nolt0({Nat.is_lt(S.blen(St.encts(l1, l2, ts)), 1n+Nat.mul(0n, 48n)) == True{} : Bool}, Hb.lent(ts), hK)
    case 1n+(+p) Nil{}:
      Nt.lt.le2(S.blen(S.hbits(l1, 256n)), 16n, 1n+Nat.mul(1n+p, 48n), Wb.hb.le(l1, h1, 256n), {==})
    case 1n+(+p) Con{+t, +q}:
      match t:
        case St.TL{+b}:
          Wb.app.le(St.enct(l1, l2, St.TL{b}), St.encts(l1, l2, q), 48n, Nat.mul(p, 48n), Wb.tl.le(l1, l2, h1, b),
            ENC.le(p, q, l1, l2, h1, h2, Con{b, h}, Arr.BP.and.r(Hb.tkL(l1, b), Hb.tsw(q, l1, l2, Con{b, h}), hw), hK))
        case St.TC{+lc, +lx, +dc, +dx}:
          +hk = Arr.BP.and.l(Hb.tkC(l1, l2, lc, lx, dc, dx, h), Hb.tsw(q, l1, l2, St.rep(St.tlen(lc, lx), St.tdist(dc, dx), h)), hw)
          +hr = Arr.BP.and.r(Hb.tkC(l1, l2, lc, lx, dc, dx, h), Hb.tsw(q, l1, l2, St.rep(St.tlen(lc, lx), St.tdist(dc, dx), h)), hw)
          Wb.app.le(St.enct(l1, l2, St.TC{lc, lx, dc, dx}), St.encts(l1, l2, q), 48n, Nat.mul(p, 48n), Wb.tc.le(l1, l2, h1, h2, lc, lx, dc, dx, Wb.tkC.lc(l1, l2, lc, lx, dc, dx, h, hk), Wb.tkC.dc(l1, l2, lc, lx, dc, dx, h, hk)),
            ENC.le(p, q, l1, l2, h1, h2, St.rep(St.tlen(lc, lx), St.tdist(dc, dx), h), hr, hK))

# a block's tokens fitting the history fit the window
def TSH(+ts: List<&2, St.Tk>, +l1: List<&2, Nat>, +l2: List<&2, Nat>, +os: List<&2, U32>, G: List<&2, U32>, +Q: Nat, +eQ: {S.p2(15n) == Q : Nat}, +hg: {gok(os, G, Q) == False{} : Bool}, +hw: {Hb.tsw(ts, l1, l2, Lk.lapp(os, G)) == True{} : Bool}) -> {Hb.tsw(ts, l1, l2, os) == True{} : Bool}:
  match G:
    case Nil{}:
      Equal.trans(Bool, Hb.tsw(ts, l1, l2, os), Hb.tsw(ts, l1, l2, Lk.lapp(os, [])), True{},
        Equal.cong(List<&2, U32>, Bool, x => Hb.tsw(ts, l1, l2, x), os, Lk.lapp(os, []), Equal.sym(List<&2, U32>, Lk.lapp(os, []), os, Lk.lapp.nil(os))), hw)
    case Con{+g, +q}:
      Wl.tsw.shrink(ts, l1, l2, os, Con{g, q}, Q, eQ, hg, hw)

# Exported: in a Huffman block, a slice with room and symbols past the
# block's tokens (k > lent ts) reads them and the end of block: the reader
# past it, their bytes on the output window, before the next header with
# BFINAL as last (which says whether blocks follow)
def HSE(+z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +T: List<&2, Bool>, +F: List<&2, U32>,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == eof : Bool}, +hEd: {Nat.is_lt(Wr.ew(eof, N), Lk.Bd(d)) == True{} : Bool},
    +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hlim: {Nat.is_lt(U32.to_nat(lim), Lk.Bd(e)) == True{} : Bool}, +hQ: {S.p2(15n) == Q : Nat}, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool},
    +l1: List<&2, Nat>, +l2: List<&2, Nat>, +ts: List<&2, St.Tk>, +fin: Bool, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>,
    +dl1: Nat, +Lt1: Arr.D.BT, +nU1: U32, +dl2: Nat, +Lt2: Arr.D.BT, +nU2: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool},
    +r: Hb.RS, +os: List<&2, U32>, +G: List<&2, U32>, +pos: U32,
    +hi: {Hb.rinv(r) == True{} : Bool}, +hP: {Bool.and(Bool.not(eof), Nat.is_lt(N, Hb.rP(r))) == False{} : Bool},
    +hV: {Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), 16n), Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r)) == S.app(Wm.menc(Wm.MU{l1, l2, ts, fin, o, fs, ps}), T) : List<&2, Bool>},
    +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hg: {gok(os, G, Q) == False{} : Bool},
    +hw: {Wm.mwf(Wm.MU{l1, l2, ts, fin, o, fs, ps}, Lk.lapp(os, G), Q) == True{} : Bool}, +hs: {Wm.msem(Wm.MU{l1, l2, ts, fin, o, fs, ps}, Lk.lapp(os, G)) == F : List<&2, U32>},
    +hkr: {U32.is_eq(kr(pos, lim), 0) == False{} : Bool}, +hk0: {U32.is_eq(kk(eof, r, n, pos, lim), 0) == False{} : Bool}, +hKe: {Nat.is_lt(Hb.lent(ts), U32.to_nat(kk(eof, r, n, pos, lim))) == True{} : Bool})
    -> Sigma<&2, &2, {W.slice(W.PHuf{D.Hs{Hb.HF(Lt1, l1, nU1), Hb.HF(Lt2, l2, nU2)}}, W.avail(Hb.BR(d, Wp.win(z, I, N), n, r), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, fin, lim, eof)
         == W.Wz{Hb.BR(d, Wp.win(z, I, N), n, Hb.tsr(ts, Wp.win(z, I, N), l1, l2, r)), Arr.AR.toArr(Pk.packr(e, St.tsem(ts, os))), Hb.tsa(ts, pos), W.PHead{}, fin} : W.Wz}, _ =>
       Sigma<&2, &2, {Dc.beq(fin, Dc.isnilF(fs)) == True{} : Bool}, _ =>
       GI(z, I, N, eof, T, Q, F, Wm.MH{o, fs, ps}, Hb.tsr(ts, Wp.win(z, I, N), l1, l2, r), St.tsem(ts, os), G, Hb.tsa(ts, pos))>>:
  +rs = Wp.win(z, I, N)
  +E = Wr.ew(eof, N)
  +b = bud(eof, Hb.rpos(r), n)
  +k = kk(eof, r, n, pos, lim)
  +K = U32.to_nat(k)
  +H = Lk.lapp(os, G)
  +enc = St.encts(l1, l2, ts)
  +M = Wm.menc(Wm.MH{o, fs, ps})
  +Wh = Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), 16n), Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r))
  +V = Hb.rview(rs, E, r)
  +Y = Wr.wy(eof, z, I, N)
  +os2 = St.tsem(ts, os)
  +hl = HL(z, I, N, eof, d, hzI, hEd)
  +hn2 = Equal.trans(Nat, U32.to_nat(n), N, Pk.lenn(rs), hn, Equal.sym(Nat, Pk.lenn(rs), N, Wr.wlen(z, I, N, hzI)))
  +e1 = Wr.WX(eof, z, I, N, hE, hzI, Hb.rP(r), Hb.rC(r), Hb.rbuf(r), hP)
  +e2 = Equal.trans(List<&2, Bool>, Wh, S.app(Wm.menc(Wm.MU{l1, l2, ts, fin, o, fs, ps}), T), S.app(S.app(enc, M), T), hV,
    Equal.cong(List<&2, Bool>, List<&2, Bool>, x => S.app(x, T), Wm.menc(Wm.MU{l1, l2, ts, fin, o, fs, ps}), S.app(enc, M), Wm.MU.end.enc(l1, l2, ts, fin, o, fs, ps)))
  +hwo = TSH(ts, l1, l2, os, G, Q, hQ, hg, Wm.MU.wt(l1, l2, ts, fin, o, fs, ps, H, Q, hw))
  +hE48 = ENC.le(K, ts, l1, l2, Wb.tbv.l15(dl1, Lt1, l1, nU1, Q, ht1), Wb.tbv.l15(dl2, Lt2, l2, nU2, Q, ht2), os, hwo, hKe)
  +hb = Ws.SLi(b, k, Ws.min.r(kr(pos, lim), ki(b)), hk0)
  +hfit = FITX(eof, z, I, N, n, hn, r, hi, enc, M, T, hT, e1, e2, K, hE48, hb)
  +R = Wv.bdrop(S.blen(enc), V)
  +hR = Wr.VT.b(V, enc, hfit)
  +hv = Wr.VT.a(Wh, V, Y, enc, M, T, e1, e2, hfit)
  +ea = ttk.all(K, ts, hKe)
  +t0 = Wb.tsem.le(Wb.ttk(K, ts), l1, l2, os, Wb.tsw.tk(K, ts, l1, l2, os, hwo))
  +t1 = Equal.trans(Bool, Nat.is_lt(Pk.lenn(os2), 1n+Nat.add(Nat.mul(Hb.lent(ts), 258n), Pk.lenn(os))), Nat.is_lt(Pk.lenn(St.tsem(Wb.ttk(K, ts), os)), 1n+Nat.add(Nat.mul(Hb.lent(Wb.ttk(K, ts)), 258n), Pk.lenn(os))), True{},
    Equal.cong(List<&2, St.Tk>, Bool, x => Nat.is_lt(Pk.lenn(St.tsem(x, os)), 1n+Nat.add(Nat.mul(Hb.lent(x), 258n), Pk.lenn(os))), ts, Wb.ttk(K, ts), Equal.sym(List<&2, St.Tk>, Wb.ttk(K, ts), ts, ea)), t0)
  +t2 = Nt.add.le(Nat.mul(Hb.lent(ts), 258n), Pk.lenn(os), Nat.mul(K, 258n), U32.to_nat(pos), Ws.mul.lec(Hb.lent(ts), K, 258n, Nt.lt.le1(Hb.lent(ts), K, hKe)),
    Nt.le.rw(Pk.lenn(os), U32.to_nat(pos), U32.to_nat(pos), Equal.sym(Nat, U32.to_nat(pos), Pk.lenn(os), hat), Nt.le.refl(U32.to_nat(pos))))
  +t3 = Ws.SLo(pos, lim, k, Ws.min.l(kr(pos, lim), ki(b)), hkr)
  +t4 = Nt.le.trans(Pk.lenn(os2), Nat.add(Nat.mul(Hb.lent(ts), 258n), Pk.lenn(os)), Nat.add(Nat.mul(K, 258n), U32.to_nat(pos)), t1, t2)
  +hO = Nt.lelt(Pk.lenn(os2), U32.to_nat(lim), Lk.Bd(e), Nt.le.trans(Pk.lenn(os2), Nat.add(Nat.mul(K, 258n), U32.to_nat(pos)), U32.to_nat(lim), t4, t3), hlim)
  +eq = Equal.trans(W.Wz, W.sl_huf((Hb.BR(d, rs, n, r), b), Arr.AR.toArr(Pk.packr(e, os)), pos, D.Hs{Hb.HF(Lt1, l1, nU1), Hb.HF(Lt2, l2, nU2)}, fin, lim),
    W.wc_run(False{}, False{}, k, Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), pos, D.Hs{Hb.HF(Lt1, l1, nU1), Hb.HF(Lt2, l2, nU2)}, fin),
    W.Wz{Hb.BR(d, rs, n, Hb.tsr(ts, rs, l1, l2, r)), Arr.AR.toArr(Pk.packr(e, os2)), Hb.tsa(ts, pos), W.PHead{}, fin},
    Ws.SLH(Hb.BR(d, rs, n, r), b, Arr.AR.toArr(Pk.packr(e, os)), pos, D.Hs{Hb.HF(Lt1, l1, nU1), Hb.HF(Lt2, l2, nU2)}, fin, lim, hkr, hk0),
    Ws.WCE(ts, dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, Q, hQ, ht1, ht2, d, hd, h2, rs, hl, n, hn2, E, hEd, r, hi, e, he, h2e, os, pos, hat, fin, R, hR, hv, hwo, hO, k, hKe))
  +r2 = Hb.tsr(ts, rs, l1, l2, r)
  +hi2 = Hb.CL.i(K, ts, dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, Q, hQ, ht1, ht2, d, hd, h2, rs, hl, n, hn2, E, hEd, r, hi, e, he, h2e, os, pos, hat, k, fin, R, hR, hv, hwo, hO, hKe)
  +hv2 = Hb.CL.v(K, ts, dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, Q, hQ, ht1, ht2, d, hd, h2, rs, hl, n, hn2, E, hEd, r, hi, e, he, h2e, os, pos, hat, k, fin, R, hR, hv, hwo, hO, hKe)
  +hat2 = Hb.CL.a(K, ts, dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, Q, hQ, ht1, ht2, d, hd, h2, rs, hl, n, hn2, E, hEd, r, hi, e, he, h2e, os, pos, hat, k, fin, R, hR, hv, hwo, hO, hKe)
  +hP2 = PNX(eof, rs, N, r2, hi2, R, hR, hv2)
  +V2 = Hb.rview(rs, E, r2)
  +hV2 = Equal.trans(List<&2, Bool>, Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), 16n), Nat.add(I, Hb.rP(r2)), Hb.rC(r2), Hb.rbuf(r2)), S.app(V2, Y), S.app(M, T),
    Wr.WX(eof, z, I, N, hE, hzI, Hb.rP(r2), Hb.rC(r2), Hb.rbuf(r2), hP2),
    Wr.VT.c(Wh, V, Y, enc, M, T, e1, e2, hfit, V2, hv2))
  +hg2 = GOK(os, os2, G, Q, Dc.tsem.ge(ts, os), hg)
  +ext = Eh.tsw.ext(ts, l1, l2, os, G, hwo)
  +hw2 = Equal.trans(Bool, Wm.mwf(Wm.MH{o, fs, ps}, Lk.lapp(os2, G), Q), Wm.mwf(Wm.MH{o, fs, ps}, St.tsem(ts, H), Q), True{},
    Equal.cong(List<&2, U32>, Bool, x => Wm.mwf(Wm.MH{o, fs, ps}, x, Q), Lk.lapp(os2, G), St.tsem(ts, H), Equal.sym(List<&2, U32>, St.tsem(ts, H), Lk.lapp(os2, G), ext)),
    Wm.MU.end.wf(l1, l2, ts, fin, o, fs, ps, H, Q, hw))
  +hs2 = Equal.trans(List<&2, U32>, Wm.msem(Wm.MH{o, fs, ps}, Lk.lapp(os2, G)), Wm.msem(Wm.MH{o, fs, ps}, St.tsem(ts, H)), F,
    Equal.cong(List<&2, U32>, List<&2, U32>, x => Wm.msem(Wm.MH{o, fs, ps}, x), Lk.lapp(os2, G), St.tsem(ts, H), Equal.sym(List<&2, U32>, St.tsem(ts, H), Lk.lapp(os2, G), ext)),
    Equal.trans(List<&2, U32>, Wm.msem(Wm.MH{o, fs, ps}, St.tsem(ts, H)), Wm.msem(Wm.MU{l1, l2, ts, fin, o, fs, ps}, H), F, Equal.sym(List<&2, U32>, Wm.msem(Wm.MU{l1, l2, ts, fin, o, fs, ps}, H), Wm.msem(Wm.MH{o, fs, ps}, St.tsem(ts, H)), Wm.MU.end.sem(l1, l2, ts, fin, o, fs, ps, H)), hs))
  +hfin = Wm.MU.fin(l1, l2, ts, fin, o, fs, ps, H, Q, hw)
  (eq, (hfin, (hi2, (hP2, (hV2, (hat2, (hg2, (hw2, hs2))))))))

# Block headers
# -------------

def e1024() -> {U32.to_nat(1024) == Arr.AR.P2(10n) : Nat}:
  Equal.trans(Nat, U32.to_nat(1024), U32.to_nat(Arr.AR.A.pow(10n)), Arr.AR.P2(10n), Equal.cong(U32, Nat, w => U32.to_nat(w), 1024, Arr.AR.A.pow(10n), {==}), Arr.AR.pow.val(10n, {==}))

# a header's bits (at most 8 * 1024 - 128) fit the window's view with
# 128 to spare: at the input's end always, mid-stream when the budget is
# 1024 bytes or more (the header slice's test)
def FITH(eof: Bool, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +r: Hb.RS, +hi: {Hb.rinv(r) == True{} : Bool}, +enc: List<&2, Bool>, +M: List<&2, Bool>, +T: List<&2, Bool>, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool},
    +e1: {Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), 16n), Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r)) == S.app(Hb.rview(Wp.win(z, I, N), Wr.ew(eof, N), r), Wr.wy(eof, z, I, N)) : List<&2, Bool>},
    +e2: {Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), 16n), Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r)) == S.app(S.app(enc, M), T) : List<&2, Bool>},
    +hH: {Nat.is_lt(Nat.add(S.blen(enc), 128n), 1n+Nat.mul(Arr.AR.P2(10n), 8n)) == True{} : Bool}, +hok: {U32.is_le(D.pick(eof, 1, 1024), bud(eof, Hb.rpos(r), n)) == True{} : Bool})
    -> {Nat.is_lt(S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(eof, N), r)), Nat.add(S.blen(enc), 128n)) == False{} : Bool}:
  match eof:
    case True{}:
      Wr.FIT.e(Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), 16n), Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r)), Hb.rview(Wp.win(z, I, N), Nat.add(N, 16n), r), enc, M, T, e1, e2, hT)
    case False{}:
      +p = Hb.rpos(r)
      +av = D.pick(U32.is_lt(p, n), (n - p : U32), 0)
      +SP = Nat.sub(N, Hb.rP(r))
      +C = Hb.rC(r)
      +V = Hb.rview(Wp.win(z, I, N), N, r)
      +X = Nat.add(S.blen(enc), 128n)
      +eS = Equal.trans(Nat, Nat.sub(U32.to_nat(n), U32.to_nat(p)), Nat.sub(N, U32.to_nat(p)), SP,
        Equal.cong(Nat, Nat, y => Nat.sub(y, U32.to_nat(p)), U32.to_nat(n), N, hn),
        Equal.cong(Nat, Nat, y => Nat.sub(N, y), U32.to_nat(p), Hb.rP(r), Hb.ri.P(r, hi)))
      +hB = Nt.le.rwb(U32.to_nat(av), Nat.sub(U32.to_nat(n), U32.to_nat(p)), SP, eS, Wr.BUD(p, n))
      +h0 = Nt.not.t(Nat.is_lt(U32.to_nat(av), U32.to_nat(1024)), Equal.trans(Bool, True{}, U32.is_le(1024, av), Bool.not(Nat.is_lt(U32.to_nat(av), U32.to_nat(1024))), Equal.sym(Bool, U32.is_le(1024, av), True{}, hok), Arr.BP.U.le(1024, av)))
      +h1 = Nt.le.rw(Arr.AR.P2(10n), U32.to_nat(1024), U32.to_nat(av), Equal.sym(Nat, U32.to_nat(1024), Arr.AR.P2(10n), e1024()), Nt.nlt.le(U32.to_nat(1024), U32.to_nat(av), h0))
      +l1 = Nt.le.trans(X, Nat.mul(Arr.AR.P2(10n), 8n), Nat.mul(SP, 8n), hH, Ws.mul.lec(Arr.AR.P2(10n), SP, 8n, Nt.le.trans(Arr.AR.P2(10n), U32.to_nat(av), SP, h1, hB)))
      +l2 = Nt.le.trans(X, Nat.mul(SP, 8n), Nat.add(C, Nat.mul(SP, 8n)), l1,
        Nt.le.rwb(Nat.mul(SP, 8n), Nat.add(Nat.mul(SP, 8n), C), Nat.add(C, Nat.mul(SP, 8n)), Arr.C4.Nat.add_comm(Nat.mul(SP, 8n), C), Nt.le.addr(Nat.mul(SP, 8n), C)))
      +l3 = Nt.le.rwb(X, Nat.add(C, Nat.mul(SP, 8n)), S.blen(V), Equal.sym(Nat, S.blen(V), Nat.add(C, Nat.mul(SP, 8n)), Dc.vw.len(Wp.win(z, I, N), N, Hb.rP(r), C, Hb.rbuf(r))), l2)
      Nt.le.nlt(X, S.blen(V), l3)

def H131() -> {Nat.is_lt(131n, 1n+Nat.mul(Arr.AR.P2(10n), 8n)) == True{} : Bool}:
  +b = Nt.lt.le1(17n, Arr.AR.P2(10n), Nt.le.lt(17n, Arr.AR.P2(5n), Arr.AR.P2(10n), {==}, Arr.AR.p2.lt(5n, 10n, {==})))
  Nt.le.trans(131n, Nat.mul(17n, 8n), Nat.mul(Arr.AR.P2(10n), 8n), {==}, Ws.mul.lec(17n, Arr.AR.P2(10n), 8n, b))

# Exported: past the final block (last), a header slice ends the stream:
# nothing read, nothing written
def HPE(+d: Nat, +rs: List<&2, U32>, +n: U32, +r: Hb.RS, +eof: Bool, -out: Array<U32>, +pos: U32, +lim: U32) -> {W.slice(W.PHead{}, W.avail(Hb.BR(d, rs, n, r), eof), out, pos, True{}, lim, eof) == W.Wz{Hb.BR(d, rs, n, r), out, pos, W.PEnd{}, True{}} : W.Wz}:
  {==}

# the model's codes rewritten
def MUL(+a: List<&2, Nat>, +a2: List<&2, Nat>, +ea: {a == a2 : List<&2, Nat>}, +b: List<&2, Nat>, +b2: List<&2, Nat>, +eb: {b == b2 : List<&2, Nat>}, +ts: List<&2, St.Tk>, +fin: Bool, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>) -> {Wm.MU{a, b, ts, fin, o, fs, ps} == Wm.MU{a2, b2, ts, fin, o, fs, ps} : Wm.Mp}:
  Equal.trans(Wm.Mp, Wm.MU{a, b, ts, fin, o, fs, ps}, Wm.MU{a2, b, ts, fin, o, fs, ps}, Wm.MU{a2, b2, ts, fin, o, fs, ps},
    Equal.cong(List<&2, Nat>, Wm.Mp, x => Wm.MU{x, b, ts, fin, o, fs, ps}, a, a2, ea),
    Equal.cong(List<&2, Nat>, Wm.Mp, x => Wm.MU{a2, x, ts, fin, o, fs, ps}, b, b2, eb))

# Exported: before a fixed block's header, a header slice with its budget
# reads the 3 bits: the reader past them, in the fixed tables' Huffman
# phase, the model inside the block. The code lengths are lf, ld, given
# equal to St.fixlit(), St.fixdst() (as hblock's FB.eq), the tables
# FL, FD (Hf.FLT(), Hf.FDT()) with hh (hblock's FTH): closed tables
# written out in a proof (HF(Hf.FLT(), x, 288) in a lambda, a Sigma body
# holding tbv(9n, FLT(), fixlit(), ..)) overflow the checker's stack
def HFX(+z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +T: List<&2, Bool>, +F: List<&2, U32>,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == eof : Bool}, +hEd: {Nat.is_lt(Wr.ew(eof, N), Lk.Bd(d)) == True{} : Bool},
    +hQ: {S.p2(15n) == Q : Nat}, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool},
    +fin: Bool, +ts: List<&2, St.Tk>, +o: Nat, +rr: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>,
    +r: Hb.RS, +os: List<&2, U32>, +G: List<&2, U32>, +pos: U32,
    +hi: {Hb.rinv(r) == True{} : Bool}, +hP: {Bool.and(Bool.not(eof), Nat.is_lt(N, Hb.rP(r))) == False{} : Bool},
    +hV: {Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), 16n), Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r)) == S.app(Wm.menc(Wm.MH{o, Con{St.Fb{fin, St.BF{ts}}, rr}, ps}), T) : List<&2, Bool>},
    +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hg: {gok(os, G, Q) == False{} : Bool},
    +hw: {Wm.mwf(Wm.MH{o, Con{St.Fb{fin, St.BF{ts}}, rr}, ps}, Lk.lapp(os, G), Q) == True{} : Bool}, +hs: {Wm.msem(Wm.MH{o, Con{St.Fb{fin, St.BF{ts}}, rr}, ps}, Lk.lapp(os, G)) == F : List<&2, U32>},
    +hok: {U32.is_le(D.pick(eof, 1, 1024), bud(eof, Hb.rpos(r), n)) == True{} : Bool}, +lf: List<&2, Nat>, +ef: {St.fixlit() == lf : List<&2, Nat>}, +ld: List<&2, Nat>, +ed: {St.fixdst() == ld : List<&2, Nat>}, -FL: Arr.D.BT, -FD: Arr.D.BT, +hh: {D.fixed_tables() == D.Hs{Hb.HF(FL, lf, 288), Hb.HF(FD, ld, 30)} : D.Hs})
    -> Sigma<&2, &2, {W.slice(W.PHead{}, W.avail(Hb.BR(d, Wp.win(z, I, N), n, r), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, False{}, lim, eof)
         == W.Wz{Hb.BR(d, Wp.win(z, I, N), n, Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Arr.AR.toArr(Pk.packr(e, os)), pos, W.PHuf{D.Hs{Hb.HF(FL, lf, 288), Hb.HF(FD, ld, 30)}}, fin} : W.Wz}, _ =>
       GI(z, I, N, eof, T, Q, F, Wm.MU{lf, ld, ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), rr, St.tlP(ps)}, Hb.rk(Wp.win(z, I, N), 3n, 3n, r), os, G, pos)>:
  +rs = Wp.win(z, I, N)
  +E = Wr.ew(eof, N)
  +H = Lk.lapp(os, G)
  +X = Hb.hfx(fin)
  +enc = S.bitsn(3n, X)
  +M = Wm.menc(Wm.MU{lf, ld, ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), rr, St.tlP(ps)})
  +mE = MUL(St.fixlit(), lf, ef, St.fixdst(), ld, ed, ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), rr, St.tlP(ps))
  +Wh = Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), 16n), Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r))
  +V = Hb.rview(rs, E, r)
  +Y = Wr.wy(eof, z, I, N)
  +hl = HL(z, I, N, eof, d, hzI, hEd)
  +hn2 = Equal.trans(Nat, U32.to_nat(n), N, Pk.lenn(rs), hn, Equal.sym(Nat, Pk.lenn(rs), N, Wr.wlen(z, I, N, hzI)))
  +e1 = Wr.WX(eof, z, I, N, hE, hzI, Hb.rP(r), Hb.rC(r), Hb.rbuf(r), hP)
  +e2a = Equal.trans(List<&2, Bool>, Wm.menc(Wm.MH{o, Con{St.Fb{fin, St.BF{ts}}, rr}, ps}), S.app([fin, True{}, False{}], Wm.menc(Wm.MU{St.fixlit(), St.fixdst(), ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), rr, St.tlP(ps)})), S.app([fin, True{}, False{}], M), Wm.MF.enc(fin, ts, o, rr, ps),
    Equal.cong(Wm.Mp, List<&2, Bool>, m => S.app([fin, True{}, False{}], Wm.menc(m)), Wm.MU{St.fixlit(), St.fixdst(), ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), rr, St.tlP(ps)}, Wm.MU{lf, ld, ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), rr, St.tlP(ps)}, mE))
  +e2b = Equal.sym(List<&2, Bool>, enc, [fin, True{}, False{}], Hb.hfx.bits(fin))
  +e2c = Equal.cong(List<&2, Bool>, List<&2, Bool>, x => S.app(x, M), [fin, True{}, False{}], enc, e2b)
  +e2d = Equal.trans(List<&2, Bool>, Wm.menc(Wm.MH{o, Con{St.Fb{fin, St.BF{ts}}, rr}, ps}), S.app([fin, True{}, False{}], M), S.app(enc, M), e2a, e2c)
  +e2 = Equal.trans(List<&2, Bool>, Wh, S.app(Wm.menc(Wm.MH{o, Con{St.Fb{fin, St.BF{ts}}, rr}, ps}), T), S.app(S.app(enc, M), T), hV,
    Equal.cong(List<&2, Bool>, List<&2, Bool>, x => S.app(x, T), Wm.menc(Wm.MH{o, Con{St.Fb{fin, St.BF{ts}}, rr}, ps}), S.app(enc, M), e2d))
  +hH = H131()
  +hfit = FITH(eof, z, I, N, n, hn, r, hi, enc, M, T, hT, e1, e2, hH, hok)
  +R = Wv.bdrop(S.blen(enc), V)
  +hR = Wr.VT.b(V, enc, hfit)
  +hv = Wr.VT.a(Wh, V, Y, enc, M, T, e1, e2, hfit)
  +eq0 = Equal.cong(Bool, W.Wz, c => W.sl_head(c, Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), pos), U32.is_le(D.pick(eof, 1, 1024), bud(eof, Hb.rpos(r), n)), True{}, hok)
  +r2 = Hb.rk(rs, 3n, 3n, r)
  +hi2 = Hb.BT.i(d, hd, h2, rs, hl, n, hn2, E, hEd, r, hi, 3n, {==}, X, Hb.hfx.lt(fin), R, hR, hv)
  +hv2 = Hb.BT.v(d, hd, h2, rs, hl, n, hn2, E, hEd, r, hi, 3n, {==}, X, Hb.hfx.lt(fin), R, hR, hv)
  +hP2 = PNX(eof, rs, N, r2, hi2, R, hR, hv2)
  +V2 = Hb.rview(rs, E, r2)
  +hV2 = Equal.trans(List<&2, Bool>, Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), 16n), Nat.add(I, Hb.rP(r2)), Hb.rC(r2), Hb.rbuf(r2)), S.app(V2, Y), S.app(M, T),
    Wr.WX(eof, z, I, N, hE, hzI, Hb.rP(r2), Hb.rC(r2), Hb.rbuf(r2), hP2),
    Wr.VT.c(Wh, V, Y, enc, M, T, e1, e2, hfit, V2, hv2))
  +hw2 = Equal.trans(Bool, Wm.mwf(Wm.MU{lf, ld, ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), rr, St.tlP(ps)}, H, Q), Wm.mwf(Wm.MU{St.fixlit(), St.fixdst(), ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), rr, St.tlP(ps)}, H, Q), True{},
    Equal.cong(Wm.Mp, Bool, m => Wm.mwf(m, H, Q), Wm.MU{lf, ld, ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), rr, St.tlP(ps)}, Wm.MU{St.fixlit(), St.fixdst(), ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), rr, St.tlP(ps)}, Equal.sym(Wm.Mp, Wm.MU{St.fixlit(), St.fixdst(), ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), rr, St.tlP(ps)}, Wm.MU{lf, ld, ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), rr, St.tlP(ps)}, mE)), Wm.MF.wf(fin, ts, o, rr, ps, H, Q, hw))
  +hs2 = Equal.trans(List<&2, U32>, Wm.msem(Wm.MU{lf, ld, ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), rr, St.tlP(ps)}, H), Wm.msem(Wm.MU{St.fixlit(), St.fixdst(), ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), rr, St.tlP(ps)}, H), F,
    Equal.cong(Wm.Mp, List<&2, U32>, m => Wm.msem(m, H), Wm.MU{lf, ld, ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), rr, St.tlP(ps)}, Wm.MU{St.fixlit(), St.fixdst(), ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), rr, St.tlP(ps)}, Equal.sym(Wm.Mp, Wm.MU{St.fixlit(), St.fixdst(), ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), rr, St.tlP(ps)}, Wm.MU{lf, ld, ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), rr, St.tlP(ps)}, mE)),
    Equal.trans(List<&2, U32>, Wm.msem(Wm.MU{St.fixlit(), St.fixdst(), ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), rr, St.tlP(ps)}, H), Wm.msem(Wm.MH{o, Con{St.Fb{fin, St.BF{ts}}, rr}, ps}, H), F,
      Equal.sym(List<&2, U32>, Wm.msem(Wm.MH{o, Con{St.Fb{fin, St.BF{ts}}, rr}, ps}, H), Wm.msem(Wm.MU{St.fixlit(), St.fixdst(), ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), rr, St.tlP(ps)}, H), Wm.MF.sem(fin, ts, o, rr, ps, H)), hs))
  +eqf = Equal.trans(W.Wz, W.sl_head(U32.is_le(D.pick(eof, 1, 1024), bud(eof, Hb.rpos(r), n)), Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), pos), W.sl_head(True{}, Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), pos),
     W.Wz{Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), Arr.AR.toArr(Pk.packr(e, os)), pos, W.PHuf{D.Hs{Hb.HF(FL, lf, 288), Hb.HF(FD, ld, 30)}}, fin}, eq0,
     Equal.trans(W.Wz, W.sl_head(True{}, Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), pos),
      W.Wz{Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), Arr.AR.toArr(Pk.packr(e, os)), pos, W.PHuf{D.fixed_tables()}, fin},
      W.Wz{Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), Arr.AR.toArr(Pk.packr(e, os)), pos, W.PHuf{D.Hs{Hb.HF(FL, lf, 288), Hb.HF(FD, ld, 30)}}, fin},
      Ws.WFX(d, hd, h2, rs, hl, n, hn2, E, hEd, r, hi, fin, R, hR, hv, Arr.AR.toArr(Pk.packr(e, os)), pos),
      Equal.cong(D.Hs, W.Wz, x => W.Wz{Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), Arr.AR.toArr(Pk.packr(e, os)), pos, W.PHuf{x}, fin}, D.fixed_tables(), D.Hs{Hb.HF(FL, lf, 288), Hb.HF(FD, ld, 30)}, hh)))
  (eqf,
   (hi2, (hP2, (hV2, (hat, (hg, (hw2, hs2)))))))
