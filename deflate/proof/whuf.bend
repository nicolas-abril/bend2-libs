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
import ./wchk.bend as Wk
import ./wmodel.bend as Wm
import ./wview.bend as Wv
import ./wput.bend as Wp
import ./wrun.bend as Wr
import ./decoder.bend as Dc
import ./stored.bend as So
import ./wout.bend as Wo
import ./hdyn.bend as Hd
import ./header.bend as Hh
import ./wdyn.bend as Wy
import ./hdec.bend as Hdc
import ./wmem.bend as Mw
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

# Exported: the run invariant's common part. The model is well formed
# after the history and after the member's part of it alone (Mw.mwm: the
# window's bytes past mfl), so a copy within the member fits.
def GI(+mfl: U32, +xb: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +T: List<&2, Bool>, +Q: Nat, +F: List<&2, U32>, +m: Wm.Mp, +r: Hb.RS, +os: List<&2, U32>, +G: List<&2, U32>, +pos: U32) -> Data:
  Sigma<&2, &2, {Hb.rinv(r) == True{} : Bool}, _ =>
  Sigma<&2, &2, {Bool.and(Bool.not(eof), Nat.is_lt(N, Hb.rP(r))) == False{} : Bool}, _ =>
  Sigma<&2, &2, {Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), xb), Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r)) == S.app(Wm.menc(m), T) : List<&2, Bool>}, _ =>
  Sigma<&2, &2, {U32.to_nat(pos) == Pk.lenn(os) : Nat}, _ =>
  Sigma<&2, &2, {gok(os, G, Q) == False{} : Bool}, _ =>
  Sigma<&2, &2, {Bool.and(Wm.mwf(m, Lk.lapp(os, G), Q), Mw.mwm(m, os, mfl, Q)) == True{} : Bool}, _ =>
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

def ewle(+xb: Nat, eof: Bool, +N: Nat) -> {Nat.is_lt(N, 1n+Wr.ew(xb, eof, N)) == True{} : Bool}:
  match eof:
    case True{}:
      Nt.le.addr(N, xb)
    case False{}:
      Nt.le.refl(N)

# the window's bytes are below its bound
def HL(+xb: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +d: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hEd: {Nat.is_lt(Wr.ew(xb, eof, N), Lk.Bd(d)) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(Wp.win(z, I, N)), Lk.Bd(d)) == True{} : Bool}:
  Nt.lt.rw(Pk.lenn(Wp.win(z, I, N)), N, Lk.Bd(d), Wr.wlen(z, I, N, hzI), Nt.lelt(N, Wr.ew(xb, eof, N), Lk.Bd(d), ewle(xb, eof, N), hEd))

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
def FITX(+xb: Nat, eof: Bool, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +r: Hb.RS, +hi: {Hb.rinv(r) == True{} : Bool}, +enc: List<&2, Bool>, +M: List<&2, Bool>, +T: List<&2, Bool>, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool},
    +e1: {Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), xb), Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r)) == S.app(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), r), Wr.wy(xb, eof, z, I, N)) : List<&2, Bool>},
    +e2: {Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), xb), Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r)) == S.app(S.app(enc, M), T) : List<&2, Bool>},
    +K: Nat, +hE48: {Nat.is_lt(S.blen(enc), 1n+Nat.mul(K, 48n)) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(Nat.mul(K, 6n), 16n), 1n+U32.to_nat(bud(eof, Hb.rpos(r), n))) == True{} : Bool})
    -> {Nat.is_lt(S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), r)), Nat.add(S.blen(enc), 128n)) == False{} : Bool}:
  match eof:
    case True{}:
      Wr.FIT.e(Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), xb), Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r)), Hb.rview(Wp.win(z, I, N), Nat.add(N, xb), r), enc, M, T, e1, e2, hT)
    case False{}:
      +p = Hb.rpos(r)
      +av = D.pick(U32.is_lt(p, n), (n - p : U32), 0)
      +eS = Equal.trans(Nat, Nat.sub(U32.to_nat(n), U32.to_nat(p)), Nat.sub(N, U32.to_nat(p)), Nat.sub(N, Hb.rP(r)),
        Equal.cong(Nat, Nat, y => Nat.sub(y, U32.to_nat(p)), U32.to_nat(n), N, hn),
        Equal.cong(Nat, Nat, y => Nat.sub(N, y), U32.to_nat(p), Hb.rP(r), Hb.ri.P(r, hi)))
      +hB = Nt.le.rwb(U32.to_nat(av), Nat.sub(U32.to_nat(n), U32.to_nat(p)), Nat.sub(N, Hb.rP(r)), eS, Wr.BUD(p, n))
      Wr.FIT.h(Wp.win(z, I, N), N, Hb.rP(r), Hb.rC(r), Hb.rbuf(r), enc, K, U32.to_nat(av), hE48, hb, hB)

# after a slice the reader is still within the window (mid-stream)
def PNX(+xb: Nat, eof: Bool, +rs: List<&2, U32>, +N: Nat, +r: Hb.RS, +hi: {Hb.rinv(r) == True{} : Bool}, +R: List<&2, Bool>, +hR: {Nat.is_lt(S.blen(R), 128n) == False{} : Bool}, +hv: {Hb.rview(rs, Wr.ew(xb, eof, N), r) == R : List<&2, Bool>}) -> {Bool.and(Bool.not(eof), Nat.is_lt(N, Hb.rP(r))) == False{} : Bool}:
  match eof:
    case True{}:
      {==}
    case False{}:
      +h = Equal.trans(Bool, Nat.is_lt(S.blen(Hb.rview(rs, N, r)), 128n), Nat.is_lt(S.blen(R), 128n), False{},
        Equal.cong(List<&2, Bool>, Bool, x => Nat.is_lt(S.blen(x), 128n), Hb.rview(rs, N, r), R, hv), hR)
      Wr.PIN(rs, N, Hb.rP(r), Hb.rC(r), Hb.rbuf(r), Hb.ri.c33(r, hi), h)

# The Huffman step within a block
# -------------------------------

# the slice in a Huffman block is the loop's run
def SLR(+mfl: U32, +fast: Bool, +d: Nat, +rs: List<&2, U32>, +n: U32, +r: Hb.RS, +eof: Bool, -out: Array<U32>, +pos: U32, -hs: D.Hs, +last: Bool, +lim: U32,
    +hkr: {U32.is_eq(kr(pos, lim), 0) == False{} : Bool}, +hk0: {U32.is_eq(kk(eof, r, n, pos, lim), 0) == False{} : Bool})
    -> {W.wc_run(False{}, False{}, fast, kk(eof, r, n, pos, lim), Hb.BR(d, rs, n, r), out, pos, hs, last, mfl) == W.slice(fast, W.PHuf{hs}, W.avail(Hb.BR(d, rs, n, r), eof), out, pos, last, lim, eof, mfl) : W.Wz}:
  Equal.sym(W.Wz, W.sl_huf(fast, (Hb.BR(d, rs, n, r), bud(eof, Hb.rpos(r), n)), out, pos, hs, last, lim, mfl), W.wc_run(False{}, False{}, fast, kk(eof, r, n, pos, lim), Hb.BR(d, rs, n, r), out, pos, hs, last, mfl),
    Ws.SLH(mfl, fast, Hb.BR(d, rs, n, r), bud(eof, Hb.rpos(r), n), out, pos, hs, last, lim, hkr, hk0))

# Exported: in a Huffman block (model MU, tables of l1, l2), a slice with
# room (kr != 0) and symbols (k != 0) within the block's tokens (k <=
# lent ts) reads the first k tokens: the reader past them, their bytes on
# the output window, still in the block; the invariant holds for the
# model past them
# HSK from the slice's loop: its reader and what is ahead of it
def HSK.r(+mfl: U32, +xb: Nat, +fast: Bool, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +T: List<&2, Bool>, +F: List<&2, U32>,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hEd: {Nat.is_lt(Wr.ew(xb, eof, N), Lk.Bd(d)) == True{} : Bool},
    +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +hQ: {S.p2(15n) == Q : Nat}, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool},
    +l1: List<&2, Nat>, +l2: List<&2, Nat>, +ts: List<&2, St.Tk>, +fin: Bool, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>,
    +dl1: Nat, +Lt1: Arr.D.BT, +nU1: U32, +dl2: Nat, +Lt2: Arr.D.BT, +nU2: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool},
    +r: Hb.RS, +os: List<&2, U32>, +G: List<&2, U32>, +pos: U32,
    +hi: {Hb.rinv(r) == True{} : Bool}, +hP: {Bool.and(Bool.not(eof), Nat.is_lt(N, Hb.rP(r))) == False{} : Bool},
    +hV: {Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), xb), Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r)) == S.app(Wm.menc(Wm.MU{l1, l2, ts, fin, o, fs, ps}), T) : List<&2, Bool>},
    +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hg: {gok(os, G, Q) == False{} : Bool},
    +hw: {Wm.mwf(Wm.MU{l1, l2, ts, fin, o, fs, ps}, Lk.lapp(os, G), Q) == True{} : Bool}, +hs: {Wm.msem(Wm.MU{l1, l2, ts, fin, o, fs, ps}, Lk.lapp(os, G)) == F : List<&2, U32>}, +hm: {Mw.mwm(Wm.MU{l1, l2, ts, fin, o, fs, ps}, os, mfl, Q) == True{} : Bool},
    +hkr: {U32.is_eq(kr(pos, lim), 0) == False{} : Bool}, +hk0: {U32.is_eq(kk(eof, r, n, pos, lim), 0) == False{} : Bool}, +hK: {Nat.is_lt(Hb.lent(ts), U32.to_nat(kk(eof, r, n, pos, lim))) == False{} : Bool},
    h: Ws.WZR(W.slice(fast, W.PHuf{D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}}, W.avail(Hb.BR(d, Wp.win(z, I, N), n, r), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, fin, lim, eof, mfl), d, Wp.win(z, I, N), n, Wr.ew(xb, eof, N), St.tsem(Wb.ttk(U32.to_nat(kk(eof, r, n, pos, lim)), ts), os), e, Hb.tsa(Wb.ttk(U32.to_nat(kk(eof, r, n, pos, lim)), ts), pos), W.PHuf{D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}}, fin, Wv.bdrop(S.blen(Wc.enctl(l1, l2, Wb.ttk(U32.to_nat(kk(eof, r, n, pos, lim)), ts))), Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), r))))
    -> Sigma<&2, &2, Hb.RS, r2 => Sigma<&2, &2, {W.slice(fast, W.PHuf{D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}}, W.avail(Hb.BR(d, Wp.win(z, I, N), n, r), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, fin, lim, eof, mfl)
         == W.Wz{Hb.BR(d, Wp.win(z, I, N), n, r2), Arr.AR.toArr(Pk.packr(e, St.tsem(Wb.ttk(U32.to_nat(kk(eof, r, n, pos, lim)), ts), os))), Hb.tsa(Wb.ttk(U32.to_nat(kk(eof, r, n, pos, lim)), ts), pos), W.PHuf{D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}}, fin} : W.Wz}, _ =>
       GI(mfl, xb, z, I, N, eof, T, Q, F, Wm.MU{l1, l2, Wb.tdp(U32.to_nat(kk(eof, r, n, pos, lim)), ts), fin, o, fs, ps}, r2, St.tsem(Wb.ttk(U32.to_nat(kk(eof, r, n, pos, lim)), ts), os), G, Hb.tsa(Wb.ttk(U32.to_nat(kk(eof, r, n, pos, lim)), ts), pos))>>:
  match h:
    case (+r2, +u1):
      match u1:
        case (+q, +u2):
          match u2:
            case (+hi2, +hv2):
              +rs = Wp.win(z, I, N)
              +E = Wr.ew(xb, eof, N)
              +b = bud(eof, Hb.rpos(r), n)
              +k = kk(eof, r, n, pos, lim)
              +K = U32.to_nat(k)
              +us = Wb.ttk(K, ts)
              +H = Lk.lapp(os, G)
              +enc = Wc.enctl(l1, l2, us)
              +M = Wm.menc(Wm.MU{l1, l2, Wb.tdp(K, ts), fin, o, fs, ps})
              +Wh = Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), xb), Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r))
              +V = Hb.rview(rs, E, r)
              +Y = Wr.wy(xb, eof, z, I, N)
              +os2 = St.tsem(us, os)
              +hl = HL(xb, z, I, N, eof, d, hzI, hEd)
              +hn2 = Equal.trans(Nat, U32.to_nat(n), N, Pk.lenn(rs), hn, Equal.sym(Nat, Pk.lenn(rs), N, Wr.wlen(z, I, N, hzI)))
              +hkl = Wb.ttk.len(K, ts, hK)
              +hk = Equal.sym(Nat, Hb.lent(us), K, hkl)
              +e1 = Wr.WX(xb, eof, z, I, N, hE, hzI, Hb.rP(r), Hb.rC(r), Hb.rbuf(r), hP)
              +e2 = Equal.trans(List<&2, Bool>, Wh, S.app(Wm.menc(Wm.MU{l1, l2, ts, fin, o, fs, ps}), T), S.app(S.app(enc, M), T), hV,
                Equal.cong(List<&2, Bool>, List<&2, Bool>, x => S.app(x, T), Wm.menc(Wm.MU{l1, l2, ts, fin, o, fs, ps}), S.app(enc, M), Wm.MU.enc(K, l1, l2, ts, fin, o, fs, ps)))
              +hwo = GSH(us, l1, l2, os, G, Q, hQ, hg, Wm.MU.wk(K, l1, l2, ts, fin, o, fs, ps, H, Q, hw))
              +hE48 = Nt.le.rwb(S.blen(enc), Nat.mul(Hb.lent(us), 48n), Nat.mul(K, 48n), Equal.cong(Nat, Nat, x => Nat.mul(x, 48n), Hb.lent(us), K, hkl),
                Wb.enctl.le(us, l1, l2, Wb.tbv.l15(dl1, Lt1, l1, nU1, Q, ht1), Wb.tbv.l15(dl2, Lt2, l2, nU2, Q, ht2), os, hwo))
              +hb = Ws.SLi(b, k, Ws.min.r(kr(pos, lim), ki(b)), hk0)
              +hfit = FITX(xb, eof, z, I, N, n, hn, r, hi, enc, M, T, hT, e1, e2, K, hE48, hb)
              +R = Wv.bdrop(S.blen(enc), V)
              +hR = Wr.VT.b(V, enc, hfit)
              +hv = Wr.VT.a(Wh, V, Y, enc, M, T, e1, e2, hfit)
              +t1 = Wb.tsem.le(us, l1, l2, os, hwo)
              +eT = Equal.trans(Nat, Nat.add(Nat.mul(Hb.lent(us), 258n), Pk.lenn(os)), Nat.add(Nat.mul(K, 258n), Pk.lenn(os)), Nat.add(Nat.mul(K, 258n), U32.to_nat(pos)),
                Equal.cong(Nat, Nat, x => Nat.add(Nat.mul(x, 258n), Pk.lenn(os)), Hb.lent(us), K, hkl),
                Equal.cong(Nat, Nat, x => Nat.add(Nat.mul(K, 258n), x), Pk.lenn(os), U32.to_nat(pos), Equal.sym(Nat, U32.to_nat(pos), Pk.lenn(os), hat)))
              +t2 = Nt.le.rwb(Pk.lenn(os2), Nat.add(Nat.mul(Hb.lent(us), 258n), Pk.lenn(os)), Nat.add(Nat.mul(K, 258n), U32.to_nat(pos)), eT, t1)
              +t3 = Ws.SLo(pos, lim, k, Ws.min.l(kr(pos, lim), ki(b)), hkr)
              +hO15 = Nt.lelt(15n+Pk.lenn(os2), 15n+U32.to_nat(lim), Lk.Bd(e), Nt.le.trans(Pk.lenn(os2), Nat.add(Nat.mul(K, 258n), U32.to_nat(pos)), U32.to_nat(lim), t2, t3), Nt.lt.add15(U32.to_nat(lim), Lk.Bd(e), hlim))
              +hO = Nt.lt.k(15n, Pk.lenn(os2), Lk.Bd(e), hO15)
              +hat2 = Wc.CP.a(us, dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, Q, hQ, ht1, ht2, d, hd, h2, rs, hl, n, hn2, E, hEd, r, hi, e, he, h2e, os, pos, hat, k, fin, R, hR, hv, hwo, hO)
              +hP2 = PNX(xb, eof, rs, N, r2, hi2, R, hR, hv2)
              +V2 = Hb.rview(rs, E, r2)
              +hV2 = Equal.trans(List<&2, Bool>, Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), xb), Nat.add(I, Hb.rP(r2)), Hb.rC(r2), Hb.rbuf(r2)), S.app(V2, Y), S.app(M, T),
                Wr.WX(xb, eof, z, I, N, hE, hzI, Hb.rP(r2), Hb.rC(r2), Hb.rbuf(r2), hP2),
                Wr.VT.c(Wh, V, Y, enc, M, T, e1, e2, hfit, V2, hv2))
              +hg2 = GOK(os, os2, G, Q, Dc.tsem.ge(us, os), hg)
              +ext = Wl.tswl.ext(us, l1, l2, os, G, hwo)
              +hw2 = Equal.trans(Bool, Wm.mwf(Wm.MU{l1, l2, Wb.tdp(K, ts), fin, o, fs, ps}, Lk.lapp(os2, G), Q), Wm.mwf(Wm.MU{l1, l2, Wb.tdp(K, ts), fin, o, fs, ps}, St.tsem(us, H), Q), True{},
                Equal.cong(List<&2, U32>, Bool, x => Wm.mwf(Wm.MU{l1, l2, Wb.tdp(K, ts), fin, o, fs, ps}, x, Q), Lk.lapp(os2, G), St.tsem(us, H), Equal.sym(List<&2, U32>, St.tsem(us, H), Lk.lapp(os2, G), ext)),
                Wm.MU.wf(K, l1, l2, ts, fin, o, fs, ps, H, Q, hw))
              +hs2 = Equal.trans(List<&2, U32>, Wm.msem(Wm.MU{l1, l2, Wb.tdp(K, ts), fin, o, fs, ps}, Lk.lapp(os2, G)), Wm.msem(Wm.MU{l1, l2, Wb.tdp(K, ts), fin, o, fs, ps}, St.tsem(us, H)), F,
                Equal.cong(List<&2, U32>, List<&2, U32>, x => Wm.msem(Wm.MU{l1, l2, Wb.tdp(K, ts), fin, o, fs, ps}, x), Lk.lapp(os2, G), St.tsem(us, H), Equal.sym(List<&2, U32>, St.tsem(us, H), Lk.lapp(os2, G), ext)),
                Equal.trans(List<&2, U32>, Wm.msem(Wm.MU{l1, l2, Wb.tdp(K, ts), fin, o, fs, ps}, St.tsem(us, H)), Wm.msem(Wm.MU{l1, l2, ts, fin, o, fs, ps}, H), F, Equal.sym(List<&2, U32>, Wm.msem(Wm.MU{l1, l2, ts, fin, o, fs, ps}, H), Wm.msem(Wm.MU{l1, l2, Wb.tdp(K, ts), fin, o, fs, ps}, St.tsem(us, H)), Wm.MU.sem(K, l1, l2, ts, fin, o, fs, ps, H)), hs))
              +hm2 = Mw.MWM.ts(Wm.MU{l1, l2, ts, fin, o, fs, ps}, Wm.MU{l1, l2, Wb.tdp(K, ts), fin, o, fs, ps}, us, os, mfl, Q, hm, Wm.MU.wf(K, l1, l2, ts, fin, o, fs, ps, Mw.MO(os, mfl), Q, Mw.MO.w(Wm.MU{l1, l2, ts, fin, o, fs, ps}, os, mfl, Q, hm)))
              (r2, (q, (hi2, (hP2, (hV2, (hat2, (hg2, (Eh.and.tt(Wm.mwf(Wm.MU{l1, l2, Wb.tdp(K, ts), fin, o, fs, ps}, Lk.lapp(os2, G), Q), Mw.mwm(Wm.MU{l1, l2, Wb.tdp(K, ts), fin, o, fs, ps}, os2, mfl, Q), hw2, hm2), hs2))))))))

def HSK(+mfl: U32, +xb: Nat, +fast: Bool, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +T: List<&2, Bool>, +F: List<&2, U32>,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hEd: {Nat.is_lt(Wr.ew(xb, eof, N), Lk.Bd(d)) == True{} : Bool},
    +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +hQ: {S.p2(15n) == Q : Nat}, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool},
    +l1: List<&2, Nat>, +l2: List<&2, Nat>, +ts: List<&2, St.Tk>, +fin: Bool, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>,
    +dl1: Nat, +Lt1: Arr.D.BT, +nU1: U32, +dl2: Nat, +Lt2: Arr.D.BT, +nU2: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool},
    +r: Hb.RS, +os: List<&2, U32>, +G: List<&2, U32>, +pos: U32,
    +hi: {Hb.rinv(r) == True{} : Bool}, +hP: {Bool.and(Bool.not(eof), Nat.is_lt(N, Hb.rP(r))) == False{} : Bool},
    +hV: {Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), xb), Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r)) == S.app(Wm.menc(Wm.MU{l1, l2, ts, fin, o, fs, ps}), T) : List<&2, Bool>},
    +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hg: {gok(os, G, Q) == False{} : Bool},
    +hw: {Wm.mwf(Wm.MU{l1, l2, ts, fin, o, fs, ps}, Lk.lapp(os, G), Q) == True{} : Bool}, +hs: {Wm.msem(Wm.MU{l1, l2, ts, fin, o, fs, ps}, Lk.lapp(os, G)) == F : List<&2, U32>}, +hm: {Mw.mwm(Wm.MU{l1, l2, ts, fin, o, fs, ps}, os, mfl, Q) == True{} : Bool},
    +hkr: {U32.is_eq(kr(pos, lim), 0) == False{} : Bool}, +hk0: {U32.is_eq(kk(eof, r, n, pos, lim), 0) == False{} : Bool}, +hK: {Nat.is_lt(Hb.lent(ts), U32.to_nat(kk(eof, r, n, pos, lim))) == False{} : Bool}, +hx: {St.tsx(ts) == True{} : Bool})
    -> Sigma<&2, &2, Hb.RS, r2 => Sigma<&2, &2, {W.slice(fast, W.PHuf{D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}}, W.avail(Hb.BR(d, Wp.win(z, I, N), n, r), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, fin, lim, eof, mfl)
         == W.Wz{Hb.BR(d, Wp.win(z, I, N), n, r2), Arr.AR.toArr(Pk.packr(e, St.tsem(Wb.ttk(U32.to_nat(kk(eof, r, n, pos, lim)), ts), os))), Hb.tsa(Wb.ttk(U32.to_nat(kk(eof, r, n, pos, lim)), ts), pos), W.PHuf{D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}}, fin} : W.Wz}, _ =>
       GI(mfl, xb, z, I, N, eof, T, Q, F, Wm.MU{l1, l2, Wb.tdp(U32.to_nat(kk(eof, r, n, pos, lim)), ts), fin, o, fs, ps}, r2, St.tsem(Wb.ttk(U32.to_nat(kk(eof, r, n, pos, lim)), ts), os), G, Hb.tsa(Wb.ttk(U32.to_nat(kk(eof, r, n, pos, lim)), ts), pos))>>:
  +rs = Wp.win(z, I, N)
  +E = Wr.ew(xb, eof, N)
  +b = bud(eof, Hb.rpos(r), n)
  +k = kk(eof, r, n, pos, lim)
  +K = U32.to_nat(k)
  +us = Wb.ttk(K, ts)
  +H = Lk.lapp(os, G)
  +enc = Wc.enctl(l1, l2, us)
  +M = Wm.menc(Wm.MU{l1, l2, Wb.tdp(K, ts), fin, o, fs, ps})
  +Wh = Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), xb), Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r))
  +V = Hb.rview(rs, E, r)
  +Y = Wr.wy(xb, eof, z, I, N)
  +os2 = St.tsem(us, os)
  +hl = HL(xb, z, I, N, eof, d, hzI, hEd)
  +hn2 = Equal.trans(Nat, U32.to_nat(n), N, Pk.lenn(rs), hn, Equal.sym(Nat, Pk.lenn(rs), N, Wr.wlen(z, I, N, hzI)))
  +hkl = Wb.ttk.len(K, ts, hK)
  +hk = Equal.sym(Nat, Hb.lent(us), K, hkl)
  +e1 = Wr.WX(xb, eof, z, I, N, hE, hzI, Hb.rP(r), Hb.rC(r), Hb.rbuf(r), hP)
  +e2 = Equal.trans(List<&2, Bool>, Wh, S.app(Wm.menc(Wm.MU{l1, l2, ts, fin, o, fs, ps}), T), S.app(S.app(enc, M), T), hV,
    Equal.cong(List<&2, Bool>, List<&2, Bool>, x => S.app(x, T), Wm.menc(Wm.MU{l1, l2, ts, fin, o, fs, ps}), S.app(enc, M), Wm.MU.enc(K, l1, l2, ts, fin, o, fs, ps)))
  +hwo = GSH(us, l1, l2, os, G, Q, hQ, hg, Wm.MU.wk(K, l1, l2, ts, fin, o, fs, ps, H, Q, hw))
  +hE48 = Nt.le.rwb(S.blen(enc), Nat.mul(Hb.lent(us), 48n), Nat.mul(K, 48n), Equal.cong(Nat, Nat, x => Nat.mul(x, 48n), Hb.lent(us), K, hkl),
    Wb.enctl.le(us, l1, l2, Wb.tbv.l15(dl1, Lt1, l1, nU1, Q, ht1), Wb.tbv.l15(dl2, Lt2, l2, nU2, Q, ht2), os, hwo))
  +hb = Ws.SLi(b, k, Ws.min.r(kr(pos, lim), ki(b)), hk0)
  +hfit = FITX(xb, eof, z, I, N, n, hn, r, hi, enc, M, T, hT, e1, e2, K, hE48, hb)
  +R = Wv.bdrop(S.blen(enc), V)
  +hR = Wr.VT.b(V, enc, hfit)
  +hv = Wr.VT.a(Wh, V, Y, enc, M, T, e1, e2, hfit)
  +t1 = Wb.tsem.le(us, l1, l2, os, hwo)
  +eT = Equal.trans(Nat, Nat.add(Nat.mul(Hb.lent(us), 258n), Pk.lenn(os)), Nat.add(Nat.mul(K, 258n), Pk.lenn(os)), Nat.add(Nat.mul(K, 258n), U32.to_nat(pos)),
    Equal.cong(Nat, Nat, x => Nat.add(Nat.mul(x, 258n), Pk.lenn(os)), Hb.lent(us), K, hkl),
    Equal.cong(Nat, Nat, x => Nat.add(Nat.mul(K, 258n), x), Pk.lenn(os), U32.to_nat(pos), Equal.sym(Nat, U32.to_nat(pos), Pk.lenn(os), hat)))
  +t2 = Nt.le.rwb(Pk.lenn(os2), Nat.add(Nat.mul(Hb.lent(us), 258n), Pk.lenn(os)), Nat.add(Nat.mul(K, 258n), U32.to_nat(pos)), eT, t1)
  +t3 = Ws.SLo(pos, lim, k, Ws.min.l(kr(pos, lim), ki(b)), hkr)
  +hO15 = Nt.lelt(15n+Pk.lenn(os2), 15n+U32.to_nat(lim), Lk.Bd(e), Nt.le.trans(Pk.lenn(os2), Nat.add(Nat.mul(K, 258n), U32.to_nat(pos)), U32.to_nat(lim), t2, t3), Nt.lt.add15(U32.to_nat(lim), Lk.Bd(e), hlim))
  HSK.r(mfl, xb, fast, z, I, N, n, d, eof, e, lim, Q, T, F, hd, h2, hn, hzI, hE, hEd, he, h2e, hlim, hQ, hT, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2, ht1, ht2, r, os, G, pos, hi, hP, hV, hat, hg, hw, hs, hm, hkr, hk0, hK, Ws.WZR.tr(W.slice(fast, W.PHuf{D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}}, W.avail(Hb.BR(d, Wp.win(z, I, N), n, r), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, fin, lim, eof, mfl), W.wc_run(False{}, False{}, fast, kk(eof, r, n, pos, lim), Hb.BR(d, Wp.win(z, I, N), n, r), Arr.AR.toArr(Pk.packr(e, os)), pos, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, fin, mfl), d, Wp.win(z, I, N), n, Wr.ew(xb, eof, N), St.tsem(Wb.ttk(U32.to_nat(kk(eof, r, n, pos, lim)), ts), os), e, Hb.tsa(Wb.ttk(U32.to_nat(kk(eof, r, n, pos, lim)), ts), pos), W.PHuf{D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}}, fin, Wv.bdrop(S.blen(Wc.enctl(l1, l2, Wb.ttk(U32.to_nat(kk(eof, r, n, pos, lim)), ts))), Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), r)),
    SLR(mfl, fast, d, Wp.win(z, I, N), n, r, eof, Arr.AR.toArr(Pk.packr(e, os)), pos, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, fin, lim, hkr, hk0),
    Ws.WCK(mfl, fast, us, dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, Q, hQ, ht1, ht2, d, hd, h2, rs, hl, n, hn2, E, hEd, r, hi, e, he, h2e, os, pos, hat, fin, R, hR, hv, hwo, hO15, Wk.tsx.ttk(K, ts, hx), k, hk, Mw.MO(os, mfl), Wm.MU.wk(K, l1, l2, ts, fin, o, fs, ps, Mw.MO(os, mfl), Q, Mw.MO.w(Wm.MU{l1, l2, ts, fin, o, fs, ps}, os, mfl, Q, hm)), Mw.MO.l(Wm.MU{l1, l2, ts, fin, o, fs, ps}, os, mfl, Q, hm))))

# Exported: HSK's slice leaves at most lim bytes in the output window
def HSK.ob(+xb: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +T: List<&2, Bool>, +F: List<&2, U32>,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hEd: {Nat.is_lt(Wr.ew(xb, eof, N), Lk.Bd(d)) == True{} : Bool},
    +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +hQ: {S.p2(15n) == Q : Nat}, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool},
    +l1: List<&2, Nat>, +l2: List<&2, Nat>, +ts: List<&2, St.Tk>, +fin: Bool, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>,
    +dl1: Nat, +Lt1: Arr.D.BT, +nU1: U32, +dl2: Nat, +Lt2: Arr.D.BT, +nU2: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool},
    +r: Hb.RS, +os: List<&2, U32>, +G: List<&2, U32>, +pos: U32,
    +hi: {Hb.rinv(r) == True{} : Bool}, +hP: {Bool.and(Bool.not(eof), Nat.is_lt(N, Hb.rP(r))) == False{} : Bool},
    +hV: {Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), xb), Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r)) == S.app(Wm.menc(Wm.MU{l1, l2, ts, fin, o, fs, ps}), T) : List<&2, Bool>},
    +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hg: {gok(os, G, Q) == False{} : Bool},
    +hw: {Wm.mwf(Wm.MU{l1, l2, ts, fin, o, fs, ps}, Lk.lapp(os, G), Q) == True{} : Bool}, +hs: {Wm.msem(Wm.MU{l1, l2, ts, fin, o, fs, ps}, Lk.lapp(os, G)) == F : List<&2, U32>},
    +hkr: {U32.is_eq(kr(pos, lim), 0) == False{} : Bool}, +hk0: {U32.is_eq(kk(eof, r, n, pos, lim), 0) == False{} : Bool}, +hK: {Nat.is_lt(Hb.lent(ts), U32.to_nat(kk(eof, r, n, pos, lim))) == False{} : Bool})
    -> {Nat.is_lt(Pk.lenn(St.tsem(Wb.ttk(U32.to_nat(kk(eof, r, n, pos, lim)), ts), os)), 1n+U32.to_nat(lim)) == True{} : Bool}:
  +b = bud(eof, Hb.rpos(r), n)
  +k = kk(eof, r, n, pos, lim)
  +K = U32.to_nat(k)
  +us = Wb.ttk(K, ts)
  +H = Lk.lapp(os, G)
  +os2 = St.tsem(us, os)
  +hkl = Wb.ttk.len(K, ts, hK)
  +hwo = GSH(us, l1, l2, os, G, Q, hQ, hg, Wm.MU.wk(K, l1, l2, ts, fin, o, fs, ps, H, Q, hw))
  +t1 = Wb.tsem.le(us, l1, l2, os, hwo)
  +eT = Equal.trans(Nat, Nat.add(Nat.mul(Hb.lent(us), 258n), Pk.lenn(os)), Nat.add(Nat.mul(K, 258n), Pk.lenn(os)), Nat.add(Nat.mul(K, 258n), U32.to_nat(pos)),
    Equal.cong(Nat, Nat, x => Nat.add(Nat.mul(x, 258n), Pk.lenn(os)), Hb.lent(us), K, hkl),
    Equal.cong(Nat, Nat, x => Nat.add(Nat.mul(K, 258n), x), Pk.lenn(os), U32.to_nat(pos), Equal.sym(Nat, U32.to_nat(pos), Pk.lenn(os), hat)))
  +t2 = Nt.le.rwb(Pk.lenn(os2), Nat.add(Nat.mul(Hb.lent(us), 258n), Pk.lenn(os)), Nat.add(Nat.mul(K, 258n), U32.to_nat(pos)), eT, t1)
  +t3 = Ws.SLo(pos, lim, k, Ws.min.l(kr(pos, lim), ki(b)), hkr)
  Nt.le.trans(Pk.lenn(os2), Nat.add(Nat.mul(K, 258n), U32.to_nat(pos)), U32.to_nat(lim), t2, t3)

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
# HSE from the slice's loop: its reader and what is ahead of it
def HSE.r(+mfl: U32, +xb: Nat, +fast: Bool, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +T: List<&2, Bool>, +F: List<&2, U32>,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hEd: {Nat.is_lt(Wr.ew(xb, eof, N), Lk.Bd(d)) == True{} : Bool},
    +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +hQ: {S.p2(15n) == Q : Nat}, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool},
    +l1: List<&2, Nat>, +l2: List<&2, Nat>, +ts: List<&2, St.Tk>, +fin: Bool, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>,
    +dl1: Nat, +Lt1: Arr.D.BT, +nU1: U32, +dl2: Nat, +Lt2: Arr.D.BT, +nU2: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool},
    +r: Hb.RS, +os: List<&2, U32>, +G: List<&2, U32>, +pos: U32,
    +hi: {Hb.rinv(r) == True{} : Bool}, +hP: {Bool.and(Bool.not(eof), Nat.is_lt(N, Hb.rP(r))) == False{} : Bool},
    +hV: {Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), xb), Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r)) == S.app(Wm.menc(Wm.MU{l1, l2, ts, fin, o, fs, ps}), T) : List<&2, Bool>},
    +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hg: {gok(os, G, Q) == False{} : Bool},
    +hw: {Wm.mwf(Wm.MU{l1, l2, ts, fin, o, fs, ps}, Lk.lapp(os, G), Q) == True{} : Bool}, +hs: {Wm.msem(Wm.MU{l1, l2, ts, fin, o, fs, ps}, Lk.lapp(os, G)) == F : List<&2, U32>}, +hm: {Mw.mwm(Wm.MU{l1, l2, ts, fin, o, fs, ps}, os, mfl, Q) == True{} : Bool},
    +hkr: {U32.is_eq(kr(pos, lim), 0) == False{} : Bool}, +hk0: {U32.is_eq(kk(eof, r, n, pos, lim), 0) == False{} : Bool}, +hKe: {Nat.is_lt(Hb.lent(ts), U32.to_nat(kk(eof, r, n, pos, lim))) == True{} : Bool},
    h: Ws.WZR(W.slice(fast, W.PHuf{D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}}, W.avail(Hb.BR(d, Wp.win(z, I, N), n, r), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, fin, lim, eof, mfl), d, Wp.win(z, I, N), n, Wr.ew(xb, eof, N), St.tsem(ts, os), e, Hb.tsa(ts, pos), W.PHead{}, fin, Wv.bdrop(S.blen(St.encts(l1, l2, ts)), Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), r))))
    -> Sigma<&2, &2, Hb.RS, r2 => Sigma<&2, &2, {W.slice(fast, W.PHuf{D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}}, W.avail(Hb.BR(d, Wp.win(z, I, N), n, r), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, fin, lim, eof, mfl)
         == W.Wz{Hb.BR(d, Wp.win(z, I, N), n, r2), Arr.AR.toArr(Pk.packr(e, St.tsem(ts, os))), Hb.tsa(ts, pos), W.PHead{}, fin} : W.Wz}, _ =>
       Sigma<&2, &2, {Dc.beq(fin, Dc.isnilF(fs)) == True{} : Bool}, _ =>
       GI(mfl, xb, z, I, N, eof, T, Q, F, Wm.MH{o, fs, ps}, r2, St.tsem(ts, os), G, Hb.tsa(ts, pos))>>>:
  match h:
    case (+r2, +u1):
      match u1:
        case (+q, +u2):
          match u2:
            case (+hi2, +hv2):
              +rs = Wp.win(z, I, N)
              +E = Wr.ew(xb, eof, N)
              +b = bud(eof, Hb.rpos(r), n)
              +k = kk(eof, r, n, pos, lim)
              +K = U32.to_nat(k)
              +H = Lk.lapp(os, G)
              +enc = St.encts(l1, l2, ts)
              +M = Wm.menc(Wm.MH{o, fs, ps})
              +Wh = Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), xb), Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r))
              +V = Hb.rview(rs, E, r)
              +Y = Wr.wy(xb, eof, z, I, N)
              +os2 = St.tsem(ts, os)
              +hl = HL(xb, z, I, N, eof, d, hzI, hEd)
              +hn2 = Equal.trans(Nat, U32.to_nat(n), N, Pk.lenn(rs), hn, Equal.sym(Nat, Pk.lenn(rs), N, Wr.wlen(z, I, N, hzI)))
              +e1 = Wr.WX(xb, eof, z, I, N, hE, hzI, Hb.rP(r), Hb.rC(r), Hb.rbuf(r), hP)
              +e2 = Equal.trans(List<&2, Bool>, Wh, S.app(Wm.menc(Wm.MU{l1, l2, ts, fin, o, fs, ps}), T), S.app(S.app(enc, M), T), hV,
                Equal.cong(List<&2, Bool>, List<&2, Bool>, x => S.app(x, T), Wm.menc(Wm.MU{l1, l2, ts, fin, o, fs, ps}), S.app(enc, M), Wm.MU.end.enc(l1, l2, ts, fin, o, fs, ps)))
              +hwo = TSH(ts, l1, l2, os, G, Q, hQ, hg, Wm.MU.wt(l1, l2, ts, fin, o, fs, ps, H, Q, hw))
              +hE48 = ENC.le(K, ts, l1, l2, Wb.tbv.l15(dl1, Lt1, l1, nU1, Q, ht1), Wb.tbv.l15(dl2, Lt2, l2, nU2, Q, ht2), os, hwo, hKe)
              +hb = Ws.SLi(b, k, Ws.min.r(kr(pos, lim), ki(b)), hk0)
              +hfit = FITX(xb, eof, z, I, N, n, hn, r, hi, enc, M, T, hT, e1, e2, K, hE48, hb)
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
              +hO15 = Nt.lelt(15n+Pk.lenn(os2), 15n+U32.to_nat(lim), Lk.Bd(e), Nt.le.trans(Pk.lenn(os2), Nat.add(Nat.mul(K, 258n), U32.to_nat(pos)), U32.to_nat(lim), t4, t3), Nt.lt.add15(U32.to_nat(lim), Lk.Bd(e), hlim))
              +hO = Nt.lt.k(15n, Pk.lenn(os2), Lk.Bd(e), hO15)
              +hat2 = Hb.CL.a(K, ts, dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, Q, hQ, ht1, ht2, d, hd, h2, rs, hl, n, hn2, E, hEd, r, hi, e, he, h2e, os, pos, hat, k, fin, R, hR, hv, hwo, hO, hKe)
              +hP2 = PNX(xb, eof, rs, N, r2, hi2, R, hR, hv2)
              +V2 = Hb.rview(rs, E, r2)
              +hV2 = Equal.trans(List<&2, Bool>, Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), xb), Nat.add(I, Hb.rP(r2)), Hb.rC(r2), Hb.rbuf(r2)), S.app(V2, Y), S.app(M, T),
                Wr.WX(xb, eof, z, I, N, hE, hzI, Hb.rP(r2), Hb.rC(r2), Hb.rbuf(r2), hP2),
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
              +hm2 = Mw.MWM.ts(Wm.MU{l1, l2, ts, fin, o, fs, ps}, Wm.MH{o, fs, ps}, ts, os, mfl, Q, hm, Wm.MU.end.wf(l1, l2, ts, fin, o, fs, ps, Mw.MO(os, mfl), Q, Mw.MO.w(Wm.MU{l1, l2, ts, fin, o, fs, ps}, os, mfl, Q, hm)))
              (r2, (q, (hfin, (hi2, (hP2, (hV2, (hat2, (hg2, (Eh.and.tt(Wm.mwf(Wm.MH{o, fs, ps}, Lk.lapp(os2, G), Q), Mw.mwm(Wm.MH{o, fs, ps}, os2, mfl, Q), hw2, hm2), hs2)))))))))

def HSE(+mfl: U32, +xb: Nat, +fast: Bool, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +T: List<&2, Bool>, +F: List<&2, U32>,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hEd: {Nat.is_lt(Wr.ew(xb, eof, N), Lk.Bd(d)) == True{} : Bool},
    +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +hQ: {S.p2(15n) == Q : Nat}, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool},
    +l1: List<&2, Nat>, +l2: List<&2, Nat>, +ts: List<&2, St.Tk>, +fin: Bool, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>,
    +dl1: Nat, +Lt1: Arr.D.BT, +nU1: U32, +dl2: Nat, +Lt2: Arr.D.BT, +nU2: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool},
    +r: Hb.RS, +os: List<&2, U32>, +G: List<&2, U32>, +pos: U32,
    +hi: {Hb.rinv(r) == True{} : Bool}, +hP: {Bool.and(Bool.not(eof), Nat.is_lt(N, Hb.rP(r))) == False{} : Bool},
    +hV: {Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), xb), Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r)) == S.app(Wm.menc(Wm.MU{l1, l2, ts, fin, o, fs, ps}), T) : List<&2, Bool>},
    +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hg: {gok(os, G, Q) == False{} : Bool},
    +hw: {Wm.mwf(Wm.MU{l1, l2, ts, fin, o, fs, ps}, Lk.lapp(os, G), Q) == True{} : Bool}, +hs: {Wm.msem(Wm.MU{l1, l2, ts, fin, o, fs, ps}, Lk.lapp(os, G)) == F : List<&2, U32>}, +hm: {Mw.mwm(Wm.MU{l1, l2, ts, fin, o, fs, ps}, os, mfl, Q) == True{} : Bool},
    +hkr: {U32.is_eq(kr(pos, lim), 0) == False{} : Bool}, +hk0: {U32.is_eq(kk(eof, r, n, pos, lim), 0) == False{} : Bool}, +hKe: {Nat.is_lt(Hb.lent(ts), U32.to_nat(kk(eof, r, n, pos, lim))) == True{} : Bool}, +hx: {St.tsx(ts) == True{} : Bool})
    -> Sigma<&2, &2, Hb.RS, r2 => Sigma<&2, &2, {W.slice(fast, W.PHuf{D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}}, W.avail(Hb.BR(d, Wp.win(z, I, N), n, r), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, fin, lim, eof, mfl)
         == W.Wz{Hb.BR(d, Wp.win(z, I, N), n, r2), Arr.AR.toArr(Pk.packr(e, St.tsem(ts, os))), Hb.tsa(ts, pos), W.PHead{}, fin} : W.Wz}, _ =>
       Sigma<&2, &2, {Dc.beq(fin, Dc.isnilF(fs)) == True{} : Bool}, _ =>
       GI(mfl, xb, z, I, N, eof, T, Q, F, Wm.MH{o, fs, ps}, r2, St.tsem(ts, os), G, Hb.tsa(ts, pos))>>>:
  +rs = Wp.win(z, I, N)
  +E = Wr.ew(xb, eof, N)
  +b = bud(eof, Hb.rpos(r), n)
  +k = kk(eof, r, n, pos, lim)
  +K = U32.to_nat(k)
  +H = Lk.lapp(os, G)
  +enc = St.encts(l1, l2, ts)
  +M = Wm.menc(Wm.MH{o, fs, ps})
  +Wh = Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), xb), Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r))
  +V = Hb.rview(rs, E, r)
  +Y = Wr.wy(xb, eof, z, I, N)
  +os2 = St.tsem(ts, os)
  +hl = HL(xb, z, I, N, eof, d, hzI, hEd)
  +hn2 = Equal.trans(Nat, U32.to_nat(n), N, Pk.lenn(rs), hn, Equal.sym(Nat, Pk.lenn(rs), N, Wr.wlen(z, I, N, hzI)))
  +e1 = Wr.WX(xb, eof, z, I, N, hE, hzI, Hb.rP(r), Hb.rC(r), Hb.rbuf(r), hP)
  +e2 = Equal.trans(List<&2, Bool>, Wh, S.app(Wm.menc(Wm.MU{l1, l2, ts, fin, o, fs, ps}), T), S.app(S.app(enc, M), T), hV,
    Equal.cong(List<&2, Bool>, List<&2, Bool>, x => S.app(x, T), Wm.menc(Wm.MU{l1, l2, ts, fin, o, fs, ps}), S.app(enc, M), Wm.MU.end.enc(l1, l2, ts, fin, o, fs, ps)))
  +hwo = TSH(ts, l1, l2, os, G, Q, hQ, hg, Wm.MU.wt(l1, l2, ts, fin, o, fs, ps, H, Q, hw))
  +hE48 = ENC.le(K, ts, l1, l2, Wb.tbv.l15(dl1, Lt1, l1, nU1, Q, ht1), Wb.tbv.l15(dl2, Lt2, l2, nU2, Q, ht2), os, hwo, hKe)
  +hb = Ws.SLi(b, k, Ws.min.r(kr(pos, lim), ki(b)), hk0)
  +hfit = FITX(xb, eof, z, I, N, n, hn, r, hi, enc, M, T, hT, e1, e2, K, hE48, hb)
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
  +hO15 = Nt.lelt(15n+Pk.lenn(os2), 15n+U32.to_nat(lim), Lk.Bd(e), Nt.le.trans(Pk.lenn(os2), Nat.add(Nat.mul(K, 258n), U32.to_nat(pos)), U32.to_nat(lim), t4, t3), Nt.lt.add15(U32.to_nat(lim), Lk.Bd(e), hlim))
  HSE.r(mfl, xb, fast, z, I, N, n, d, eof, e, lim, Q, T, F, hd, h2, hn, hzI, hE, hEd, he, h2e, hlim, hQ, hT, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2, ht1, ht2, r, os, G, pos, hi, hP, hV, hat, hg, hw, hs, hm, hkr, hk0, hKe, Ws.WZR.tr(W.slice(fast, W.PHuf{D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}}, W.avail(Hb.BR(d, Wp.win(z, I, N), n, r), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, fin, lim, eof, mfl), W.wc_run(False{}, False{}, fast, kk(eof, r, n, pos, lim), Hb.BR(d, Wp.win(z, I, N), n, r), Arr.AR.toArr(Pk.packr(e, os)), pos, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, fin, mfl), d, Wp.win(z, I, N), n, Wr.ew(xb, eof, N), St.tsem(ts, os), e, Hb.tsa(ts, pos), W.PHead{}, fin, Wv.bdrop(S.blen(St.encts(l1, l2, ts)), Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), r)),
    SLR(mfl, fast, d, Wp.win(z, I, N), n, r, eof, Arr.AR.toArr(Pk.packr(e, os)), pos, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, fin, lim, hkr, hk0),
    Ws.WCE(mfl, fast, ts, dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, Q, hQ, ht1, ht2, d, hd, h2, rs, hl, n, hn2, E, hEd, r, hi, e, he, h2e, os, pos, hat, fin, R, hR, hv, hwo, hO15, hx, k, hKe, Mw.MO(os, mfl), Wm.MU.wt(l1, l2, ts, fin, o, fs, ps, Mw.MO(os, mfl), Q, Mw.MO.w(Wm.MU{l1, l2, ts, fin, o, fs, ps}, os, mfl, Q, hm)), Mw.MO.l(Wm.MU{l1, l2, ts, fin, o, fs, ps}, os, mfl, Q, hm))))

# Exported: HSE's slice leaves at most lim bytes in the output window
def HSE.ob(+xb: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +T: List<&2, Bool>, +F: List<&2, U32>,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hEd: {Nat.is_lt(Wr.ew(xb, eof, N), Lk.Bd(d)) == True{} : Bool},
    +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +hQ: {S.p2(15n) == Q : Nat}, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool},
    +l1: List<&2, Nat>, +l2: List<&2, Nat>, +ts: List<&2, St.Tk>, +fin: Bool, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>,
    +dl1: Nat, +Lt1: Arr.D.BT, +nU1: U32, +dl2: Nat, +Lt2: Arr.D.BT, +nU2: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool},
    +r: Hb.RS, +os: List<&2, U32>, +G: List<&2, U32>, +pos: U32,
    +hi: {Hb.rinv(r) == True{} : Bool}, +hP: {Bool.and(Bool.not(eof), Nat.is_lt(N, Hb.rP(r))) == False{} : Bool},
    +hV: {Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), xb), Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r)) == S.app(Wm.menc(Wm.MU{l1, l2, ts, fin, o, fs, ps}), T) : List<&2, Bool>},
    +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hg: {gok(os, G, Q) == False{} : Bool},
    +hw: {Wm.mwf(Wm.MU{l1, l2, ts, fin, o, fs, ps}, Lk.lapp(os, G), Q) == True{} : Bool}, +hs: {Wm.msem(Wm.MU{l1, l2, ts, fin, o, fs, ps}, Lk.lapp(os, G)) == F : List<&2, U32>},
    +hkr: {U32.is_eq(kr(pos, lim), 0) == False{} : Bool}, +hk0: {U32.is_eq(kk(eof, r, n, pos, lim), 0) == False{} : Bool}, +hKe: {Nat.is_lt(Hb.lent(ts), U32.to_nat(kk(eof, r, n, pos, lim))) == True{} : Bool})
    -> {Nat.is_lt(Pk.lenn(St.tsem(ts, os)), 1n+U32.to_nat(lim)) == True{} : Bool}:
  +b = bud(eof, Hb.rpos(r), n)
  +k = kk(eof, r, n, pos, lim)
  +K = U32.to_nat(k)
  +H = Lk.lapp(os, G)
  +os2 = St.tsem(ts, os)
  +hwo = TSH(ts, l1, l2, os, G, Q, hQ, hg, Wm.MU.wt(l1, l2, ts, fin, o, fs, ps, H, Q, hw))
  +ea = ttk.all(K, ts, hKe)
  +t0 = Wb.tsem.le(Wb.ttk(K, ts), l1, l2, os, Wb.tsw.tk(K, ts, l1, l2, os, hwo))
  +t1 = Equal.trans(Bool, Nat.is_lt(Pk.lenn(os2), 1n+Nat.add(Nat.mul(Hb.lent(ts), 258n), Pk.lenn(os))), Nat.is_lt(Pk.lenn(St.tsem(Wb.ttk(K, ts), os)), 1n+Nat.add(Nat.mul(Hb.lent(Wb.ttk(K, ts)), 258n), Pk.lenn(os))), True{},
    Equal.cong(List<&2, St.Tk>, Bool, x => Nat.is_lt(Pk.lenn(St.tsem(x, os)), 1n+Nat.add(Nat.mul(Hb.lent(x), 258n), Pk.lenn(os))), ts, Wb.ttk(K, ts), Equal.sym(List<&2, St.Tk>, Wb.ttk(K, ts), ts, ea)), t0)
  +t2 = Nt.add.le(Nat.mul(Hb.lent(ts), 258n), Pk.lenn(os), Nat.mul(K, 258n), U32.to_nat(pos), Ws.mul.lec(Hb.lent(ts), K, 258n, Nt.lt.le1(Hb.lent(ts), K, hKe)),
    Nt.le.rw(Pk.lenn(os), U32.to_nat(pos), U32.to_nat(pos), Equal.sym(Nat, U32.to_nat(pos), Pk.lenn(os), hat), Nt.le.refl(U32.to_nat(pos))))
  +t3 = Ws.SLo(pos, lim, k, Ws.min.l(kr(pos, lim), ki(b)), hkr)
  +t4 = Nt.le.trans(Pk.lenn(os2), Nat.add(Nat.mul(Hb.lent(ts), 258n), Pk.lenn(os)), Nat.add(Nat.mul(K, 258n), U32.to_nat(pos)), t1, t2)
  Nt.le.trans(Pk.lenn(os2), Nat.add(Nat.mul(K, 258n), U32.to_nat(pos)), U32.to_nat(lim), t4, t3)

# Block headers
# -------------

def e1024() -> {U32.to_nat(1024) == Arr.AR.P2(10n) : Nat}:
  Equal.trans(Nat, U32.to_nat(1024), U32.to_nat(Arr.AR.A.pow(10n)), Arr.AR.P2(10n), Equal.cong(U32, Nat, w => U32.to_nat(w), 1024, Arr.AR.A.pow(10n), {==}), Arr.AR.pow.val(10n, {==}))

# a header's bits (at most 8 * 1024 - 128) fit the window's view with
# 128 to spare: at the input's end always, mid-stream when the budget is
# 1024 bytes or more (the header slice's test)
def FITH(+xb: Nat, eof: Bool, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +r: Hb.RS, +hi: {Hb.rinv(r) == True{} : Bool}, +enc: List<&2, Bool>, +M: List<&2, Bool>, +T: List<&2, Bool>, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool},
    +e1: {Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), xb), Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r)) == S.app(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), r), Wr.wy(xb, eof, z, I, N)) : List<&2, Bool>},
    +e2: {Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), xb), Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r)) == S.app(S.app(enc, M), T) : List<&2, Bool>},
    +hH: {Nat.is_lt(Nat.add(S.blen(enc), 128n), 1n+Nat.mul(Arr.AR.P2(10n), 8n)) == True{} : Bool}, +hok: {U32.is_le(D.pick(eof, 1, 1024), bud(eof, Hb.rpos(r), n)) == True{} : Bool})
    -> {Nat.is_lt(S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), r)), Nat.add(S.blen(enc), 128n)) == False{} : Bool}:
  match eof:
    case True{}:
      Wr.FIT.e(Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), xb), Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r)), Hb.rview(Wp.win(z, I, N), Nat.add(N, xb), r), enc, M, T, e1, e2, hT)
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
def HPE(+mfl: U32, +fast: Bool, +d: Nat, +rs: List<&2, U32>, +n: U32, +r: Hb.RS, +eof: Bool, -out: Array<U32>, +pos: U32, +lim: U32) -> {W.slice(fast, W.PHead{}, W.avail(Hb.BR(d, rs, n, r), eof), out, pos, True{}, lim, eof, mfl) == W.Wz{Hb.BR(d, rs, n, r), out, pos, W.PEnd{}, True{}} : W.Wz}:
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
# FL, FD (Hf.FLT(), Hf.FDT()) with hh (hblock's FTR): closed tables
# written out in a proof (RHF(Hf.FLT(), x, 288, ..) in a lambda, a Sigma body
# holding tbv(9n, FLT(), fixlit(), ..)) overflow the checker's stack
def HFX(+mfl: U32, +xb: Nat, +fast: Bool, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +T: List<&2, Bool>, +F: List<&2, U32>,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hEd: {Nat.is_lt(Wr.ew(xb, eof, N), Lk.Bd(d)) == True{} : Bool},
    +hQ: {S.p2(15n) == Q : Nat}, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool},
    +fin: Bool, +ts: List<&2, St.Tk>, +o: Nat, +rr: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>,
    +r: Hb.RS, +os: List<&2, U32>, +G: List<&2, U32>, +pos: U32,
    +hi: {Hb.rinv(r) == True{} : Bool}, +hP: {Bool.and(Bool.not(eof), Nat.is_lt(N, Hb.rP(r))) == False{} : Bool},
    +hV: {Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), xb), Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r)) == S.app(Wm.menc(Wm.MH{o, Con{St.Fb{fin, St.BF{ts}}, rr}, ps}), T) : List<&2, Bool>},
    +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hg: {gok(os, G, Q) == False{} : Bool},
    +hw: {Wm.mwf(Wm.MH{o, Con{St.Fb{fin, St.BF{ts}}, rr}, ps}, Lk.lapp(os, G), Q) == True{} : Bool}, +hs: {Wm.msem(Wm.MH{o, Con{St.Fb{fin, St.BF{ts}}, rr}, ps}, Lk.lapp(os, G)) == F : List<&2, U32>}, +hm: {Mw.mwm(Wm.MH{o, Con{St.Fb{fin, St.BF{ts}}, rr}, ps}, os, mfl, Q) == True{} : Bool},
    +hok: {U32.is_le(D.pick(eof, 1, 1024), bud(eof, Hb.rpos(r), n)) == True{} : Bool}, +lf: List<&2, Nat>, +ef: {St.fixlit() == lf : List<&2, Nat>}, +ld: List<&2, Nat>, +ed: {St.fixdst() == ld : List<&2, Nat>}, -FL: Arr.D.BT, -FD: Arr.D.BT, +hh: {D.fixed_rich() == D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})} : D.Hs})
    -> Sigma<&2, &2, {W.slice(fast, W.PHead{}, W.avail(Hb.BR(d, Wp.win(z, I, N), n, r), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, False{}, lim, eof, mfl)
         == W.Wz{Hb.BR(d, Wp.win(z, I, N), n, Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Arr.AR.toArr(Pk.packr(e, os)), pos, W.PHuf{D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})}}, fin} : W.Wz}, _ =>
       GI(mfl, xb, z, I, N, eof, T, Q, F, Wm.MU{lf, ld, ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), rr, St.tlP(ps)}, Hb.rk(Wp.win(z, I, N), 3n, 3n, r), os, G, pos)>:
  +rs = Wp.win(z, I, N)
  +E = Wr.ew(xb, eof, N)
  +H = Lk.lapp(os, G)
  +X = Hb.hfx(fin)
  +enc = S.bitsn(3n, X)
  +M = Wm.menc(Wm.MU{lf, ld, ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), rr, St.tlP(ps)})
  +mE = MUL(St.fixlit(), lf, ef, St.fixdst(), ld, ed, ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), rr, St.tlP(ps))
  +Wh = Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), xb), Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r))
  +V = Hb.rview(rs, E, r)
  +Y = Wr.wy(xb, eof, z, I, N)
  +hl = HL(xb, z, I, N, eof, d, hzI, hEd)
  +hn2 = Equal.trans(Nat, U32.to_nat(n), N, Pk.lenn(rs), hn, Equal.sym(Nat, Pk.lenn(rs), N, Wr.wlen(z, I, N, hzI)))
  +e1 = Wr.WX(xb, eof, z, I, N, hE, hzI, Hb.rP(r), Hb.rC(r), Hb.rbuf(r), hP)
  +e2a = Equal.trans(List<&2, Bool>, Wm.menc(Wm.MH{o, Con{St.Fb{fin, St.BF{ts}}, rr}, ps}), S.app([fin, True{}, False{}], Wm.menc(Wm.MU{St.fixlit(), St.fixdst(), ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), rr, St.tlP(ps)})), S.app([fin, True{}, False{}], M), Wm.MF.enc(fin, ts, o, rr, ps),
    Equal.cong(Wm.Mp, List<&2, Bool>, m => S.app([fin, True{}, False{}], Wm.menc(m)), Wm.MU{St.fixlit(), St.fixdst(), ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), rr, St.tlP(ps)}, Wm.MU{lf, ld, ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), rr, St.tlP(ps)}, mE))
  +e2b = Equal.sym(List<&2, Bool>, enc, [fin, True{}, False{}], Hb.hfx.bits(fin))
  +e2c = Equal.cong(List<&2, Bool>, List<&2, Bool>, x => S.app(x, M), [fin, True{}, False{}], enc, e2b)
  +e2d = Equal.trans(List<&2, Bool>, Wm.menc(Wm.MH{o, Con{St.Fb{fin, St.BF{ts}}, rr}, ps}), S.app([fin, True{}, False{}], M), S.app(enc, M), e2a, e2c)
  +e2 = Equal.trans(List<&2, Bool>, Wh, S.app(Wm.menc(Wm.MH{o, Con{St.Fb{fin, St.BF{ts}}, rr}, ps}), T), S.app(S.app(enc, M), T), hV,
    Equal.cong(List<&2, Bool>, List<&2, Bool>, x => S.app(x, T), Wm.menc(Wm.MH{o, Con{St.Fb{fin, St.BF{ts}}, rr}, ps}), S.app(enc, M), e2d))
  +hH = H131()
  +hfit = FITH(xb, eof, z, I, N, n, hn, r, hi, enc, M, T, hT, e1, e2, hH, hok)
  +R = Wv.bdrop(S.blen(enc), V)
  +hR = Wr.VT.b(V, enc, hfit)
  +hv = Wr.VT.a(Wh, V, Y, enc, M, T, e1, e2, hfit)
  +eq0 = Equal.cong(Bool, W.Wz, c => W.sl_head(c, Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), pos), U32.is_le(D.pick(eof, 1, 1024), bud(eof, Hb.rpos(r), n)), True{}, hok)
  +r2 = Hb.rk(rs, 3n, 3n, r)
  +hi2 = Hb.BT.i(d, hd, h2, rs, hl, n, hn2, E, hEd, r, hi, 3n, {==}, X, Hb.hfx.lt(fin), R, hR, hv)
  +hv2 = Hb.BT.v(d, hd, h2, rs, hl, n, hn2, E, hEd, r, hi, 3n, {==}, X, Hb.hfx.lt(fin), R, hR, hv)
  +hP2 = PNX(xb, eof, rs, N, r2, hi2, R, hR, hv2)
  +V2 = Hb.rview(rs, E, r2)
  +hV2 = Equal.trans(List<&2, Bool>, Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), xb), Nat.add(I, Hb.rP(r2)), Hb.rC(r2), Hb.rbuf(r2)), S.app(V2, Y), S.app(M, T),
    Wr.WX(xb, eof, z, I, N, hE, hzI, Hb.rP(r2), Hb.rC(r2), Hb.rbuf(r2), hP2),
    Wr.VT.c(Wh, V, Y, enc, M, T, e1, e2, hfit, V2, hv2))
  +hw2 = Equal.trans(Bool, Wm.mwf(Wm.MU{lf, ld, ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), rr, St.tlP(ps)}, H, Q), Wm.mwf(Wm.MU{St.fixlit(), St.fixdst(), ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), rr, St.tlP(ps)}, H, Q), True{},
    Equal.cong(Wm.Mp, Bool, m => Wm.mwf(m, H, Q), Wm.MU{lf, ld, ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), rr, St.tlP(ps)}, Wm.MU{St.fixlit(), St.fixdst(), ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), rr, St.tlP(ps)}, Equal.sym(Wm.Mp, Wm.MU{St.fixlit(), St.fixdst(), ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), rr, St.tlP(ps)}, Wm.MU{lf, ld, ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), rr, St.tlP(ps)}, mE)), Wm.MF.wf(fin, ts, o, rr, ps, H, Q, hw))
  +hs2 = Equal.trans(List<&2, U32>, Wm.msem(Wm.MU{lf, ld, ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), rr, St.tlP(ps)}, H), Wm.msem(Wm.MU{St.fixlit(), St.fixdst(), ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), rr, St.tlP(ps)}, H), F,
    Equal.cong(Wm.Mp, List<&2, U32>, m => Wm.msem(m, H), Wm.MU{lf, ld, ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), rr, St.tlP(ps)}, Wm.MU{St.fixlit(), St.fixdst(), ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), rr, St.tlP(ps)}, Equal.sym(Wm.Mp, Wm.MU{St.fixlit(), St.fixdst(), ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), rr, St.tlP(ps)}, Wm.MU{lf, ld, ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), rr, St.tlP(ps)}, mE)),
    Equal.trans(List<&2, U32>, Wm.msem(Wm.MU{St.fixlit(), St.fixdst(), ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), rr, St.tlP(ps)}, H), Wm.msem(Wm.MH{o, Con{St.Fb{fin, St.BF{ts}}, rr}, ps}, H), F,
      Equal.sym(List<&2, U32>, Wm.msem(Wm.MH{o, Con{St.Fb{fin, St.BF{ts}}, rr}, ps}, H), Wm.msem(Wm.MU{St.fixlit(), St.fixdst(), ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), rr, St.tlP(ps)}, H), Wm.MF.sem(fin, ts, o, rr, ps, H)), hs))
  +eqf = Equal.trans(W.Wz, W.sl_head(U32.is_le(D.pick(eof, 1, 1024), bud(eof, Hb.rpos(r), n)), Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), pos), W.sl_head(True{}, Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), pos),
     W.Wz{Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), Arr.AR.toArr(Pk.packr(e, os)), pos, W.PHuf{D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})}}, fin}, eq0,
     Equal.trans(W.Wz, W.sl_head(True{}, Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), pos),
      W.Wz{Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), Arr.AR.toArr(Pk.packr(e, os)), pos, W.PHuf{D.fixed_rich()}, fin},
      W.Wz{Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), Arr.AR.toArr(Pk.packr(e, os)), pos, W.PHuf{D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})}}, fin},
      Ws.WFX(d, hd, h2, rs, hl, n, hn2, E, hEd, r, hi, fin, R, hR, hv, Arr.AR.toArr(Pk.packr(e, os)), pos),
      Equal.cong(D.Hs, W.Wz, x => W.Wz{Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), Arr.AR.toArr(Pk.packr(e, os)), pos, W.PHuf{x}, fin}, D.fixed_rich(), D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})}, hh)))
  +hm2 = Equal.trans(Bool, Mw.mwm(Wm.MU{lf, ld, ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), rr, St.tlP(ps)}, os, mfl, Q), Mw.mwm(Wm.MU{St.fixlit(), St.fixdst(), ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), rr, St.tlP(ps)}, os, mfl, Q), True{},
    Equal.cong(Wm.Mp, Bool, m => Mw.mwm(m, os, mfl, Q), Wm.MU{lf, ld, ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), rr, St.tlP(ps)}, Wm.MU{St.fixlit(), St.fixdst(), ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), rr, St.tlP(ps)}, Equal.sym(Wm.Mp, Wm.MU{St.fixlit(), St.fixdst(), ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), rr, St.tlP(ps)}, Wm.MU{lf, ld, ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), rr, St.tlP(ps)}, mE)),
    Mw.MWM.id(Wm.MH{o, Con{St.Fb{fin, St.BF{ts}}, rr}, ps}, Wm.MU{St.fixlit(), St.fixdst(), ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), rr, St.tlP(ps)}, os, mfl, Q, hm, Wm.MF.wf(fin, ts, o, rr, ps, Mw.MO(os, mfl), Q, Mw.MO.w(Wm.MH{o, Con{St.Fb{fin, St.BF{ts}}, rr}, ps}, os, mfl, Q, hm))))
  (eqf,
   (hi2, (hP2, (hV2, (hat, (hg, (Eh.and.tt(Wm.mwf(Wm.MU{lf, ld, ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), rr, St.tlP(ps)}, Lk.lapp(os, G), Q), Mw.mwm(Wm.MU{lf, ld, ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), rr, St.tlP(ps)}, os, mfl, Q), hw2, hm2), hs2)))))))

# Stored blocks
# -------------

# a stored block's 3 header bits
def b2u.b3(+fin: Bool) -> {S.bitsn(3n, D.b2u(fin)) == [fin, False{}, False{}] : List<&2, Bool>}:
  match fin:
    case True{}:
      {==}
    case False{}:
      {==}

def b2u.lt(+fin: Bool) -> {Nat.is_lt(U32.to_nat(D.b2u(fin)), S.p2(3n)) == True{} : Bool}:
  match fin:
    case True{}:
      {==}
    case False{}:
      {==}

# a view of 128 bits or more (C <= 32 of them in the buffer) has 8 bytes
# or more past its reader
def SBD(+rs: List<&2, U32>, +E: Nat, +P: Nat, +C: Nat, +buf: U32, +hC33: {Nat.is_lt(C, 33n) == True{} : Bool}, +h: {Nat.is_lt(S.blen(Rd.VW(rs, E, P, C, buf)), 128n) == False{} : Bool}) -> {Nat.is_lt(Nat.add(8n, P), 1n+E) == True{} : Bool}:
  +h2 = Equal.trans(Bool, Nat.is_lt(Nat.add(C, Nat.mul(Nat.sub(E, P), 8n)), 128n), Nat.is_lt(S.blen(Rd.VW(rs, E, P, C, buf)), 128n), False{},
    Equal.cong(Nat, Bool, x => Nat.is_lt(x, 128n), Nat.add(C, Nat.mul(Nat.sub(E, P), 8n)), S.blen(Rd.VW(rs, E, P, C, buf)), Equal.sym(Nat, S.blen(Rd.VW(rs, E, P, C, buf)), Nat.add(C, Nat.mul(Nat.sub(E, P), 8n)), Dc.vw.len(rs, E, P, C, buf))), h)
  +L = Dc.L12(C, Nat.sub(E, P), hC33, h2)
  +hPE = Nt.nlt.le(P, E, Wr.sub12(E, P, L))
  +h12 = Dc.le.sub(P, E, 12n, L, hPE)
  +h12b = Equal.trans(Bool, Nat.is_lt(Nat.add(12n, P), 1n+E), Nat.is_lt(Nat.add(P, 12n), 1n+E), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, 1n+E), Nat.add(12n, P), Nat.add(P, 12n), Arr.C4.Nat.add_comm(12n, P)), h12)
  Nt.le.lt(Nat.add(8n, P), Nat.add(12n, P), 1n+E, Rd.add.lt0(P, 4n), h12b)

# the reader within the window's end: within the window mid-stream
def HPX(+xb: Nat, eof: Bool, +N: Nat, +P: Nat, +h: {Nat.is_lt(P, 1n+Wr.ew(xb, eof, N)) == True{} : Bool}) -> {Bool.and(Bool.not(eof), Nat.is_lt(N, P)) == False{} : Bool}:
  match eof:
    case True{}:
      {==}
    case False{}:
      Nt.le.nlt(P, N, h)

# after LEN and NLEN, the reader's position is its byte offset
def SO2P(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +pos: U32, +buf: U32, +cnt: U32, +P: Nat, +C: Nat, +hP: {U32.to_nat(pos) == P : Nat}, +hC: {U32.to_nat(cnt) == C : Nat}, +hC33: {Nat.is_lt(C, 33n) == True{} : Bool}, +hb1: {Nat.is_lt(Nat.add(4n, P), Lk.Bd(d)) == True{} : Bool}, +hb2: {Nat.is_lt(Nat.add(4n, Rd.mP(So.o1(rs, pos, buf, cnt, P, C))), Lk.Bd(d)) == True{} : Bool}) -> {U32.to_nat(Rd.mpos(So.o2(rs, pos, buf, cnt, P, C))) == Rd.mP(So.o2(rs, pos, buf, cnt, P, C)) : Nat}:
  +r = U32.to_nat(U32.mod(cnt, 8))
  +buf1 = U32.shrn(buf, r)
  +cnt1 = (cnt - U32.mod(cnt, 8) : U32)
  +C1 = So.mC1(cnt, C)
  +a = So.o1(rs, pos, buf, cnt, P, C)
  +buf2 = U32.shrn(Rd.mbuf(a), 16n)
  +cnt2 = (Rd.mcnt(a) - U32.from_nat(16n) : U32)
  +P2 = Rd.mP(a)
  +C2 = Nat.sub(Rd.mC(a), 16n)
  +hC1 = Rd.al.cnt(cnt, C, hC)
  +hC1_33 = Rd.sub.lt(C, r, 33n, hC33)
  +hP2 = Rd.rbx.pos(d, h2, rs, pos, buf1, cnt1, 16n, P, C1, hP, hC1, hC1_33, {==}, hb1)
  +hC2 = Rd.rbx.cnt(d, h2, rs, pos, buf1, cnt1, 16n, P, C1, hP, hC1, hC1_33, {==}, hb1)
  +hC2_33 = Rd.rbx.c33(rs, pos, buf1, cnt1, 16n, P, C1, hC1_33, {==})
  Rd.rbx.pos(d, h2, rs, Rd.mpos(a), buf2, cnt2, 16n, P2, C2, hP2, hC2, hC2_33, {==}, hb2)
# Exported: before a stored block's header (o + C a whole number of
# bytes: ho; its padding as long as pad: hpb), a header slice with its
# budget reads the 3 bits, the padding, LEN and NLEN: the reader at the
# block's bytes, empty, in the stored phase with LEN bytes (or before the
# next header when LEN is 0), the model inside the block
def HST(+mfl: U32, +xb: Nat, +fast: Bool, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +T: List<&2, Bool>, +F: List<&2, U32>,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hEd: {Nat.is_lt(Wr.ew(xb, eof, N), Lk.Bd(d)) == True{} : Bool},
    +hQ: {S.p2(15n) == Q : Nat}, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool},
    +fin: Bool, +bs: List<&2, U32>, +o: Nat, +rr: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>,
    +r: Hb.RS, +os: List<&2, U32>, +G: List<&2, U32>, +pos: U32,
    +hi: {Hb.rinv(r) == True{} : Bool}, +hP: {Bool.and(Bool.not(eof), Nat.is_lt(N, Hb.rP(r))) == False{} : Bool},
    +hV: {Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), xb), Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r)) == S.app(Wm.menc(Wm.MH{o, Con{St.Fb{fin, St.BS{bs}}, rr}, ps}), T) : List<&2, Bool>},
    +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hg: {gok(os, G, Q) == False{} : Bool},
    +hw: {Wm.mwf(Wm.MH{o, Con{St.Fb{fin, St.BS{bs}}, rr}, ps}, Lk.lapp(os, G), Q) == True{} : Bool}, +hs: {Wm.msem(Wm.MH{o, Con{St.Fb{fin, St.BS{bs}}, rr}, ps}, Lk.lapp(os, G)) == F : List<&2, U32>}, +hm: {Mw.mwm(Wm.MH{o, Con{St.Fb{fin, St.BS{bs}}, rr}, ps}, os, mfl, Q) == True{} : Bool},
    +hok: {U32.is_le(D.pick(eof, 1, 1024), bud(eof, Hb.rpos(r), n)) == True{} : Bool},
    +hpb: {S.blen(St.hdP(ps)) == St.pad(Nat.add(o, 3n)) : Nat}, +ho: {Dc.r8(Nat.add(o, Hb.rC(r))) == 0n : Nat})
    -> Sigma<&2, &2, {W.slice(fast, W.PHead{}, W.avail(Hb.BR(d, Wp.win(z, I, N), n, r), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, False{}, lim, eof, mfl)
         == W.wh_go(U32.is_eq(So.slen(Wp.win(z, I, N), Hb.rpos(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rbuf(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rcnt(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rP(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rC(Hb.rk(Wp.win(z, I, N), 3n, 3n, r))), 0), D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), Rd.mpos(So.o2(Wp.win(z, I, N), Hb.rpos(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rbuf(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rcnt(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rP(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rC(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)))), n, 0, 0}, Arr.AR.toArr(Pk.packr(e, os)), pos, So.slen(Wp.win(z, I, N), Hb.rpos(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rbuf(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rcnt(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rP(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rC(Hb.rk(Wp.win(z, I, N), 3n, 3n, r))), fin) : W.Wz}, _ =>
       Sigma<&2, &2, {U32.to_nat(So.slen(Wp.win(z, I, N), Hb.rpos(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rbuf(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rcnt(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rP(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rC(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)))) == St.lenb(bs) : Nat}, _ =>
       GI(mfl, xb, z, I, N, eof, T, Q, F, Wm.MS{bs, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BS{bs}))), rr, St.tlP(ps)}, Hb.RS{Rd.mpos(So.o2(Wp.win(z, I, N), Hb.rpos(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rbuf(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rcnt(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rP(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rC(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)))), 0, 0, Rd.mP(So.o2(Wp.win(z, I, N), Hb.rpos(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rbuf(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rcnt(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rP(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rC(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)))), 0n}, os, G, pos)>>:
  +rs = Wp.win(z, I, N)
  +E = Wr.ew(xb, eof, N)
  +H = Lk.lapp(os, G)
  +X = D.b2u(fin)
  +enc = S.bitsn(3n, X)
  +MSE = Wm.menc(Wm.MS{bs, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BS{bs}))), rr, St.tlP(ps)})
  +L16 = S.bitsn(16n, U32.from_nat(St.lenb(bs)))
  +N16 = S.bitsn(16n, U32.xor(U32.from_nat(St.lenb(bs)), 65535))
  +Z1 = S.app(L16, S.app(N16, MSE))
  +M = S.app(St.hdP(ps), Z1)
  +Wh = Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), xb), Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r))
  +V = Hb.rview(rs, E, r)
  +Y = Wr.wy(xb, eof, z, I, N)
  +hl = HL(xb, z, I, N, eof, d, hzI, hEd)
  +hn2 = Equal.trans(Nat, U32.to_nat(n), N, Pk.lenn(rs), hn, Equal.sym(Nat, Pk.lenn(rs), N, Wr.wlen(z, I, N, hzI)))
  +e1 = Wr.WX(xb, eof, z, I, N, hE, hzI, Hb.rP(r), Hb.rC(r), Hb.rbuf(r), hP)
  +e2a = Wm.MS.enc(fin, bs, o, rr, ps)
  +e2b = Equal.sym(List<&2, Bool>, enc, [fin, False{}, False{}], b2u.b3(fin))
  +e2c = Equal.cong(List<&2, Bool>, List<&2, Bool>, x => S.app(x, M), [fin, False{}, False{}], enc, e2b)
  +e2d = Equal.trans(List<&2, Bool>, Wm.menc(Wm.MH{o, Con{St.Fb{fin, St.BS{bs}}, rr}, ps}), S.app([fin, False{}, False{}], M), S.app(enc, M), e2a, e2c)
  +e2 = Equal.trans(List<&2, Bool>, Wh, S.app(Wm.menc(Wm.MH{o, Con{St.Fb{fin, St.BS{bs}}, rr}, ps}), T), S.app(S.app(enc, M), T), hV, Equal.cong(List<&2, Bool>, List<&2, Bool>, x => S.app(x, T), Wm.menc(Wm.MH{o, Con{St.Fb{fin, St.BS{bs}}, rr}, ps}), S.app(enc, M), e2d))
  +hH = H131()
  +hfit = FITH(xb, eof, z, I, N, n, hn, r, hi, enc, M, T, hT, e1, e2, hH, hok)
  +R = Wv.bdrop(S.blen(enc), V)
  +hR = Wr.VT.b(V, enc, hfit)
  +hv = Wr.VT.a(Wh, V, Y, enc, M, T, e1, e2, hfit)
  +r2 = Hb.rk(Wp.win(z, I, N), 3n, 3n, r)
  +hi2 = Hb.BT.i(d, hd, h2, rs, hl, n, hn2, E, hEd, r, hi, 3n, {==}, X, b2u.lt(fin), R, hR, hv)
  +hv2 = Hb.BT.v(d, hd, h2, rs, hl, n, hn2, E, hEd, r, hi, 3n, {==}, X, b2u.lt(fin), R, hR, hv)
  +V2 = Hb.rview(rs, E, r2)
  +hY = Wr.VT.c(Wh, V, Y, enc, M, T, e1, e2, hfit, V2, hv2)
  +p3 = Hb.rpos(r2)
  +b3 = Hb.rbuf(r2)
  +c3 = Hb.rcnt(r2)
  +P3 = Hb.rP(r2)
  +C3 = Hb.rC(r2)
  +hP3 = Hb.ri.P(r2, hi2)
  +hC3 = Hb.ri.C(r2, hi2)
  +hz3 = Hb.ri.z(r2, hi2)
  +h33 = Hb.ri.c33(r2, hi2)
  +hR2 = Equal.trans(Bool, Nat.is_lt(S.blen(V2), 128n), Nat.is_lt(S.blen(R), 128n), False{}, Equal.cong(List<&2, Bool>, Bool, x => Nat.is_lt(S.blen(x), 128n), V2, R, hv2), hR)
  +h8 = SBD(rs, E, P3, C3, b3, h33, hR2)
  +hE1 = Nt.le.lt(Nat.add(4n, P3), Nat.add(8n, P3), 1n+E, Rd.add.lt0(P3, 4n), h8)
  +hb1 = Nt.le.lt(Nat.add(4n, P3), E, Lk.Bd(d), hE1, hEd)
  +rm = U32.to_nat(U32.mod(c3, 8))
  +O1 = So.o1(rs, p3, b3, c3, P3, C3)
  +O2 = So.o2(rs, p3, b3, c3, P3, C3)
  +P1 = Rd.mP(O1)
  +P2 = Rd.mP(O2)
  +adv1 = Rd.rbx.adv(rs, p3, U32.shrn(b3, rm), (c3 - U32.mod(c3, 8) : U32), 16n, P3, So.mC1(c3, C3))
  +hE2 = Nt.le.lt(Nat.add(4n, P1), Nat.add(8n, P3), 1n+E, adv1, h8)
  +hb2 = Nt.le.lt(Nat.add(4n, P1), E, Lk.Bd(d), hE2, hEd)
  +adv2 = Rd.rbx.adv(rs, Rd.mpos(O1), U32.shrn(Rd.mbuf(O1), 16n), (Rd.mcnt(O1) - U32.from_nat(16n) : U32), 16n, P1, Nat.sub(Rd.mC(O1), 16n))
  +hP2E = Nt.le.lt(P2, Nat.add(4n, P1), 1n+E, adv2, hE2)
  +O3 = Rd.mloop(4n, rs, 3n, Hb.rpos(r), Hb.rbuf(r), Hb.rcnt(r), Hb.rP(r), Hb.rC(r))
  +mC3 = Rd.mC(O3)
  +eA = Equal.trans(Nat, Nat.add(Nat.add(o, 3n), C3), Nat.add(o, Nat.add(3n, C3)), Nat.add(o, mC3), Arr.C4.Nat.add_assoc(o, 3n, C3), Equal.cong(Nat, Nat, x => Nat.add(o, x), Nat.add(3n, C3), mC3, Rd.add.sub(3n, mC3, Rd.ready.hk(rs, Hb.rpos(r), Hb.rbuf(r), Hb.rcnt(r), 3n, Hb.rP(r), Hb.rC(r), {==}))))
  +eB = Equal.trans(Nat, Dc.r8(Nat.add(o, mC3)), Dc.r8(Nat.add(o, Rd.cl(4n, 3n, Hb.rC(r)))), Dc.r8(Nat.add(o, Hb.rC(r))), Equal.cong(Nat, Nat, x => Dc.r8(Nat.add(o, x)), mC3, Rd.cl(4n, 3n, Hb.rC(r)), Rd.mC.cl(4n, rs, 3n, Hb.rpos(r), Hb.rbuf(r), Hb.rcnt(r), Hb.rP(r), Hb.rC(r), Nat.is_lt(Hb.rC(r), 3n), {==})), Dc.r8.cl(4n, o, 3n, Hb.rC(r)))
  +hr8 = Equal.trans(Nat, Dc.r8(Nat.add(Nat.add(o, 3n), C3)), Dc.r8(Nat.add(o, mC3)), 0n, Equal.cong(Nat, Nat, x => Dc.r8(x), Nat.add(Nat.add(o, 3n), C3), Nat.add(o, mC3), eA), Equal.trans(Nat, Dc.r8(Nat.add(o, mC3)), Dc.r8(Nat.add(o, Hb.rC(r))), 0n, eB, ho))
  +hpad = Dc.pad.c(Nat.add(o, 3n), c3, C3, hC3, hr8)
  +SG = S.bbits(So.seg2(rs, E, P2))
  +b16o1 = S.bitsn(16n, Rd.mbuf(O1))
  +b16o2 = S.bitsn(16n, Rd.mbuf(O2))
  +Y2 = S.app(b16o2, SG)
  +Y1 = S.app(b16o1, Y2)
  +B3 = S.bitsn(rm, b3)
  +stv = So.st.view(rs, p3, b3, c3, E, P3, C3, hC3, hz3, h33, hE1, hE2)
  +f1 = Equal.trans(List<&2, Bool>, S.app(S.app(B3, Y1), Y), S.app(V2, Y), S.app(M, T), Equal.cong(List<&2, Bool>, List<&2, Bool>, x => S.app(x, Y), S.app(B3, Y1), V2, Equal.sym(List<&2, Bool>, V2, S.app(B3, Y1), stv)), hY)
  +f2 = Equal.trans(List<&2, Bool>, S.app(B3, S.app(Y1, Y)), S.app(S.app(B3, Y1), Y), S.app(St.hdP(ps), S.app(Z1, T)), Equal.sym(List<&2, Bool>, S.app(S.app(B3, Y1), Y), S.app(B3, S.app(Y1, Y)), RB.app.assoc(B3, Y1, Y)), Equal.trans(List<&2, Bool>, S.app(S.app(B3, Y1), Y), S.app(M, T), S.app(St.hdP(ps), S.app(Z1, T)), f1, RB.app.assoc(St.hdP(ps), Z1, T)))
  +hlen = Equal.trans(Nat, S.blen(B3), rm, S.blen(St.hdP(ps)), RB.bits.len(rm, b3), Equal.trans(Nat, rm, St.pad(Nat.add(o, 3n)), S.blen(St.hdP(ps)), Equal.sym(Nat, St.pad(Nat.add(o, 3n)), rm, hpad), Equal.sym(Nat, S.blen(St.hdP(ps)), St.pad(Nat.add(o, 3n)), hpb)))
  +f3 = RB.cancel.r(B3, S.app(Y1, Y), St.hdP(ps), S.app(Z1, T), hlen, f2)
  +f4 = Equal.trans(List<&2, Bool>, S.app(b16o1, S.app(Y2, Y)), S.app(Y1, Y), S.app(L16, S.app(S.app(N16, MSE), T)), Equal.sym(List<&2, Bool>, S.app(Y1, Y), S.app(b16o1, S.app(Y2, Y)), RB.app.assoc(b16o1, Y2, Y)), Equal.trans(List<&2, Bool>, S.app(Y1, Y), S.app(Z1, T), S.app(L16, S.app(S.app(N16, MSE), T)), f3, RB.app.assoc(L16, S.app(N16, MSE), T)))
  +hL16 = RB.cancel.l(b16o1, S.app(Y2, Y), L16, S.app(S.app(N16, MSE), T), {==}, f4)
  +f5 = RB.cancel.r(b16o1, S.app(Y2, Y), L16, S.app(S.app(N16, MSE), T), {==}, f4)
  +f6 = Equal.trans(List<&2, Bool>, S.app(b16o2, S.app(SG, Y)), S.app(Y2, Y), S.app(N16, S.app(MSE, T)), Equal.sym(List<&2, Bool>, S.app(Y2, Y), S.app(b16o2, S.app(SG, Y)), RB.app.assoc(b16o2, SG, Y)), Equal.trans(List<&2, Bool>, S.app(Y2, Y), S.app(S.app(N16, MSE), T), S.app(N16, S.app(MSE, T)), f5, RB.app.assoc(N16, MSE, T)))
  +f7 = RB.cancel.r(b16o2, S.app(SG, Y), N16, S.app(MSE, T), {==}, f6)
  +hPx = HPX(xb, eof, N, P2, hP2E)
  +hV2 = Equal.trans(List<&2, Bool>, Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), xb), Nat.add(I, P2), 0n, 0), S.app(SG, Y), S.app(MSE, T), Wr.WX(xb, eof, z, I, N, hE, hzI, P2, 0n, 0, hPx), f7)
  +hpo = SO2P(d, h2, rs, p3, b3, c3, P3, C3, hP3, hC3, h33, hb1, hb2)
  +hi3 = Hb.ri.mk(Hb.RS{Rd.mpos(So.o2(Wp.win(z, I, N), Hb.rpos(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rbuf(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rcnt(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rP(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rC(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)))), 0, 0, Rd.mP(So.o2(Wp.win(z, I, N), Hb.rpos(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rbuf(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rcnt(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rP(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rC(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)))), 0n}, hpo, {==}, {==}, {==})
  +eL = Equal.trans(Nat, U32.to_nat(So.slen(Wp.win(z, I, N), Hb.rpos(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rbuf(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rcnt(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rP(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rC(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)))), S.val(b16o1), St.lenb(bs), So.st.len(rs, p3, b3, c3, P3, C3), Equal.trans(Nat, S.val(b16o1), S.val(L16), St.lenb(bs), Equal.cong(List<&2, Bool>, Nat, x => S.val(x), b16o1, L16, hL16), Pk.eq.true(S.val(L16), St.lenb(bs), Wm.MS.len(fin, bs, o, rr, ps, H, Q, hw))))
  +hw2 = Wm.MS.wf(fin, bs, o, rr, ps, H, Q, hw)
  +hs2 = Equal.trans(List<&2, U32>, Wm.msem(Wm.MS{bs, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BS{bs}))), rr, St.tlP(ps)}, H), Wm.msem(Wm.MH{o, Con{St.Fb{fin, St.BS{bs}}, rr}, ps}, H), F, Equal.sym(List<&2, U32>, Wm.msem(Wm.MH{o, Con{St.Fb{fin, St.BS{bs}}, rr}, ps}, H), Wm.msem(Wm.MS{bs, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BS{bs}))), rr, St.tlP(ps)}, H), Wm.MS.sem(fin, bs, o, rr, ps, H)), hs)
  +eq0 = Equal.cong(Bool, W.Wz, c => W.sl_head(c, Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), pos), U32.is_le(D.pick(eof, 1, 1024), bud(eof, Hb.rpos(r), n)), True{}, hok)
  +eq1 = Ws.WSH(d, hd, h2, rs, hl, n, hn2, E, hEd, r, hi, fin, R, hR, hv, Arr.AR.toArr(Pk.packr(e, os)), pos)
  +hN16 = RB.cancel.l(b16o2, S.app(SG, Y), N16, S.app(MSE, T), {==}, f6)
  +hNL = Wk.nlen.ok(Rd.mbuf(O1), Rd.mbuf(O2), St.lenb(bs), hN16, eL)
  +eq2 = Ws.WST(d, hd, h2, rs, hl, n, hn2, p3, b3, c3, E, P3, C3, hP3, hC3, hz3, h33, hb1, hE1, hb2, hE2, hNL, Arr.AR.toArr(Pk.packr(e, os)), pos, fin)
  +eqf = Equal.trans(W.Wz, W.sl_head(U32.is_le(D.pick(eof, 1, 1024), bud(eof, Hb.rpos(r), n)), Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), pos), W.sl_head(True{}, Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), pos), W.wh_go(U32.is_eq(So.slen(Wp.win(z, I, N), Hb.rpos(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rbuf(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rcnt(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rP(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rC(Hb.rk(Wp.win(z, I, N), 3n, 3n, r))), 0), D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), Rd.mpos(So.o2(Wp.win(z, I, N), Hb.rpos(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rbuf(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rcnt(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rP(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rC(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)))), n, 0, 0}, Arr.AR.toArr(Pk.packr(e, os)), pos, So.slen(Wp.win(z, I, N), Hb.rpos(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rbuf(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rcnt(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rP(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rC(Hb.rk(Wp.win(z, I, N), 3n, 3n, r))), fin), eq0, Equal.trans(W.Wz, W.sl_head(True{}, Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), pos), W.wh_stored(D.br_bitsx(16n, D.br_align(Hb.BR(d, rs, n, r2))), Arr.AR.toArr(Pk.packr(e, os)), pos, fin), W.wh_go(U32.is_eq(So.slen(Wp.win(z, I, N), Hb.rpos(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rbuf(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rcnt(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rP(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rC(Hb.rk(Wp.win(z, I, N), 3n, 3n, r))), 0), D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), Rd.mpos(So.o2(Wp.win(z, I, N), Hb.rpos(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rbuf(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rcnt(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rP(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rC(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)))), n, 0, 0}, Arr.AR.toArr(Pk.packr(e, os)), pos, So.slen(Wp.win(z, I, N), Hb.rpos(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rbuf(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rcnt(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rP(Hb.rk(Wp.win(z, I, N), 3n, 3n, r)), Hb.rC(Hb.rk(Wp.win(z, I, N), 3n, 3n, r))), fin), eq1, eq2))
  (eqf, (eL,
   (hi3, (hPx, (hV2, (hat, (hg, (Eh.and.tt(Wm.mwf(Wm.MS{bs, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BS{bs}))), rr, St.tlP(ps)}, Lk.lapp(os, G), Q), Mw.mwm(Wm.MS{bs, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BS{bs}))), rr, St.tlP(ps)}, os, mfl, Q), hw2, Mw.MWM.id(Wm.MH{o, Con{St.Fb{fin, St.BS{bs}}, rr}, ps}, Wm.MS{bs, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BS{bs}))), rr, St.tlP(ps)}, os, mfl, Q, hm, Wm.MS.wf(fin, bs, o, rr, ps, Mw.MO(os, mfl), Q, Mw.MO.w(Wm.MH{o, Con{St.Fb{fin, St.BS{bs}}, rr}, ps}, os, mfl, Q, hm)))), hs2))))))))

# Stored data
# -----------

# sl_sto's input budget (avail's, less 64 at the input's end) and count
def sa(+eof: Bool, +p: U32, +n: U32) -> U32:
  D.pick(eof, D.pick(U32.is_lt(bud(eof, p, n), 64), 0, (bud(eof, p, n) - 64 : U32)), bud(eof, p, n))

def sm(+eof: Bool, +p: U32, +n: U32, +left: U32, +pos: U32, +lim: U32) -> U32:
  W.min(W.min(left, W.room(pos, lim)), sa(eof, p, n))

def lenb.tk(n: Nat, +xs: List<&2, U32>, +h: {Nat.is_lt(n, 1n+St.lenb(xs)) == True{} : Bool}) -> {St.lenb(Wo.tk(n, xs)) == n : Nat}:
  match n xs:
    case 0n xs:
      {==}
    case 1n+(+p) Nil{}:
      Nt.clash.ft({St.lenb(Wo.tk(1n+p, [])) == 1n+p : Nat}, Equal.trans(Bool, False{}, Nat.is_lt(p, 0n), True{}, Equal.sym(Bool, Nat.is_lt(p, 0n), False{}, Nt.lt0(p)), h))
    case 1n+(+p) Con{+x, +t}:
      Equal.cong(Nat, Nat, y => 1n+y, St.lenb(Wo.tk(p, t)), p, lenb.tk(p, t, h))

def sub0(+x: Nat) -> {Nat.sub(x, 0n) == x : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+(+a):
      {==}

def lenb.dp(n: Nat, +xs: List<&2, U32>, +h: {Nat.is_lt(n, 1n+St.lenb(xs)) == True{} : Bool}) -> {St.lenb(Wo.dp(n, xs)) == Nat.sub(St.lenb(xs), n) : Nat}:
  match n xs:
    case 0n xs:
      Equal.sym(Nat, Nat.sub(St.lenb(xs), 0n), St.lenb(xs), sub0(St.lenb(xs)))
    case 1n+(+p) Nil{}:
      Nt.clash.ft({St.lenb(Wo.dp(1n+p, [])) == Nat.sub(0n, 1n+p) : Nat}, Equal.trans(Bool, False{}, Nat.is_lt(p, 0n), True{}, Equal.sym(Bool, Nat.is_lt(p, 0n), False{}, Nt.lt0(p)), h))
    case 1n+(+p) Con{+x, +t}:
      lenb.dp(p, t, h)

# E - P at least M > 0: P <= E
def subM(E: Nat, P: Nat, +M: Nat, +h: {Nat.is_lt(Nat.sub(E, P), M) == False{} : Bool}, +h0: {Nat.is_lt(0n, M) == True{} : Bool}) -> {Nat.is_lt(P, 1n+E) == True{} : Bool}:
  match E P:
    case 0n 0n:
      {==}
    case 0n 1n+(+q):
      Nt.clash.ft({Nat.is_lt(1n+q, 1n) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(0n, M), True{}, Equal.sym(Bool, Nat.is_lt(0n, M), False{}, h), h0))
    case 1n+(+a) 0n:
      {==}
    case 1n+(+a) 1n+(+b):
      subM(a, b, M, h, h0)

# k bytes within the room: below lim
def RMG(c: Bool, +pos: U32, +lim: U32, +e: {U32.is_lt(pos, lim) == c : Bool}, +k: Nat, +hk: {Nat.is_lt(k, 1n+U32.to_nat(D.pick(c, (lim - pos : U32), 0))) == True{} : Bool}, +hr: {U32.is_eq(D.pick(c, (lim - pos : U32), 0), 0) == False{} : Bool}) -> {Nat.is_lt(Nat.add(k, U32.to_nat(pos)), 1n+U32.to_nat(lim)) == True{} : Bool}:
  match c:
    case False{}:
      Nt.clash.ft({Nat.is_lt(Nat.add(k, U32.to_nat(pos)), 1n+U32.to_nat(lim)) == True{} : Bool}, Equal.sym(Bool, True{}, False{}, hr))
    case True{}:
      +P = U32.to_nat(pos)
      +L = U32.to_nat(lim)
      +hLP = Arr.V.Lt.asym(P, L, Nt.u.lt(pos, lim, e))
      +eR = Arr.BP.U.sub(lim, pos, hLP)
      +hk2 = Nt.le.rwb(k, U32.to_nat((lim - pos : U32)), Nat.sub(L, P), eR, hk)
      +m3 = Nt.add.le.l(k, Nat.sub(L, P), P, hk2)
      +e4 = Equal.trans(Nat, Nat.add(Nat.sub(L, P), P), Nat.add(P, Nat.sub(L, P)), L, Arr.C4.Nat.add_comm(Nat.sub(L, P), P), Rd.add.sub(P, L, Nt.nlt.le(P, L, hLP)))
      Nt.le.rwb(Nat.add(k, P), Nat.add(Nat.sub(L, P), P), L, e4, m3)

# k bytes (enc, 8k bits) within sa fit the window's view: at the input's
# end the view holds the stream's rest, mid-stream sa is avail's budget
def SFIT(+xb: Nat, eof: Bool, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +p: U32, +P: Nat, +hp: {U32.to_nat(p) == P : Nat}, +enc: List<&2, Bool>, +R: List<&2, Bool>,
    +e: {S.app(Rd.VW(Wp.win(z, I, N), Wr.ew(xb, eof, N), P, 0n, 0), Wr.wy(xb, eof, z, I, N)) == S.app(enc, R) : List<&2, Bool>},
    +k: Nat, +hke: {S.blen(enc) == Nat.mul(k, 8n) : Nat}, +hk: {Nat.is_lt(k, 1n+U32.to_nat(sa(eof, p, n))) == True{} : Bool})
    -> {Nat.is_lt(S.blen(Rd.VW(Wp.win(z, I, N), Wr.ew(xb, eof, N), P, 0n, 0)), S.blen(enc)) == False{} : Bool}:
  match eof:
    case True{}:
      +V = Rd.VW(Wp.win(z, I, N), Nat.add(N, xb), P, 0n, 0)
      +eq = Equal.trans(Nat, Nat.add(S.blen(enc), S.blen(R)), S.blen(S.app(enc, R)), S.blen(V), Equal.sym(Nat, S.blen(S.app(enc, R)), Nat.add(S.blen(enc), S.blen(R)), RB.app.len(enc, R)),
        Equal.trans(Nat, S.blen(S.app(enc, R)), S.blen(S.app(V, [])), S.blen(V), Equal.cong(List<&2, Bool>, Nat, x => S.blen(x), S.app(enc, R), S.app(V, []), Equal.sym(List<&2, Bool>, S.app(V, []), S.app(enc, R), e)),
          Equal.cong(List<&2, Bool>, Nat, x => S.blen(x), S.app(V, []), V, RB.app.nil(V))))
      Nt.le.nlt(S.blen(enc), S.blen(V), Nt.le.rwb(S.blen(enc), Nat.add(S.blen(enc), S.blen(R)), S.blen(V), eq, Nt.le.addr(S.blen(enc), S.blen(R))))
    case False{}:
      +V = Rd.VW(Wp.win(z, I, N), N, P, 0n, 0)
      +av = D.pick(U32.is_lt(p, n), (n - p : U32), 0)
      +SP = Nat.sub(N, P)
      +eS = Equal.trans(Nat, Nat.sub(U32.to_nat(n), U32.to_nat(p)), Nat.sub(N, U32.to_nat(p)), SP,
        Equal.cong(Nat, Nat, y => Nat.sub(y, U32.to_nat(p)), U32.to_nat(n), N, hn),
        Equal.cong(Nat, Nat, y => Nat.sub(N, y), U32.to_nat(p), P, hp))
      +hB = Nt.le.rwb(U32.to_nat(av), Nat.sub(U32.to_nat(n), U32.to_nat(p)), SP, eS, Wr.BUD(p, n))
      +hkB = Nt.le.trans(k, U32.to_nat(av), SP, hk, hB)
      +m8 = Ws.mul.lec(k, SP, 8n, hkB)
      +m9 = Nt.le.rw(S.blen(enc), Nat.mul(k, 8n), Nat.mul(SP, 8n), hke, m8)
      +m10 = Nt.le.rwb(S.blen(enc), Nat.mul(SP, 8n), S.blen(V), Equal.sym(Nat, S.blen(V), Nat.mul(SP, 8n), Dc.vw.len(Wp.win(z, I, N), N, P, 0n, 0)), m9)
      Nt.le.nlt(S.blen(enc), S.blen(V), m10)

# Exported: in a stored block with left == LEN bytes to go (the reader
# empty at byte P), a slice with room and budget for m > 0 of them copies
# them: the output gets the block's first m bytes, the reader moves past
# them, left - m to go, the model past them (MS.D)
def HSD(+mfl: U32, +xb: Nat, +fast: Bool, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +T: List<&2, Bool>, +F: List<&2, U32>,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hEd: {Nat.is_lt(Wr.ew(xb, eof, N), Lk.Bd(d)) == True{} : Bool},
    +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool},
    +hQ: {S.p2(15n) == Q : Nat}, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool},
    +fin: Bool, +bs: List<&2, U32>, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>,
    +p: U32, +P: Nat, +os: List<&2, U32>, +G: List<&2, U32>, +pos: U32, +left: U32, +hleft: {U32.to_nat(left) == St.lenb(bs) : Nat},
    +hi: {Hb.rinv(Hb.RS{p, 0, 0, P, 0n}) == True{} : Bool}, +hP: {Bool.and(Bool.not(eof), Nat.is_lt(N, P)) == False{} : Bool},
    +hV: {Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), xb), Nat.add(I, Hb.rP(Hb.RS{p, 0, 0, P, 0n})), Hb.rC(Hb.RS{p, 0, 0, P, 0n}), Hb.rbuf(Hb.RS{p, 0, 0, P, 0n})) == S.app(Wm.menc(Wm.MS{bs, fin, o, fs, ps}), T) : List<&2, Bool>},
    +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hg: {gok(os, G, Q) == False{} : Bool},
    +hw: {Wm.mwf(Wm.MS{bs, fin, o, fs, ps}, Lk.lapp(os, G), Q) == True{} : Bool}, +hs: {Wm.msem(Wm.MS{bs, fin, o, fs, ps}, Lk.lapp(os, G)) == F : List<&2, U32>}, +hm: {Mw.mwm(Wm.MS{bs, fin, o, fs, ps}, os, mfl, Q) == True{} : Bool},
    +hr0: {U32.is_eq(W.room(pos, lim), 0) == False{} : Bool}, +hm0: {U32.is_eq(sm(eof, p, n, left, pos, lim), 0) == False{} : Bool})
    -> Sigma<&2, &2, {W.slice(fast, W.PSto{left}, W.avail(Hb.BR(d, Wp.win(z, I, N), n, Hb.RS{p, 0, 0, P, 0n}), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, fin, lim, eof, mfl)
         == W.wh_go(U32.is_eq((left - sm(eof, p, n, left, pos, lim) : U32), 0), Hb.BR(d, Wp.win(z, I, N), n, Hb.RS{So.posc(U32.to_nat(U32.and(sm(eof, p, n, left, pos, lim), 3)), So.posw(U32.to_nat(U32.shrn(sm(eof, p, n, left, pos, lim), 2n)), p)), 0, 0, Nat.add(P, U32.to_nat(sm(eof, p, n, left, pos, lim))), 0n}), Arr.AR.toArr(Pk.packr(e, St.onto(Wo.tk(U32.to_nat(sm(eof, p, n, left, pos, lim)), bs), os))), So.posc(U32.to_nat(U32.and(sm(eof, p, n, left, pos, lim), 3)), So.posw(U32.to_nat(U32.shrn(sm(eof, p, n, left, pos, lim), 2n)), pos)), (left - sm(eof, p, n, left, pos, lim) : U32), fin) : W.Wz}, _ =>
       Sigma<&2, &2, {U32.to_nat((left - sm(eof, p, n, left, pos, lim) : U32)) == St.lenb(Wo.dp(U32.to_nat(sm(eof, p, n, left, pos, lim)), bs)) : Nat}, _ =>
       GI(mfl, xb, z, I, N, eof, T, Q, F, Wm.MS{Wo.dp(U32.to_nat(sm(eof, p, n, left, pos, lim)), bs), fin, o, fs, ps}, Hb.RS{So.posc(U32.to_nat(U32.and(sm(eof, p, n, left, pos, lim), 3)), So.posw(U32.to_nat(U32.shrn(sm(eof, p, n, left, pos, lim), 2n)), p)), 0, 0, Nat.add(P, U32.to_nat(sm(eof, p, n, left, pos, lim))), 0n}, St.onto(Wo.tk(U32.to_nat(sm(eof, p, n, left, pos, lim)), bs), os), G, So.posc(U32.to_nat(U32.and(sm(eof, p, n, left, pos, lim), 3)), So.posw(U32.to_nat(U32.shrn(sm(eof, p, n, left, pos, lim), 2n)), pos)))>>:
  +rs = Wp.win(z, I, N)
  +E = Wr.ew(xb, eof, N)
  +H = Lk.lapp(os, G)
  +m = sm(eof, p, n, left, pos, lim)
  +M = U32.to_nat(m)
  +rr = W.room(pos, lim)
  +mm = W.min(left, rr)
  +tk = Wo.tk(M, bs)
  +dp = Wo.dp(M, bs)
  +hl = HL(xb, z, I, N, eof, d, hzI, hEd)
  +hn2 = Equal.trans(Nat, U32.to_nat(n), N, Pk.lenn(rs), hn, Equal.sym(Nat, Pk.lenn(rs), N, Wr.wlen(z, I, N, hzI)))
  +hpP = Hb.ri.P(Hb.RS{p, 0, 0, P, 0n}, hi)
  +hMl0 = Nt.le.trans(M, U32.to_nat(mm), U32.to_nat(left), Ws.min.l(mm, sa(eof, p, n)), Ws.min.l(left, rr))
  +hMl = Nt.le.rwb(M, U32.to_nat(left), St.lenb(bs), hleft, hMl0)
  +hMr = Nt.le.trans(M, U32.to_nat(mm), U32.to_nat(rr), Ws.min.l(mm, sa(eof, p, n)), Ws.min.r(left, rr))
  +hMa = Ws.min.r(mm, sa(eof, p, n))
  +hM0 = Ws.nz(m, hm0)
  +hMo = RMG(U32.is_lt(pos, lim), pos, lim, {==}, M, hMr, hr0)
  +hbo = Nt.le.lt(Nat.add(M, Pk.lenn(os)), U32.to_nat(lim), Lk.Bd(e), Nt.le.rw(Nat.add(M, Pk.lenn(os)), Nat.add(M, U32.to_nat(pos)), U32.to_nat(lim), Equal.cong(Nat, Nat, x => Nat.add(M, x), Pk.lenn(os), U32.to_nat(pos), Equal.sym(Nat, U32.to_nat(pos), Pk.lenn(os), hat)), hMo), Nt.lt.add0(U32.to_nat(lim), Lk.Bd(e), hlim))
  +V = Rd.VW(rs, E, P, 0n, 0)
  +Y = Wr.wy(xb, eof, z, I, N)
  +Wh = Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), xb), Nat.add(I, Hb.rP(Hb.RS{p, 0, 0, P, 0n})), Hb.rC(Hb.RS{p, 0, 0, P, 0n}), Hb.rbuf(Hb.RS{p, 0, 0, P, 0n}))
  +enc = S.bbits(tk)
  +MD = Wm.menc(Wm.MS{Wo.dp(U32.to_nat(sm(eof, p, n, left, pos, lim)), bs), fin, o, fs, ps})
  +e1 = Wr.WX(xb, eof, z, I, N, hE, hzI, P, 0n, 0, hP)
  +e2 = Equal.trans(List<&2, Bool>, Wh, S.app(Wm.menc(Wm.MS{bs, fin, o, fs, ps}), T), S.app(S.app(enc, MD), T), hV, Equal.cong(List<&2, Bool>, List<&2, Bool>, x => S.app(x, T), Wm.menc(Wm.MS{bs, fin, o, fs, ps}), S.app(enc, MD), Wm.MS.D.enc(M, bs, fin, o, fs, ps)))
  +eVY = Wr.VT.e(Wh, V, Y, enc, MD, T, e1, e2)
  +htk = lenb.tk(M, bs, hMl)
  +hke = Equal.trans(Nat, S.blen(enc), Nat.mul(St.lenb(tk), 8n), Nat.mul(M, 8n), Dc.bb.len(tk), Equal.cong(Nat, Nat, x => Nat.mul(x, 8n), St.lenb(tk), M, htk))
  +hfit = SFIT(xb, eof, z, I, N, n, hn, p, P, hpP, enc, S.app(MD, T), eVY, M, hke, hMa)
  +hpf = Wv.PFX(enc, V, Y, S.app(MD, T), eVY, hfit)
  +hpr = Wv.PFX.r(enc, V, Y, S.app(MD, T), eVY, hfit)
  +R = Wv.bdrop(S.blen(enc), V)
  +SUB = Nat.sub(E, P)
  +hseg = hpf
  +hEP0 = Dc.sg.le(tk, SUB, rs, P, R, hseg)
  +hEP = Equal.trans(Bool, Nat.is_lt(SUB, M), Nat.is_lt(SUB, St.lenb(tk)), False{}, Equal.cong(Nat, Bool, x => Nat.is_lt(SUB, x), M, St.lenb(tk), Equal.sym(Nat, St.lenb(tk), M, htk)), hEP0)
  +hPE = subM(E, P, M, hEP, hM0)
  +hPM = Dc.le.sub(P, E, M, hEP, hPE)
  +hbi0 = Nt.le.lt(Nat.add(P, U32.to_nat(sm(eof, p, n, left, pos, lim))), E, Lk.Bd(d), hPM, hEd)
  +hbi = Equal.trans(Bool, Nat.is_lt(Nat.add(M, P), Lk.Bd(d)), Nat.is_lt(Nat.add(P, U32.to_nat(sm(eof, p, n, left, pos, lim))), Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, Lk.Bd(d)), Nat.add(M, P), Nat.add(P, U32.to_nat(sm(eof, p, n, left, pos, lim))), Arr.C4.Nat.add_comm(M, P)), hbi0)
  +hby = Wm.MS.D.b8(M, bs, fin, o, fs, ps, H, Q, hw)
  +hscp0 = Dc.sg.scp(tk, SUB, rs, P, os, R, hby, hseg)
  +hscp = Equal.trans(List<&2, U32>, So.scp(M, os, rs, P), So.scp(St.lenb(tk), os, rs, P), St.onto(tk, os), Equal.cong(Nat, List<&2, U32>, x => So.scp(x, os, rs, P), M, St.lenb(tk), Equal.sym(Nat, St.lenb(tk), M, htk)), hscp0)
  +q1 = Equal.cong(Bool, W.Wz, c => W.ws_run(c, U32.is_eq(m, 0), m, left, D.Br{Arr.AR.toArr(Pk.packr(d, rs)), p, n, 0, 0}, Arr.AR.toArr(Pk.packr(e, os)), pos, fin), U32.is_eq(rr, 0), False{}, hr0)
  +q2 = Equal.cong(Bool, W.Wz, c => W.ws_run(False{}, c, m, left, D.Br{Arr.AR.toArr(Pk.packr(d, rs)), p, n, 0, 0}, Arr.AR.toArr(Pk.packr(e, os)), pos, fin), U32.is_eq(m, 0), False{}, hm0)
  +q3 = Ws.WSD(d, hd, h2, rs, hl, n, e, he, h2e, os, p, pos, fin, m, M, P, {==}, hpP, hat, hbi, hbo, left)
  +q4 = Equal.cong(List<&2, U32>, W.Wz, x => W.wh_go(U32.is_eq((left - sm(eof, p, n, left, pos, lim) : U32), 0), D.Br{Arr.AR.toArr(Pk.packr(d, rs)), So.posc(U32.to_nat(U32.and(sm(eof, p, n, left, pos, lim), 3)), So.posw(U32.to_nat(U32.shrn(sm(eof, p, n, left, pos, lim), 2n)), p)), n, 0, 0}, Arr.AR.toArr(Pk.packr(e, x)), So.posc(U32.to_nat(U32.and(sm(eof, p, n, left, pos, lim), 3)), So.posw(U32.to_nat(U32.shrn(sm(eof, p, n, left, pos, lim), 2n)), pos)), (left - sm(eof, p, n, left, pos, lim) : U32), fin), So.scp(M, os, rs, P), St.onto(tk, os), hscp)
  +eqf = Equal.trans(W.Wz, W.ws_run(U32.is_eq(rr, 0), U32.is_eq(m, 0), m, left, D.Br{Arr.AR.toArr(Pk.packr(d, rs)), p, n, 0, 0}, Arr.AR.toArr(Pk.packr(e, os)), pos, fin), W.ws_run(False{}, U32.is_eq(m, 0), m, left, D.Br{Arr.AR.toArr(Pk.packr(d, rs)), p, n, 0, 0}, Arr.AR.toArr(Pk.packr(e, os)), pos, fin), W.wh_go(U32.is_eq((left - sm(eof, p, n, left, pos, lim) : U32), 0), D.Br{Arr.AR.toArr(Pk.packr(d, rs)), So.posc(U32.to_nat(U32.and(sm(eof, p, n, left, pos, lim), 3)), So.posw(U32.to_nat(U32.shrn(sm(eof, p, n, left, pos, lim), 2n)), p)), n, 0, 0}, Arr.AR.toArr(Pk.packr(e, St.onto(tk, os))), So.posc(U32.to_nat(U32.and(sm(eof, p, n, left, pos, lim), 3)), So.posw(U32.to_nat(U32.shrn(sm(eof, p, n, left, pos, lim), 2n)), pos)), (left - sm(eof, p, n, left, pos, lim) : U32), fin), q1, Equal.trans(W.Wz, W.ws_run(False{}, U32.is_eq(m, 0), m, left, D.Br{Arr.AR.toArr(Pk.packr(d, rs)), p, n, 0, 0}, Arr.AR.toArr(Pk.packr(e, os)), pos, fin), W.ws_run(False{}, False{}, m, left, D.Br{Arr.AR.toArr(Pk.packr(d, rs)), p, n, 0, 0}, Arr.AR.toArr(Pk.packr(e, os)), pos, fin), W.wh_go(U32.is_eq((left - sm(eof, p, n, left, pos, lim) : U32), 0), D.Br{Arr.AR.toArr(Pk.packr(d, rs)), So.posc(U32.to_nat(U32.and(sm(eof, p, n, left, pos, lim), 3)), So.posw(U32.to_nat(U32.shrn(sm(eof, p, n, left, pos, lim), 2n)), p)), n, 0, 0}, Arr.AR.toArr(Pk.packr(e, St.onto(tk, os))), So.posc(U32.to_nat(U32.and(sm(eof, p, n, left, pos, lim), 3)), So.posw(U32.to_nat(U32.shrn(sm(eof, p, n, left, pos, lim), 2n)), pos)), (left - sm(eof, p, n, left, pos, lim) : U32), fin), q2, Equal.trans(W.Wz, W.ws_run(False{}, False{}, m, left, D.Br{Arr.AR.toArr(Pk.packr(d, rs)), p, n, 0, 0}, Arr.AR.toArr(Pk.packr(e, os)), pos, fin), W.wh_go(U32.is_eq((left - sm(eof, p, n, left, pos, lim) : U32), 0), D.Br{Arr.AR.toArr(Pk.packr(d, rs)), So.posc(U32.to_nat(U32.and(sm(eof, p, n, left, pos, lim), 3)), So.posw(U32.to_nat(U32.shrn(sm(eof, p, n, left, pos, lim), 2n)), p)), n, 0, 0}, Arr.AR.toArr(Pk.packr(e, So.scp(M, os, rs, P))), So.posc(U32.to_nat(U32.and(sm(eof, p, n, left, pos, lim), 3)), So.posw(U32.to_nat(U32.shrn(sm(eof, p, n, left, pos, lim), 2n)), pos)), (left - sm(eof, p, n, left, pos, lim) : U32), fin), W.wh_go(U32.is_eq((left - sm(eof, p, n, left, pos, lim) : U32), 0), D.Br{Arr.AR.toArr(Pk.packr(d, rs)), So.posc(U32.to_nat(U32.and(sm(eof, p, n, left, pos, lim), 3)), So.posw(U32.to_nat(U32.shrn(sm(eof, p, n, left, pos, lim), 2n)), p)), n, 0, 0}, Arr.AR.toArr(Pk.packr(e, St.onto(tk, os))), So.posc(U32.to_nat(U32.and(sm(eof, p, n, left, pos, lim), 3)), So.posw(U32.to_nat(U32.shrn(sm(eof, p, n, left, pos, lim), 2n)), pos)), (left - sm(eof, p, n, left, pos, lim) : U32), fin), q3, q4)))
  +hlm = Arr.BP.U.sub(left, m, Nt.le.nlt(M, U32.to_nat(left), hMl0))
  +eL = Equal.trans(Nat, U32.to_nat((left - sm(eof, p, n, left, pos, lim) : U32)), Nat.sub(U32.to_nat(left), M), St.lenb(dp), hlm, Equal.trans(Nat, Nat.sub(U32.to_nat(left), M), Nat.sub(St.lenb(bs), M), St.lenb(dp), Equal.cong(Nat, Nat, x => Nat.sub(x, M), U32.to_nat(left), St.lenb(bs), hleft), Equal.sym(Nat, St.lenb(dp), Nat.sub(St.lenb(bs), M), lenb.dp(M, bs, hMl))))
  +hp1 = Equal.trans(Nat, U32.to_nat(So.posc(U32.to_nat(U32.and(sm(eof, p, n, left, pos, lim), 3)), So.posw(U32.to_nat(U32.shrn(sm(eof, p, n, left, pos, lim), 2n)), p))), Nat.add(M, P), Nat.add(P, U32.to_nat(sm(eof, p, n, left, pos, lim))), So.st.end(d, h2, m, M, {==}, p, P, hpP, hbi), Arr.C4.Nat.add_comm(M, P))
  +hi1 = Hb.ri.mk(Hb.RS{So.posc(U32.to_nat(U32.and(sm(eof, p, n, left, pos, lim), 3)), So.posw(U32.to_nat(U32.shrn(sm(eof, p, n, left, pos, lim), 2n)), p)), 0, 0, Nat.add(P, U32.to_nat(sm(eof, p, n, left, pos, lim))), 0n}, hp1, {==}, {==}, {==})
  +hP1 = HPX(xb, eof, N, Nat.add(P, U32.to_nat(sm(eof, p, n, left, pos, lim))), hPM)
  +hsg = Wv.segapp(M, rs, P, Nat.sub(SUB, M))
  +hsa = Rd.add.sub(M, SUB, Nt.nlt.le(M, SUB, hEP))
  +hV0 = Equal.trans(List<&2, Bool>, V, S.bbits(Rd.seg(Nat.add(M, Nat.sub(SUB, M)), rs, P)), S.app(S.bbits(Rd.seg(M, rs, P)), S.bbits(Rd.seg(Nat.sub(SUB, M), rs, Nat.add(P, U32.to_nat(sm(eof, p, n, left, pos, lim)))))), Equal.cong(Nat, List<&2, Bool>, x => S.bbits(Rd.seg(x, rs, P)), SUB, Nat.add(M, Nat.sub(SUB, M)), Equal.sym(Nat, Nat.add(M, Nat.sub(SUB, M)), SUB, hsa)), Equal.trans(List<&2, Bool>, S.bbits(Rd.seg(Nat.add(M, Nat.sub(SUB, M)), rs, P)), S.bbits(Lk.lapp(Rd.seg(M, rs, P), Rd.seg(Nat.sub(SUB, M), rs, Nat.add(P, U32.to_nat(sm(eof, p, n, left, pos, lim)))))), S.app(S.bbits(Rd.seg(M, rs, P)), S.bbits(Rd.seg(Nat.sub(SUB, M), rs, Nat.add(P, U32.to_nat(sm(eof, p, n, left, pos, lim)))))), Equal.cong(List<&2, U32>, List<&2, Bool>, x => S.bbits(x), Rd.seg(Nat.add(M, Nat.sub(SUB, M)), rs, P), Lk.lapp(Rd.seg(M, rs, P), Rd.seg(Nat.sub(SUB, M), rs, Nat.add(P, U32.to_nat(sm(eof, p, n, left, pos, lim))))), hsg), Wv.bb.lapp(Rd.seg(M, rs, P), Rd.seg(Nat.sub(SUB, M), rs, Nat.add(P, U32.to_nat(sm(eof, p, n, left, pos, lim)))))))
  +hV1 = Equal.trans(List<&2, Bool>, S.app(S.bbits(Rd.seg(M, rs, P)), S.bbits(Rd.seg(Nat.sub(SUB, M), rs, Nat.add(P, U32.to_nat(sm(eof, p, n, left, pos, lim)))))), V, S.app(enc, R), Equal.sym(List<&2, Bool>, V, S.app(S.bbits(Rd.seg(M, rs, P)), S.bbits(Rd.seg(Nat.sub(SUB, M), rs, Nat.add(P, U32.to_nat(sm(eof, p, n, left, pos, lim)))))), hV0), hpf)
  +hl1 = Equal.trans(Nat, S.blen(S.bbits(Rd.seg(M, rs, P))), Nat.mul(St.lenb(Rd.seg(M, rs, P)), 8n), S.blen(enc), Dc.bb.len(Rd.seg(M, rs, P)), Equal.trans(Nat, Nat.mul(St.lenb(Rd.seg(M, rs, P)), 8n), Nat.mul(M, 8n), S.blen(enc), Equal.cong(Nat, Nat, x => Nat.mul(x, 8n), St.lenb(Rd.seg(M, rs, P)), M, Dc.seg.len(M, rs, P)), Equal.sym(Nat, S.blen(enc), Nat.mul(M, 8n), hke)))
  +hV2 = RB.cancel.r(S.bbits(Rd.seg(M, rs, P)), S.bbits(Rd.seg(Nat.sub(SUB, M), rs, Nat.add(P, U32.to_nat(sm(eof, p, n, left, pos, lim))))), enc, R, hl1, hV1)
  +hV3 = Equal.trans(List<&2, Bool>, Rd.VW(rs, E, Nat.add(P, U32.to_nat(sm(eof, p, n, left, pos, lim))), 0n, 0), S.bbits(Rd.seg(Nat.sub(SUB, M), rs, Nat.add(P, U32.to_nat(sm(eof, p, n, left, pos, lim))))), R, Equal.cong(Nat, List<&2, Bool>, x => S.bbits(Rd.seg(x, rs, Nat.add(P, U32.to_nat(sm(eof, p, n, left, pos, lim))))), Nat.sub(E, Nat.add(P, U32.to_nat(sm(eof, p, n, left, pos, lim)))), Nat.sub(SUB, M), Equal.sym(Nat, Nat.sub(SUB, M), Nat.sub(E, Nat.add(P, U32.to_nat(sm(eof, p, n, left, pos, lim)))), Dc.sub.sub(E, P, M))), hV2)
  +hVn = Equal.trans(List<&2, Bool>, Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), xb), Nat.add(I, Nat.add(P, U32.to_nat(sm(eof, p, n, left, pos, lim)))), 0n, 0), S.app(Rd.VW(rs, E, Nat.add(P, U32.to_nat(sm(eof, p, n, left, pos, lim))), 0n, 0), Y), S.app(MD, T), Wr.WX(xb, eof, z, I, N, hE, hzI, Nat.add(P, U32.to_nat(sm(eof, p, n, left, pos, lim))), 0n, 0, hP1), Equal.trans(List<&2, Bool>, S.app(Rd.VW(rs, E, Nat.add(P, U32.to_nat(sm(eof, p, n, left, pos, lim))), 0n, 0), Y), S.app(R, Y), S.app(MD, T), Equal.cong(List<&2, Bool>, List<&2, Bool>, x => S.app(x, Y), Rd.VW(rs, E, Nat.add(P, U32.to_nat(sm(eof, p, n, left, pos, lim))), 0n, 0), R, hV3), Equal.sym(List<&2, Bool>, S.app(MD, T), S.app(R, Y), hpr)))
  +hol = Equal.trans(Nat, Pk.lenn(St.onto(tk, os)), Nat.add(St.lenb(tk), Pk.lenn(os)), Nat.add(M, Pk.lenn(os)), Dc.onto.len(tk, os), Equal.cong(Nat, Nat, x => Nat.add(x, Pk.lenn(os)), St.lenb(tk), M, htk))
  +hat1 = Equal.trans(Nat, U32.to_nat(So.posc(U32.to_nat(U32.and(sm(eof, p, n, left, pos, lim), 3)), So.posw(U32.to_nat(U32.shrn(sm(eof, p, n, left, pos, lim), 2n)), pos))), Nat.add(M, Pk.lenn(os)), Pk.lenn(St.onto(tk, os)), So.st.end(e, h2e, m, M, {==}, pos, Pk.lenn(os), hat, hbo), Equal.sym(Nat, Pk.lenn(St.onto(tk, os)), Nat.add(M, Pk.lenn(os)), hol))
  +hge = Nt.le.rwb(Pk.lenn(os), Nat.add(Pk.lenn(os), M), Pk.lenn(St.onto(tk, os)), Equal.trans(Nat, Nat.add(Pk.lenn(os), M), Nat.add(M, Pk.lenn(os)), Pk.lenn(St.onto(tk, os)), Arr.C4.Nat.add_comm(Pk.lenn(os), M), Equal.sym(Nat, Pk.lenn(St.onto(tk, os)), Nat.add(M, Pk.lenn(os)), hol)), Nt.le.addr(Pk.lenn(os), M))
  +hg1 = GOK(os, St.onto(tk, os), G, Q, hge, hg)
  +eH = Eh.onto.ext(tk, os, G)
  +hw1 = Equal.trans(Bool, Wm.mwf(Wm.MS{Wo.dp(U32.to_nat(sm(eof, p, n, left, pos, lim)), bs), fin, o, fs, ps}, Lk.lapp(St.onto(tk, os), G), Q), Wm.mwf(Wm.MS{Wo.dp(U32.to_nat(sm(eof, p, n, left, pos, lim)), bs), fin, o, fs, ps}, St.onto(tk, H), Q), True{}, Equal.cong(List<&2, U32>, Bool, x => Wm.mwf(Wm.MS{Wo.dp(U32.to_nat(sm(eof, p, n, left, pos, lim)), bs), fin, o, fs, ps}, x, Q), Lk.lapp(St.onto(tk, os), G), St.onto(tk, H), Equal.sym(List<&2, U32>, St.onto(tk, H), Lk.lapp(St.onto(tk, os), G), eH)), Wm.MS.D.wf(M, bs, fin, o, fs, ps, H, Q, hw))
  +hs1 = Equal.trans(List<&2, U32>, Wm.msem(Wm.MS{Wo.dp(U32.to_nat(sm(eof, p, n, left, pos, lim)), bs), fin, o, fs, ps}, Lk.lapp(St.onto(tk, os), G)), Wm.msem(Wm.MS{Wo.dp(U32.to_nat(sm(eof, p, n, left, pos, lim)), bs), fin, o, fs, ps}, St.onto(tk, H)), F, Equal.cong(List<&2, U32>, List<&2, U32>, x => Wm.msem(Wm.MS{Wo.dp(U32.to_nat(sm(eof, p, n, left, pos, lim)), bs), fin, o, fs, ps}, x), Lk.lapp(St.onto(tk, os), G), St.onto(tk, H), Equal.sym(List<&2, U32>, St.onto(tk, H), Lk.lapp(St.onto(tk, os), G), eH)), Equal.trans(List<&2, U32>, Wm.msem(Wm.MS{Wo.dp(U32.to_nat(sm(eof, p, n, left, pos, lim)), bs), fin, o, fs, ps}, St.onto(tk, H)), Wm.msem(Wm.MS{bs, fin, o, fs, ps}, H), F, Equal.sym(List<&2, U32>, Wm.msem(Wm.MS{bs, fin, o, fs, ps}, H), Wm.msem(Wm.MS{Wo.dp(U32.to_nat(sm(eof, p, n, left, pos, lim)), bs), fin, o, fs, ps}, St.onto(tk, H)), Wm.MS.D.sem(M, bs, fin, o, fs, ps, H)), hs))
  (eqf, (eL,
   (hi1, (hP1, (hVn, (hat1, (hg1, (Eh.and.tt(Wm.mwf(Wm.MS{Wo.dp(U32.to_nat(sm(eof, p, n, left, pos, lim)), bs), fin, o, fs, ps}, Lk.lapp(St.onto(tk, os), G), Q), Mw.mwm(Wm.MS{Wo.dp(U32.to_nat(sm(eof, p, n, left, pos, lim)), bs), fin, o, fs, ps}, St.onto(tk, os), mfl, Q), hw1, Mw.MWM.on(Wm.MS{bs, fin, o, fs, ps}, Wm.MS{Wo.dp(U32.to_nat(sm(eof, p, n, left, pos, lim)), bs), fin, o, fs, ps}, tk, os, mfl, Q, hm, Wm.MS.D.wf(M, bs, fin, o, fs, ps, Mw.MO(os, mfl), Q, Mw.MO.w(Wm.MS{bs, fin, o, fs, ps}, os, mfl, Q, hm)))), hs1))))))))

# Exported: HSD's slice leaves at most lim bytes in the output window
def HSD.ob(+xb: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +T: List<&2, Bool>, +F: List<&2, U32>,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hEd: {Nat.is_lt(Wr.ew(xb, eof, N), Lk.Bd(d)) == True{} : Bool},
    +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool},
    +hQ: {S.p2(15n) == Q : Nat}, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool},
    +fin: Bool, +bs: List<&2, U32>, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>,
    +p: U32, +P: Nat, +os: List<&2, U32>, +G: List<&2, U32>, +pos: U32, +left: U32, +hleft: {U32.to_nat(left) == St.lenb(bs) : Nat},
    +hi: {Hb.rinv(Hb.RS{p, 0, 0, P, 0n}) == True{} : Bool}, +hP: {Bool.and(Bool.not(eof), Nat.is_lt(N, P)) == False{} : Bool},
    +hV: {Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), xb), Nat.add(I, Hb.rP(Hb.RS{p, 0, 0, P, 0n})), Hb.rC(Hb.RS{p, 0, 0, P, 0n}), Hb.rbuf(Hb.RS{p, 0, 0, P, 0n})) == S.app(Wm.menc(Wm.MS{bs, fin, o, fs, ps}), T) : List<&2, Bool>},
    +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hg: {gok(os, G, Q) == False{} : Bool},
    +hw: {Wm.mwf(Wm.MS{bs, fin, o, fs, ps}, Lk.lapp(os, G), Q) == True{} : Bool}, +hs: {Wm.msem(Wm.MS{bs, fin, o, fs, ps}, Lk.lapp(os, G)) == F : List<&2, U32>},
    +hr0: {U32.is_eq(W.room(pos, lim), 0) == False{} : Bool}, +hm0: {U32.is_eq(sm(eof, p, n, left, pos, lim), 0) == False{} : Bool})
    -> {Nat.is_lt(Pk.lenn(St.onto(Wo.tk(U32.to_nat(sm(eof, p, n, left, pos, lim)), bs), os)), 1n+U32.to_nat(lim)) == True{} : Bool}:
  +m = sm(eof, p, n, left, pos, lim)
  +M = U32.to_nat(m)
  +rr = W.room(pos, lim)
  +mm = W.min(left, rr)
  +tk = Wo.tk(M, bs)
  +hMl0 = Nt.le.trans(M, U32.to_nat(mm), U32.to_nat(left), Ws.min.l(mm, sa(eof, p, n)), Ws.min.l(left, rr))
  +hMl = Nt.le.rwb(M, U32.to_nat(left), St.lenb(bs), hleft, hMl0)
  +hMr = Nt.le.trans(M, U32.to_nat(mm), U32.to_nat(rr), Ws.min.l(mm, sa(eof, p, n)), Ws.min.r(left, rr))
  +hMo = RMG(U32.is_lt(pos, lim), pos, lim, {==}, M, hMr, hr0)
  +htk = lenb.tk(M, bs, hMl)
  +hol = Equal.trans(Nat, Pk.lenn(St.onto(tk, os)), Nat.add(St.lenb(tk), Pk.lenn(os)), Nat.add(M, Pk.lenn(os)), Dc.onto.len(tk, os), Equal.cong(Nat, Nat, x => Nat.add(x, Pk.lenn(os)), St.lenb(tk), M, htk))
  Nt.le.rw(Pk.lenn(St.onto(tk, os)), Nat.add(M, Pk.lenn(os)), U32.to_nat(lim), hol,
    Nt.le.rw(Nat.add(M, Pk.lenn(os)), Nat.add(M, U32.to_nat(pos)), U32.to_nat(lim), Equal.cong(Nat, Nat, x => Nat.add(M, x), Pk.lenn(os), U32.to_nat(pos), Equal.sym(Nat, U32.to_nat(pos), Pk.lenn(os), hat)), hMo))

# Dynamic-Huffman headers
# -----------------------

# a header's pieces, flat or nested before what follows
def NEST(+p1: List<&2, Bool>, +p2: List<&2, Bool>, +p3: List<&2, Bool>, +p4: List<&2, Bool>, +p5: List<&2, Bool>, +p6: List<&2, Bool>, +X: List<&2, Bool>) -> {S.app(S.app(p1, S.app(p2, S.app(p3, S.app(p4, S.app(p5, p6))))), X) == S.app(p1, S.app(p2, S.app(p3, S.app(p4, S.app(p5, S.app(p6, X)))))) : List<&2, Bool>}:
  Equal.trans(List<&2, Bool>, S.app(S.app(p1, S.app(p2, S.app(p3, S.app(p4, S.app(p5, p6))))), X), S.app(p1, S.app(S.app(p2, S.app(p3, S.app(p4, S.app(p5, p6)))), X)), S.app(p1, S.app(p2, S.app(p3, S.app(p4, S.app(p5, S.app(p6, X)))))), RB.app.assoc(p1, S.app(p2, S.app(p3, S.app(p4, S.app(p5, p6)))), X), Equal.trans(List<&2, Bool>, S.app(p1, S.app(S.app(p2, S.app(p3, S.app(p4, S.app(p5, p6)))), X)), S.app(p1, S.app(p2, S.app(S.app(p3, S.app(p4, S.app(p5, p6))), X))), S.app(p1, S.app(p2, S.app(p3, S.app(p4, S.app(p5, S.app(p6, X)))))), Equal.cong(List<&2, Bool>, List<&2, Bool>, x => S.app(p1, x), S.app(S.app(p2, S.app(p3, S.app(p4, S.app(p5, p6)))), X), S.app(p2, S.app(S.app(p3, S.app(p4, S.app(p5, p6))), X)), RB.app.assoc(p2, S.app(p3, S.app(p4, S.app(p5, p6))), X)), Equal.trans(List<&2, Bool>, S.app(p1, S.app(p2, S.app(S.app(p3, S.app(p4, S.app(p5, p6))), X))), S.app(p1, S.app(p2, S.app(p3, S.app(S.app(p4, S.app(p5, p6)), X)))), S.app(p1, S.app(p2, S.app(p3, S.app(p4, S.app(p5, S.app(p6, X)))))), Equal.cong(List<&2, Bool>, List<&2, Bool>, x => S.app(p1, S.app(p2, x)), S.app(S.app(p3, S.app(p4, S.app(p5, p6))), X), S.app(p3, S.app(S.app(p4, S.app(p5, p6)), X)), RB.app.assoc(p3, S.app(p4, S.app(p5, p6)), X)), Equal.trans(List<&2, Bool>, S.app(p1, S.app(p2, S.app(p3, S.app(S.app(p4, S.app(p5, p6)), X)))), S.app(p1, S.app(p2, S.app(p3, S.app(p4, S.app(S.app(p5, p6), X))))), S.app(p1, S.app(p2, S.app(p3, S.app(p4, S.app(p5, S.app(p6, X)))))), Equal.cong(List<&2, Bool>, List<&2, Bool>, x => S.app(p1, S.app(p2, S.app(p3, x))), S.app(S.app(p4, S.app(p5, p6)), X), S.app(p4, S.app(S.app(p5, p6), X)), RB.app.assoc(p4, S.app(p5, p6), X)), Equal.cong(List<&2, Bool>, List<&2, Bool>, x => S.app(p1, S.app(p2, S.app(p3, S.app(p4, x)))), S.app(S.app(p5, p6), X), S.app(p5, S.app(p6, X)), RB.app.assoc(p5, p6, X))))))

def rb7.go(c1: Bool, c2: Bool, c3: Bool) -> {Nat.is_lt(U32.to_nat(D.pick(c1, 2, D.pick(c2, 3, D.pick(c3, 7, 0)))), 8n) == True{} : Bool}:
  match c1:
    case True{}:
      {==}
    case False{}:
      match c2:
        case True{}:
          {==}
        case False{}:
          match c3:
            case True{}:
              {==}
            case False{}:
              {==}

# a run-length token's extra bits: at most 7
def RB7(+s: U32) -> {Nat.is_lt(St.rbits(s), 8n) == True{} : Bool}:
  rb7.go(U32.is_eq(s, 16), U32.is_eq(s, 17), U32.is_eq(s, 18))

# run-length tokens under code lengths below 8: at most 14 bits each
def ENA(+cl: List<&2, Nat>, +hc: {Hd.all8(cl) == True{} : Bool}, +as: List<&2, Hd.RA>) -> {Nat.is_lt(S.blen(Hd.encA(cl, as)), 1n+Nat.mul(Hd.lenA(as), 14n)) == True{} : Bool}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, +q}:
      match a:
        case Hd.RA{+s, +x, +c1, +c2, +c3}:
          +h1 = Nt.le.rw(S.blen(S.hbits(cl, U32.to_nat(s))), S.nth(cl, U32.to_nat(s)), 7n, Hdc.blen.msb(S.nth(cl, U32.to_nat(s)), S.hcode(cl, U32.to_nat(s))), Hd.lt8.nth(cl, hc, U32.to_nat(s)))
          +h2 = Nt.le.rw(S.blen(S.bitsn(St.rbits(s), x)), St.rbits(s), 7n, RB.bits.len(St.rbits(s), x), RB7(s))
          Wb.app.le(S.app(S.hbits(cl, U32.to_nat(s)), S.bitsn(St.rbits(s), x)), Hd.encA(cl, q), 14n, Nat.mul(Hd.lenA(q), 14n), Wb.app.le(S.hbits(cl, U32.to_nat(s)), S.bitsn(St.rbits(s), x), 7n, 7n, h1, h2), ENA(cl, hc, q))

# k code-length code lengths: 3 bits each
def EN3(k: Nat, +i: Nat, +cl: List<&2, Nat>) -> {Nat.is_lt(S.blen(St.enccl(k, i, cl)), 1n+Nat.mul(k, 3n)) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +X = U32.from_nat(S.nth(cl, U32.to_nat(D.cl_order(U32.from_nat(i)))))
      Wb.app.le(S.bitsn(3n, X), St.enccl(p, 1n+i, cl), 3n, Nat.mul(p, 3n), Nt.le.rw(S.blen(S.bitsn(3n, X)), 3n, 3n, RB.bits.len(3n, X), Nt.le.refl(3n)), EN3(p, 1n+i, cl))

def bitsle(+k: Nat, +v: U32) -> {Nat.is_lt(S.blen(S.bitsn(k, v)), 1n+k) == True{} : Bool}:
  Nt.le.rw(S.blen(S.bitsn(k, v)), k, k, RB.bits.len(k, v), Nt.le.refl(k))

# Exported: before a dynamic-Huffman block's header, a header slice with
# its budget reads the header (at most 8 * 1024 - 128 bits: 17, 3 per
# code-length code length, at most 321 run-length tokens of 14): the
# reader past it, the block's two tables (their tbv: Wy.WDH.tl/td), the
# model inside the block
def HDY(+mfl: U32, +xb: Nat, +fast: Bool, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +T: List<&2, Bool>, +F: List<&2, U32>,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hEd: {Nat.is_lt(Wr.ew(xb, eof, N), Lk.Bd(d)) == True{} : Bool},
    +hQ: {S.p2(15n) == Q : Nat}, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool},
    +fin: Bool, +nl: Nat, +nd: Nat, +nc: Nat, +cl: List<&2, Nat>, +rle: List<&2, St.Rt>, +lit: List<&2, Nat>, +dst: List<&2, Nat>, +ts: List<&2, St.Tk>, +o: Nat, +rr: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>,
    +r: Hb.RS, +os: List<&2, U32>, +G: List<&2, U32>, +pos: U32,
    +hi: {Hb.rinv(r) == True{} : Bool}, +hP: {Bool.and(Bool.not(eof), Nat.is_lt(N, Hb.rP(r))) == False{} : Bool},
    +hV: {Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), xb), Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r)) == S.app(Wm.menc(Wm.MH{o, Con{St.Fb{fin, St.BD{nl, nd, nc, cl, rle, lit, dst, ts}}, rr}, ps}), T) : List<&2, Bool>},
    +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hg: {gok(os, G, Q) == False{} : Bool},
    +hw: {Wm.mwf(Wm.MH{o, Con{St.Fb{fin, St.BD{nl, nd, nc, cl, rle, lit, dst, ts}}, rr}, ps}, Lk.lapp(os, G), Q) == True{} : Bool}, +hs: {Wm.msem(Wm.MH{o, Con{St.Fb{fin, St.BD{nl, nd, nc, cl, rle, lit, dst, ts}}, rr}, ps}, Lk.lapp(os, G)) == F : List<&2, U32>}, +hm: {Mw.mwm(Wm.MH{o, Con{St.Fb{fin, St.BD{nl, nd, nc, cl, rle, lit, dst, ts}}, rr}, ps}, os, mfl, Q) == True{} : Bool},
    +hok: {U32.is_le(D.pick(eof, 1, 1024), bud(eof, Hb.rpos(r), n)) == True{} : Bool})
    -> Sigma<&2, &2, {W.slice(fast, W.PHead{}, W.avail(Hb.BR(d, Wp.win(z, I, N), n, r), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, False{}, lim, eof, mfl)
         == W.Wz{Hb.BR(d, Wp.win(z, I, N), n, Hd.rlR(Hd.ann(rle), Wp.win(z, I, N), cl, Hd.clr(nc, Wp.win(z, I, N), Hb.rk(Wp.win(z, I, N), 4n, 4n, Hb.rk(Wp.win(z, I, N), 5n, 5n, Hb.rk(Wp.win(z, I, N), 5n, 5n, Hb.rk(Wp.win(z, I, N), 3n, 3n, r))))))), Arr.AR.toArr(Pk.packr(e, os)), pos, W.PHuf{D.Hs{Hb.RHF(Hh.Tr(9n, Hd.rlS(Hd.ann(rle), [], 0)), lit, (U32.from_nat(Nat.sub(nl, 257n)) + 257 : U32), False{}), Hb.RHF(Hh.Tr(5n, Hh.spf(U32.to_nat((U32.from_nat(Nat.sub(nd, 1n)) + 1 : U32)), 9n, Hh.Tr(9n, Hd.rlS(Hd.ann(rle), [], 0)), [], U32.to_nat((U32.from_nat(Nat.sub(nl, 257n)) + 257 : U32)))), dst, (U32.from_nat(Nat.sub(nd, 1n)) + 1 : U32), True{})}}, fin} : W.Wz}, _ =>
       Sigma<&2, &2, {Hb.tbv(9n, Hh.Tr(9n, Hd.rlS(Hd.ann(rle), [], 0)), lit, (U32.from_nat(Nat.sub(nl, 257n)) + 257 : U32), Q) == True{} : Bool}, _ =>
       Sigma<&2, &2, {Hb.tbv(5n, Hh.Tr(5n, Hh.spf(U32.to_nat((U32.from_nat(Nat.sub(nd, 1n)) + 1 : U32)), 9n, Hh.Tr(9n, Hd.rlS(Hd.ann(rle), [], 0)), [], U32.to_nat((U32.from_nat(Nat.sub(nl, 257n)) + 257 : U32)))), dst, (U32.from_nat(Nat.sub(nd, 1n)) + 1 : U32), Q) == True{} : Bool}, _ =>
       GI(mfl, xb, z, I, N, eof, T, Q, F, Wm.MU{lit, dst, ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BD{nl, nd, nc, cl, rle, lit, dst, ts}))), rr, St.tlP(ps)}, Hd.rlR(Hd.ann(rle), Wp.win(z, I, N), cl, Hd.clr(nc, Wp.win(z, I, N), Hb.rk(Wp.win(z, I, N), 4n, 4n, Hb.rk(Wp.win(z, I, N), 5n, 5n, Hb.rk(Wp.win(z, I, N), 5n, 5n, Hb.rk(Wp.win(z, I, N), 3n, 3n, r)))))), os, G, pos)>>>:
  +rs = Wp.win(z, I, N)
  +E = Wr.ew(xb, eof, N)
  +H = Lk.lapp(os, G)
  +Wh = Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), xb), Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r))
  +V = Hb.rview(rs, E, r)
  +Y = Wr.wy(xb, eof, z, I, N)
  +hl = HL(xb, z, I, N, eof, d, hzI, hEd)
  +hn2 = Equal.trans(Nat, U32.to_nat(n), N, Pk.lenn(rs), hn, Equal.sym(Nat, Pk.lenn(rs), N, Wr.wlen(z, I, N, hzI)))
  +a2 = S.bitsn(5n, U32.from_nat(Nat.sub(nl, 257n)))
  +a3 = S.bitsn(5n, U32.from_nat(Nat.sub(nd, 1n)))
  +a4 = S.bitsn(4n, U32.from_nat(Nat.sub(nc, 4n)))
  +a5 = St.enccl(nc, 0n, cl)
  +a6 = St.encr(cl, rle)
  +HB = S.app([fin, False{}, True{}], S.app(a2, S.app(a3, S.app(a4, S.app(a5, a6)))))
  +MUE = Wm.menc(Wm.MU{lit, dst, ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BD{nl, nd, nc, cl, rle, lit, dst, ts}))), rr, St.tlP(ps)})
  +eM = Equal.trans(List<&2, Bool>, Wm.menc(Wm.MH{o, Con{St.Fb{fin, St.BD{nl, nd, nc, cl, rle, lit, dst, ts}}, rr}, ps}), S.app([fin, False{}, True{}], S.app(a2, S.app(a3, S.app(a4, S.app(a5, S.app(a6, MUE)))))), S.app(HB, MUE), Wm.MD.enc(fin, nl, nd, nc, cl, rle, lit, dst, ts, o, rr, ps), Equal.sym(List<&2, Bool>, S.app(HB, MUE), S.app([fin, False{}, True{}], S.app(a2, S.app(a3, S.app(a4, S.app(a5, S.app(a6, MUE)))))), NEST([fin, False{}, True{}], a2, a3, a4, a5, a6, MUE)))
  +e1 = Wr.WX(xb, eof, z, I, N, hE, hzI, Hb.rP(r), Hb.rC(r), Hb.rbuf(r), hP)
  +e2 = Equal.trans(List<&2, Bool>, Wh, S.app(Wm.menc(Wm.MH{o, Con{St.Fb{fin, St.BD{nl, nd, nc, cl, rle, lit, dst, ts}}, rr}, ps}), T), S.app(S.app(HB, MUE), T), hV, Equal.cong(List<&2, Bool>, List<&2, Bool>, x => S.app(x, T), Wm.menc(Wm.MH{o, Con{St.Fb{fin, St.BD{nl, nd, nc, cl, rle, lit, dst, ts}}, rr}, ps}), S.app(HB, MUE), eM))
  +hwd = Wm.MD.dbw(fin, nl, nd, nc, cl, rle, lit, dst, ts, o, rr, ps, H, Q, hw)
  +hc20 = Wy.WDH.c(Q, nl, nd, nc, cl, rle, lit, dst, hwd)
  +hn322 = Wy.WDH.n(Q, nl, nd, nc, cl, rle, lit, dst, hwd)
  +ha8 = Wy.WDH.a8(Q, nl, nd, nc, cl, rle, lit, dst, hwd)
  +hB3 = Nt.le.trans(S.blen(a5), Nat.mul(nc, 3n), Nat.mul(19n, 3n), EN3(nc, 0n, cl), Ws.mul.lec(nc, 19n, 3n, hc20))
  +AS = Hd.ann(rle)
  +hBA = Nt.le.trans(S.blen(Hd.encA(cl, AS)), Nat.mul(Hd.lenA(AS), 14n), Nat.mul(321n, 14n), ENA(cl, ha8, AS), Ws.mul.lec(Hd.lenA(AS), 321n, 14n, hn322))
  +hBr = Nt.le.rw(S.blen(a6), S.blen(Hd.encA(cl, AS)), Nat.mul(321n, 14n), Equal.cong(List<&2, Bool>, Nat, x => S.blen(x), a6, Hd.encA(cl, AS), Equal.sym(List<&2, Bool>, Hd.encA(cl, AS), a6, Hd.encA.ann(cl, rle))), hBA)
  +l5 = Wb.app.le(a5, a6, Nat.mul(19n, 3n), Nat.mul(321n, 14n), hB3, hBr)
  +l4 = Wb.app.le(a4, S.app(a5, a6), 4n, Nat.add(Nat.mul(19n, 3n), Nat.mul(321n, 14n)), bitsle(4n, U32.from_nat(Nat.sub(nc, 4n))), l5)
  +l3 = Wb.app.le(a3, S.app(a4, S.app(a5, a6)), 5n, Nat.add(4n, Nat.add(Nat.mul(19n, 3n), Nat.mul(321n, 14n))), bitsle(5n, U32.from_nat(Nat.sub(nd, 1n))), l4)
  +l2 = Wb.app.le(a2, S.app(a3, S.app(a4, S.app(a5, a6))), 5n, Nat.add(5n, Nat.add(4n, Nat.add(Nat.mul(19n, 3n), Nat.mul(321n, 14n)))), bitsle(5n, U32.from_nat(Nat.sub(nl, 257n))), l3)
  +l1 = Wb.app.le([fin, False{}, True{}], S.app(a2, S.app(a3, S.app(a4, S.app(a5, a6)))), 3n, Nat.add(5n, Nat.add(5n, Nat.add(4n, Nat.add(Nat.mul(19n, 3n), Nat.mul(321n, 14n))))), {==}, l2)
  +s1 = Nt.add.le.l(S.blen(HB), Nat.add(3n, Nat.add(5n, Nat.add(5n, Nat.add(4n, Nat.add(Nat.mul(19n, 3n), Nat.mul(321n, 14n)))))), 128n, l1)
  +s3 = Ws.mul.lec(587n, Arr.AR.P2(10n), 8n, {==})
  +hH = Nt.le.trans(Nat.add(S.blen(HB), 128n), Nat.mul(587n, 8n), Nat.mul(Arr.AR.P2(10n), 8n), Nt.le.trans(Nat.add(S.blen(HB), 128n), Nat.add(Nat.add(3n, Nat.add(5n, Nat.add(5n, Nat.add(4n, Nat.add(Nat.mul(19n, 3n), Nat.mul(321n, 14n)))))), 128n), Nat.mul(587n, 8n), s1, {==}), s3)
  +hfit = FITH(xb, eof, z, I, N, n, hn, r, hi, HB, MUE, T, hT, e1, e2, hH, hok)
  +R = Wv.bdrop(S.blen(HB), V)
  +hR = Wr.VT.b(V, HB, hfit)
  +hvf = Wr.VT.a(Wh, V, Y, HB, MUE, T, e1, e2, hfit)
  +hvW = Equal.trans(List<&2, Bool>, V, S.app(HB, R), S.app([fin, False{}, True{}], S.app(a2, S.app(a3, S.app(a4, S.app(a5, S.app(a6, R)))))), hvf, NEST([fin, False{}, True{}], a2, a3, a4, a5, a6, R))
  +r6 = Hd.rlR(Hd.ann(rle), rs, cl, Hd.clr(nc, rs, Hb.rk(rs, 4n, 4n, Hb.rk(rs, 5n, 5n, Hb.rk(rs, 5n, 5n, Hb.rk(rs, 3n, 3n, r))))))
  +hi6 = Wy.WDH.i(d, hd, h2, rs, hl, n, hn2, E, hEd, r, hi, Q, hQ, fin, nl, nd, nc, cl, rle, lit, dst, R, hR, hvW, hwd)
  +hv6 = Wy.WDH.v(d, hd, h2, rs, hl, n, hn2, E, hEd, r, hi, Q, hQ, fin, nl, nd, nc, cl, rle, lit, dst, R, hR, hvW, hwd)
  +hP6 = PNX(xb, eof, rs, N, r6, hi6, R, hR, hv6)
  +V6 = Hb.rview(rs, E, r6)
  +hV6 = Equal.trans(List<&2, Bool>, Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), xb), Nat.add(I, Hb.rP(r6)), Hb.rC(r6), Hb.rbuf(r6)), S.app(V6, Y), S.app(MUE, T), Wr.WX(xb, eof, z, I, N, hE, hzI, Hb.rP(r6), Hb.rC(r6), Hb.rbuf(r6), hP6), Wr.VT.c(Wh, V, Y, HB, MUE, T, e1, e2, hfit, V6, hv6))
  +hw6 = Wm.MD.wf(fin, nl, nd, nc, cl, rle, lit, dst, ts, o, rr, ps, H, Q, hw)
  +hs6 = Equal.trans(List<&2, U32>, Wm.msem(Wm.MU{lit, dst, ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BD{nl, nd, nc, cl, rle, lit, dst, ts}))), rr, St.tlP(ps)}, H), Wm.msem(Wm.MH{o, Con{St.Fb{fin, St.BD{nl, nd, nc, cl, rle, lit, dst, ts}}, rr}, ps}, H), F, Equal.sym(List<&2, U32>, Wm.msem(Wm.MH{o, Con{St.Fb{fin, St.BD{nl, nd, nc, cl, rle, lit, dst, ts}}, rr}, ps}, H), Wm.msem(Wm.MU{lit, dst, ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BD{nl, nd, nc, cl, rle, lit, dst, ts}))), rr, St.tlP(ps)}, H), Wm.MD.sem(fin, nl, nd, nc, cl, rle, lit, dst, ts, o, rr, ps, H)), hs)
  +eq0 = Equal.cong(Bool, W.Wz, c => W.sl_head(c, Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), pos), U32.is_le(D.pick(eof, 1, 1024), bud(eof, Hb.rpos(r), n)), True{}, hok)
  +h287 = Wm.MD.n287(fin, nl, nd, nc, cl, rle, lit, dst, ts, o, rr, ps, H, Q, hw)
  +hr16 = Wm.MD.r16(fin, nl, nd, nc, cl, rle, lit, dst, ts, o, rr, ps, H, Q, hw)
  +eqW = Wy.WDH(d, hd, h2, rs, hl, n, hn2, E, hEd, r, hi, e, os, pos, Q, hQ, fin, nl, nd, nc, cl, rle, lit, dst, R, hR, hvW, hwd, h287, hr16)
  +eqf = Equal.trans(W.Wz, W.sl_head(U32.is_le(D.pick(eof, 1, 1024), bud(eof, Hb.rpos(r), n)), Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), pos), W.sl_head(True{}, Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), pos), W.Wz{Hb.BR(d, rs, n, Hd.rlR(Hd.ann(rle), rs, cl, Hd.clr(nc, rs, Hb.rk(rs, 4n, 4n, Hb.rk(rs, 5n, 5n, Hb.rk(rs, 5n, 5n, Hb.rk(rs, 3n, 3n, r))))))), Arr.AR.toArr(Pk.packr(e, os)), pos, W.PHuf{D.Hs{Hb.RHF(Hh.Tr(9n, Hd.rlS(Hd.ann(rle), [], 0)), lit, (U32.from_nat(Nat.sub(nl, 257n)) + 257 : U32), False{}), Hb.RHF(Hh.Tr(5n, Hh.spf(U32.to_nat((U32.from_nat(Nat.sub(nd, 1n)) + 1 : U32)), 9n, Hh.Tr(9n, Hd.rlS(Hd.ann(rle), [], 0)), [], U32.to_nat((U32.from_nat(Nat.sub(nl, 257n)) + 257 : U32)))), dst, (U32.from_nat(Nat.sub(nd, 1n)) + 1 : U32), True{})}}, fin}, eq0, eqW)
  +ht9 = Wy.WDH.tl(d, hd, h2, rs, hl, n, hn2, E, hEd, r, hi, Q, hQ, fin, nl, nd, nc, cl, rle, lit, dst, R, hR, hvW, hwd)
  +ht5 = Wy.WDH.td(d, hd, h2, rs, hl, n, hn2, E, hEd, r, hi, Q, hQ, fin, nl, nd, nc, cl, rle, lit, dst, R, hR, hvW, hwd)
  (eqf, (ht9, (ht5,
   (hi6, (hP6, (hV6, (hat, (hg, (Eh.and.tt(Wm.mwf(Wm.MU{lit, dst, ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BD{nl, nd, nc, cl, rle, lit, dst, ts}))), rr, St.tlP(ps)}, Lk.lapp(os, G), Q), Mw.mwm(Wm.MU{lit, dst, ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BD{nl, nd, nc, cl, rle, lit, dst, ts}))), rr, St.tlP(ps)}, os, mfl, Q), hw6, Mw.MWM.id(Wm.MH{o, Con{St.Fb{fin, St.BD{nl, nd, nc, cl, rle, lit, dst, ts}}, rr}, ps}, Wm.MU{lit, dst, ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BD{nl, nd, nc, cl, rle, lit, dst, ts}))), rr, St.tlP(ps)}, os, mfl, Q, hm, Wm.MD.wf(fin, nl, nd, nc, cl, rle, lit, dst, ts, o, rr, ps, Mw.MO(os, mfl), Q, Mw.MO.w(Wm.MH{o, Con{St.Fb{fin, St.BD{nl, nd, nc, cl, rle, lit, dst, ts}}, rr}, ps}, os, mfl, Q, hm)))), hs6)))))))))


def MW0.w(+m: Wm.Mp, +os: List<&2, U32>, G: List<&2, U32>, +Q: Nat, +eQ: {S.p2(15n) == Q : Nat}, +hg: {gok(os, G, Q) == False{} : Bool}, +hw: {Wm.mwf(m, Lk.lapp(os, G), Q) == True{} : Bool}) -> {Wm.mwf(m, Mw.hz(Pk.lenn(os)), Q) == True{} : Bool}:
  match G:
    case Nil{}:
      +w = Equal.trans(Bool, Wm.mwf(m, os, Q), Wm.mwf(m, Lk.lapp(os, []), Q), True{}, Equal.cong(List<&2, U32>, Bool, x => Wm.mwf(m, x, Q), os, Lk.lapp(os, []), Equal.sym(List<&2, U32>, Lk.lapp(os, []), os, Lk.lapp.nil(os))), hw)
      Mw.mwf.G(m, os, Mw.hz(Pk.lenn(os)), Q, w, Equal.trans(Bool, Nat.is_lt(Pk.lenn(Mw.hz(Pk.lenn(os))), Pk.lenn(os)), Nat.is_lt(Pk.lenn(os), Pk.lenn(os)), False{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, Pk.lenn(os)), Pk.lenn(Mw.hz(Pk.lenn(os))), Pk.lenn(os), Mw.hz.len(Pk.lenn(os))), Mw.nlt.self(Pk.lenn(os))))
    case Con{+g, +q}:
      Mw.mwf.L(m, Lk.lapp(os, Con{g, q}), Mw.hz(Pk.lenn(os)), Q, eQ, hw, Equal.trans(Bool, Nat.is_lt(Pk.lenn(Mw.hz(Pk.lenn(os))), Q), Nat.is_lt(Pk.lenn(os), Q), False{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, Q), Pk.lenn(Mw.hz(Pk.lenn(os))), Pk.lenn(os), Mw.hz.len(Pk.lenn(os))), hg))

# Exported: a run whose member starts at the window's start (mfl = 0, a
# raw deflate stream or a lane) has the member's part of the invariant
def MW0(+m: Wm.Mp, +os: List<&2, U32>, G: List<&2, U32>, +Q: Nat, +eQ: {S.p2(15n) == Q : Nat}, +hg: {gok(os, G, Q) == False{} : Bool}, +hw: {Wm.mwf(m, Lk.lapp(os, G), Q) == True{} : Bool}) -> {Mw.mwm(m, os, 0, Q) == True{} : Bool}:
  Mw.MWZ(m, os, Q, MW0.w(m, os, G, Q, eQ, hg, hw))
