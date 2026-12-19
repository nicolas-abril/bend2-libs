# Soundness S5, the drive's frame (PROOF-PLAN xsd 26): the decoder's
# states are completeness's snapshots (wstep's Ws.wz over the input window
# win(z, I, N), the output window os in 2^18 words; the snapshot's model
# fields are not used), with the facts JW that every state the drive
# reaches has. RT (s5rest), indexed by the snapshot's reader and phase
# description (sdo), goes back over: DAF, the drive after a run (the
# stream's end: s5rest's DONE; the output window full: wdrv's DSF; the
# input short: wfill's DSI); RUNF, a run by its fuel; DRV, the drive by
# its fuel. A run's slices come in as a parameter (sl: one slice of each
# live phase); the drive's recursion is passed to DAF as a function.
import Base
import ./spec.bend as S
import ./hblock.bend as Hb
import ./topa.bend as Ta
import ./hb1.bend as Hb1
import ./wstep.bend as Ws
import ./wdrv.bend as Wdr
import ./wfill.bend as Wf
import ./wdv.bend as Wdv
import ./weof.bend as We
import ./wput.bend as Wp
import ./wrun.bend as Wr
import ./wout.bend as Wo
import ./wget.bend as Wg
import ./s5rest.bend as S5r
import ../wdrive.bend as Wd
import ../window.bend as W
import ../../u64/u64.bend as U64
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk

# States
# ------

# a snapshot's phase description
def sdo(+s: Ws.Sp) -> S5r.SD:
  match s:
    case Ws.SH{+r, +o, +fs, +ps, +last}:
      S5r.DH{last}
    case Ws.SU{+r, +l1, +l2, +ts, +fin, +o, +fs, +ps, +dl1, +Lt1, +nU1, +dl2, +Lt2, +nU2}:
      S5r.DU{dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, fin}
    case Ws.SS{+p, +P, +bs, +fin, +o, +fs, +ps, +left}:
      S5r.DS{left, fin}
    case Ws.SE{+r, +o, +ps}:
      S5r.DE{}

# the phase's own facts: a Huffman block's two tables valid, a stored
# block with bytes left
def sx(+s: Ws.Sp, +Q: Nat) -> Data:
  match s:
    case Ws.SH{+r, +o, +fs, +ps, +last}:
      {True{} == True{} : Bool}
    case Ws.SU{+r, +l1, +l2, +ts, +fin, +o, +fs, +ps, +dl1, +Lt1, +nU1, +dl2, +Lt2, +nU2}:
      Sigma<&2, &2, {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, _ => {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}>
    case Ws.SS{+p, +P, +bs, +fin, +o, +fs, +ps, +left}:
      {U32.is_eq(left, 0) == False{} : Bool}
    case Ws.SE{+r, +o, +ps}:
      {True{} == True{} : Bool}

# how the state stopped: the input short only before the input's end, with
# fewer than 1024 bytes past the reader (the fill's condition)
def kx(+kk: Ws.Sk, +eof: Bool, +N: Nat, +P: Nat) -> Bool:
  match kk:
    case Ws.KL{}:
      True{}
    case Ws.KF{}:
      True{}
    case Ws.KI{}:
      We.kin(eof, N, P)

# what the drive says: done
def dd(v: Wd.Dv) -> Bool:
  match v:
    case Wd.Dv{wins, done, at}:
      done

# RT at a snapshot over the window from input byte I, output length L
def RTS(+z: List<&2, U32>, +k: Nat, +zn: U64.U64, +Q: Nat, +I: Nat, +L: Nat, +s: Ws.Sp) -> Type:
  S5r.RT<z, k, zn, Q, Nat.add(I, Hb.rP(Ws.srd(s))), Hb.rC(Ws.srd(s)), Hb.rbuf(Ws.srd(s)), L, sdo(s)>

# Exported: the facts of a state Ws.wz(d, win(z, I, N), n, 18, os, pos, s,
# kk) of the drive at input byte inb (eof: the window reaches z's end), in
# input mode w (wdv's MF), the reader within the view zv pads by k bytes
type JW<-z: List<&2, U32>, -k: Nat, -d: Nat, -cin: U32, -lim: U32, -w: Bool, -Q: Nat, -I: Nat, -N: Nat, -n: U32, -inb: U64.U64, -eof: Bool, -os: List<&2, U32>, -pos: U32, -s: Ws.Sp, -kk: Ws.Sk> is Type:
  JW{+hn: {U32.to_nat(n) == N : Nat}, +hi: {U64.to_nat(inb) == I : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == eof : Bool},
    +hNB: {Nat.is_lt(Nat.add(16n, N), 1n+Lk.Bd(d)) == True{} : Bool}, +mf: Wdv.MF(w, eof, N, cin, d),
    +hr: {Hb.rinv(Ws.srd(s)) == True{} : Bool}, +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool},
    +hC8: {Nat.is_lt(Hb.rC(Ws.srd(s)), 1n+Ta.d8(Nat.add(I, Hb.rP(Ws.srd(s))))) == True{} : Bool}, +hPw: {Nat.is_lt(Wr.ew(k, eof, N), Hb.rP(Ws.srd(s))) == False{} : Bool},
    +hx: sx(s, Q), +hk: {kx(kk, eof, N, Hb.rP(Ws.srd(s))) == True{} : Bool}}

# Small facts
# -----------

# JW's slack (N + 16 <= Bd(d), as gzip-frame's input windows have it) from
# the drive's N + 17 <= Bd(d)
def W16(+N: Nat, +B: Nat, +h: {Nat.is_lt(Nat.add(17n, N), 1n+B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(16n, N), 1n+B) == True{} : Bool}:
  Nt.le.trans(Nat.add(16n, N), Nat.add(17n, N), B, Nt.add.le.l(16n, 17n, N, {==}), h)

# a drive that ended stays ended
def DEND(p: Nat, +acc: List<&2, Wd.Wv>, +done: Bool, +at: U64.U64, +z: List<&2, U32>, +zn: U64.U64, +cin: U32, +lim: U32) -> {Wd.drive(p, Wd.DEnd{acc, done, at}, z, zn, cin, lim) == Wd.Dv{List.reverse(&2, Wd.Wv, acc), done, at} : Wd.Dv}:
  match p:
    case 0n:
      {==}
    case 1n+(+q):
      {==}

# the drive from an ended state says done only if the end said so
def DNO(-A: Type, +p: Nat, +acc: List<&2, Wd.Wv>, +at: U64.U64, +z: List<&2, U32>, +zn: U64.U64, +cin: U32, +lim: U32, +h: {dd(Wd.drive(p, Wd.DEnd{acc, False{}, at}, z, zn, cin, lim)) == True{} : Bool}) -> A:
  Nt.clash.ft(A, Equal.trans(Bool, False{}, dd(Wd.drive(p, Wd.DEnd{acc, False{}, at}, z, zn, cin, lim)), True{}, Equal.cong(Wd.Dv, Bool, v => dd(v), Wd.Dv{List.reverse(&2, Wd.Wv, acc), False{}, at}, Wd.drive(p, Wd.DEnd{acc, False{}, at}, z, zn, cin, lim), Equal.sym(Wd.Dv, Wd.drive(p, Wd.DEnd{acc, False{}, at}, z, zn, cin, lim), Wd.Dv{List.reverse(&2, Wd.Wv, acc), False{}, at}, DEND(p, acc, False{}, at, z, zn, cin, lim))), h))

# done moved along an equation of drive states
def DDE(+p: Nat, -a: Wd.Ds, -b: Wd.Ds, +e: {a == b : Wd.Ds}, +z: List<&2, U32>, +zn: U64.U64, +cin: U32, +lim: U32, +h: {dd(Wd.drive(p, a, z, zn, cin, lim)) == True{} : Bool}) -> {dd(Wd.drive(p, b, z, zn, cin, lim)) == True{} : Bool}:
  Equal.trans(Bool, dd(Wd.drive(p, b, z, zn, cin, lim)), dd(Wd.drive(p, a, z, zn, cin, lim)), True{}, Equal.cong(Wd.Ds, Bool, x => dd(Wd.drive(p, x, z, zn, cin, lim)), b, a, Equal.sym(Wd.Ds, a, b, e)), h)

# the next drop request, taken apart
def askw(+ss: List<&2, U32>) -> U32:
  match ss:
    case []:
      4294967295
    case Con{+h, +t}:
      h

def asks(+ss: List<&2, U32>) -> List<&2, U32>:
  match ss:
    case []:
      []
    case Con{+h, +t}:
      t

def ASKE(+ss: List<&2, U32>) -> {Wd.ask(ss) == (askw(ss), asks(ss)) : U32 & List<&2, U32>}:
  match ss:
    case []:
      {==}
    case Con{+h, +t}:
      {==}

# the reader at most at the view's end: I + P <= |z| + k
def PZK(eof: Bool, +z: List<&2, U32>, +k: Nat, +I: Nat, +N: Nat, +P: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == eof : Bool}, +hPw: {Nat.is_lt(Wr.ew(k, eof, N), P) == False{} : Bool})
    -> {Nat.is_lt(Nat.add(I, P), 1n+Nat.add(Pk.lenn(z), k)) == True{} : Bool}:
  match eof:
    case True{}:
      +e = Pk.eq.true(Nat.add(I, N), Pk.lenn(z), hE)
      +h1 = Nt.le.rwb(Nat.add(I, P), Nat.add(I, Nat.add(N, k)), Nat.add(Nat.add(I, N), k), Equal.sym(Nat, Nat.add(Nat.add(I, N), k), Nat.add(I, Nat.add(N, k)), Arr.C4.Nat.add_assoc(I, N, k)), Nt.add.le.r(I, P, Nat.add(N, k), Nt.nlt.le(P, Nat.add(N, k), hPw)))
      Nt.le.rwb(Nat.add(I, P), Nat.add(Nat.add(I, N), k), Nat.add(Pk.lenn(z), k), Equal.cong(Nat, Nat, x => Nat.add(x, k), Nat.add(I, N), Pk.lenn(z), e), h1)
    case False{}:
      +h1 = Nt.add.le.r(I, P, N, Nt.nlt.le(P, N, hPw))
      Nt.le.trans(Nat.add(I, P), Nat.add(I, N), Nat.add(Pk.lenn(z), k), h1, Nt.le.trans(Nat.add(I, N), Pk.lenn(z), Nat.add(Pk.lenn(z), k), Nt.nlt.le(Nat.add(I, N), Pk.lenn(z), hzI), Nt.le.addr(Pk.lenn(z), k)))

# RT moved along the snapshot's reader, its absolute byte and its
# description
def TRR(+z: List<&2, U32>, +k: Nat, +zn: U64.U64, +Q: Nat, +I: Nat, +L: Nat, +sd: S5r.SD, +X: Hb.RS, +Y: Hb.RS, +e: {X == Y : Hb.RS}, t: S5r.RT<z, k, zn, Q, Nat.add(I, Hb.rP(X)), Hb.rC(X), Hb.rbuf(X), L, sd>) -> S5r.RT<z, k, zn, Q, Nat.add(I, Hb.rP(Y)), Hb.rC(Y), Hb.rbuf(Y), L, sd>:
  %e : S5r.RT<z, k, zn, Q, Nat.add(I, Hb.rP(_)), Hb.rC(_), Hb.rbuf(_), L, sd>
  t

def TRP(+z: List<&2, U32>, +k: Nat, +zn: U64.U64, +Q: Nat, +Pa: Nat, +Pb: Nat, +e: {Pa == Pb : Nat}, +C: Nat, +buf: U32, +L: Nat, +sd: S5r.SD, t: S5r.RT<z, k, zn, Q, Pa, C, buf, L, sd>) -> S5r.RT<z, k, zn, Q, Pb, C, buf, L, sd>:
  %e : S5r.RT<z, k, zn, Q, _, C, buf, L, sd>
  t

def TRD(+z: List<&2, U32>, +k: Nat, +zn: U64.U64, +Q: Nat, +Pa: Nat, +C: Nat, +buf: U32, +L: Nat, +sa: S5r.SD, +sb: S5r.SD, +e: {sa == sb : S5r.SD}, t: S5r.RT<z, k, zn, Q, Pa, C, buf, L, sa>) -> S5r.RT<z, k, zn, Q, Pa, C, buf, L, sb>:
  %e : S5r.RT<z, k, zn, Q, Pa, C, buf, L, _>
  t

# a fill's snapshot keeps the description and the phase's facts
def SDOS(+s: Ws.Sp, +sw: U32, +Sx: Nat) -> {sdo(Wf.ssh(s, sw, Sx)) == sdo(s) : S5r.SD}:
  match s:
    case Ws.SH{+r, +o, +fs, +ps, +last}:
      {==}
    case Ws.SU{+r, +l1, +l2, +ts, +fin, +o, +fs, +ps, +dl1, +Lt1, +nU1, +dl2, +Lt2, +nU2}:
      {==}
    case Ws.SS{+p, +P, +bs, +fin, +o, +fs, +ps, +left}:
      {==}
    case Ws.SE{+r, +o, +ps}:
      {==}

def SXS(+s: Ws.Sp, +sw: U32, +Sx: Nat, +Q: Nat, +h: sx(s, Q)) -> sx(Wf.ssh(s, sw, Sx), Q):
  match s:
    case Ws.SH{+r, +o, +fs, +ps, +last}:
      h
    case Ws.SU{+r, +l1, +l2, +ts, +fin, +o, +fs, +ps, +dl1, +Lt1, +nU1, +dl2, +Lt2, +nU2}:
      h
    case Ws.SS{+p, +P, +bs, +fin, +o, +fs, +ps, +left}:
      h
    case Ws.SE{+r, +o, +ps}:
      h

# the view's end is the window's end or past it
def EWGE(eof: Bool, +k: Nat, +N: Nat, +X: Nat, +h: {Nat.is_lt(N, X) == False{} : Bool}) -> {Nat.is_lt(Wr.ew(k, eof, N), X) == False{} : Bool}:
  match eof:
    case True{}:
      Wr.ge.addr(N, X, k, h)
    case False{}:
      h

# After a run
# -----------

# the stream ended (a snapshot past the final block): dw_end said done, so
# s5rest's DONE; any other live phase ends the drive not done
def DAFL(+p: Nat, +z: List<&2, U32>, +k: Nat, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +hzk: {Nat.is_lt(Nat.add(Pk.lenn(z), k), U64.up(64n, 1n)) == True{} : Bool}, +Q: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +cin: U32, +lim: U32, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +w: Bool, +I: Nat, +N: Nat, +n: U32, +inb: U64.U64, +eof: Bool, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Wd.Wv>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +L: Nat, j: JW<z, k, d, cin, lim, w, Q, I, N, n, inb, eof, os, pos, s, Ws.KL{}>, +hL: {Nat.is_lt(Pk.lenn(os), 1n+L) == True{} : Bool}, +hv: {dd(Wd.drive(p, Wd.dw_after(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool}) -> RTS(z, k, zn, Q, I, L, s):
  match s:
    case Ws.SH{+r, +o, +fs, +ps, +last}:
      DNO(RTS(z, k, zn, Q, I, L, Ws.SH{r, o, fs, ps, last}), p, acc, U64.zero(), z, zn, cin, lim, hv)
    case Ws.SU{+r, +l1, +l2, +ts, +fin, +o, +fs, +ps, +dl1, +Lt1, +nU1, +dl2, +Lt2, +nU2}:
      DNO(RTS(z, k, zn, Q, I, L, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}), p, acc, U64.zero(), z, zn, cin, lim, hv)
    case Ws.SS{+p0, +P0, +bs, +fin, +o, +fs, +ps, +left}:
      DNO(RTS(z, k, zn, Q, I, L, Ws.SS{p0, P0, bs, fin, o, fs, ps, left}), p, acc, U64.zero(), z, zn, cin, lim, hv)
    case Ws.SE{+r, +o, +ps}:
      match j:
        case JW{+hn, +hi, +hzI, +hE, +hNB, +mf, +hr, +hat, +hO, +hC8, +hPw, +hx, +hk}:
          +P = Hb.rP(r)
          +hl3 = Nt.lelt(Nat.add(Pk.lenn(os), 3n), Nat.add(U32.to_nat(lim), 3n), Lk.Bd(e), Nt.add.le.l(Pk.lenn(os), U32.to_nat(lim), 3n, hO), Nt.lt.add3(U32.to_nat(lim), Lk.Bd(e), hlim))
          +hl = Nt.lelt(Pk.lenn(os), Nat.add(Pk.lenn(os), 3n), Lk.Bd(e), Nt.le.addr(Pk.lenn(os), 3n), hl3)
          +at = Wd.end_at(U32.is_lt(Hb.rpos(r), (Hb.rcnt(r) >> 3n : U32)), inb, Hb.rpos(r), (Hb.rcnt(r) >> 3n : U32))
          +A1 : List<&2, Wd.Wv> = Con{Wd.Wv{base, Lk.rev_onto(Wg.MM(os), [])}, acc}
          +eq = Wdr.DSE(d, Wp.win(z, I, N), n, e, he, h2e, os, pos, r, o, ps, inb, eof, z, zn, cin, ss, base, acc, hat, hl)
          +h1 = DDE(p, Wd.dw_after(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, Ws.SE{r, o, ps}, Ws.KL{}), inb, eof, z, zn, cin, ss, base, acc), Wd.DEnd{A1, U64.le(at, zn), at}, eq, z, zn, cin, lim, hv)
          +hdone = Equal.trans(Bool, U64.le(at, zn), dd(Wd.drive(p, Wd.DEnd{A1, U64.le(at, zn), at}, z, zn, cin, lim)), True{}, Equal.cong(Wd.Dv, Bool, v => dd(v), Wd.Dv{List.reverse(&2, Wd.Wv, A1), U64.le(at, zn), at}, Wd.drive(p, Wd.DEnd{A1, U64.le(at, zn), at}, z, zn, cin, lim), Equal.sym(Wd.Dv, Wd.drive(p, Wd.DEnd{A1, U64.le(at, zn), at}, z, zn, cin, lim), Wd.Dv{List.reverse(&2, Wd.Wv, A1), U64.le(at, zn), at}, DEND(p, A1, U64.le(at, zn), at, z, zn, cin, lim))), h1)
          +hz = PZK(eof, z, k, I, N, P, hzI, hE, hPw)
          +hwr = Nt.lelt(Nat.add(I, P), Nat.add(Pk.lenn(z), k), U64.up(64n, 1n), hz, hzk)
          +hPE = Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), Nat.add(I, P)), Nat.is_lt(Nat.add(Pk.lenn(z), k), Nat.add(I, P)), False{}, Equal.cong(Nat, Bool, x => Nat.is_lt(Nat.add(x, k), Nat.add(I, P)), Pk.lenn(Lk.rev_onto(z, [])), Pk.lenn(z), Lk.ro.len0(z)), Nt.le.nlt(Nat.add(I, P), Nat.add(Pk.lenn(z), k), hz))
          S5r.DONE(z, k, zn, Q, L, inb, I, hi, r, hr, hwr, hdone, hPE, hC8)

# the output window full: wdrv's DSF shows it and drops drop_for of its
# bytes; the drive goes on from the slid state (any output length L will
# do: the window is shorter)
def DAFF(+p: Nat, +z: List<&2, U32>, +k: Nat, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +hzk: {Nat.is_lt(Nat.add(Pk.lenn(z), k), U64.up(64n, 1n)) == True{} : Bool}, +Q: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +cin: U32, +lim: U32, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +w: Bool, +I: Nat, +N: Nat, +n: U32, +inb: U64.U64, +eof: Bool, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Wd.Wv>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +L: Nat, j: JW<z, k, d, cin, lim, w, Q, I, N, n, inb, eof, os, pos, s, Ws.KF{}>, +hL: {Nat.is_lt(Pk.lenn(os), 1n+L) == True{} : Bool}, +hv: {dd(Wd.drive(p, Wd.dw_after(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KF{}), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool}, rec: @I2: Nat -> @N2: Nat -> @n2: U32 -> @inb2: U64.U64 -> @eof2: Bool -> @ss2: List<&2, U32> -> @base2: U64.U64 -> @acc2: List<&2, Wd.Wv> -> @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @L2: Nat -> JW<z, k, d, cin, lim, w, Q, I2, N2, n2, inb2, eof2, os2, pos2, s2, Ws.KL{}> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {dd(Wd.drive(p, Wd.DQ{Ws.wz(d, Wp.win(z, I2, N2), n2, e, os2, pos2, s2, Ws.KL{}), inb2, eof2, ss2, base2, acc2}, z, zn, cin, lim)) == True{} : Bool} -> RTS(z, k, zn, Q, I2, L2, s2)) -> RTS(z, k, zn, Q, I, L, s):
  match j:
    case JW{+hn, +hi, +hzI, +hE, +hNB, +mf, +hr, +hat, +hO, +hC8, +hPw, +hx, +hk}:
      +want = askw(ss)
      +ss2 = asks(ss)
      +hl3 = Nt.lelt(Nat.add(Pk.lenn(os), 3n), Nat.add(U32.to_nat(lim), 3n), Lk.Bd(e), Nt.add.le.l(Pk.lenn(os), U32.to_nat(lim), 3n, hO), Nt.lt.add3(U32.to_nat(lim), Lk.Bd(e), hlim))
      +Dw = Wd.drop_for(pos, want)
      +M = Nat.sub(Pk.lenn(os), U32.to_nat(Dw))
      +os2 = Wo.tk(M, os)
      +A1 : List<&2, Wd.Wv> = Con{Wd.Wv{base, Lk.rev_onto(Wg.MM(os), [])}, acc}
      +eq = Wdr.DSF(d, Wp.win(z, I, N), n, e, he, h2e, os, pos, s, inb, eof, z, zn, cin, ss, want, ss2, ASKE(ss), base, acc, hat, hl3)
      +hDle = Nt.le.rwb(U32.to_nat(Dw), U32.to_nat(pos), Pk.lenn(os), hat, Wdr.DLE(pos, want))
      +hDP = Nt.le.nlt(U32.to_nat(Dw), Pk.lenn(os), hDle)
      +hMle = Hb1.sub.le(Pk.lenn(os), U32.to_nat(Dw))
      +hkl = Wo.tk.len(M, os, Nt.le.nlt(M, Pk.lenn(os), hMle))
      +hp2 = Equal.trans(Nat, U32.to_nat((pos - Dw : U32)), M, Pk.lenn(os2), Wf.USUB(pos, Dw, Pk.lenn(os), U32.to_nat(Dw), hat, {==}, hDP), Equal.sym(Nat, Pk.lenn(os2), M, hkl))
      +hO2 = Nt.le.rw(Pk.lenn(os2), M, U32.to_nat(lim), hkl, Nt.le.trans(M, Pk.lenn(os), U32.to_nat(lim), hMle, hO))
      +hL2 = Nt.le.rw(Pk.lenn(os2), M, L, hkl, Nt.le.trans(M, Pk.lenn(os), L, hMle, hL))
      +hv2 = DDE(p, Wd.dw_after(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KF{}), inb, eof, z, zn, cin, ss, base, acc), Wd.DQ{Ws.wz(d, Wp.win(z, I, N), n, e, os2, (pos - Dw : U32), s, Ws.KL{}), inb, eof, ss2, U64.add_u32(base, Dw), A1}, eq, z, zn, cin, lim, hv)
      rec(I, N, n, inb, eof, ss2, U64.add_u32(base, Dw), A1, os2, (pos - Dw : U32), s, L, JW{hn, hi, hzI, hE, hNB, mf, hr, hp2, hO2, hC8, hPw, hx, {==}}, hL2, hv2)

# the input short (in input windows, before the input's end): wfill's DSI
# slides the window to the reader's word and fills it; the reader reads
# the same input byte
def DAFI.k(+p: Nat, +z: List<&2, U32>, +k: Nat, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +hzk: {Nat.is_lt(Nat.add(Pk.lenn(z), k), U64.up(64n, 1n)) == True{} : Bool}, +Q: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +cin: U32, +lim: U32, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +I: Nat, +N: Nat, +n: U32, +inb: U64.U64, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Wd.Wv>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +L: Nat, +Cn: Nat, +hc: {U32.to_nat(cin) == Cn : Nat}, +hCk: {Nat.is_lt(1045n, 1n+Cn) == True{} : Bool}, +hCB: {Nat.is_lt(Cn, 1n+Lk.Bd(d)) == True{} : Bool}, +hC: {Nat.is_lt(Nat.add(17n, N), 1n+Cn) == True{} : Bool},
    +hn: {U32.to_nat(n) == N : Nat}, +hi: {U64.to_nat(inb) == I : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == False{} : Bool},
    +hr: {Hb.rinv(Ws.srd(s)) == True{} : Bool}, +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool},
    +hC8: {Nat.is_lt(Hb.rC(Ws.srd(s)), 1n+Ta.d8(Nat.add(I, Hb.rP(Ws.srd(s))))) == True{} : Bool}, +hP: {Nat.is_lt(N, Hb.rP(Ws.srd(s))) == False{} : Bool}, +hx: sx(s, Q), +hK: {Nat.is_lt(Nat.sub(N, Hb.rP(Ws.srd(s))), 1024n) == True{} : Bool},
    +hL: {Nat.is_lt(Pk.lenn(os), 1n+L) == True{} : Bool}, +hv: {dd(Wd.drive(p, Wd.dw_after(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KI{}), inb, False{}, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool}, rec: @I2: Nat -> @N2: Nat -> @n2: U32 -> @inb2: U64.U64 -> @eof2: Bool -> @ss2: List<&2, U32> -> @base2: U64.U64 -> @acc2: List<&2, Wd.Wv> -> @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @L2: Nat -> JW<z, k, d, cin, lim, True{}, Q, I2, N2, n2, inb2, eof2, os2, pos2, s2, Ws.KL{}> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {dd(Wd.drive(p, Wd.DQ{Ws.wz(d, Wp.win(z, I2, N2), n2, e, os2, pos2, s2, Ws.KL{}), inb2, eof2, ss2, base2, acc2}, z, zn, cin, lim)) == True{} : Bool} -> RTS(z, k, zn, Q, I2, L2, s2)) -> RTS(z, k, zn, Q, I, L, s):
  +b = Hb.rpos(Ws.srd(s))
  +P = Hb.rP(Ws.srd(s))
  +hbP = Hb.ri.P(Ws.srd(s), hr)
  +hz = Nt.lelt(Pk.lenn(z), Nat.add(Pk.lenn(z), k), U64.up(64n, 1n), Nt.le.addr(Pk.lenn(z), k), hzk)
  +eq = Wf.DSI(z, I, N, hzI, hE, zn, hzn, U64.up(64n, 1n), {==}, hz, inb, hi, n, hn, cin, Cn, hc, hC, hCk, b, P, hbP, hP, hK, d, hd, h2, hCB, e, os, pos, s, {==}, ss, base, acc)
  +hC2 = Wf.F.C2(z, I, N, hzI, hE, zn, hzn, U64.up(64n, 1n), {==}, hz, inb, hi, n, hn, cin, Cn, hc, hC, hCk, b, P, hbP, hP, hK)
  +eS = Wf.SRD(s, Wf.fsw(b), Wf.bS(b))
  +r2 = Wf.rsh(Ws.srd(s), Wf.fsw(b), Wf.bS(b))
  +hr2 = Equal.trans(Bool, Hb.rinv(Ws.srd(Wf.ssh(s, Wf.fsw(b), Wf.bS(b)))), Hb.rinv(r2), True{}, Equal.cong(Hb.RS, Bool, x => Hb.rinv(x), Ws.srd(Wf.ssh(s, Wf.fsw(b), Wf.bS(b))), r2, eS), Wf.RINV(Ws.srd(s), Wf.fsw(b), Wf.bS(b), hr, Wf.F.rp(b, P, hbP)))
  +eV = Wf.F.eV(I, b, P, hbP)
  +hC82 = Equal.trans(Bool, Nat.is_lt(Hb.rC(Ws.srd(Wf.ssh(s, Wf.fsw(b), Wf.bS(b)))), 1n+Ta.d8(Nat.add(Nat.add(I, Wf.bS(b)), Hb.rP(Ws.srd(Wf.ssh(s, Wf.fsw(b), Wf.bS(b))))))), Nat.is_lt(Hb.rC(r2), 1n+Ta.d8(Nat.add(Nat.add(I, Wf.bS(b)), Hb.rP(r2)))), True{},
    Equal.cong(Hb.RS, Bool, x => Nat.is_lt(Hb.rC(x), 1n+Ta.d8(Nat.add(Nat.add(I, Wf.bS(b)), Hb.rP(x)))), Ws.srd(Wf.ssh(s, Wf.fsw(b), Wf.bS(b))), r2, eS),
    Equal.trans(Bool, Nat.is_lt(Hb.rC(Ws.srd(s)), 1n+Ta.d8(Nat.add(Nat.add(I, Wf.bS(b)), Nat.sub(P, Wf.bS(b))))), Nat.is_lt(Hb.rC(Ws.srd(s)), 1n+Ta.d8(Nat.add(I, P))), True{}, Equal.cong(Nat, Bool, y => Nat.is_lt(Hb.rC(Ws.srd(s)), 1n+Ta.d8(y)), Nat.add(Nat.add(I, Wf.bS(b)), Nat.sub(P, Wf.bS(b))), Nat.add(I, P), eV), hC8))
  +hPw2 = Equal.trans(Bool, Nat.is_lt(Wr.ew(k, U64.eq(U64.add_u32(Wf.goff(inb, n, b), Wf.fk(zn, inb, n, b, cin)), zn), Nat.add(Nat.sub(N, Wf.bS(b)), Wf.bK(zn, inb, n, b, cin))), Hb.rP(Ws.srd(Wf.ssh(s, Wf.fsw(b), Wf.bS(b))))), Nat.is_lt(Wr.ew(k, U64.eq(U64.add_u32(Wf.goff(inb, n, b), Wf.fk(zn, inb, n, b, cin)), zn), Nat.add(Nat.sub(N, Wf.bS(b)), Wf.bK(zn, inb, n, b, cin))), Hb.rP(r2)), False{},
    Equal.cong(Hb.RS, Bool, x => Nat.is_lt(Wr.ew(k, U64.eq(U64.add_u32(Wf.goff(inb, n, b), Wf.fk(zn, inb, n, b, cin)), zn), Nat.add(Nat.sub(N, Wf.bS(b)), Wf.bK(zn, inb, n, b, cin))), Hb.rP(x)), Ws.srd(Wf.ssh(s, Wf.fsw(b), Wf.bS(b))), r2, eS), EWGE(U64.eq(U64.add_u32(Wf.goff(inb, n, b), Wf.fk(zn, inb, n, b, cin)), zn), k, Nat.add(Nat.sub(N, Wf.bS(b)), Wf.bK(zn, inb, n, b, cin)), Nat.sub(P, Wf.bS(b)), Wf.F.P2(z, I, N, hzI, hE, zn, hzn, U64.up(64n, 1n), {==}, hz, inb, hi, n, hn, cin, Cn, hc, hC, hCk, b, P, hbP, hP, hK)))
  j2 : JW<z, k, d, cin, lim, True{}, Q, Nat.add(I, Wf.bS(b)), Nat.add(Nat.sub(N, Wf.bS(b)), Wf.bK(zn, inb, n, b, cin)), (Wf.fn1(n, b) + Wf.fk(zn, inb, n, b, cin) : U32), Wf.gi1(inb, b), U64.eq(U64.add_u32(Wf.goff(inb, n, b), Wf.fk(zn, inb, n, b, cin)), zn), os, pos, Wf.ssh(s, Wf.fsw(b), Wf.bS(b)), Ws.KL{}> = JW{Wf.F.n2(z, I, N, hzI, hE, zn, hzn, U64.up(64n, 1n), {==}, hz, inb, hi, n, hn, cin, Cn, hc, hC, hCk, b, P, hbP, hP, hK), Wf.F.gi1(z, I, N, hzI, hE, zn, hzn, U64.up(64n, 1n), {==}, hz, inb, hi, n, hn, cin, Cn, hc, hC, hCk, b, P, hbP, hP, hK), Wf.F.zI2(z, I, N, hzI, hE, zn, hzn, U64.up(64n, 1n), {==}, hz, inb, hi, n, hn, cin, Cn, hc, hC, hCk, b, P, hbP, hP, hK), Equal.sym(Bool, U64.eq(U64.add_u32(Wf.goff(inb, n, b), Wf.fk(zn, inb, n, b, cin)), zn), Nat.is_eq(Nat.add(Nat.add(I, Wf.bS(b)), Nat.add(Nat.sub(N, Wf.bS(b)), Wf.bK(zn, inb, n, b, cin))), Pk.lenn(z)), Wf.F.eof(z, I, N, hzI, hE, zn, hzn, U64.up(64n, 1n), {==}, hz, inb, hi, n, hn, cin, Cn, hc, hC, hCk, b, P, hbP, hP, hK)), W16(Nat.add(Nat.sub(N, Wf.bS(b)), Wf.bK(zn, inb, n, b, cin)), Lk.Bd(d), Nt.le.trans(Nat.add(17n, Nat.add(Nat.sub(N, Wf.bS(b)), Wf.bK(zn, inb, n, b, cin))), Cn, Lk.Bd(d), hC2, hCB)), (Cn, (hc, (hCk, (hCB, hC2)))), hr2, hat, hO, hC82, hPw2, SXS(s, Wf.fsw(b), Wf.bS(b), Q, hx), {==}}
  +hv2 = DDE(p, Wd.dw_after(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KI{}), inb, False{}, z, zn, cin, ss, base, acc), Wd.DQ{Ws.wz(d, Wp.win(z, Nat.add(I, Wf.bS(b)), Nat.add(Nat.sub(N, Wf.bS(b)), Wf.bK(zn, inb, n, b, cin))), (Wf.fn1(n, b) + Wf.fk(zn, inb, n, b, cin) : U32), e, os, pos, Wf.ssh(s, Wf.fsw(b), Wf.bS(b)), Ws.KL{}), Wf.gi1(inb, b), U64.eq(U64.add_u32(Wf.goff(inb, n, b), Wf.fk(zn, inb, n, b, cin)), zn), ss, base, acc}, eq, z, zn, cin, lim, hv)
  t = rec(Nat.add(I, Wf.bS(b)), Nat.add(Nat.sub(N, Wf.bS(b)), Wf.bK(zn, inb, n, b, cin)), (Wf.fn1(n, b) + Wf.fk(zn, inb, n, b, cin) : U32), Wf.gi1(inb, b), U64.eq(U64.add_u32(Wf.goff(inb, n, b), Wf.fk(zn, inb, n, b, cin)), zn), ss, base, acc, os, pos, Wf.ssh(s, Wf.fsw(b), Wf.bS(b)), L, j2, hL, hv2)
  t1 = TRR(z, k, zn, Q, Nat.add(I, Wf.bS(b)), L, sdo(Wf.ssh(s, Wf.fsw(b), Wf.bS(b))), Ws.srd(Wf.ssh(s, Wf.fsw(b), Wf.bS(b))), r2, eS, t)
  t2 = TRD(z, k, zn, Q, Nat.add(Nat.add(I, Wf.bS(b)), Hb.rP(r2)), Hb.rC(Ws.srd(s)), Hb.rbuf(Ws.srd(s)), L, sdo(Wf.ssh(s, Wf.fsw(b), Wf.bS(b))), sdo(s), SDOS(s, Wf.fsw(b), Wf.bS(b)), t1)
  TRP(z, k, zn, Q, Nat.add(Nat.add(I, Wf.bS(b)), Hb.rP(r2)), Nat.add(I, P), eV, Hb.rC(Ws.srd(s)), Hb.rbuf(Ws.srd(s)), L, sdo(s), t2)

# the input mode: in windows (MF's facts), or all of it (then eof)
def DAFI.w(+p: Nat, +z: List<&2, U32>, +k: Nat, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +hzk: {Nat.is_lt(Nat.add(Pk.lenn(z), k), U64.up(64n, 1n)) == True{} : Bool}, +Q: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +cin: U32, +lim: U32, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, w: Bool, +I: Nat, +N: Nat, +n: U32, +inb: U64.U64, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Wd.Wv>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +L: Nat, +mf: Wdv.MF(w, False{}, N, cin, d),
    +hn: {U32.to_nat(n) == N : Nat}, +hi: {U64.to_nat(inb) == I : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == False{} : Bool},
    +hr: {Hb.rinv(Ws.srd(s)) == True{} : Bool}, +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool},
    +hC8: {Nat.is_lt(Hb.rC(Ws.srd(s)), 1n+Ta.d8(Nat.add(I, Hb.rP(Ws.srd(s))))) == True{} : Bool}, +hP: {Nat.is_lt(N, Hb.rP(Ws.srd(s))) == False{} : Bool}, +hx: sx(s, Q), +hK: {Nat.is_lt(Nat.sub(N, Hb.rP(Ws.srd(s))), 1024n) == True{} : Bool},
    +hL: {Nat.is_lt(Pk.lenn(os), 1n+L) == True{} : Bool}, +hv: {dd(Wd.drive(p, Wd.dw_after(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KI{}), inb, False{}, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool}, rec: @I2: Nat -> @N2: Nat -> @n2: U32 -> @inb2: U64.U64 -> @eof2: Bool -> @ss2: List<&2, U32> -> @base2: U64.U64 -> @acc2: List<&2, Wd.Wv> -> @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @L2: Nat -> JW<z, k, d, cin, lim, w, Q, I2, N2, n2, inb2, eof2, os2, pos2, s2, Ws.KL{}> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {dd(Wd.drive(p, Wd.DQ{Ws.wz(d, Wp.win(z, I2, N2), n2, e, os2, pos2, s2, Ws.KL{}), inb2, eof2, ss2, base2, acc2}, z, zn, cin, lim)) == True{} : Bool} -> RTS(z, k, zn, Q, I2, L2, s2)) -> RTS(z, k, zn, Q, I, L, s):
  match w:
    case True{}:
      match mf:
        case (+Cn, +m1):
          match m1:
            case (+hc, +m2):
              match m2:
                case (+hCk, +m3):
                  match m3:
                    case (+hCB, +hC):
                      DAFI.k(p, z, k, zn, hzn, hzk, Q, d, hd, h2, e, he, h2e, cin, lim, hlim, I, N, n, inb, ss, base, acc, os, pos, s, L, Cn, hc, hCk, hCB, hC, hn, hi, hzI, hE, hr, hat, hO, hC8, hP, hx, hK, hL, hv, rec)
    case False{}:
      Nt.clash.ft(RTS(z, k, zn, Q, I, L, s), mf)

# the input short: at the input's end the drive ends not done, before it
# DAFI.w
def DAFI(+p: Nat, +z: List<&2, U32>, +k: Nat, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +hzk: {Nat.is_lt(Nat.add(Pk.lenn(z), k), U64.up(64n, 1n)) == True{} : Bool}, +Q: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +cin: U32, +lim: U32, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +w: Bool, +I: Nat, +N: Nat, +n: U32, +inb: U64.U64, +eof: Bool, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Wd.Wv>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +L: Nat, j: JW<z, k, d, cin, lim, w, Q, I, N, n, inb, eof, os, pos, s, Ws.KI{}>, +hL: {Nat.is_lt(Pk.lenn(os), 1n+L) == True{} : Bool}, +hv: {dd(Wd.drive(p, Wd.dw_after(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KI{}), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool}, rec: @I2: Nat -> @N2: Nat -> @n2: U32 -> @inb2: U64.U64 -> @eof2: Bool -> @ss2: List<&2, U32> -> @base2: U64.U64 -> @acc2: List<&2, Wd.Wv> -> @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @L2: Nat -> JW<z, k, d, cin, lim, w, Q, I2, N2, n2, inb2, eof2, os2, pos2, s2, Ws.KL{}> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {dd(Wd.drive(p, Wd.DQ{Ws.wz(d, Wp.win(z, I2, N2), n2, e, os2, pos2, s2, Ws.KL{}), inb2, eof2, ss2, base2, acc2}, z, zn, cin, lim)) == True{} : Bool} -> RTS(z, k, zn, Q, I2, L2, s2)) -> RTS(z, k, zn, Q, I, L, s):
  match eof:
    case True{}:
      DNO(RTS(z, k, zn, Q, I, L, s), p, acc, U64.zero(), z, zn, cin, lim, hv)
    case False{}:
      match j:
        case JW{+hn, +hi, +hzI, +hE, +hNB, +mf, +hr, +hat, +hO, +hC8, +hPw, +hx, +hk}:
          DAFI.w(p, z, k, zn, hzn, hzk, Q, d, hd, h2, e, he, h2e, cin, lim, hlim, w, I, N, n, inb, ss, base, acc, os, pos, s, L, mf, hn, hi, hzI, hE, hr, hat, hO, hC8, hPw, hx, hk, hL, hv, rec)

# Exported: the drive after a run, from any state with JW (rec: the drive
# from a live state, at the same fuel)
def DAF(+p: Nat, +z: List<&2, U32>, +k: Nat, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +hzk: {Nat.is_lt(Nat.add(Pk.lenn(z), k), U64.up(64n, 1n)) == True{} : Bool}, +Q: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +cin: U32, +lim: U32, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +w: Bool, +I: Nat, +N: Nat, +n: U32, +inb: U64.U64, +eof: Bool, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Wd.Wv>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +kk: Ws.Sk, +L: Nat, j: JW<z, k, d, cin, lim, w, Q, I, N, n, inb, eof, os, pos, s, kk>, +hL: {Nat.is_lt(Pk.lenn(os), 1n+L) == True{} : Bool}, +hv: {dd(Wd.drive(p, Wd.dw_after(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, kk), inb, eof, z, zn, cin, ss, base, acc), z, zn, cin, lim)) == True{} : Bool}, rec: @I2: Nat -> @N2: Nat -> @n2: U32 -> @inb2: U64.U64 -> @eof2: Bool -> @ss2: List<&2, U32> -> @base2: U64.U64 -> @acc2: List<&2, Wd.Wv> -> @os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @L2: Nat -> JW<z, k, d, cin, lim, w, Q, I2, N2, n2, inb2, eof2, os2, pos2, s2, Ws.KL{}> -> {Nat.is_lt(Pk.lenn(os2), 1n+L2) == True{} : Bool} -> {dd(Wd.drive(p, Wd.DQ{Ws.wz(d, Wp.win(z, I2, N2), n2, e, os2, pos2, s2, Ws.KL{}), inb2, eof2, ss2, base2, acc2}, z, zn, cin, lim)) == True{} : Bool} -> RTS(z, k, zn, Q, I2, L2, s2)) -> RTS(z, k, zn, Q, I, L, s):
  match kk:
    case Ws.KL{}:
      DAFL(p, z, k, zn, hzn, hzk, Q, d, hd, h2, e, he, h2e, cin, lim, hlim, w, I, N, n, inb, eof, ss, base, acc, os, pos, s, L, j, hL, hv)
    case Ws.KF{}:
      DAFF(p, z, k, zn, hzn, hzk, Q, d, hd, h2, e, he, h2e, cin, lim, hlim, w, I, N, n, inb, eof, ss, base, acc, os, pos, s, L, j, hL, hv, rec)
    case Ws.KI{}:
      DAFI(p, z, k, zn, hzn, hzk, Q, d, hd, h2, e, he, h2e, cin, lim, hlim, w, I, N, n, inb, eof, ss, base, acc, os, pos, s, L, j, hL, hv, rec)
