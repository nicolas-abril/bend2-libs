#!/usr/bin/env python3
# Generates s5j.bend (S5's drive frame: JW, DAF, RUNF, DRV). The drive's
# long parameter lists are spelled once here.
HEAD = r"""# Soundness S5, the drive's frame (PROOF-PLAN xsd 26): the decoder's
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
    +hNB: {Nat.is_lt(Nat.add(17n, N), 1n+Lk.Bd(d)) == True{} : Bool}, +mf: Wdv.MF(w, eof, N, cin, d),
    +hr: {Hb.rinv(Ws.srd(s)) == True{} : Bool}, +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool},
    +hC8: {Nat.is_lt(Hb.rC(Ws.srd(s)), 1n+Ta.d8(Nat.add(I, Hb.rP(Ws.srd(s))))) == True{} : Bool}, +hPw: {Nat.is_lt(Wr.ew(k, eof, N), Hb.rP(Ws.srd(s))) == False{} : Bool},
    +hx: sx(s, Q), +hk: {kx(kk, eof, N, Hb.rP(Ws.srd(s))) == True{} : Bool}}

# Small facts
# -----------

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
"""

GP = ("+z: List<&2, U32>, +k: Nat, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, "
  "+hzk: {Nat.is_lt(Nat.add(Pk.lenn(z), k), U64.up(64n, 1n)) == True{} : Bool}, +Q: Nat, "
  "+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, "
  "+e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, "
  "+cin: U32, +lim: U32, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +w: Bool")
GA = "z, k, zn, hzn, hzk, Q, d, hd, h2, e, he, h2e, cin, lim, hlim, w"
WP = "+I: Nat, +N: Nat, +n: U32, +inb: U64.U64, +eof: Bool, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Wd.Wv>"
WA = "I, N, n, inb, eof, ss, base, acc"
JF = "+hn, +hi, +hzI, +hE, +hNB, +mf, +hr, +hat, +hO, +hC8, +hPw, +hx, +hk"

def JT(I, N, n, inb, eof, os, pos, s, kk, w="w"):
  return "JW<z, k, d, cin, lim, " + w + ", Q, " + ", ".join([I, N, n, inb, eof, os, pos, s, kk]) + ">"

def WZ(I, N, n, os, pos, s, kk):
  return "Ws.wz(d, Wp.win(z, " + I + ", " + N + "), " + n + ", e, " + os + ", " + pos + ", " + s + ", " + kk + ")"

def DD(p, ds):
  return "{dd(Wd.drive(" + p + ", " + ds + ", z, zn, cin, lim)) == True{} : Bool}"

def AFT(y, inb="inb", eof="eof", ss="ss", base="base", acc="acc"):
  return "Wd.dw_after(" + y + ", " + inb + ", " + eof + ", z, zn, cin, " + ss + ", " + base + ", " + acc + ")"

def RTS(I, L, s):
  return "RTS(z, k, zn, Q, " + I + ", " + L + ", " + s + ")"

def LE(a, b):
  return "{Nat.is_lt(" + a + ", 1n+" + b + ") == True{} : Bool}"

# the drive's recursion at fuel p: from any live state of any window
def DCT(p, w="w"):
  return ("@I2: Nat -> @N2: Nat -> @n2: U32 -> @inb2: U64.U64 -> @eof2: Bool -> @ss2: List<&2, U32> -> @base2: U64.U64 -> @acc2: List<&2, Wd.Wv> -> "
    "@os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @L2: Nat -> " + JT("I2", "N2", "n2", "inb2", "eof2", "os2", "pos2", "s2", "Ws.KL{}", w) + " -> "
    + LE("Pk.lenn(os2)", "L2") + " -> " + DD(p, "Wd.DQ{" + WZ("I2", "N2", "n2", "os2", "pos2", "s2", "Ws.KL{}") + ", inb2, eof2, ss2, base2, acc2}") + " -> " + RTS("I2", "L2", "s2"))

out = [HEAD]
def emit(x):
  out.append(x)

# Transport
# ---------
emit('''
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
''')

# After a run
# -----------
JA = "hn, hi, hzI, hE, hNB, mf, hr, hat, hO, hC8, hPw, hx, hk"
P_ST = "+os: List<&2, U32>, +pos: U32, +s: Ws.Sp"
emit('''
# After a run
# -----------

# the stream ended (a snapshot past the final block): dw_end said done, so
# s5rest's DONE; any other live phase ends the drive not done
def DAFL(+p: Nat, ''' + GP + ", " + WP + ", " + P_ST + ''', +L: Nat, j: ''' + JT("I", "N", "n", "inb", "eof", "os", "pos", "s", "Ws.KL{}") + ''', +hL: ''' + LE("Pk.lenn(os)", "L") + ''', +hv: ''' + DD("p", AFT(WZ("I", "N", "n", "os", "pos", "s", "Ws.KL{}"))) + ''') -> ''' + RTS("I", "L", "s") + ''':
  match s:
    case Ws.SH{+r, +o, +fs, +ps, +last}:
      DNO(''' + RTS("I", "L", "Ws.SH{r, o, fs, ps, last}") + ''', p, acc, U64.zero(), z, zn, cin, lim, hv)
    case Ws.SU{+r, +l1, +l2, +ts, +fin, +o, +fs, +ps, +dl1, +Lt1, +nU1, +dl2, +Lt2, +nU2}:
      DNO(''' + RTS("I", "L", "Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}") + ''', p, acc, U64.zero(), z, zn, cin, lim, hv)
    case Ws.SS{+p0, +P0, +bs, +fin, +o, +fs, +ps, +left}:
      DNO(''' + RTS("I", "L", "Ws.SS{p0, P0, bs, fin, o, fs, ps, left}") + ''', p, acc, U64.zero(), z, zn, cin, lim, hv)
    case Ws.SE{+r, +o, +ps}:
      match j:
        case JW{''' + JF + '''}:
          +P = Hb.rP(r)
          +hl3 = Nt.lelt(Nat.add(Pk.lenn(os), 3n), Nat.add(U32.to_nat(lim), 3n), Lk.Bd(e), Nt.add.le.l(Pk.lenn(os), U32.to_nat(lim), 3n, hO), Nt.lt.add3(U32.to_nat(lim), Lk.Bd(e), hlim))
          +hl = Nt.lelt(Pk.lenn(os), Nat.add(Pk.lenn(os), 3n), Lk.Bd(e), Nt.le.addr(Pk.lenn(os), 3n), hl3)
          +at = Wd.end_at(U32.is_lt(Hb.rpos(r), (Hb.rcnt(r) >> 3n : U32)), inb, Hb.rpos(r), (Hb.rcnt(r) >> 3n : U32))
          +A1 : List<&2, Wd.Wv> = Con{Wd.Wv{base, Lk.rev_onto(Wg.MM(os), [])}, acc}
          +eq = Wdr.DSE(d, Wp.win(z, I, N), n, e, he, h2e, os, pos, r, o, ps, inb, eof, z, zn, cin, ss, base, acc, hat, hl)
          +h1 = DDE(p, ''' + AFT(WZ("I", "N", "n", "os", "pos", "Ws.SE{r, o, ps}", "Ws.KL{}")) + ''', Wd.DEnd{A1, U64.le(at, zn), at}, eq, z, zn, cin, lim, hv)
          +hdone = Equal.trans(Bool, U64.le(at, zn), dd(Wd.drive(p, Wd.DEnd{A1, U64.le(at, zn), at}, z, zn, cin, lim)), True{}, Equal.cong(Wd.Dv, Bool, v => dd(v), Wd.Dv{List.reverse(&2, Wd.Wv, A1), U64.le(at, zn), at}, Wd.drive(p, Wd.DEnd{A1, U64.le(at, zn), at}, z, zn, cin, lim), Equal.sym(Wd.Dv, Wd.drive(p, Wd.DEnd{A1, U64.le(at, zn), at}, z, zn, cin, lim), Wd.Dv{List.reverse(&2, Wd.Wv, A1), U64.le(at, zn), at}, DEND(p, A1, U64.le(at, zn), at, z, zn, cin, lim))), h1)
          +hz = PZK(eof, z, k, I, N, P, hzI, hE, hPw)
          +hwr = Nt.lelt(Nat.add(I, P), Nat.add(Pk.lenn(z), k), U64.up(64n, 1n), hz, hzk)
          +hPE = Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), Nat.add(I, P)), Nat.is_lt(Nat.add(Pk.lenn(z), k), Nat.add(I, P)), False{}, Equal.cong(Nat, Bool, x => Nat.is_lt(Nat.add(x, k), Nat.add(I, P)), Pk.lenn(Lk.rev_onto(z, [])), Pk.lenn(z), Lk.ro.len0(z)), Nt.le.nlt(Nat.add(I, P), Nat.add(Pk.lenn(z), k), hz))
          S5r.DONE(z, k, zn, Q, L, inb, I, hi, r, hr, hwr, hdone, hPE, hC8)
''')


emit("""
# the output window full: wdrv's DSF shows it and drops drop_for of its
# bytes; the drive goes on from the slid state (any output length L will
# do: the window is shorter)
def DAFF(+p: Nat, """ + GP + ", " + WP + ", " + P_ST + """, +L: Nat, j: """ + JT("I", "N", "n", "inb", "eof", "os", "pos", "s", "Ws.KF{}") + """, +hL: """ + LE("Pk.lenn(os)", "L") + """, +hv: """ + DD("p", AFT(WZ("I", "N", "n", "os", "pos", "s", "Ws.KF{}"))) + """, rec: """ + DCT("p") + """) -> """ + RTS("I", "L", "s") + """:
  match j:
    case JW{""" + JF + """}:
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
      +hv2 = DDE(p, """ + AFT(WZ("I", "N", "n", "os", "pos", "s", "Ws.KF{}")) + """, Wd.DQ{""" + WZ("I", "N", "n", "os2", "(pos - Dw : U32)", "s", "Ws.KL{}") + """, inb, eof, ss2, U64.add_u32(base, Dw), A1}, eq, z, zn, cin, lim, hv)
      rec(I, N, n, inb, eof, ss2, U64.add_u32(base, Dw), A1, os2, (pos - Dw : U32), s, L, JW{hn, hi, hzI, hE, hNB, mf, hr, hp2, hO2, hC8, hPw, hx, {==}}, hL2, hv2)
""")

FA = "z, I, N, hzI, hE, zn, hzn, U64.up(64n, 1n), {==}, hz, inb, hi, n, hn, cin, Cn, hc, hC, hCk, b, P, hbP, hP, hK"
I2 = "Nat.add(I, Wf.bS(b))"
N2 = "Nat.add(Nat.sub(N, Wf.bS(b)), Wf.bK(zn, inb, n, b, cin))"
n2 = "(Wf.fn1(n, b) + Wf.fk(zn, inb, n, b, cin) : U32)"
inb2 = "Wf.gi1(inb, b)"
eof2 = "U64.eq(U64.add_u32(Wf.goff(inb, n, b), Wf.fk(zn, inb, n, b, cin)), zn)"
s2 = "Wf.ssh(s, Wf.fsw(b), Wf.bS(b))"
emit("""
# the input short (in input windows, before the input's end): wfill's DSI
# slides the window to the reader's word and fills it; the reader reads
# the same input byte
def DAFI.k(+p: Nat, """ + GP.replace(", +w: Bool", "") + """, +I: Nat, +N: Nat, +n: U32, +inb: U64.U64, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Wd.Wv>, """ + P_ST + """, +L: Nat, +Cn: Nat, +hc: {U32.to_nat(cin) == Cn : Nat}, +hCk: {Nat.is_lt(1045n, 1n+Cn) == True{} : Bool}, +hCB: {Nat.is_lt(Cn, 1n+Lk.Bd(d)) == True{} : Bool}, +hC: {Nat.is_lt(Nat.add(17n, N), 1n+Cn) == True{} : Bool},
    +hn: {U32.to_nat(n) == N : Nat}, +hi: {U64.to_nat(inb) == I : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == False{} : Bool},
    +hr: {Hb.rinv(Ws.srd(s)) == True{} : Bool}, +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool},
    +hC8: {Nat.is_lt(Hb.rC(Ws.srd(s)), 1n+Ta.d8(Nat.add(I, Hb.rP(Ws.srd(s))))) == True{} : Bool}, +hP: {Nat.is_lt(N, Hb.rP(Ws.srd(s))) == False{} : Bool}, +hx: sx(s, Q), +hK: {Nat.is_lt(Nat.sub(N, Hb.rP(Ws.srd(s))), 1024n) == True{} : Bool},
    +hL: """ + LE("Pk.lenn(os)", "L") + """, +hv: """ + DD("p", AFT(WZ("I", "N", "n", "os", "pos", "s", "Ws.KI{}"), eof="False{}")) + """, rec: """ + DCT("p", "True{}") + """) -> """ + RTS("I", "L", "s") + """:
  +b = Hb.rpos(Ws.srd(s))
  +P = Hb.rP(Ws.srd(s))
  +hbP = Hb.ri.P(Ws.srd(s), hr)
  +hz = Nt.lelt(Pk.lenn(z), Nat.add(Pk.lenn(z), k), U64.up(64n, 1n), Nt.le.addr(Pk.lenn(z), k), hzk)
  +eq = Wf.DSI(""" + FA + """, d, hd, h2, hCB, e, os, pos, s, {==}, ss, base, acc)
  +hC2 = Wf.F.C2(""" + FA + """)
  +eS = Wf.SRD(s, Wf.fsw(b), Wf.bS(b))
  +r2 = Wf.rsh(Ws.srd(s), Wf.fsw(b), Wf.bS(b))
  +hr2 = Equal.trans(Bool, Hb.rinv(Ws.srd(""" + s2 + """)), Hb.rinv(r2), True{}, Equal.cong(Hb.RS, Bool, x => Hb.rinv(x), Ws.srd(""" + s2 + """), r2, eS), Wf.RINV(Ws.srd(s), Wf.fsw(b), Wf.bS(b), hr, Wf.F.rp(b, P, hbP)))
  +eV = Wf.F.eV(I, b, P, hbP)
  +hC82 = Equal.trans(Bool, Nat.is_lt(Hb.rC(Ws.srd(""" + s2 + """)), 1n+Ta.d8(Nat.add(""" + I2 + """, Hb.rP(Ws.srd(""" + s2 + """))))), Nat.is_lt(Hb.rC(r2), 1n+Ta.d8(Nat.add(""" + I2 + """, Hb.rP(r2)))), True{},
    Equal.cong(Hb.RS, Bool, x => Nat.is_lt(Hb.rC(x), 1n+Ta.d8(Nat.add(""" + I2 + """, Hb.rP(x)))), Ws.srd(""" + s2 + """), r2, eS),
    Equal.trans(Bool, Nat.is_lt(Hb.rC(Ws.srd(s)), 1n+Ta.d8(Nat.add(""" + I2 + """, Nat.sub(P, Wf.bS(b))))), Nat.is_lt(Hb.rC(Ws.srd(s)), 1n+Ta.d8(Nat.add(I, P))), True{}, Equal.cong(Nat, Bool, y => Nat.is_lt(Hb.rC(Ws.srd(s)), 1n+Ta.d8(y)), Nat.add(""" + I2 + """, Nat.sub(P, Wf.bS(b))), Nat.add(I, P), eV), hC8))
  +hPw2 = Equal.trans(Bool, Nat.is_lt(Wr.ew(k, """ + eof2 + """, """ + N2 + """), Hb.rP(Ws.srd(""" + s2 + """))), Nat.is_lt(Wr.ew(k, """ + eof2 + """, """ + N2 + """), Hb.rP(r2)), False{},
    Equal.cong(Hb.RS, Bool, x => Nat.is_lt(Wr.ew(k, """ + eof2 + """, """ + N2 + """), Hb.rP(x)), Ws.srd(""" + s2 + """), r2, eS), EWGE(""" + eof2 + """, k, """ + N2 + """, Nat.sub(P, Wf.bS(b)), Wf.F.P2(""" + FA + """)))
  j2 : """ + JT(I2, N2, n2, inb2, eof2, "os", "pos", s2, "Ws.KL{}", "True{}") + """ = JW{Wf.F.n2(""" + FA + """), Wf.F.gi1(""" + FA + """), Wf.F.zI2(""" + FA + """), Equal.sym(Bool, """ + eof2 + """, Nat.is_eq(Nat.add(""" + I2 + """, """ + N2 + """), Pk.lenn(z)), Wf.F.eof(""" + FA + """)), Nt.le.trans(Nat.add(17n, """ + N2 + """), Cn, Lk.Bd(d), hC2, hCB), (Cn, (hc, (hCk, (hCB, hC2)))), hr2, hat, hO, hC82, hPw2, SXS(s, Wf.fsw(b), Wf.bS(b), Q, hx), {==}}
  +hv2 = DDE(p, """ + AFT(WZ("I", "N", "n", "os", "pos", "s", "Ws.KI{}"), eof="False{}") + """, Wd.DQ{""" + WZ(I2, N2, n2, "os", "pos", s2, "Ws.KL{}") + """, """ + inb2 + """, """ + eof2 + """, ss, base, acc}, eq, z, zn, cin, lim, hv)
  t = rec(""" + I2 + ", " + N2 + ", " + n2 + ", " + inb2 + ", " + eof2 + """, ss, base, acc, os, pos, """ + s2 + """, L, j2, hL, hv2)
  t1 = TRR(z, k, zn, Q, """ + I2 + """, L, sdo(""" + s2 + """), Ws.srd(""" + s2 + """), r2, eS, t)
  t2 = TRD(z, k, zn, Q, Nat.add(""" + I2 + """, Hb.rP(r2)), Hb.rC(Ws.srd(s)), Hb.rbuf(Ws.srd(s)), L, sdo(""" + s2 + """), sdo(s), SDOS(s, Wf.fsw(b), Wf.bS(b)), t1)
  TRP(z, k, zn, Q, Nat.add(""" + I2 + """, Hb.rP(r2)), Nat.add(I, P), eV, Hb.rC(Ws.srd(s)), Hb.rbuf(Ws.srd(s)), L, sdo(s), t2)

# the input mode: in windows (MF's facts), or all of it (then eof)
def DAFI.w(+p: Nat, """ + GP.replace(", +w: Bool", "") + """, w: Bool, +I: Nat, +N: Nat, +n: U32, +inb: U64.U64, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Wd.Wv>, """ + P_ST + """, +L: Nat, +mf: Wdv.MF(w, False{}, N, cin, d),
    +hn: {U32.to_nat(n) == N : Nat}, +hi: {U64.to_nat(inb) == I : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == False{} : Bool},
    +hr: {Hb.rinv(Ws.srd(s)) == True{} : Bool}, +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool},
    +hC8: {Nat.is_lt(Hb.rC(Ws.srd(s)), 1n+Ta.d8(Nat.add(I, Hb.rP(Ws.srd(s))))) == True{} : Bool}, +hP: {Nat.is_lt(N, Hb.rP(Ws.srd(s))) == False{} : Bool}, +hx: sx(s, Q), +hK: {Nat.is_lt(Nat.sub(N, Hb.rP(Ws.srd(s))), 1024n) == True{} : Bool},
    +hL: """ + LE("Pk.lenn(os)", "L") + """, +hv: """ + DD("p", AFT(WZ("I", "N", "n", "os", "pos", "s", "Ws.KI{}"), eof="False{}")) + """, rec: """ + DCT("p") + """) -> """ + RTS("I", "L", "s") + """:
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
                      DAFI.k(p, """ + GA.replace(", w", "") + """, I, N, n, inb, ss, base, acc, os, pos, s, L, Cn, hc, hCk, hCB, hC, hn, hi, hzI, hE, hr, hat, hO, hC8, hP, hx, hK, hL, hv, rec)
    case False{}:
      Nt.clash.ft(""" + RTS("I", "L", "s") + """, mf)

# the input short: at the input's end the drive ends not done, before it
# DAFI.w
def DAFI(+p: Nat, """ + GP + ", " + WP + ", " + P_ST + """, +L: Nat, j: """ + JT("I", "N", "n", "inb", "eof", "os", "pos", "s", "Ws.KI{}") + """, +hL: """ + LE("Pk.lenn(os)", "L") + """, +hv: """ + DD("p", AFT(WZ("I", "N", "n", "os", "pos", "s", "Ws.KI{}"))) + """, rec: """ + DCT("p") + """) -> """ + RTS("I", "L", "s") + """:
  match eof:
    case True{}:
      DNO(""" + RTS("I", "L", "s") + """, p, acc, U64.zero(), z, zn, cin, lim, hv)
    case False{}:
      match j:
        case JW{""" + JF + """}:
          DAFI.w(p, z, k, zn, hzn, hzk, Q, d, hd, h2, e, he, h2e, cin, lim, hlim, w, I, N, n, inb, ss, base, acc, os, pos, s, L, mf, hn, hi, hzI, hE, hr, hat, hO, hC8, hPw, hx, hk, hL, hv, rec)

# Exported: the drive after a run, from any state with JW (rec: the drive
# from a live state, at the same fuel)
def DAF(+p: Nat, """ + GP + ", " + WP + ", " + P_ST + """, +kk: Ws.Sk, +L: Nat, j: """ + JT("I", "N", "n", "inb", "eof", "os", "pos", "s", "kk") + """, +hL: """ + LE("Pk.lenn(os)", "L") + """, +hv: """ + DD("p", AFT(WZ("I", "N", "n", "os", "pos", "s", "kk"))) + """, rec: """ + DCT("p") + """) -> """ + RTS("I", "L", "s") + """:
  match kk:
    case Ws.KL{}:
      DAFL(p, """ + GA + ", " + WA + """, os, pos, s, L, j, hL, hv)
    case Ws.KF{}:
      DAFF(p, """ + GA + ", " + WA + """, os, pos, s, L, j, hL, hv, rec)
    case Ws.KI{}:
      DAFI(p, """ + GA + ", " + WA + """, os, pos, s, L, j, hL, hv, rec)
""")


# a run's state and its slice, as run unfolds them
def RUN(q, y):
  return "W.run(" + q + ", " + y + ", lim, eof, 0)"
SLC = "W.slice(True{}, Ws.sph(s), W.avail(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), eof), Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.slast(s), lim, eof, 0)"

# the run's recursion at fuel q (same window), handed the drive's
def IHR(p, q):
  return ("@os2: List<&2, U32> -> @pos2: U32 -> @s2: Ws.Sp -> @kk2: Ws.Sk -> @L2: Nat -> " + JT("I", "N", "n", "inb", "eof", "os2", "pos2", "s2", "kk2") + " -> "
    + LE("Pk.lenn(os2)", "L2") + " -> " + DD(p, AFT(RUN(q, WZ("I", "N", "n", "os2", "pos2", "s2", "kk2")))) + " -> (" + DCT(p) + ") -> " + RTS("I", "L2", "s2"))

# Exported (by the slice files): one slice from a live state, then the run
# with fuel q and the drive at fuel p said done
def SLICE_T():
  return ("(+q: Nat, +p: Nat, " + GP + ", " + WP + ", " + P_ST + ", +L: Nat, j: " + JT("I", "N", "n", "inb", "eof", "os", "pos", "s", "Ws.KL{}") + ", +hL: " + LE("Pk.lenn(os)", "L")
    + ", +hsd: {Ws.sdone(s) == False{} : Bool}, +hv: " + DD("p", AFT(RUN("q", SLC))) + ", rec: " + DCT("p") + ", ih: " + IHR("p", "q") + ") -> " + RTS("I", "L", "s"))

def drv(SL):
  r = []
  r.append("""
# The run
# -------

# a live state: past the final block the run stops, else one slice
def RUNS(+q: Nat, +p: Nat, """ + GP + ", " + WP + ", " + P_ST + """, +L: Nat, j: """ + JT("I", "N", "n", "inb", "eof", "os", "pos", "s", "Ws.KL{}") + """, +hL: """ + LE("Pk.lenn(os)", "L") + """, +hv: """ + DD("p", AFT(RUN("1n+q", WZ("I", "N", "n", "os", "pos", "s", "Ws.KL{}")))) + """, rec: """ + DCT("p") + """, ih: """ + IHR("p", "q") + """) -> """ + RTS("I", "L", "s") + """:
  match s:
    case Ws.SH{+r, +o, +fs, +ps, +last}:
      """ + SL + """(q, p, """ + GA + ", " + WA + """, os, pos, Ws.SH{r, o, fs, ps, last}, L, j, hL, {==}, hv, rec, ih)
    case Ws.SU{+r, +l1, +l2, +ts, +fin, +o, +fs, +ps, +dl1, +Lt1, +nU1, +dl2, +Lt2, +nU2}:
      """ + SL + """(q, p, """ + GA + ", " + WA + """, os, pos, Ws.SU{r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}, L, j, hL, {==}, hv, rec, ih)
    case Ws.SS{+p0, +P0, +bs, +fin, +o, +fs, +ps, +left}:
      """ + SL + """(q, p, """ + GA + ", " + WA + """, os, pos, Ws.SS{p0, P0, bs, fin, o, fs, ps, left}, L, j, hL, {==}, hv, rec, ih)
    case Ws.SE{+r, +o, +ps}:
      J.DAF(p, """ + GA + ", " + WA + """, os, pos, Ws.SE{r, o, ps}, Ws.KL{}, L, j, hL, hv, rec)

# a stopped state stays (full, short); a live one goes on
def RUNK(+q: Nat, +p: Nat, """ + GP + ", " + WP + ", " + P_ST + """, +kk: Ws.Sk, +L: Nat, j: """ + JT("I", "N", "n", "inb", "eof", "os", "pos", "s", "kk") + """, +hL: """ + LE("Pk.lenn(os)", "L") + """, +hv: """ + DD("p", AFT(RUN("1n+q", WZ("I", "N", "n", "os", "pos", "s", "kk")))) + """, rec: """ + DCT("p") + """, ih: """ + IHR("p", "q") + """) -> """ + RTS("I", "L", "s") + """:
  match kk:
    case Ws.KL{}:
      RUNS(q, p, """ + GA + ", " + WA + """, os, pos, s, L, j, hL, hv, rec, ih)
    case Ws.KF{}:
      J.DAF(p, """ + GA + ", " + WA + """, os, pos, s, Ws.KF{}, L, j, hL, hv, rec)
    case Ws.KI{}:
      J.DAF(p, """ + GA + ", " + WA + """, os, pos, s, Ws.KI{}, L, j, hL, hv, rec)

# Exported: a run with fuel q, then the drive at fuel p (rec) said done:
# RT at the run's first state
def RUNF(q: Nat, +p: Nat, """ + GP + ", " + WP + ", " + P_ST + """, +kk: Ws.Sk, +L: Nat, j: """ + JT("I", "N", "n", "inb", "eof", "os", "pos", "s", "kk") + """, +hL: """ + LE("Pk.lenn(os)", "L") + """, +hv: """ + DD("p", AFT(RUN("q", WZ("I", "N", "n", "os", "pos", "s", "kk")))) + """, rec: """ + DCT("p") + """) -> """ + RTS("I", "L", "s") + """:
  match q:
    case 0n:
      J.DAF(p, """ + GA + ", " + WA + """, os, pos, s, kk, L, j, hL, hv, rec)
    case 1n+(+q2):
      RUNK(q2, p, """ + GA + ", " + WA + """, os, pos, s, kk, L, j, hL, hv, rec, os2 => pos2 => s2 => kk2 => L2 => j2 => hL2 => hv2 => rec2 => RUNF(q2, p, """ + GA + ", " + WA + """, os2, pos2, s2, kk2, L2, j2, hL2, hv2, rec2))

# The drive
# ---------

# Exported: the drive with fuel f from a live state with JW said done: RT
# there
def DRV(f: Nat, """ + GP + ", " + WP + ", " + P_ST + """, +L: Nat, j: """ + JT("I", "N", "n", "inb", "eof", "os", "pos", "s", "Ws.KL{}") + """, +hL: """ + LE("Pk.lenn(os)", "L") + """, +hv: """ + DD("f", "Wd.DQ{" + WZ("I", "N", "n", "os", "pos", "s", "Ws.KL{}") + ", inb, eof, ss, base, acc}") + """) -> """ + RTS("I", "L", "s") + """:
  match f:
    case 0n:
      Nt.clash.ft(""" + RTS("I", "L", "s") + """, hv)
    case 1n+(+p):
      RUNF(Wd.wfuel(n, lim), p, """ + GA + ", " + WA + """, os, pos, s, Ws.KL{}, L, j, hL, hv, I2 => N2 => n2 => inb2 => eof2 => ss2 => base2 => acc2 => os2 => pos2 => s2 => L2 => j2 => hL2 => hv2 => DRV(p, """ + GA + """, I2, N2, n2, inb2, eof2, ss2, base2, acc2, os2, pos2, s2, L2, j2, hL2, hv2))
""")
  return "".join(r)

# s5sh.bend: the slice steps
def qj(t):
  for a, b in [("JW<", "J.JW<"), ("JW{", "J.JW{"), ("RTS(", "J.RTS("), ("{dd(", "{J.dd("), ("DDE(", "J.DDE("), ("DNO(", "J.DNO(")]:
    t = t.replace(a, b)
  return t

def SLC_OF(s):
  return SLC.replace("Ws.sph(s)", "Ws.sph(" + s + ")").replace("Ws.srd(s)", "Ws.srd(" + s + ")").replace("Ws.slast(s)", "Ws.slast(" + s + ")")

# a slice step's parameters at the state s
def SLP(s, extra=""):
  return ("+q: Nat, +p: Nat, " + GP + ", " + WP + ", +os: List<&2, U32>, +pos: U32, " + extra + "+L: Nat, j: " + JT("I", "N", "n", "inb", "eof", "os", "pos", s, "Ws.KL{}") + ", +hL: " + LE("Pk.lenn(os)", "L")
    + ", +hv: " + DD("p", AFT(RUN("q", SLC_OF(s)))) + ", rec: " + DCT("p") + ", ih: " + IHR("p", "q"))

SH_HEAD = HEAD.split("\n# States\n")[0].replace("# Soundness S5, the drive's frame", "# Soundness S5, the slice steps").replace("import ./s5rest.bend as S5r", "import ./s5rest.bend as S5r\nimport ./s5bk.bend as Bk\nimport ./stream.bend as St\nimport ./whuf.bend as Wh\nimport ./s5j.bend as J").replace("import ../window.bend as W", "import ../window.bend as W\nimport ../deflate.bend as D")
SH_HEAD = SH_HEAD.split("\n")
i = [k for k, l in enumerate(SH_HEAD) if l.startswith("import")][0]
SH_HEAD = "\n".join(["# Soundness S5, the slice steps (PROOF-PLAN xsd 26): one slice from a live",
  "# state of the drive (s5j's JW), then the run with fuel q and the drive",
  "# said done, gives RT at the state, from RT at the state after the slice",
  "# (ih: the run's recursion) and s5bk's steps back."] + SH_HEAD[i:]) + "\n"

SHL = "Ws.SH{r, o, fs, ps, True{}}"
SHF = "Ws.SH{r, o, fs, ps, False{}}"
SHP_ = "+r: Hb.RS, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, "
sh = []
sh.append("""
# Headers
# -------

# a stopped state stays through a run
def RSTOP(q: Nat, -br: D.Br, -out: Array<U32>, +pos: U32, -ph: W.Ph, -last: Bool, +lim: U32, +eof: Bool, +mb: U32) -> {W.run(q, W.Wz{br, out, pos, W.PIn{ph}, last}, lim, eof, mb) == W.Wz{br, out, pos, W.PIn{ph}, last} : W.Wz}:
  match q:
    case 0n:
      {==}
    case 1n+(+q2):
      {==}

# Exported: a bad result (W.bad: the stream's end, not the last block) is
# refuted by a drive that said done
def BADR(-A: Type, q: Nat, +p: Nat, -br: D.Br, -out: Array<U32>, +pos: U32, +inb: U64.U64, +eof: Bool, +z: List<&2, U32>, +zn: U64.U64, +cin: U32, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Wd.Wv>, +lim: U32, +h: """ + DD("p", "Wd.dw_after(W.run(q, W.bad(br, out, pos), lim, eof, 0), inb, eof, z, zn, cin, ss, base, acc)") + """) -> A:
  match q:
    case 0n:
      DNO(A, p, acc, U64.zero(), z, zn, cin, lim, h)
    case 1n+(+q2):
      DNO(A, p, acc, U64.zero(), z, zn, cin, lim, h)

def E1K() -> {Arr.AR.P2(10n) == 1024n : Nat}:
  {==}

# Exported: the header place with the last flag set: the slice ends the
# stream (past the final block), RT there gives RT here (s5bk's BL)
def SLHE(""" + SLP(SHL, SHP_) + """) -> """ + RTS("I", "L", SHL) + """:
  match j:
    case JW{""" + JF + """}:
      Bk.BL(z, k, zn, Q, Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r), L, ih(os, pos, Ws.SE{r, o, ps}, Ws.KL{}, L, JW{hn, hi, hzI, hE, hNB, mf, hr, hat, hO, hC8, hPw, {==}, {==}}, hL, hv, rec))

# the budget short before the input's end: fewer than 1024 bytes past the
# reader
def BSH(+p: U32, +n: U32, +P: Nat, +N: Nat, +hp: {U32.to_nat(p) == P : Nat}, +hn: {U32.to_nat(n) == N : Nat}, +hb: {U32.is_le(1024, We.xv(p, n)) == False{} : Bool}) -> {Nat.is_lt(Nat.sub(N, P), 1024n) == True{} : Bool}:
  +h1 = We.NOTF(Nat.is_lt(U32.to_nat(We.xv(p, n)), U32.to_nat(1024)), Equal.trans(Bool, Bool.not(Nat.is_lt(U32.to_nat(We.xv(p, n)), U32.to_nat(1024))), U32.is_le(1024, We.xv(p, n)), False{}, Equal.sym(Bool, U32.is_le(1024, We.xv(p, n)), Bool.not(Nat.is_lt(U32.to_nat(We.xv(p, n)), U32.to_nat(1024))), Arr.BP.U.le(1024, We.xv(p, n))), hb))
  +e = Equal.trans(Nat, U32.to_nat(1024), Arr.AR.P2(10n), 1024n, Wh.e1024(), E1K())
  +h2 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(We.xv(p, n)), 1024n), Nat.is_lt(U32.to_nat(We.xv(p, n)), U32.to_nat(1024)), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(U32.to_nat(We.xv(p, n)), x), 1024n, U32.to_nat(1024), Equal.sym(Nat, U32.to_nat(1024), 1024n, e)), h1)
  We.LOW(p, n, P, N, hp, hn, h2)

# the input short at the header: the slice stops (PIn); at the input's end
# the drive ends not done, else the drive goes on from the same state
def SLHS.m(eof: Bool, """ + SLP(SHF, SHP_).replace("+eof: Bool, ", "").replace(", +hv: " + DD("p", AFT(RUN("q", SLC_OF(SHF)))), "") + """, +hb: {U32.is_le(D.pick(eof, 1, 1024), Wh.bud(eof, Hb.rpos(r), n)) == False{} : Bool}, +hv1: """ + DD("p", AFT(RUN("q", WZ("I", "N", "n", "os", "pos", SHF, "Ws.KI{}")))) + """, +hv2: """ + DD("p", AFT(WZ("I", "N", "n", "os", "pos", SHF, "Ws.KI{}"))) + """) -> """ + RTS("I", "L", SHF) + """:
  match eof:
    case True{}:
      DNO(""" + RTS("I", "L", SHF) + """, p, acc, U64.zero(), z, zn, cin, lim, hv2)
    case False{}:
      match j:
        case JW{""" + JF + """}:
          ih(os, pos, """ + SHF + """, Ws.KI{}, L, JW{hn, hi, hzI, hE, hNB, mf, hr, hat, hO, hC8, hPw, {==}, BSH(Hb.rpos(r), n, Hb.rP(r), N, Hb.ri.P(r, hr), hn, hb)}, hL, hv1, rec)

# Exported: the input short at the header
def SLHS(""" + SLP(SHF, SHP_) + """, +hb: {U32.is_le(D.pick(eof, 1, 1024), Wh.bud(eof, Hb.rpos(r), n)) == False{} : Bool}) -> """ + RTS("I", "L", SHF) + """:
  +e1 = Equal.cong(Bool, W.Wz, c => W.sl_head(c, Hb.BR(d, Wp.win(z, I, N), n, r), Arr.AR.toArr(Pk.packr(e, os)), pos), U32.is_le(D.pick(eof, 1, 1024), Wh.bud(eof, Hb.rpos(r), n)), False{}, hb)
  +e2 = Equal.trans(W.Wz, """ + RUN("q", SLC_OF(SHF)) + """, """ + RUN("q", WZ("I", "N", "n", "os", "pos", SHF, "Ws.KI{}")) + """, """ + WZ("I", "N", "n", "os", "pos", SHF, "Ws.KI{}") + """, Equal.cong(W.Wz, W.Wz, x => """ + RUN("q", "x") + """, """ + SLC_OF(SHF) + """, """ + WZ("I", "N", "n", "os", "pos", SHF, "Ws.KI{}") + """, e1), RSTOP(q, Hb.BR(d, Wp.win(z, I, N), n, r), Arr.AR.toArr(Pk.packr(e, os)), pos, W.PHead{}, False{}, lim, eof, 0))
  +hv1 = DDE(p, """ + AFT(RUN("q", SLC_OF(SHF))) + """, """ + AFT(RUN("q", WZ("I", "N", "n", "os", "pos", SHF, "Ws.KI{}"))) + """, Equal.cong(W.Wz, Wd.Ds, y => """ + AFT(RUN("q", "y")) + """, """ + SLC_OF(SHF) + """, """ + WZ("I", "N", "n", "os", "pos", SHF, "Ws.KI{}") + """, e1), z, zn, cin, lim, hv)
  +hv2 = DDE(p, """ + AFT(RUN("q", SLC_OF(SHF))) + """, """ + AFT(WZ("I", "N", "n", "os", "pos", SHF, "Ws.KI{}")) + """, Equal.cong(W.Wz, Wd.Ds, y => """ + AFT("y") + """, """ + RUN("q", SLC_OF(SHF)) + """, """ + WZ("I", "N", "n", "os", "pos", SHF, "Ws.KI{}") + """, e2), z, zn, cin, lim, hv)
  SLHS.m(eof, q, p, """ + GA + """, I, N, n, inb, ss, base, acc, os, pos, r, o, fs, ps, L, j, hL, rec, ih, hb, hv1, hv2)
""")

def gen_sh():
  return SH_HEAD + qj("".join(sh))

import sys
if __name__ == "__main__":
  if len(sys.argv) > 1 and sys.argv[1] == "drvstub":
    # scratch only: the drive over a stub slice (probe with BEND_ONLY skipping SLICE)
    h = HEAD.split("\n# States\n")[0]
    sys.stdout.write(h.replace("import ./s5rest.bend as S5r", "import ./s5rest.bend as S5r\nimport ./s5j.bend as J") + "\n")
    q = lambda t: t.replace("JW<", "J.JW<").replace("RTS(", "J.RTS(").replace("{dd(", "{J.dd(")
    sys.stdout.write("def SLICE" + q(SLICE_T()) + ":\n  ?h\n")
    sys.stdout.write(q(drv("SLICE")))
  elif len(sys.argv) > 1 and sys.argv[1] == "sh":
    sys.stdout.write(gen_sh())
  else:
    sys.stdout.write("".join(out))
