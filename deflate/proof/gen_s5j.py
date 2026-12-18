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


# s5hd.bend: a header slice with its budget (xsd 27)
# ---------------------------------------------------
# the fixed tables as hypotheses (as wtop3), the view's numbers
FXP = ("+dF1: Nat, +FL: Arr.D.BT, +lf: List<&2, Nat>, +ef: {St.fixlit() == lf : List<&2, Nat>}, +dF2: Nat, +FD: Arr.D.BT, +ld: List<&2, Nat>, +ed: {St.fixdst() == ld : List<&2, Nat>}, "
  "+hh: {D.fixed_rich() == D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})} : D.Hs}, +hF1: {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}, +hF2: {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool}")
FXA = "dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2"
XP = "+hQ: {S.p2(15n) == Q : Nat}, +hd29: {Nat.is_lt(d, 29n) == True{} : Bool}, +ek: {Arr.AR.P2(17n) == k : Nat}, " + FXP
XA = "hQ, hd29, ek, " + FXA
GPX = GP + ", " + XP
GAX = GA + ", " + XA

def SLPX(s, extra=""):
  return SLP(s, extra).replace(GP, GPX)

RSW = "Wp.win(z, I, N)"
EWV = "Wr.ew(k, eof, N)"
OUTA = "Arr.AR.toArr(Pk.packr(e, os))"
X46 = "Nat.add(3n, Nat.add(71n, Nat.add(7n, Sh3.wm(320n))))"
BUDG = "U32.is_le(D.pick(eof, 1, 1024), Wh.bud(eof, Hb.rpos(r), n))"
SHT = "W.sl_head(True{}, Hb.BR(d, " + RSW + ", n, r), " + OUTA + ", pos)"
# the facts every header case takes
HXP = ("+hl: {Nat.is_lt(Pk.lenn(" + RSW + "), Lk.Bd(d)) == True{} : Bool}, +hn2: {U32.to_nat(n) == Pk.lenn(" + RSW + ") : Nat}, +hEd: {Nat.is_lt(" + EWV + ", Lk.Bd(29n)) == True{} : Bool}, "
  "+hV: {Nat.is_lt(S.blen(Hb.rview(" + RSW + ", " + EWV + ", r)), " + X46 + ") == False{} : Bool}, +e1: {" + SLC_OF(SHF) + " == " + SHT + " : W.Wz}")
HXA = "hl, hn2, hEd, hV, e1"

def sub_rs(t):
  t = t.replace("(R3)", "(Hb.rk(RSW, 3n, 3n, r))")
  return t.replace("RSW", RSW).replace("EWV", EWV).replace("OUTA", OUTA).replace("X46", X46)

hd = []
hd.append(sub_rs("""
# Small facts
# -----------

# a view's end: N, or N + k at the input's end
def EWK(eof: Bool, +k: Nat, +N: Nat) -> {Nat.is_lt(Wr.ew(k, eof, N), 1n+Nat.add(N, k)) == True{} : Bool}:
  match eof:
    case True{}:
      Nt.le.refl(Nat.add(N, k))
    case False{}:
      Nt.le.addr(N, k)

# N + k <= Bd(d) + 2^17 < Bd(29)
def HEW(+eof: Bool, +k: Nat, +N: Nat, +d: Nat, +hd29: {Nat.is_lt(d, 29n) == True{} : Bool}, +ek: {Arr.AR.P2(17n) == k : Nat}, +hNB: {Nat.is_lt(Nat.add(17n, N), 1n+Lk.Bd(d)) == True{} : Bool}) -> {Nat.is_lt(Wr.ew(k, eof, N), Lk.Bd(29n)) == True{} : Bool}:
  +hN = Nt.le.trans(N, Nat.add(17n, N), Lk.Bd(d), Nt.le.addl(17n, N), hNB)
  +h1 = Nt.add.le.l(N, Lk.Bd(d), k, hN)
  +h2 = Equal.trans(Bool, Nat.is_lt(Nat.add(Lk.Bd(d), k), Lk.Bd(29n)), Nat.is_lt(Nat.add(Lk.Bd(d), Arr.AR.P2(17n)), Lk.Bd(29n)), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(Nat.add(Lk.Bd(d), x), Lk.Bd(29n)), k, Arr.AR.P2(17n), Equal.sym(Nat, Arr.AR.P2(17n), k, ek)), Fcl.HED(d, 29n, hd29, {==}))
  Nt.le.lt(Wr.ew(k, eof, N), Nat.add(Lk.Bd(d), k), Lk.Bd(29n), Nt.le.trans(Wr.ew(k, eof, N), Nat.add(N, k), Nat.add(Lk.Bd(d), k), EWK(eof, k, N), h1), h2)

# the window is shorter than Bd(d)
def HLW(+z: List<&2, U32>, +I: Nat, +N: Nat, +d: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hNB: {Nat.is_lt(Nat.add(17n, N), 1n+Lk.Bd(d)) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(RSW), Lk.Bd(d)) == True{} : Bool}:
  Nt.lt.rw(Pk.lenn(RSW), N, Lk.Bd(d), Wr.wlen(z, I, N, hzI), Nt.lt.le(Nat.add(17n, N), N, Lk.Bd(d), Nt.le.addl(16n, N), hNB))

# a ~ eof: the window reaches z's end at the input's end
def HEO(eof: Bool, +x: Bool, +h: {x == eof : Bool}) -> {Bool.or(Bool.not(eof), x) == True{} : Bool}:
  match eof:
    case True{}:
      h
    case False{}:
      {==}

# a reader within the view's end: within z's view
def PEZ(eof: Bool, +z: List<&2, U32>, +k: Nat, +I: Nat, +N: Nat, +P: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == eof : Bool}, +hPw: {Nat.is_lt(Wr.ew(k, eof, N), P) == False{} : Bool}) -> {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), Nat.add(I, P)) == False{} : Bool}:
  +hz = J.PZK(eof, z, k, I, N, P, hzI, hE, hPw)
  Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), Nat.add(I, P)), Nat.is_lt(Nat.add(Pk.lenn(z), k), Nat.add(I, P)), False{}, Equal.cong(Nat, Bool, x => Nat.is_lt(Nat.add(x, k), Nat.add(I, P)), Pk.lenn(Lk.rev_onto(z, [])), Pk.lenn(z), Lk.ro.len0(z)), Nt.le.nlt(Nat.add(I, P), Nat.add(Pk.lenn(z), k), hz))

# c + a <= c + b gives a <= b
def LECL(c: Nat, +a: Nat, +b: Nat, +h: {Nat.is_lt(Nat.add(c, a), 1n+Nat.add(c, b)) == True{} : Bool}) -> {Nat.is_lt(a, 1n+b) == True{} : Bool}:
  match c:
    case 0n:
      h
    case 1n+(+cp):
      LECL(cp, a, b, h)

# a + c <= b + c gives a <= b
def LECR(+a: Nat, +b: Nat, +c: Nat, +h: {Nat.is_lt(Nat.add(a, c), 1n+Nat.add(b, c)) == True{} : Bool}) -> {Nat.is_lt(a, 1n+b) == True{} : Bool}:
  +h1 = Nt.le.rw(Nat.add(c, a), Nat.add(a, c), Nat.add(c, b), Nt.add.comm(c, a), Nt.le.rwb(Nat.add(a, c), Nat.add(b, c), Nat.add(c, b), Nt.add.comm(b, c), h))
  LECL(c, a, b, h1)

# the buffer within the bytes before the reader, carried over a step's
# bits: C <= 8 Pa gives C2 <= 8 Pa2 (both readers within z's view)
def C8V(+z: List<&2, U32>, +k: Nat, +Pa: Nat, +C: Nat, +buf: U32, +X: List<&2, Bool>, +Pa2: Nat, +C2: Nat, +buf2: U32, +hv0: {S5r.zv(z, k, Pa, C, buf) == S.app(X, S5r.zv(z, k, Pa2, C2, buf2)) : List<&2, Bool>},
    +hC: {Nat.is_lt(C, 1n+Ta.d8(Pa)) == True{} : Bool}, +hPE: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), Pa) == False{} : Bool}, +hPE2: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), Pa2) == False{} : Bool}) -> {Nat.is_lt(C2, 1n+Ta.d8(Pa2)) == True{} : Bool}:
  +Ez = Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k)
  +M2 = Nat.sub(Ez, Pa2)
  +V1 = S5r.zv(z, k, Pa, C, buf)
  +V2 = S5r.zv(z, k, Pa2, C2, buf2)
  +l0 = S5r.ZVLE(z, k, Pa, C, buf, hC, hPE)
  +l1 = Nt.le.rwb(S.blen(V2), Nat.add(S.blen(X), S.blen(V2)), S.blen(V1), Equal.sym(Nat, S.blen(V1), Nat.add(S.blen(X), S.blen(V2)), Bk.ZLA(z, k, Pa, C, buf, X, Pa2, C2, buf2, hv0)), Nt.le.addl(S.blen(X), S.blen(V2)))
  +l2 = Nt.le.rw(Nat.add(C2, Ta.d8(M2)), S.blen(V2), Ta.d8(Ez), Equal.sym(Nat, S.blen(V2), Nat.add(C2, Ta.d8(M2)), S5r.ZVL(z, k, Pa2, C2, buf2)), Nt.le.trans(S.blen(V2), S.blen(V1), Ta.d8(Ez), l1, l0))
  +eE = Equal.trans(Nat, Ta.d8(Ez), Ta.d8(Nat.add(Pa2, M2)), Nat.add(Ta.d8(Pa2), Ta.d8(M2)), Equal.cong(Nat, Nat, t => Ta.d8(t), Ez, Nat.add(Pa2, M2), Equal.sym(Nat, Nat.add(Pa2, M2), Ez, Z.add.sub(Pa2, Ez, hPE2))), Ta.d8.add(Pa2, M2))
  LECR(C2, Ta.d8(Pa2), Ta.d8(M2), Nt.le.rwb(Nat.add(C2, Ta.d8(M2)), Ta.d8(Ez), Nat.add(Ta.d8(Pa2), Ta.d8(M2)), eE, l2))

# a >= P + K gives a - P >= K
def SUBM(a: Nat, P: Nat, +K: Nat, +h: {Nat.is_lt(a, Nat.add(P, K)) == False{} : Bool}) -> {Nat.is_lt(Nat.sub(a, P), K) == False{} : Bool}:
  match a P:
    case 0n 0n:
      h
    case 1n+(+ap) 0n:
      h
    case 0n 1n+(+pp):
      Nt.clash.ft({Nat.is_lt(Nat.sub(0n, 1n+pp), K) == False{} : Bool}, Equal.sym(Bool, Nat.is_lt(0n, Nat.add(1n+pp, K)), False{}, h))
    case 1n+(+ap) 1n+(+pp):
      SUBM(ap, pp, K, h)

def U8() -> {U32.to_nat(8) == 8n : Nat}:
  {==}

# at the input's end a header runs only up to 8 bytes past it
def P8.go(c: Bool, +p: U32, +n: U32, +av: U32, +e: {U32.is_lt((n + 8 : U32), p) == c : Bool}, +h: {U32.is_le(1, D.pick(c, 0, av)) == True{} : Bool}) -> {U32.is_lt((n + 8 : U32), p) == False{} : Bool}:
  match c:
    case True{}:
      Nt.clash.ft({U32.is_lt((n + 8 : U32), p) == False{} : Bool}, h)
    case False{}:
      e

def P8(+p: U32, +n: U32, +P: Nat, +N: Nat, +hp: {U32.to_nat(p) == P : Nat}, +hn: {U32.to_nat(n) == N : Nat}, +h8: {Nat.is_lt(Nat.add(N, 8n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool},
    +h: {U32.is_le(1, Wh.bud(True{}, p, n)) == True{} : Bool}) -> {Nat.is_lt(P, 1n+Nat.add(N, 8n)) == True{} : Bool}:
  +h0 = Nt.u.nlt((n + 8 : U32), p, P8.go(U32.is_lt((n + 8 : U32), p), p, n, (D.pick(U32.is_lt(p, n), (n - p : U32), 0) + 64 : U32), {==}, h))
  +eN = Equal.trans(Nat, Nat.add(U32.to_nat(n), U32.to_nat(8)), Nat.add(N, U32.to_nat(8)), Nat.add(N, 8n), Equal.cong(Nat, Nat, x => Nat.add(x, U32.to_nat(8)), U32.to_nat(n), N, hn), Equal.cong(Nat, Nat, x => Nat.add(N, x), U32.to_nat(8), 8n, U8()))
  +h8b = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(n), U32.to_nat(8)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(Nat.add(N, 8n), Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, Arr.C4.Nat.up(32n, 1n)), Nat.add(U32.to_nat(n), U32.to_nat(8)), Nat.add(N, 8n), eN), h8)
  +eA = Equal.trans(Nat, U32.to_nat((n + 8 : U32)), Nat.add(U32.to_nat(n), U32.to_nat(8)), Nat.add(N, 8n), Arr.BP.U.add(n, 8, h8b), eN)
  +h1 = Equal.trans(Bool, Nat.is_lt(Nat.add(N, 8n), P), Nat.is_lt(U32.to_nat((n + 8 : U32)), U32.to_nat(p)), False{}, Equal.trans(Bool, Nat.is_lt(Nat.add(N, 8n), P), Nat.is_lt(U32.to_nat((n + 8 : U32)), P), Nat.is_lt(U32.to_nat((n + 8 : U32)), U32.to_nat(p)), Equal.cong(Nat, Bool, x => Nat.is_lt(x, P), Nat.add(N, 8n), U32.to_nat((n + 8 : U32)), Equal.sym(Nat, U32.to_nat((n + 8 : U32)), Nat.add(N, 8n), eA)), Equal.cong(Nat, Bool, x => Nat.is_lt(U32.to_nat((n + 8 : U32)), x), P, U32.to_nat(p), Equal.sym(Nat, U32.to_nat(p), P, hp))), h0)
  Nt.nlt.le(P, Nat.add(N, 8n), h1)

def HXLE() -> {Nat.is_lt(X46, 1n+Nat.mul(587n, 8n)) == True{} : Bool}:
  {==}

def HXK() -> {Nat.is_lt(X46, 1n+Nat.mul(Arr.AR.P2(10n), 8n)) == True{} : Bool}:
  {==}

def K595() -> {Nat.is_lt(595n, 1n+Arr.AR.P2(17n)) == True{} : Bool}:
  {==}

# Exported: the header's view with the budget: mid-stream 1024 bytes past
# the reader, at the input's end at most 8 past N with k past N
def VLH(eof: Bool, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +r: Hb.RS, +hi: {Hb.rinv(r) == True{} : Bool}, +k: Nat, +ek: {Arr.AR.P2(17n) == k : Nat}, +h8: {Nat.is_lt(Nat.add(N, 8n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool},
    +hok: {U32.is_le(D.pick(eof, 1, 1024), Wh.bud(eof, Hb.rpos(r), n)) == True{} : Bool}) -> {Nat.is_lt(S.blen(Hb.rview(RSW, Wr.ew(k, eof, N), r)), X46) == False{} : Bool}:
  match eof:
    case True{}:
      +P = Hb.rP(r)
      +hP = P8(Hb.rpos(r), n, P, N, Hb.ri.P(r, hi), hn, h8, hok)
      +hk = Nt.le.rwb(595n, Arr.AR.P2(17n), k, ek, K595())
      +a1 = Nt.add.le.l(P, Nat.add(N, 8n), 587n, hP)
      +e2 = Arr.C4.Nat.add_assoc(N, 8n, 587n)
      +a2 = Nt.le.rwb(Nat.add(P, 587n), Nat.add(Nat.add(N, 8n), 587n), Nat.add(N, 595n), e2, a1)
      +a3 = Nt.le.trans(Nat.add(P, 587n), Nat.add(N, 595n), Nat.add(N, k), a2, Nt.add.le.r(N, 595n, k, hk))
      +hS = SUBM(Nat.add(N, k), P, 587n, Nt.le.nlt(Nat.add(P, 587n), Nat.add(N, k), a3))
      +SP = Nat.sub(Nat.add(N, k), P)
      +l1 = Wsl.mul.lec(587n, SP, 8n, Nt.nlt.le(587n, SP, hS))
      +l2 = Nt.le.trans(X46, Nat.mul(587n, 8n), Nat.add(Hb.rC(r), Nat.mul(SP, 8n)), HXLE(), Nt.le.trans(Nat.mul(587n, 8n), Nat.mul(SP, 8n), Nat.add(Hb.rC(r), Nat.mul(SP, 8n)), l1, Nt.le.addl(Hb.rC(r), Nat.mul(SP, 8n))))
      +l3 = Nt.le.rwb(X46, Nat.add(Hb.rC(r), Nat.mul(SP, 8n)), S.blen(Hb.rview(RSW, Nat.add(N, k), r)), Equal.sym(Nat, S.blen(Hb.rview(RSW, Nat.add(N, k), r)), Nat.add(Hb.rC(r), Nat.mul(SP, 8n)), Dc.vw.len(RSW, Nat.add(N, k), P, Hb.rC(r), Hb.rbuf(r))), l2)
      Nt.le.nlt(X46, S.blen(Hb.rview(RSW, Nat.add(N, k), r)), l3)
    case False{}:
      +p = Hb.rpos(r)
      +av = D.pick(U32.is_lt(p, n), (n - p : U32), 0)
      +SP = Nat.sub(N, Hb.rP(r))
      +C = Hb.rC(r)
      +V = Hb.rview(RSW, N, r)
      +eS = Equal.trans(Nat, Nat.sub(U32.to_nat(n), U32.to_nat(p)), Nat.sub(N, U32.to_nat(p)), SP,
        Equal.cong(Nat, Nat, y => Nat.sub(y, U32.to_nat(p)), U32.to_nat(n), N, hn),
        Equal.cong(Nat, Nat, y => Nat.sub(N, y), U32.to_nat(p), Hb.rP(r), Hb.ri.P(r, hi)))
      +hB = Nt.le.rwb(U32.to_nat(av), Nat.sub(U32.to_nat(n), U32.to_nat(p)), SP, eS, Wr.BUD(p, n))
      +h0 = Nt.not.t(Nat.is_lt(U32.to_nat(av), U32.to_nat(1024)), Equal.trans(Bool, True{}, U32.is_le(1024, av), Bool.not(Nat.is_lt(U32.to_nat(av), U32.to_nat(1024))), Equal.sym(Bool, U32.is_le(1024, av), True{}, hok), Arr.BP.U.le(1024, av)))
      +h1 = Nt.le.rw(Arr.AR.P2(10n), U32.to_nat(1024), U32.to_nat(av), Equal.sym(Nat, U32.to_nat(1024), Arr.AR.P2(10n), Wh.e1024()), Nt.nlt.le(U32.to_nat(1024), U32.to_nat(av), h0))
      +l1 = Nt.le.trans(X46, Nat.mul(Arr.AR.P2(10n), 8n), Nat.mul(SP, 8n), HXK(), Wsl.mul.lec(Arr.AR.P2(10n), SP, 8n, Nt.le.trans(Arr.AR.P2(10n), U32.to_nat(av), SP, h1, hB)))
      +l2 = Nt.le.trans(X46, Nat.mul(SP, 8n), Nat.add(C, Nat.mul(SP, 8n)), l1, Nt.le.addl(C, Nat.mul(SP, 8n)))
      +l3 = Nt.le.rwb(X46, Nat.add(C, Nat.mul(SP, 8n)), S.blen(V), Equal.sym(Nat, S.blen(V), Nat.add(C, Nat.mul(SP, 8n)), Dc.vw.len(RSW, N, Hb.rP(r), C, Hb.rbuf(r))), l2)
      Nt.le.nlt(X46, S.blen(V), l3)
"""))

# the fixed tables' description
DUF = "S5r.DU{dF1, FL, lf, 288, dF2, FD, ld, 30, fin}"
DUS = "S5r.DU{dF1, FL, St.fixlit(), 288, dF2, FD, St.fixdst(), 30, fin}"
R3 = "Hb.rk(" + RSW + ", 3n, 3n, r)"
SUF = "Ws.SU{" + R3 + ", lf, ld, [], fin, o, fs, ps, dF1, FL, 288, dF2, FD, 30}"
WZF = WZ("I", "N", "n", "os", "pos", SUF, "Ws.KL{}")
hd.append(sub_rs("""
# Headers with the budget
# -----------------------

# a fixed block's header: its 3 bits; the slice is in the block (the fixed
# tables), RT there gives RT here (s5bk's BF)
def SLHF(""" + SLPX(SHF, SHP_) + ", " + HXP + """, +fin: Bool, +R: List<&2, Bool>, +hR: {Nat.is_lt(S.blen(R), 128n) == False{} : Bool}, +hv3: {Hb.rview(RSW, EWV, r) == S.app(S.bitsn(3n, Hb.hfx(fin)), R) : List<&2, Bool>}) -> """ + RTS("I", "L", SHF) + """:
  match j:
    case JW{""" + JF + """}:
      +eqW = Fh.WFXg(d, hd, 29n, {==}, RSW, hl, n, hn2, EWV, hEd, r, hr, fin, R, hR, hv3, OUTA, pos)
      +eqH = Equal.cong(D.Hs, W.Wz, x => W.Wz{Hb.BR(d, RSW, n, """ + R3 + """), OUTA, pos, W.PHuf{x}, fin}, D.fixed_rich(), D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})}, hh)
      +eqA = Equal.trans(W.Wz, """ + SLC_OF(SHF) + """, """ + SHT + """, """ + WZF + """, e1, Equal.trans(W.Wz, """ + SHT + """, W.Wz{Hb.BR(d, RSW, n, """ + R3 + """), OUTA, pos, W.PHuf{D.fixed_rich()}, fin}, """ + WZF + """, eqW, eqH))
      +hv2 = DDE(p, """ + AFT(RUN("q", SLC_OF(SHF))) + """, """ + AFT(RUN("q", WZF)) + """, Equal.cong(W.Wz, Wd.Ds, y => """ + AFT(RUN("q", "y")) + """, """ + SLC_OF(SHF) + """, """ + WZF + """, eqA), z, zn, cin, lim, hv)
      +h128 = V6.GE.tr(S.blen(Hb.rview(RSW, EWV, r)), X46, 128n, hV, {==})
      +h131 = V6.GE.tr(S.blen(Hb.rview(RSW, EWV, r)), X46, 131n, hV, {==})
      +hr3 = Sh1.SHB.ig(d, hd, 29n, {==}, RSW, hl, n, hn2, EWV, hEd, r, hr, h131)
      +hvb = Equal.trans(List<&2, Bool>, Hb.rview(RSW, EWV, r), S.app(S.bitsn(3n, Hb.hfx(fin)), R), S.app([fin, True{}, False{}], R), hv3, Equal.cong(List<&2, Bool>, List<&2, Bool>, x => S.app(x, R), S.bitsn(3n, Hb.hfx(fin)), [fin, True{}, False{}], Hb.hfx.bits(fin)))
      +eR = Tr.HV3(RSW, EWV, r, hr, h128, fin, True{}, False{}, R, hvb)
      +hR3 = Equal.trans(Bool, Nat.is_lt(S.blen(Hb.rview(RSW, EWV, """ + R3 + """)), 128n), Nat.is_lt(S.blen(R), 128n), False{}, Equal.cong(List<&2, Bool>, Bool, x => Nat.is_lt(S.blen(x), 128n), Hb.rview(RSW, EWV, """ + R3 + """), R, Equal.sym(List<&2, Bool>, R, Hb.rview(RSW, EWV, """ + R3 + """), eR)), hR)
      +hP3 = Wr.PIN(RSW, EWV, Hb.rP(""" + R3 + """), Hb.rC(""" + R3 + """), Hb.rbuf(""" + R3 + """), Hb.ri.c33(""" + R3 + """, hr3), hR3)
      +hvw = Equal.trans(List<&2, Bool>, Hb.rview(RSW, EWV, r), S.app([fin, True{}, False{}], R), S.app([fin, True{}, False{}], Hb.rview(RSW, EWV, """ + R3 + """)), hvb, Equal.cong(List<&2, Bool>, List<&2, Bool>, x => S.app([fin, True{}, False{}], x), R, Hb.rview(RSW, EWV, """ + R3 + """), eR))
      +hX = Tr.HT(eof, z, k, I, N, HEO(eof, Nat.is_eq(Nat.add(I, N), Pk.lenn(z)), hE), hzI, Hb.rP(r), Hb.rC(r), Hb.rbuf(r), Wh.HPX(k, eof, N, Hb.rP(r), Nt.nlt.le(Hb.rP(r), EWV, hPw)), Hb.rP(""" + R3 + """), Hb.rC(""" + R3 + """), Hb.rbuf(""" + R3 + """), Wh.HPX(k, eof, N, Hb.rP(""" + R3 + """), Nt.nlt.le(Hb.rP(""" + R3 + """), EWV, hP3)), [fin, True{}, False{}], hvw)
      +hPa = PEZ(eof, z, k, I, N, Hb.rP(r), hzI, hE, hPw)
      +hPa3 = PEZ(eof, z, k, I, N, Hb.rP(""" + R3 + """), hzI, hE, hP3)
      +hC3 = C8V(z, k, Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r), [fin, True{}, False{}], Nat.add(I, Hb.rP(""" + R3 + """)), Hb.rC(""" + R3 + """), Hb.rbuf(""" + R3 + """), hX, hC8, hPa, hPa3)
      t = ih(os, pos, """ + SUF + """, Ws.KL{}, L, JW{hn, hi, hzI, hE, hNB, mf, hr3, hat, hO, hC3, hP3, (hF1, hF2), {==}}, hL, hv2, rec)
      +eD = Equal.trans(S5r.SD, """ + DUF + """, S5r.DU{dF1, FL, St.fixlit(), 288, dF2, FD, ld, 30, fin}, """ + DUS + """, Equal.cong(List<&2, Nat>, S5r.SD, x => S5r.DU{dF1, FL, x, 288, dF2, FD, ld, 30, fin}, lf, St.fixlit(), Equal.sym(List<&2, Nat>, St.fixlit(), lf, ef)), Equal.cong(List<&2, Nat>, S5r.SD, x => S5r.DU{dF1, FL, St.fixlit(), 288, dF2, FD, x, 30, fin}, ld, St.fixdst(), Equal.sym(List<&2, Nat>, St.fixdst(), ld, ed)))
      t2 = J.TRD(z, k, zn, Q, Nat.add(I, Hb.rP(""" + R3 + """)), Hb.rC(""" + R3 + """), Hb.rbuf(""" + R3 + """), L, """ + DUF + """, """ + DUS + """, eD, t)
      Bk.BF(z, k, zn, Q, Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r), Nat.add(I, Hb.rP(""" + R3 + """)), Hb.rC(""" + R3 + """), Hb.rbuf(""" + R3 + """), L, dF1, FL, 288, dF2, FD, 30, fin, hX, hC8, hPa, t2)
"""))

# the dynamic header's six pieces in front of x, nested and flat
DYP = ["[fin, False{}, True{}]", "S.bitsn(5n, U32.from_nat(Nat.sub(nl, 257n)))", "S.bitsn(5n, U32.from_nat(Nat.sub(nd, 1n)))", "S.bitsn(4n, U32.from_nat(Nat.sub(nc, 4n)))", "St.enccl(nc, 0n, cl)", "St.encr(cl, rle)"]
def nest(ps, x):
  for a in reversed(ps):
    x = "S.app(" + a + ", " + x + ")"
  return x
def flat(ps):
  x = ps[-1]
  for a in reversed(ps[:-1]):
    x = "S.app(" + a + ", " + x + ")"
  return x
def nst_def(n):
  vs = ["a%d" % i for i in range(n)]
  ps = ", ".join("+" + v + ": List<&2, Bool>" for v in vs)
  lhs = "S.app(" + flat(vs) + ", x)"
  rhs = nest(vs, "x")
  if n == 2:
    body = "RB.app.assoc(a0, a1, x)"
  else:
    rest = vs[1:]
    mid = "S.app(a0, S.app(" + flat(rest) + ", x))"
    body = ("Equal.trans(List<&2, Bool>, " + lhs + ", " + mid + ", " + rhs + ", RB.app.assoc(a0, " + flat(rest) + ", x), "
      "Equal.cong(List<&2, Bool>, List<&2, Bool>, w => S.app(a0, w), S.app(" + flat(rest) + ", x), " + nest(rest, "x") + ", NST%d(%s, x)))" % (n - 1, ", ".join(rest)))
  return "def NST%d(%s, +x: List<&2, Bool>) -> {%s == %s : List<&2, Bool>}:\n  %s\n\n" % (n, ps, lhs, rhs, body)
hd.append("""
# a nested prefix is the flat prefix's append
""" + "".join(nst_def(n) for n in range(2, 7)))

R6 = "Hd.rlR(Hd.ann(rle), RSW, cl, Hd.clr(nc, RSW, Hb.rk(RSW, 4n, 4n, Hb.rk(RSW, 5n, 5n, Hb.rk(RSW, 5n, 5n, Hb.rk(RSW, 3n, 3n, r))))))"
NU1 = "(U32.from_nat(Nat.sub(nl, 257n)) + 257 : U32)"
NU2 = "(U32.from_nat(Nat.sub(nd, 1n)) + 1 : U32)"
T1 = "Hh.Tr(9n, Hd.rlS(Hd.ann(rle), [], 0))"
T2 = "Hh.Tr(5n, Hh.spf(U32.to_nat(" + NU2 + "), 9n, " + T1 + ", [], U32.to_nat(" + NU1 + ")))"
SUD = "Ws.SU{" + R6 + ", lit, dst, [], fin, o, fs, ps, 9n, " + T1 + ", " + NU1 + ", 5n, " + T2 + ", " + NU2 + "}"
WZD = WZ("I", "N", "n", "os", "pos", SUD, "Ws.KL{}")
DYA = "d, hd, 29n, {==}, RSW, hl, n, hn2, EWV, hEd, r, hr, Q, hQ, fin, nl, nd, nc, cl, rle, lit, dst, rest, hR, hvd, hwd"
FP = flat(DYP)
hd.append(sub_rs("""
# a dynamic block's header: 3 bits, the counts, the code lengths' code and
# the run lengths; the slice is in the block (its built tables), RT there
# gives RT here (s5bk's BD)
def SLHD(""" + SLPX(SHF, SHP_) + ", " + HXP + """, +fin: Bool, +nl: Nat, +nd: Nat, +nc: Nat, +cl: List<&2, Nat>, +rle: List<&2, St.Rt>, +lit: List<&2, Nat>, +dst: List<&2, Nat>, +rest: List<&2, Bool>, +hR: {Nat.is_lt(S.blen(rest), 128n) == False{} : Bool}, +hvd: {Hb.rview(RSW, EWV, r) == """ + nest(DYP, "rest") + """ : List<&2, Bool>}, +hwd: {Hd.dbw(nl, nd, nc, cl, rle, lit, dst, Q) == True{} : Bool}, +h287: {Nat.is_lt(nl, 287n) == True{} : Bool}, +hr16: {St.r16(rle) == True{} : Bool}) -> """ + RTS("I", "L", SHF) + """:
  match j:
    case JW{""" + JF + """}:
      +eqW = Wdy.WDHg(d, hd, 29n, {==}, RSW, hl, n, hn2, EWV, hEd, r, hr, e, os, pos, Q, hQ, fin, nl, nd, nc, cl, rle, lit, dst, rest, hR, hvd, hwd, h287, hr16)
      +eqA = Equal.trans(W.Wz, """ + SLC_OF(SHF) + """, """ + SHT + """, """ + WZD + """, e1, eqW)
      +hv2 = DDE(p, """ + AFT(RUN("q", SLC_OF(SHF))) + """, """ + AFT(RUN("q", WZD)) + """, Equal.cong(W.Wz, Wd.Ds, y => """ + AFT(RUN("q", "y")) + """, """ + SLC_OF(SHF) + """, """ + WZD + """, eqA), z, zn, cin, lim, hv)
      +hr6 = Wdy.WDH.ig(""" + DYA + """)
      +eR = Wdy.WDH.vg(""" + DYA + """)
      +hR6 = Equal.trans(Bool, Nat.is_lt(S.blen(Hb.rview(RSW, EWV, """ + R6 + """)), 128n), Nat.is_lt(S.blen(rest), 128n), False{}, Equal.cong(List<&2, Bool>, Bool, x => Nat.is_lt(S.blen(x), 128n), Hb.rview(RSW, EWV, """ + R6 + """), rest, eR), hR)
      +hP6 = Wr.PIN(RSW, EWV, Hb.rP(""" + R6 + """), Hb.rC(""" + R6 + """), Hb.rbuf(""" + R6 + """), Hb.ri.c33(""" + R6 + """, hr6), hR6)
      +hvn = Equal.trans(List<&2, Bool>, Hb.rview(RSW, EWV, r), """ + nest(DYP, "rest") + """, """ + nest(DYP, "Hb.rview(RSW, EWV, " + R6 + ")") + """, hvd, Equal.cong(List<&2, Bool>, List<&2, Bool>, x => """ + nest(DYP, "x") + """, rest, Hb.rview(RSW, EWV, """ + R6 + """), Equal.sym(List<&2, Bool>, Hb.rview(RSW, EWV, """ + R6 + """), rest, eR)))
      +hvw = Equal.trans(List<&2, Bool>, Hb.rview(RSW, EWV, r), """ + nest(DYP, "Hb.rview(RSW, EWV, " + R6 + ")") + """, S.app(""" + FP + """, Hb.rview(RSW, EWV, """ + R6 + """)), hvn, Equal.sym(List<&2, Bool>, S.app(""" + FP + """, Hb.rview(RSW, EWV, """ + R6 + """)), """ + nest(DYP, "Hb.rview(RSW, EWV, " + R6 + ")") + """, NST6(""" + ", ".join(DYP) + """, Hb.rview(RSW, EWV, """ + R6 + """))))
      +hX = Tr.HT(eof, z, k, I, N, HEO(eof, Nat.is_eq(Nat.add(I, N), Pk.lenn(z)), hE), hzI, Hb.rP(r), Hb.rC(r), Hb.rbuf(r), Wh.HPX(k, eof, N, Hb.rP(r), Nt.nlt.le(Hb.rP(r), EWV, hPw)), Hb.rP(""" + R6 + """), Hb.rC(""" + R6 + """), Hb.rbuf(""" + R6 + """), Wh.HPX(k, eof, N, Hb.rP(""" + R6 + """), Nt.nlt.le(Hb.rP(""" + R6 + """), EWV, hP6)), """ + FP + """, hvw)
      +ZV6 = S5r.zv(z, k, Nat.add(I, Hb.rP(""" + R6 + """)), Hb.rC(""" + R6 + """), Hb.rbuf(""" + R6 + """))
      +hXn = Equal.trans(List<&2, Bool>, S5r.zv(z, k, Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r)), S.app(""" + FP + """, ZV6), """ + nest(DYP, "ZV6") + """, hX, NST6(""" + ", ".join(DYP) + """, ZV6))
      +hPa = PEZ(eof, z, k, I, N, Hb.rP(r), hzI, hE, hPw)
      +hPa6 = PEZ(eof, z, k, I, N, Hb.rP(""" + R6 + """), hzI, hE, hP6)
      +hC6 = C8V(z, k, Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r), """ + FP + """, Nat.add(I, Hb.rP(""" + R6 + """)), Hb.rC(""" + R6 + """), Hb.rbuf(""" + R6 + """), hX, hC8, hPa, hPa6)
      +hT1 = Wdy.WDH.tlg(""" + DYA + """)
      +hT2 = Wdy.WDH.tdg(""" + DYA + """)
      t = ih(os, pos, """ + SUD + """, Ws.KL{}, L, JW{hn, hi, hzI, hE, hNB, mf, hr6, hat, hO, hC6, hP6, (hT1, hT2), {==}}, hL, hv2, rec)
      Bk.BD(z, k, zn, Q, Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r), Nat.add(I, Hb.rP(""" + R6 + """)), Hb.rC(""" + R6 + """), Hb.rbuf(""" + R6 + """), L, 9n, """ + T1 + """, """ + NU1 + """, 5n, """ + T2 + """, """ + NU2 + """, fin, nl, nd, nc, cl, rle, lit, dst, hXn, hwd, h287, hr16, hC8, hPa, t)
"""))

# the stored header's pieces
O1 = "So.o1(RSW, Hb.rpos(R3), Hb.rbuf(R3), Hb.rcnt(R3), Hb.rP(R3), Hb.rC(R3))"
O2 = "So.o2(RSW, Hb.rpos(R3), Hb.rbuf(R3), Hb.rcnt(R3), Hb.rP(R3), Hb.rC(R3))"
SLN = "So.slen(RSW, Hb.rpos(R3), Hb.rbuf(R3), Hb.rcnt(R3), Hb.rP(R3), Hb.rC(R3))"
NLN = "U32.and(Rd.mbuf(" + O2 + "), Rd.mask(16n))"
P2S = "Rd.mP(" + O2 + ")"
PBS = "S.bitsn(U32.to_nat(U32.mod(Hb.rcnt(R3), 8)), Hb.rbuf(R3))"
SGS = "S.bbits(So.seg2(RSW, EWV, " + P2S + "))"
STP = ["[fin, False{}, False{}]", PBS, "S.bitsn(16n, " + SLN + ")", "S.bitsn(16n, " + NLN + ")"]
BR3 = "D.Br{Arr.AR.toArr(Pk.packr(d, RSW)), Rd.mpos(" + O2 + "), n, 0, 0}"
RS2 = "Hb.RS{Rd.mpos(" + O2 + "), 0, 0, " + P2S + ", 0n}"
SH2 = "Ws.SH{" + RS2 + ", o, fs, ps, fin}"
SS2 = "Ws.SS{Rd.mpos(" + O2 + "), " + P2S + ", [], fin, o, fs, ps, " + SLN + "}"
ZV2 = "S5r.zv(z, k, Nat.add(I, " + P2S + "), 0n, 0)"
WHG = "W.wh_go(c, " + BR3 + ", OUTA, pos, " + SLN + ", fin)"
# the facts both stored cases take
STF = ("+hi3: {Hb.rinv(" + RS2 + ") == True{} : Bool}, +hP2w: {Nat.is_lt(EWV, " + P2S + ") == False{} : Bool}, "
  "+hval: {S.val(S.bitsn(16n, " + SLN + ")) == U32.to_nat(" + SLN + ") : Nat}, +hN: {" + NLN + " == U32.xor(" + SLN + ", 65535) : U32}, +hPb: {Nat.is_lt(S.blen(" + PBS + "), 8n) == True{} : Bool}, "
  "+hv0: {S5r.zv(z, k, Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r)) == " + nest(STP, ZV2) + " : List<&2, Bool>}, +hPa: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), Nat.add(I, Hb.rP(r))) == False{} : Bool}, +hPa2: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), k), Nat.add(I, " + P2S + ")) == False{} : Bool}")
STA = "hi3, hP2w, hval, hN, hPb, hv0, hPa, hPa2"
hd.append(sub_rs("""
# a 16-bit value with no higher bits reads back
def V16(+x: U32, +hz: {U32.shrn(x, 16n) == 0 : U32}) -> {S.val(S.bitsn(16n, x)) == U32.to_nat(x) : Nat}:
  Equal.trans(Nat, S.val(S.bitsn(16n, x)), S.val(S.app(S.bitsn(16n, x), S.zeros(16n))), U32.to_nat(x),
    Equal.sym(Nat, S.val(S.app(S.bitsn(16n, x), S.zeros(16n))), S.val(S.bitsn(16n, x)), RB.val.zeros(S.bitsn(16n, x), 16n)),
    Equal.trans(Nat, S.val(S.app(S.bitsn(16n, x), S.zeros(16n))), S.val(S.bitsn(32n, x)), U32.to_nat(x),
      Equal.cong(List<&2, Bool>, Nat, l => S.val(l), S.app(S.bitsn(16n, x), S.zeros(16n)), S.bitsn(32n, x), Equal.sym(List<&2, Bool>, S.bitsn(Nat.add(16n, 16n), x), S.app(S.bitsn(16n, x), S.zeros(16n)), RB.hi(16n, 16n, x, hz))),
      RB.val.u32(x)))

# a stored header read, NLEN right: LEN 0 goes to the next header (s5bk's
# BSZ), else to the bytes (BSH)
def SLHT.g(c: Bool, """ + SLPX(SHF, SHP_) + ", " + HXP + """, +fin: Bool, """ + STF + """, +ec: {U32.is_eq(""" + SLN + """, 0) == c : Bool}, +eo: {""" + SLC_OF(SHF) + """ == """ + WHG + """ : W.Wz}) -> """ + RTS("I", "L", SHF) + """:
  match c:
    case True{}:
      match j:
        case JW{""" + JF + """}:
          +hv2 = DDE(p, """ + AFT(RUN("q", SLC_OF(SHF))) + """, """ + AFT(RUN("q", WZ("I", "N", "n", "os", "pos", SH2, "Ws.KL{}"))) + """, Equal.cong(W.Wz, Wd.Ds, y => """ + AFT(RUN("q", "y")) + """, """ + SLC_OF(SHF) + """, """ + WZ("I", "N", "n", "os", "pos", SH2, "Ws.KL{}") + """, eo), z, zn, cin, lim, hv)
          t = ih(os, pos, """ + SH2 + """, Ws.KL{}, L, JW{hn, hi, hzI, hE, hNB, mf, hi3, hat, hO, {==}, hP2w, {==}, {==}}, hL, hv2, rec)
          Bk.BSZ(z, k, zn, Q, Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r), Nat.add(I, """ + P2S + """), L, fin, """ + SLN + """, """ + NLN + """, """ + PBS + """, Nt.ueq(""" + SLN + """, 0, ec), hval, hN, hPb, hv0, hC8, hPa, hPa2, t)
    case False{}:
      match j:
        case JW{""" + JF + """}:
          +hv2 = DDE(p, """ + AFT(RUN("q", SLC_OF(SHF))) + """, """ + AFT(RUN("q", WZ("I", "N", "n", "os", "pos", SS2, "Ws.KL{}"))) + """, Equal.cong(W.Wz, Wd.Ds, y => """ + AFT(RUN("q", "y")) + """, """ + SLC_OF(SHF) + """, """ + WZ("I", "N", "n", "os", "pos", SS2, "Ws.KL{}") + """, eo), z, zn, cin, lim, hv)
          t = ih(os, pos, """ + SS2 + """, Ws.KL{}, L, JW{hn, hi, hzI, hE, hNB, mf, hi3, hat, hO, {==}, hP2w, ec, {==}}, hL, hv2, rec)
          Bk.BSH(z, k, zn, Q, Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r), Nat.add(I, """ + P2S + """), L, fin, """ + SLN + """, """ + NLN + """, """ + PBS + """, hval, hN, hPb, hv0, hC8, hPa, hPa2, t)

# the stored header past its 3 bits: NLEN wrong (bad) or right
def SLHT.s(""" + SLPX(SHF, SHP_) + ", " + HXP + """, +fin: Bool, +R: List<&2, Bool>, +hR: {Nat.is_lt(S.blen(R), 128n) == False{} : Bool}, +hes: {""" + SHT + """ == W.wh_stored(D.br_bitsx(16n, D.br_align(Hb.BR(d, RSW, n, """ + R3 + """))), OUTA, pos, fin) : W.Wz}, +hr3: {Hb.rinv(""" + R3 + """) == True{} : Bool}, +hR3: {Nat.is_lt(S.blen(Hb.rview(RSW, EWV, """ + R3 + """)), 128n) == False{} : Bool}, +eR: {R == Hb.rview(RSW, EWV, """ + R3 + """) : List<&2, Bool>}, +hvb: {Hb.rview(RSW, EWV, r) == S.app([fin, False{}, False{}], R) : List<&2, Bool>}, sd: Sh1.SD<""" + SLN + """, """ + NLN + """, """ + BR3 + """, OUTA, pos, fin, W.wh_stored(D.br_bitsx(16n, D.br_align(Hb.BR(d, RSW, n, """ + R3 + """))), OUTA, pos, fin)>) -> """ + RTS("I", "L", SHF) + """:
  match j:
    case JW{""" + JF + """}:
      match sd:
        case Sh1.SBad{+hN, +he2}:
          +eb = Equal.trans(W.Wz, """ + SLC_OF(SHF) + """, """ + SHT + """, W.bad(""" + BR3 + """, OUTA, pos), e1, Equal.trans(W.Wz, """ + SHT + """, W.wh_stored(D.br_bitsx(16n, D.br_align(Hb.BR(d, RSW, n, """ + R3 + """))), OUTA, pos, fin), W.bad(""" + BR3 + """, OUTA, pos), hes, he2))
          Sh.BADR(""" + RTS("I", "L", SHF) + """, q, p, """ + BR3 + """, OUTA, pos, inb, eof, z, zn, cin, ss, base, acc, lim, DDE(p, """ + AFT(RUN("q", SLC_OF(SHF))) + """, """ + AFT(RUN("q", "W.bad(" + BR3 + ", OUTA, pos)")) + """, Equal.cong(W.Wz, Wd.Ds, y => """ + AFT(RUN("q", "y")) + """, """ + SLC_OF(SHF) + """, W.bad(""" + BR3 + """, OUTA, pos), eb), z, zn, cin, lim, hv))
        case Sh1.SOk{+hN, +he2}:
          +eo = Equal.trans(W.Wz, """ + SLC_OF(SHF) + """, """ + SHT + """, """ + WHG.replace("W.wh_go(c,", "W.wh_go(U32.is_eq(" + SLN + ", 0),") + """, e1, Equal.trans(W.Wz, """ + SHT + """, W.wh_stored(D.br_bitsx(16n, D.br_align(Hb.BR(d, RSW, n, """ + R3 + """))), OUTA, pos, fin), """ + WHG.replace("W.wh_go(c,", "W.wh_go(U32.is_eq(" + SLN + ", 0),") + """, hes, he2))
          +ev = Sh1.SST.v(RSW, EWV, """ + R3 + """, hr3, hR3)
          +hvn = Equal.trans(List<&2, Bool>, Hb.rview(RSW, EWV, r), S.app([fin, False{}, False{}], R), """ + nest(STP, SGS) + """, hvb, Equal.cong(List<&2, Bool>, List<&2, Bool>, x => S.app([fin, False{}, False{}], x), R, """ + nest(STP[1:], SGS) + """, Equal.trans(List<&2, Bool>, R, Hb.rview(RSW, EWV, """ + R3 + """), """ + nest(STP[1:], SGS) + """, eR, ev)))
          +hvw = Equal.trans(List<&2, Bool>, Hb.rview(RSW, EWV, r), """ + nest(STP, SGS) + """, S.app(""" + flat(STP) + """, """ + SGS + """), hvn, Equal.sym(List<&2, Bool>, S.app(""" + flat(STP) + """, """ + SGS + """), """ + nest(STP, SGS) + """, NST4(""" + ", ".join(STP) + """, """ + SGS + """)))
          +sb = Sh1.SST.b(29n, RSW, EWV, hEd, """ + R3 + """, hr3, hR3)
          +a1 = Sh1.SST.a(RSW, """ + R3 + """)
          +adv2 = Rd.rbx.adv(RSW, Rd.mpos(""" + O1 + """), U32.shrn(Rd.mbuf(""" + O1 + """), 16n), (Rd.mcnt(""" + O1 + """) - U32.from_nat(16n) : U32), 16n, Rd.mP(""" + O1 + """), Nat.sub(Rd.mC(""" + O1 + """), 16n))
          +hP2E = Nt.le.trans(""" + P2S + """, Nat.add(4n, Rd.mP(""" + O1 + """)), EWV, adv2, Nt.le.trans(Nat.add(4n, Rd.mP(""" + O1 + """)), Nat.add(8n, Hb.rP(""" + R3 + """)), EWV, a1, sb))
          +hP2w = Nt.le.nlt(""" + P2S + """, EWV, hP2E)
          +hX = Tr.HT(eof, z, k, I, N, HEO(eof, Nat.is_eq(Nat.add(I, N), Pk.lenn(z)), hE), hzI, Hb.rP(r), Hb.rC(r), Hb.rbuf(r), Wh.HPX(k, eof, N, Hb.rP(r), Nt.nlt.le(Hb.rP(r), EWV, hPw)), """ + P2S + """, 0n, 0, Wh.HPX(k, eof, N, """ + P2S + """, hP2E), """ + flat(STP) + """, hvw)
          +hv0 = Equal.trans(List<&2, Bool>, S5r.zv(z, k, Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r)), S.app(""" + flat(STP) + """, """ + ZV2 + """), """ + nest(STP, ZV2) + """, hX, NST4(""" + ", ".join(STP) + """, """ + ZV2 + """))
          +hPa = PEZ(eof, z, k, I, N, Hb.rP(r), hzI, hE, hPw)
          +hPa2 = PEZ(eof, z, k, I, N, """ + P2S + """, hzI, hE, hP2w)
          +hpo = Sh1.SST.p(29n, {==}, RSW, EWV, hEd, """ + R3 + """, hr3, hR3)
          +hi3 = Hb.ri.mk(""" + RS2 + """, hpo, {==}, {==}, {==})
          +hval = V16(""" + SLN + """, Fv.MKZ(Rd.mbuf(""" + O1 + """), 16n, 16n, {==}))
          +hPb = Equal.trans(Bool, Nat.is_lt(S.blen(""" + PBS + """), 8n), Nat.is_lt(U32.to_nat(U32.mod(Hb.rcnt(""" + R3 + """), 8)), 8n), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, 8n), S.blen(""" + PBS + """), U32.to_nat(U32.mod(Hb.rcnt(""" + R3 + """), 8)), RB.bits.len(U32.to_nat(U32.mod(Hb.rcnt(""" + R3 + """), 8)), Hb.rbuf(""" + R3 + """))), Fh.PAD8(Hb.rcnt(""" + R3 + """)))
          SLHT.g(U32.is_eq(""" + SLN + """, 0), q, p, """ + GAX + """, I, N, n, inb, eof, ss, base, acc, os, pos, r, o, fs, ps, L, JW{hn, hi, hzI, hE, hNB, mf, hr, hat, hO, hC8, hPw, hx, hk}, hL, hv, rec, ih, """ + HXA + """, fin, hi3, hP2w, hval, Nt.ueq(""" + NLN + """, U32.xor(""" + SLN + """, 65535), hN), hPb, hv0, hPa, hPa2, {==}, eo)

# a stored block's header: 3 bits, the pad to a byte, LEN, NLEN; NLEN
# wrong: the slice is bad (s5sh's BADR)
def SLHT(""" + SLPX(SHF, SHP_) + ", " + HXP + """, +fin: Bool, +R: List<&2, Bool>, +hR: {Nat.is_lt(S.blen(R), 128n) == False{} : Bool}, +hvs: {Hb.rview(RSW, EWV, r) == S.app(S.bitsn(3n, D.b2u(fin)), R) : List<&2, Bool>}, +hes: {""" + SHT + """ == W.wh_stored(D.br_bitsx(16n, D.br_align(Hb.BR(d, RSW, n, """ + R3 + """))), OUTA, pos, fin) : W.Wz}) -> """ + RTS("I", "L", SHF) + """:
  match j:
    case JW{""" + JF + """}:
      +h128 = V6.GE.tr(S.blen(Hb.rview(RSW, EWV, r)), X46, 128n, hV, {==})
      +h131 = V6.GE.tr(S.blen(Hb.rview(RSW, EWV, r)), X46, 131n, hV, {==})
      +hr3 = Sh1.SHB.ig(d, hd, 29n, {==}, RSW, hl, n, hn2, EWV, hEd, r, hr, h131)
      +hvb = Equal.trans(List<&2, Bool>, Hb.rview(RSW, EWV, r), S.app(S.bitsn(3n, D.b2u(fin)), R), S.app([fin, False{}, False{}], R), hvs, Equal.cong(List<&2, Bool>, List<&2, Bool>, x => S.app(x, R), S.bitsn(3n, D.b2u(fin)), [fin, False{}, False{}], Wh.b2u.b3(fin)))
      +eR = Tr.HV3(RSW, EWV, r, hr, h128, fin, False{}, False{}, R, hvb)
      +hR3 = Equal.trans(Bool, Nat.is_lt(S.blen(Hb.rview(RSW, EWV, """ + R3 +""")), 128n), Nat.is_lt(S.blen(R), 128n), False{}, Equal.cong(List<&2, Bool>, Bool, x => Nat.is_lt(S.blen(x), 128n), Hb.rview(RSW, EWV, """ + R3 + """), R, Equal.sym(List<&2, Bool>, R, Hb.rview(RSW, EWV, """ + R3 + """), eR)), hR)
      SLHT.s(q, p, """ + GAX + """, I, N, n, inb, eof, ss, base, acc, os, pos, r, o, fs, ps, L, JW{hn, hi, hzI, hE, hNB, mf, hr, hat, hO, hC8, hPw, hx, hk}, hL, hv, rec, ih, """ + HXA + """, fin, R, hR, hes, hr3, hR3, eR, hvb, Sh1.SSTg(d, hd, 29n, {==}, RSW, hl, n, hn2, EWV, hEd, """ + R3 + """, hr3, hR3, OUTA, pos, fin))
"""))

SLA = "q, p, " + GAX + ", I, N, n, inb, eof, ss, base, acc, os, pos, r, o, fs, ps, L, j, hL, hv, rec, ih"
hd.append(sub_rs("""
# the header's four answers (sh4's S3T)
def SLHB.t(""" + SLPX(SHF, SHP_) + ", " + HXP + """, x: Sh4.S3T<d, RSW, n, EWV, r, Q, OUTA, pos, """ + SHT + """>) -> """ + RTS("I", "L", SHF) + """:
  match x:
    case Sh4.TBad{br, +hbd}:
      +eb = Equal.trans(W.Wz, """ + SLC_OF(SHF) + """, """ + SHT + """, W.bad(br, OUTA, pos), e1, hbd)
      Sh.BADR(""" + RTS("I", "L", SHF) + """, q, p, br, OUTA, pos, inb, eof, z, zn, cin, ss, base, acc, lim, DDE(p, """ + AFT(RUN("q", SLC_OF(SHF))) + """, """ + AFT(RUN("q", "W.bad(br, OUTA, pos)")) + """, Equal.cong(W.Wz, Wd.Ds, y => """ + AFT(RUN("q", "y")) + """, """ + SLC_OF(SHF) + """, W.bad(br, OUTA, pos), eb), z, zn, cin, lim, hv))
    case Sh4.TSto{+fin, +R, +hR, +hvs, +hes}:
      SLHT(""" + SLA + ", " + HXA + """, fin, R, hR, hvs, hes)
    case Sh4.TFix{+fin, +R, +hR, +hv3}:
      SLHF(""" + SLA + ", " + HXA + """, fin, R, hR, hv3)
    case Sh4.TDyn{+fin, +nl, +nd, +nc, +cl, +rle, +lit, +dst, +rest, +hR, +hvd, +hwd, +h287, +hr16}:
      SLHD(""" + SLA + ", " + HXA + """, fin, nl, nd, nc, cl, rle, lit, dst, rest, hR, hvd, hwd, h287, hr16)

# Exported: a header with its budget (at least 1 byte at the input's end,
# else 1024 past the reader): the view holds a whole header (VLH)
def SLHB(""" + SLPX(SHF, SHP_) + """, +hb: {""" + BUDG + """ == True{} : Bool}) -> """ + RTS("I", "L", SHF) + """:
  match j:
    case JW{""" + JF + """}:
      +hl = HLW(z, I, N, d, hzI, hNB)
      +hn2 = Equal.trans(Nat, U32.to_nat(n), N, Pk.lenn(RSW), hn, Equal.sym(Nat, Pk.lenn(RSW), N, Wr.wlen(z, I, N, hzI)))
      +hEd = HEW(eof, k, N, d, hd29, ek, hNB)
      +h8 = Fcl.HN8(N, d, h2, Equal.trans(Bool, Nat.is_lt(Nat.add(N, 17n), 1n+Lk.Bd(d)), Nat.is_lt(Nat.add(17n, N), 1n+Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, 1n+Lk.Bd(d)), Nat.add(N, 17n), Nat.add(17n, N), Nt.add.comm(N, 17n)), hNB))
      +hV = VLH(eof, z, I, N, n, hn, r, hr, k, ek, h8, hb)
      +e1 = Equal.cong(Bool, W.Wz, c => W.sl_head(c, Hb.BR(d, RSW, n, r), OUTA, pos), """ + BUDG + """, True{}, hb)
      SLHB.t(""" + SLA.replace(", j,", ", JW{hn, hi, hzI, hE, hNB, mf, hr, hat, hO, hC8, hPw, hx, hk},") + """, hl, hn2, hEd, hV, e1, Sh4.S3Hg(d, hd, 29n, {==}, RSW, hl, n, hn2, EWV, hEd, r, hr, Q, hQ, 320n, {==}, hV, OUTA, pos))
"""))

def gen_hd():
  h = SH_HEAD.replace("# Soundness S5, the slice steps (PROOF-PLAN xsd 26): one slice from a live", "# Soundness S5, a header slice with its budget (PROOF-PLAN xsd 27): one slice from a live")
  h = h.replace("import ./s5j.bend as J", "import ./s5j.bend as J\nimport ./s5sh.bend as Sh\nimport ./s5tr.bend as Tr\nimport ./sv6.bend as V6\nimport ./sh1.bend as Sh1\nimport ./sh3.bend as Sh3\nimport ./sh4.bend as Sh4\nimport ./fhd.bend as Fh\nimport ./wdyn.bend as Wdy\nimport ./wslice.bend as Wsl\nimport ./fcall.bend as Fcl\nimport ./decoder.bend as Dc\nimport ./dsz.bend as Z\nimport ./header.bend as Hh\nimport ./hdyn.bend as Hd\nimport ./rbits.bend as RB\nimport ./reader.bend as Rd\nimport ./stored.bend as So\nimport ./fview.bend as Fv")
  return h + qj("".join(hd))

# appended to gen_s5j.py: s5sd.bend, the stored bytes slice
SSS = "Ws.SS{p0, P0, bs, fin, o, fs, ps, left}"
SSP_ = "+p0: U32, +P0: Nat, +bs: List<&2, U32>, +fin: Bool, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +left: U32, "
SSA_ = "p0, P0, bs, fin, o, fs, ps, left"
RS0 = "Hb.RS{p0, 0, 0, P0, 0n}"
BR0 = "D.Br{Arr.AR.toArr(Pk.packr(d, RSW)), p0, n, 0, 0}"
MM = "Wh.sm(eof, p0, n, left, pos, lim)"
MN = "U32.to_nat(" + MM + ")"
MMN = "W.min(left, W.room(pos, lim))"
SAE = "Wh.sa(eof, p0, n)"
RR = "W.room(pos, lim)"
def WSR(c1, c2):
  return "W.ws_run(" + c1 + ", " + c2 + ", " + MM + ", left, " + BR0 + ", OUTA, pos, fin)"
P1 = "Nat.add(P0, " + MN + ")"
PP1 = "So.posc(U32.to_nat(U32.and(" + MM + ", 3)), So.posw(U32.to_nat(U32.shrn(" + MM + ", 2n)), p0))"
AT1 = "So.posc(U32.to_nat(U32.and(" + MM + ", 3)), So.posw(U32.to_nat(U32.shrn(" + MM + ", 2n)), pos))"
OS1 = "So.scp(" + MN + ", os, RSW, P0)"
RS1 = "Hb.RS{" + PP1 + ", 0, 0, " + P1 + ", 0n}"
CP = "Rd.seg(" + MN + ", RSW, P0)"
L1 = "Pk.lenn(St.onto(" + CP + ", S5r.Hc(L)))"
LM = "(left - " + MM + " : U32)"
SH1 = "Ws.SH{" + RS1 + ", o, fs, ps, fin}"
SS1 = "Ws.SS{" + PP1 + ", " + P1 + ", bs, fin, o, fs, ps, " + LM + "}"
WHG1 = "W.wh_go(c3, D.Br{Arr.AR.toArr(Pk.packr(d, RSW)), " + PP1 + ", n, 0, 0}, Arr.AR.toArr(Pk.packr(e, " + OS1 + ")), " + AT1 + ", " + LM + ", fin)"
ZVA = "S5r.zv(z, k, Nat.add(I, P0), 0n, 0)"
ZVB = "S5r.zv(z, k, Nat.add(I, " + P1 + "), 0n, 0)"
SLPS = SLPX(SSS, SSP_)
SLAS = "q, p, " + GAX + ", I, N, n, inb, eof, ss, base, acc, os, pos, " + SSA_ + ", L, j, hL, hv, rec, ih"
JWR = "JW{hn, hi, hzI, hE, hNB, mf, hr, hat, hO, hC8, hPw, hx, hk}"
SDF = ("+hi1: {Hb.rinv(" + RS1 + ") == True{} : Bool}, +hat1: {U32.to_nat(" + AT1 + ") == Pk.lenn(" + OS1 + ") : Nat}, +hO1: " + LE("Pk.lenn(" + OS1 + ")", "U32.to_nat(lim)")
  + ", +hP1w: {Nat.is_lt(EWV, " + P1 + ") == False{} : Bool}, +hL1: " + LE("Pk.lenn(" + OS1 + ")", L1)
  + ", +hv0: {" + ZVA + " == S.app(S.bbits(" + CP + "), " + ZVB + ") : List<&2, Bool>}, +hlc: {U32.to_nat(left) == Nat.add(St.lenb(" + CP + "), U32.to_nat(" + LM + ")) : Nat}")
SDA = "hi1, hat1, hO1, hP1w, hL1, hv0, hlc"
sd = []
sd.append(sub_rs("""
# Small facts
# -----------

def U64c() -> {U32.to_nat(64) == 64n : Nat}:
  {==}

def K64() -> {Nat.is_lt(64n, 1n+Arr.AR.P2(17n)) == True{} : Bool}:
  {==}

# a difference is at most its first term
def SUBL(a: Nat, b: Nat) -> {Nat.is_lt(Nat.sub(a, b), 1n+a) == True{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+(+y):
      {==}
    case 1n+(+x) 0n:
      Nt.le.refl(1n+x)
    case 1n+(+x) 1n+(+y):
      Nt.le.trans(Nat.sub(x, y), x, 1n+x, SUBL(x, y), Nt.le.addl(1n, x))

def NL1(x: Nat, +h: {Nat.is_lt(1n+x, 1n) == True{} : Bool}) -> {False{} == True{} : Bool}:
  match x:
    case 0n:
      h
    case 1n+(+w):
      h

def SADD(c: Nat, y: Nat) -> {Nat.sub(Nat.add(c, y), c) == y : Nat}:
  match c:
    case 0n:
      match y:
        case 0n:
          {==}
        case 1n+(+w):
          {==}
    case 1n+(+c2):
      SADD(c2, y)

# a difference grows with its first term
def SUBLE(P: Nat, N: Nat, E: Nat, +h: {Nat.is_lt(N, 1n+E) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(N, P), 1n+Nat.sub(E, P)) == True{} : Bool}:
  match P N E:
    case 0n 0n 0n:
      h
    case 0n 0n 1n+(+y):
      h
    case 0n 1n+(+x) 0n:
      h
    case 0n 1n+(+x) 1n+(+y):
      h
    case 1n+(+p) 0n 0n:
      {==}
    case 1n+(+p) 0n 1n+(+y):
      {==}
    case 1n+(+p) 1n+(+x) 0n:
      Nt.clash.ft({Nat.is_lt(Nat.sub(x, p), 1n+Nat.sub(0n, 1n+p)) == True{} : Bool}, NL1(x, h))
    case 1n+(+p) 1n+(+x) 1n+(+y):
      SUBLE(p, x, y, h)

# the window view's end is past N
def EWN(eof: Bool, +k: Nat, +N: Nat) -> {Nat.is_lt(N, 1n+EWV) == True{} : Bool}:
  match eof:
    case True{}:
      Nt.le.addr(N, k)
    case False{}:
      Nt.le.refl(N)

# the stored budget's bytes (sa) are within the window: eof's 64 extra
# bytes are taken off again
def SAF(+AV: U32, +X: Nat, +hX: {Nat.is_lt(U32.to_nat(AV), 1n+X) == True{} : Bool}, +hA: {Nat.is_lt(Nat.add(U32.to_nat(AV), 64n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(D.pick(U32.is_lt((AV + 64 : U32), 64), 0, ((AV + 64 : U32) - 64 : U32))), 1n+X) == True{} : Bool}:
  +y = U32.to_nat(AV)
  +A = (AV + 64 : U32)
  +hb = Equal.trans(Bool, Nat.is_lt(Nat.add(y, U32.to_nat(64)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(Nat.add(y, 64n), Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(Nat.add(y, x), Arr.C4.Nat.up(32n, 1n)), U32.to_nat(64), 64n, U64c()), hA)
  +eA = Equal.trans(Nat, U32.to_nat(A), Nat.add(y, U32.to_nat(64)), Nat.add(64n, y), Arr.BP.U.add(AV, 64, hb), Equal.trans(Nat, Nat.add(y, U32.to_nat(64)), Nat.add(y, 64n), Nat.add(64n, y), Equal.cong(Nat, Nat, x => Nat.add(y, x), U32.to_nat(64), 64n, U64c()), Nt.add.comm(y, 64n)))
  +hn = Equal.trans(Bool, Nat.is_lt(U32.to_nat(A), U32.to_nat(64)), Nat.is_lt(Nat.add(64n, y), 64n), False{}, Equal.trans(Bool, Nat.is_lt(U32.to_nat(A), U32.to_nat(64)), Nat.is_lt(Nat.add(64n, y), U32.to_nat(64)), Nat.is_lt(Nat.add(64n, y), 64n), Equal.cong(Nat, Bool, x => Nat.is_lt(x, U32.to_nat(64)), U32.to_nat(A), Nat.add(64n, y), eA), Equal.cong(Nat, Bool, x => Nat.is_lt(Nat.add(64n, y), x), U32.to_nat(64), 64n, U64c())), Nt.le.nlt(64n, Nat.add(64n, y), Nt.le.addr(64n, y)))
  +hl = Equal.trans(Bool, U32.is_lt(A, 64), Nat.is_lt(U32.to_nat(A), U32.to_nat(64)), False{}, Arr.AR.u32.lt(A, 64), hn)
  +eS = Equal.trans(Nat, U32.to_nat((A - 64 : U32)), Nat.sub(U32.to_nat(A), U32.to_nat(64)), y, Arr.BP.U.sub(A, 64, hn), Equal.trans(Nat, Nat.sub(U32.to_nat(A), U32.to_nat(64)), Nat.sub(Nat.add(64n, y), U32.to_nat(64)), y, Equal.cong(Nat, Nat, x => Nat.sub(x, U32.to_nat(64)), U32.to_nat(A), Nat.add(64n, y), eA), Equal.trans(Nat, Nat.sub(Nat.add(64n, y), U32.to_nat(64)), Nat.sub(Nat.add(64n, y), 64n), y, Equal.cong(Nat, Nat, x => Nat.sub(Nat.add(64n, y), x), U32.to_nat(64), 64n, U64c()), SADD(64n, y))))
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(D.pick(U32.is_lt(A, 64), 0, (A - 64 : U32))), 1n+X), Nat.is_lt(U32.to_nat((A - 64 : U32)), 1n+X), True{}, Equal.cong(Bool, Bool, c => Nat.is_lt(U32.to_nat(D.pick(c, 0, (A - 64 : U32))), 1n+X), U32.is_lt(A, 64), False{}, hl),
    Equal.trans(Bool, Nat.is_lt(U32.to_nat((A - 64 : U32)), 1n+X), Nat.is_lt(y, 1n+X), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, 1n+X), U32.to_nat((A - 64 : U32)), y, eS), hX))

def SAB.t(c: Bool, +AV: U32, +X: Nat, +hX: {Nat.is_lt(U32.to_nat(AV), 1n+X) == True{} : Bool}, +hA: {Nat.is_lt(Nat.add(U32.to_nat(AV), 64n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(D.pick(U32.is_lt(D.pick(c, 0, (AV + 64 : U32)), 64), 0, (D.pick(c, 0, (AV + 64 : U32)) - 64 : U32))), 1n+X) == True{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      SAF(AV, X, hX, hA)

# Exported: sa(eof, p, n) <= n - p
def SAB(eof: Bool, +p: U32, +n: U32, +h64: {Nat.is_lt(Nat.add(U32.to_nat(n), 64n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(Wh.sa(eof, p, n)), 1n+Nat.sub(U32.to_nat(n), U32.to_nat(p))) == True{} : Bool}:
  match eof:
    case True{}:
      +AV = D.pick(U32.is_lt(p, n), (n - p : U32), 0)
      +X = Nat.sub(U32.to_nat(n), U32.to_nat(p))
      +hX = Wr.BUD(p, n)
      +hA = Nt.le.lt(Nat.add(U32.to_nat(AV), 64n), Nat.add(U32.to_nat(n), 64n), Arr.C4.Nat.up(32n, 1n), Nt.add.le.l(U32.to_nat(AV), U32.to_nat(n), 64n, Nt.le.trans(U32.to_nat(AV), X, U32.to_nat(n), hX, SUBL(U32.to_nat(n), U32.to_nat(p)))), h64)
      SAB.t(U32.is_lt((n + 8 : U32), p), AV, X, hX, hA)
    case False{}:
      Wr.BUD(p, n)

# min with both sides non-zero is non-zero; min zero with a non-zero left
# side has a zero right side
def MNZ(c: Bool, +a: U32, +b: U32, +e: {U32.is_lt(a, b) == c : Bool}, +ha: {U32.is_eq(a, 0) == False{} : Bool}, +hb: {U32.is_eq(b, 0) == False{} : Bool}) -> {U32.is_eq(D.pick(c, a, b), 0) == False{} : Bool}:
  match c:
    case True{}:
      ha
    case False{}:
      hb

def MZ(c: Bool, +a: U32, +b: U32, +e: {U32.is_lt(a, b) == c : Bool}, +h: {U32.is_eq(D.pick(c, a, b), 0) == True{} : Bool}, +ha: {U32.is_eq(a, 0) == False{} : Bool}) -> {U32.is_eq(b, 0) == True{} : Bool}:
  match c:
    case True{}:
      Nt.clash.ft({U32.is_eq(b, 0) == True{} : Bool}, Equal.trans(Bool, False{}, U32.is_eq(a, 0), True{}, Equal.sym(Bool, U32.is_eq(a, 0), False{}, ha), h))
    case False{}:
      h

# no bytes past the reader mid-stream: fewer than 1024 (kin)
def AVZ(c: Bool, +p: U32, +n: U32, +e: {U32.is_lt(p, n) == c : Bool}, +h: {U32.is_eq(D.pick(c, (n - p : U32), 0), 0) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(U32.to_nat(n), U32.to_nat(p)), 1024n) == True{} : Bool}:
  match c:
    case True{}:
      +hpn = Nt.le.nlt(U32.to_nat(p), U32.to_nat(n), Nt.lt.le1(U32.to_nat(p), U32.to_nat(n), Nt.u.lt(p, n, e)))
      +eS = Equal.trans(Nat, Nat.sub(U32.to_nat(n), U32.to_nat(p)), U32.to_nat((n - p : U32)), 0n, Equal.sym(Nat, U32.to_nat((n - p : U32)), Nat.sub(U32.to_nat(n), U32.to_nat(p)), Arr.BP.U.sub(n, p, hpn)), Equal.cong(U32, Nat, x => U32.to_nat(x), (n - p : U32), 0, Nt.ueq((n - p : U32), 0, h)))
      Equal.trans(Bool, Nat.is_lt(Nat.sub(U32.to_nat(n), U32.to_nat(p)), 1024n), Nat.is_lt(0n, 1024n), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, 1024n), Nat.sub(U32.to_nat(n), U32.to_nat(p)), 0n, eS), {==})
    case False{}:
      +eS = We.SUB0(U32.to_nat(n), U32.to_nat(p), Nt.u.nlt(p, n, e))
      Equal.trans(Bool, Nat.is_lt(Nat.sub(U32.to_nat(n), U32.to_nat(p)), 1024n), Nat.is_lt(0n, 1024n), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, 1024n), Nat.sub(U32.to_nat(n), U32.to_nat(p)), 0n, eS), {==})

# N + 64 < 2^32 (N + 17 <= Bd(d), d < 29)
def N64B(+N: Nat, +d: Nat, +hd29: {Nat.is_lt(d, 29n) == True{} : Bool}, +hNB: {Nat.is_lt(Nat.add(17n, N), 1n+Lk.Bd(d)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(N, 64n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  +a1 = Nt.le.trans(N, Nat.add(17n, N), Lk.Bd(d), Nt.le.addl(17n, N), hNB)
  +a2 = Nt.add.le.l(N, Lk.Bd(d), 64n, a1)
  +a3 = Nt.add.le.r(Lk.Bd(d), 64n, Arr.AR.P2(17n), K64())
  +hB = Nt.lelt(Nat.add(Lk.Bd(d), Arr.AR.P2(17n)), Lk.Bd(29n), Arr.C4.Nat.up(32n, 1n), Nt.lt.le1(Nat.add(Lk.Bd(d), Arr.AR.P2(17n)), Lk.Bd(29n), Fcl.HED(d, 29n, hd29, {==})), Lk.Bd.lt(29n, {==}))
  Nt.le.lt(Nat.add(N, 64n), Nat.add(Lk.Bd(d), Arr.AR.P2(17n)), Arr.C4.Nat.up(32n, 1n), Nt.le.trans(Nat.add(N, 64n), Nat.add(Lk.Bd(d), 64n), Nat.add(Lk.Bd(d), Arr.AR.P2(17n)), a2, a3), hB)
"""))
sd.append(sub_rs("""
# Stored bytes
# ------------

# m > 0 bytes copied: the last ones (s5bk's BCZ, before the next header)
# or more to go (BC)
def SLS.d(c3: Bool, """ + SLPS + ", " + SDF + """, +hz0: {U32.is_eq(left, 0) == False{} : Bool}, +ec: {U32.is_eq(""" + LM + """, 0) == c3 : Bool}, +eo: {""" + SLC_OF(SSS) + " == " + WHG1 + """ : W.Wz}) -> """ + RTS("I", "L", SSS) + """:
  match c3:
    case True{}:
      match j:
        case JW{""" + JF + """}:
          +hv2 = DDE(p, """ + AFT(RUN("q", SLC_OF(SSS))) + """, """ + AFT(RUN("q", WZ("I", "N", "n", OS1, AT1, SH1, "Ws.KL{}"))) + """, Equal.cong(W.Wz, Wd.Ds, y => """ + AFT(RUN("q", "y")) + """, """ + SLC_OF(SSS) + """, """ + WZ("I", "N", "n", OS1, AT1, SH1, "Ws.KL{}") + """, eo), z, zn, cin, lim, hv)
          t = ih(""" + OS1 + ", " + AT1 + ", " + SH1 + ", Ws.KL{}, " + L1 + """, JW{hn, hi, hzI, hE, hNB, mf, hi1, hat1, hO1, {==}, hP1w, {==}, {==}}, hL1, hv2, rec)
          +e0 = Equal.cong(U32, Nat, x => U32.to_nat(x), """ + LM + """, 0, Nt.ueq(""" + LM + """, 0, ec))
          +hlz = Equal.trans(Nat, U32.to_nat(left), Nat.add(St.lenb(""" + CP + """), U32.to_nat(""" + LM + """)), St.lenb(""" + CP + """), hlc, Equal.trans(Nat, Nat.add(St.lenb(""" + CP + """), U32.to_nat(""" + LM + """)), Nat.add(St.lenb(""" + CP + """), 0n), St.lenb(""" + CP + """), Equal.cong(Nat, Nat, x => Nat.add(St.lenb(""" + CP + """), x), U32.to_nat(""" + LM + """), 0n, e0), Nt.add.comm(St.lenb(""" + CP + """), 0n)))
          Bk.BCZ(z, k, zn, Q, Nat.add(I, P0), Nat.add(I, """ + P1 + """), L, fin, left, """ + CP + """, hv0, Bk.BOKS(""" + MN + """, RSW, P0), hlz, hz0, t)
    case False{}:
      match j:
        case JW{""" + JF + """}:
          +hv2 = DDE(p, """ + AFT(RUN("q", SLC_OF(SSS))) + """, """ + AFT(RUN("q", WZ("I", "N", "n", OS1, AT1, SS1, "Ws.KL{}"))) + """, Equal.cong(W.Wz, Wd.Ds, y => """ + AFT(RUN("q", "y")) + """, """ + SLC_OF(SSS) + """, """ + WZ("I", "N", "n", OS1, AT1, SS1, "Ws.KL{}") + """, eo), z, zn, cin, lim, hv)
          t = ih(""" + OS1 + ", " + AT1 + ", " + SS1 + ", Ws.KL{}, " + L1 + """, JW{hn, hi, hzI, hE, hNB, mf, hi1, hat1, hO1, {==}, hP1w, ec, {==}}, hL1, hv2, rec)
          Bk.BC(z, k, zn, Q, Nat.add(I, P0), Nat.add(I, """ + P1 + """), L, fin, left, """ + LM + """, """ + CP + """, hv0, Bk.BOKS(""" + MN + """, RSW, P0), hlc, hz0, t)

# the input short (no byte to copy): at the input's end the drive ends not
# done; mid-stream no byte past the reader (kin)
def SLS.i(eof: Bool, """ + SLPS.replace("+eof: Bool, ", "").replace(", +hv: " + DD("p", AFT(RUN("q", SLC_OF(SSS)))), "") + """, +e1: {U32.is_eq(""" + RR + """, 0) == False{} : Bool}, +e2: {U32.is_eq(""" + MM + """, 0) == True{} : Bool}, +hv1: """ + DD("p", AFT(RUN("q", WZ("I", "N", "n", "os", "pos", SSS, "Ws.KI{}")))) + """, +hv2: """ + DD("p", AFT(WZ("I", "N", "n", "os", "pos", SSS, "Ws.KI{}"))) + """) -> """ + RTS("I", "L", SSS) + """:
  match eof:
    case True{}:
      DNO(""" + RTS("I", "L", SSS) + """, p, acc, U64.zero(), z, zn, cin, lim, hv2)
    case False{}:
      match j:
        case JW{""" + JF + """}:
          +h1 = MNZ(U32.is_lt(left, """ + RR + """), left, """ + RR + """, {==}, hx, e1)
          +h2 = MZ(U32.is_lt(""" + MMN + """, """ + SAE + """), """ + MMN + """, """ + SAE + """, {==}, e2, h1)
          +h3 = AVZ(U32.is_lt(p0, n), p0, n, {==}, h2)
          +hpP = Hb.ri.P(""" + RS0 + """, hr)
          +h4 = Equal.trans(Bool, Nat.is_lt(Nat.sub(N, P0), 1024n), Nat.is_lt(Nat.sub(U32.to_nat(n), U32.to_nat(p0)), 1024n), True{}, Equal.trans(Bool, Nat.is_lt(Nat.sub(N, P0), 1024n), Nat.is_lt(Nat.sub(U32.to_nat(n), P0), 1024n), Nat.is_lt(Nat.sub(U32.to_nat(n), U32.to_nat(p0)), 1024n), Equal.cong(Nat, Bool, x => Nat.is_lt(Nat.sub(x, P0), 1024n), N, U32.to_nat(n), Equal.sym(Nat, U32.to_nat(n), N, hn)), Equal.cong(Nat, Bool, x => Nat.is_lt(Nat.sub(U32.to_nat(n), x), 1024n), P0, U32.to_nat(p0), Equal.sym(Nat, U32.to_nat(p0), P0, hpP))), h3)
          ih(os, pos, """ + SSS + """, Ws.KI{}, L, JW{hn, hi, hzI, hE, hNB, mf, hr, hat, hO, hC8, hPw, hx, h4}, hL, hv1, rec)

# the slice by its two checks: no room (full), no byte (short), else copy
def SLS.r(c1: Bool, c2: Bool, """ + SLPS + """, +e1: {U32.is_eq(""" + RR + """, 0) == c1 : Bool}, +e2: {U32.is_eq(""" + MM + """, 0) == c2 : Bool}, +eo: {""" + SLC_OF(SSS) + " == " + WSR("c1", "c2") + """ : W.Wz}) -> """ + RTS("I", "L", SSS) + """:
  match c1 c2:
    case True{} True{}:
      match j:
        case JW{""" + JF + """}:
          ih(os, pos, """ + SSS + """, Ws.KF{}, L, JW{hn, hi, hzI, hE, hNB, mf, hr, hat, hO, hC8, hPw, hx, {==}}, hL, DDE(p, """ + AFT(RUN("q", SLC_OF(SSS))) + """, """ + AFT(RUN("q", WZ("I", "N", "n", "os", "pos", SSS, "Ws.KF{}"))) + """, Equal.cong(W.Wz, Wd.Ds, y => """ + AFT(RUN("q", "y")) + """, """ + SLC_OF(SSS) + """, """ + WZ("I", "N", "n", "os", "pos", SSS, "Ws.KF{}") + """, eo), z, zn, cin, lim, hv), rec)
    case True{} False{}:
      match j:
        case JW{""" + JF + """}:
          ih(os, pos, """ + SSS + """, Ws.KF{}, L, JW{hn, hi, hzI, hE, hNB, mf, hr, hat, hO, hC8, hPw, hx, {==}}, hL, DDE(p, """ + AFT(RUN("q", SLC_OF(SSS))) + """, """ + AFT(RUN("q", WZ("I", "N", "n", "os", "pos", SSS, "Ws.KF{}"))) + """, Equal.cong(W.Wz, Wd.Ds, y => """ + AFT(RUN("q", "y")) + """, """ + SLC_OF(SSS) + """, """ + WZ("I", "N", "n", "os", "pos", SSS, "Ws.KF{}") + """, eo), z, zn, cin, lim, hv), rec)
    case False{} True{}:
      +hv1 = DDE(p, """ + AFT(RUN("q", SLC_OF(SSS))) + """, """ + AFT(RUN("q", WZ("I", "N", "n", "os", "pos", SSS, "Ws.KI{}"))) + """, Equal.cong(W.Wz, Wd.Ds, y => """ + AFT(RUN("q", "y")) + """, """ + SLC_OF(SSS) + """, """ + WZ("I", "N", "n", "os", "pos", SSS, "Ws.KI{}") + """, eo), z, zn, cin, lim, hv)
      +e3 = Equal.trans(W.Wz, """ + RUN("q", SLC_OF(SSS)) + """, """ + RUN("q", WZ("I", "N", "n", "os", "pos", SSS, "Ws.KI{}")) + """, """ + WZ("I", "N", "n", "os", "pos", SSS, "Ws.KI{}") + """, Equal.cong(W.Wz, W.Wz, x => """ + RUN("q", "x") + """, """ + SLC_OF(SSS) + """, """ + WZ("I", "N", "n", "os", "pos", SSS, "Ws.KI{}") + """, eo), Sh.RSTOP(q, """ + BR0 + """, OUTA, pos, W.PSto{left}, fin, lim, eof, 0))
      +hv2 = DDE(p, """ + AFT(RUN("q", SLC_OF(SSS))) + """, """ + AFT(WZ("I", "N", "n", "os", "pos", SSS, "Ws.KI{}")) + """, Equal.cong(W.Wz, Wd.Ds, y => """ + AFT("y") + """, """ + RUN("q", SLC_OF(SSS)) + """, """ + WZ("I", "N", "n", "os", "pos", SSS, "Ws.KI{}") + """, e3), z, zn, cin, lim, hv)
      SLS.i(eof, """ + SLAS.replace(", eof,", ",").replace(", hv, rec,", ", rec,") + """, e1, e2, hv1, hv2)
    case False{} False{}:
      match j:
        case JW{""" + JF + """}:
          +hpP = Hb.ri.P(""" + RS0 + """, hr)
          +hl = Hdr.HLW(z, I, N, d, hzI, hNB)
          +hN64 = N64B(N, d, hd29, hNB)
          +h64 = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(n), 64n), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(Nat.add(N, 64n), Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(Nat.add(x, 64n), Arr.C4.Nat.up(32n, 1n)), U32.to_nat(n), N, hn), hN64)
          +hMa = Wsl.min.r(""" + MMN + """, """ + SAE + """)
          +hMS0 = Nt.le.trans(""" + MN + """, U32.to_nat(""" + SAE + """), Nat.sub(U32.to_nat(n), U32.to_nat(p0)), hMa, SAB(eof, p0, n, h64))
          +hMS = Nt.le.rwb(""" + MN + """, Nat.sub(U32.to_nat(n), P0), Nat.sub(N, P0), Equal.cong(Nat, Nat, x => Nat.sub(x, P0), U32.to_nat(n), N, hn), Nt.le.rwb(""" + MN + """, Nat.sub(U32.to_nat(n), U32.to_nat(p0)), Nat.sub(U32.to_nat(n), P0), Equal.cong(Nat, Nat, x => Nat.sub(U32.to_nat(n), x), U32.to_nat(p0), P0, hpP), hMS0))
          +hM0 = Wsl.nz(""" + MM + """, e2)
          +hPN = Wh.subM(N, P0, """ + MN + """, Nt.le.nlt(""" + MN + """, Nat.sub(N, P0), hMS), hM0)
          +hPMN = Dc.le.sub(P0, N, """ + MN + """, Nt.le.nlt(""" + MN + """, Nat.sub(N, P0), hMS), hPN)
          +hNE = EWN(eof, k, N)
          +hPM = Nt.le.trans(""" + P1 + """, N, EWV, hPMN, hNE)
          +hP0E = Nt.nlt.le(P0, EWV, hPw)
          +hNd = Nt.lt.le(Nat.add(17n, N), N, Lk.Bd(d), Nt.le.addl(16n, N), hNB)
          +hbi = Nt.le.lt(Nat.add(""" + MN + """, P0), N, Lk.Bd(d), Nt.le.rw(Nat.add(""" + MN + """, P0), """ + P1 + """, N, Nt.add.comm(""" + MN + """, P0), hPMN), hNd)
          +hMr = Nt.le.trans(""" + MN + """, U32.to_nat(""" + MMN + """), U32.to_nat(""" + RR + """), Wsl.min.l(""" + MMN + """, """ + SAE + """), Wsl.min.r(left, """ + RR + """))
          +hMo = Wh.RMG(U32.is_lt(pos, lim), pos, lim, {==}, """ + MN + """, hMr, e1)
          +hMos = Nt.le.rw(Nat.add(""" + MN + """, Pk.lenn(os)), Nat.add(""" + MN + """, U32.to_nat(pos)), U32.to_nat(lim), Equal.cong(Nat, Nat, x => Nat.add(""" + MN + """, x), Pk.lenn(os), U32.to_nat(pos), Equal.sym(Nat, U32.to_nat(pos), Pk.lenn(os), hat)), hMo)
          +hbo = Nt.le.lt(Nat.add(""" + MN + """, Pk.lenn(os)), U32.to_nat(lim), Lk.Bd(e), hMos, Nt.lt.add0(U32.to_nat(lim), Lk.Bd(e), hlim))
          +q3 = Wsl.WSD(d, hd, h2, RSW, hl, n, e, he, h2e, os, p0, pos, fin, """ + MM + """, """ + MN + """, P0, {==}, hpP, hat, hbi, hbo, left)
          +eo2 = Equal.trans(W.Wz, """ + SLC_OF(SSS) + """, """ + WSR("False{}", "False{}") + """, """ + WHG1.replace("W.wh_go(c3,", "W.wh_go(U32.is_eq(" + LM + ", 0),") + """, eo, q3)
          +hp1 = Equal.trans(Nat, U32.to_nat(""" + PP1 + """), Nat.add(""" + MN + """, P0), """ + P1 + """, So.st.end(d, h2, """ + MM + """, """ + MN + """, {==}, p0, P0, hpP, hbi), Nt.add.comm(""" + MN + """, P0))
          +hi1 = Hb.ri.mk(""" + RS1 + """, hp1, {==}, {==}, {==})
          +eos = So.lenn.scp(""" + MN + """, os, RSW, P0)
          +hat1 = Equal.trans(Nat, U32.to_nat(""" + AT1 + """), Nat.add(""" + MN + """, Pk.lenn(os)), Pk.lenn(""" + OS1 + """), So.st.end(e, h2e, """ + MM + """, """ + MN + """, {==}, pos, Pk.lenn(os), hat, hbo), Equal.sym(Nat, Pk.lenn(""" + OS1 + """), Nat.add(""" + MN + """, Pk.lenn(os)), eos))
          +hO1 = Nt.le.rw(Pk.lenn(""" + OS1 + """), Nat.add(""" + MN + """, Pk.lenn(os)), U32.to_nat(lim), eos, hMos)
          +hP1w = Nt.le.nlt(""" + P1 + """, EWV, hPM)
          +eL1 = Equal.trans(Nat, """ + L1 + """, Nat.add(St.lenb(""" + CP + """), Pk.lenn(S5r.Hc(L))), Nat.add(""" + MN + """, L), Dc.onto.len(""" + CP + """, S5r.Hc(L)), Equal.trans(Nat, Nat.add(St.lenb(""" + CP + """), Pk.lenn(S5r.Hc(L))), Nat.add(""" + MN + """, Pk.lenn(S5r.Hc(L))), Nat.add(""" + MN + """, L), Equal.cong(Nat, Nat, x => Nat.add(x, Pk.lenn(S5r.Hc(L))), St.lenb(""" + CP + """), """ + MN + """, Dc.seg.len(""" + MN + """, RSW, P0)), Equal.cong(Nat, Nat, x => Nat.add(""" + MN + """, x), Pk.lenn(S5r.Hc(L)), L, Bk.HcL(L))))
          +hL1 = Nt.le.rw(Pk.lenn(""" + OS1 + """), Nat.add(""" + MN + """, Pk.lenn(os)), """ + L1 + """, eos, Nt.le.rwb(Nat.add(""" + MN + """, Pk.lenn(os)), Nat.add(""" + MN + """, L), """ + L1 + """, Equal.sym(Nat, """ + L1 + """, Nat.add(""" + MN + """, L), eL1), Nt.add.le.r(""" + MN + """, Pk.lenn(os), L, hL)))
          +SUB = Nat.sub(EWV, P0)
          +hMS3 = Nt.le.trans(""" + MN + """, Nat.sub(N, P0), SUB, hMS, SUBLE(P0, N, EWV, hNE))
          +hsa = Rd.add.sub(""" + MN + """, SUB, hMS3)
          +hsg = Wv.segapp(""" + MN + """, RSW, P0, Nat.sub(SUB, """ + MN + """))
          +hV0 = Equal.trans(List<&2, Bool>, Rd.VW(RSW, EWV, P0, 0n, 0), S.bbits(Rd.seg(Nat.add(""" + MN + """, Nat.sub(SUB, """ + MN + """)), RSW, P0)), S.app(S.bbits(""" + CP + """), S.bbits(Rd.seg(Nat.sub(SUB, """ + MN + """), RSW, """ + P1 + """))), Equal.cong(Nat, List<&2, Bool>, x => S.bbits(Rd.seg(x, RSW, P0)), SUB, Nat.add(""" + MN + """, Nat.sub(SUB, """ + MN + """)), Equal.sym(Nat, Nat.add(""" + MN + """, Nat.sub(SUB, """ + MN + """)), SUB, hsa)), Equal.trans(List<&2, Bool>, S.bbits(Rd.seg(Nat.add(""" + MN + """, Nat.sub(SUB, """ + MN + """)), RSW, P0)), S.bbits(Lk.lapp(""" + CP + """, Rd.seg(Nat.sub(SUB, """ + MN + """), RSW, """ + P1 + """))), S.app(S.bbits(""" + CP + """), S.bbits(Rd.seg(Nat.sub(SUB, """ + MN + """), RSW, """ + P1 + """))), Equal.cong(List<&2, U32>, List<&2, Bool>, x => S.bbits(x), Rd.seg(Nat.add(""" + MN + """, Nat.sub(SUB, """ + MN + """)), RSW, P0), Lk.lapp(""" + CP + """, Rd.seg(Nat.sub(SUB, """ + MN + """), RSW, """ + P1 + """)), hsg), Wv.bb.lapp(""" + CP + """, Rd.seg(Nat.sub(SUB, """ + MN + """), RSW, """ + P1 + """))))
          +hVW = Equal.trans(List<&2, Bool>, Rd.VW(RSW, EWV, P0, 0n, 0), S.app(S.bbits(""" + CP + """), S.bbits(Rd.seg(Nat.sub(SUB, """ + MN + """), RSW, """ + P1 + """))), S.app(S.bbits(""" + CP + """), Rd.VW(RSW, EWV, """ + P1 + """, 0n, 0)), hV0, Equal.cong(Nat, List<&2, Bool>, x => S.app(S.bbits(""" + CP + """), S.bbits(Rd.seg(x, RSW, """ + P1 + """))), Nat.sub(SUB, """ + MN + """), Nat.sub(EWV, """ + P1 + """), Dc.sub.sub(EWV, P0, """ + MN + """)))
          +hv0 = Tr.HT(eof, z, k, I, N, Hdr.HEO(eof, Nat.is_eq(Nat.add(I, N), Pk.lenn(z)), hE), hzI, P0, 0n, 0, Wh.HPX(k, eof, N, P0, hP0E), """ + P1 + """, 0n, 0, Wh.HPX(k, eof, N, """ + P1 + """, hPM), S.bbits(""" + CP + """), hVW)
          +hMl0 = Nt.le.trans(""" + MN + """, U32.to_nat(""" + MMN + """), U32.to_nat(left), Wsl.min.l(""" + MMN + """, """ + SAE + """), Wsl.min.l(left, """ + RR + """))
          +hlm = Arr.BP.U.sub(left, """ + MM + """, Nt.le.nlt(""" + MN + """, U32.to_nat(left), hMl0))
          +hlc = Equal.sym(Nat, Nat.add(St.lenb(""" + CP + """), U32.to_nat(""" + LM + """)), U32.to_nat(left), Equal.trans(Nat, Nat.add(St.lenb(""" + CP + """), U32.to_nat(""" + LM + """)), Nat.add(""" + MN + """, Nat.sub(U32.to_nat(left), """ + MN + """)), U32.to_nat(left), Equal.trans(Nat, Nat.add(St.lenb(""" + CP + """), U32.to_nat(""" + LM + """)), Nat.add(""" + MN + """, U32.to_nat(""" + LM + """)), Nat.add(""" + MN + """, Nat.sub(U32.to_nat(left), """ + MN + """)), Equal.cong(Nat, Nat, x => Nat.add(x, U32.to_nat(""" + LM + """)), St.lenb(""" + CP + """), """ + MN + """, Dc.seg.len(""" + MN + """, RSW, P0)), Equal.cong(Nat, Nat, x => Nat.add(""" + MN + """, x), U32.to_nat(""" + LM + """), Nat.sub(U32.to_nat(left), """ + MN + """), hlm)), Rd.add.sub(""" + MN + """, U32.to_nat(left), hMl0)))
          SLS.d(U32.is_eq(""" + LM + """, 0), """ + SLAS.replace(", j,", ", " + JWR + ",") + ", " + SDA + """, hx, {==}, eo2)

# Exported: one slice in a stored block (left > 0 bytes to go)
def SLS(""" + SLPS + """) -> """ + RTS("I", "L", SSS) + """:
  SLS.r(U32.is_eq(""" + RR + """, 0), U32.is_eq(""" + MM + """, 0), """ + SLAS + """, {==}, {==}, {==})
"""))

def gen_sd():
  h = gen_hd().split("\n# Small facts\n")[0]
  h = h.replace("# Soundness S5, a header slice with its budget (PROOF-PLAN xsd 27): one slice from a live", "# Soundness S5, a stored block's bytes (PROOF-PLAN xsd 27): one slice from a live")
  h = h.replace("import ./s5sh.bend as Sh", "import ./s5sh.bend as Sh\nimport ./s5hd.bend as Hdr\nimport ./wview.bend as Wv")
  return h + qj("".join(sd))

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
  elif len(sys.argv) > 1 and sys.argv[1] == "sd":
    sys.stdout.write(gen_sd())
  elif len(sys.argv) > 1 and sys.argv[1] == "hd":
    sys.stdout.write(gen_hd())
  else:
    sys.stdout.write("".join(out))
