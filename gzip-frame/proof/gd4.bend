# The drive's step in a member's data short of input: facts (law
# source_complete; gralha-deflate's PROOF-PLAN.md, "Streaming"). The
# gzip reader slides its input window to the word of its first unused
# byte U = rP - rC / 8 (not rP as wdrive's dw_fill): with the window full
# (16 + N == Bd(d) >= 4096) and the reader within 1024 bytes of its end,
# rP > 3055, so U = rP - q (q = rC / 8 < 33) does not wrap (N4, PN, P3,
# QP), U >= 4 gives the feed's room (Q4P, SUBGE, H20), and the member's
# trailer byte B stays in the slid window (BI2, from gse's UAB). INV.FX:
# wfill's INV.F for any view margin xb (the gzip reader's is 8).
import Base
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/reader.bend as Rd
import ../../deflate/proof/hblock.bend as Hb
import ../../deflate/proof/hbits.bend as Hi
import ../../deflate/proof/cs2.bend as C2
import ../../deflate/proof/wmodel.bend as Wm
import ../../deflate/proof/whuf.bend as Wh
import ../../deflate/proof/wstep.bend as Ws
import ../../deflate/proof/wfill.bend as Wf
import ../../deflate/proof/wacc.bend as Wc
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/divmod.bend as DM

# Nat facts
# ---------

# half x at most x
def HLE(+x: Nat) -> {Nat.is_lt(Hi.half(x), 1n+x) == True{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+(+y):
      Nt.lt.succ(Hi.half(y), 1n+y, HLE(y))

# Exported: x halved k times at most x
def HKL(+k: Nat, +x: Nat) -> {Nat.is_lt(C2.halfk(k, x), 1n+x) == True{} : Bool}:
  match k:
    case 0n:
      Nt.le.refl(x)
    case 1n+(+p):
      Nt.le.trans(Hi.half(C2.halfk(p, x)), C2.halfk(p, x), x, HLE(C2.halfk(p, x)), HKL(p, x))

# Exported: not a < b, not b < c: not a < c
def NLTT(+a: Nat, +b: Nat, +c: Nat, +h1: {Nat.is_lt(a, b) == False{} : Bool}, +h2: {Nat.is_lt(b, c) == False{} : Bool}) -> {Nat.is_lt(a, c) == False{} : Bool}:
  Nt.le.nlt(c, a, Nt.le.trans(c, b, a, Nt.nlt.le(c, b, h2), Nt.nlt.le(b, a, h1)))

# Exported: P - q at most P
def SUBLE0(+P: Nat, +q: Nat) -> {Nat.is_lt(P, Nat.sub(P, q)) == False{} : Bool}:
  match P q:
    case 0n q:
      {==}
    case 1n+(+p) 0n:
      Pk.lt.irrefl(1n+p)
    case 1n+(+p) 1n+(+r):
      NLTT(1n+p, p, Nat.sub(p, r), Nt.le.nlt(p, 1n+p, Nt.lt.succ(p, 1n+p, Nt.lt.self(p))), SUBLE0(p, r))

# Exported: P at least q + k: P - q at least k
def SUBGE(+P: Nat, +q: Nat, +k: Nat, +h: {Nat.is_lt(P, Nat.add(q, k)) == False{} : Bool}) -> {Nat.is_lt(Nat.sub(P, q), k) == False{} : Bool}:
  match P q:
    case 0n 0n:
      h
    case 0n 1n+(+r):
      Arr.C1.Bool.clash.tf({Nat.is_lt(0n, k) == False{} : Bool}, h)
    case 1n+(+p) 0n:
      h
    case 1n+(+p) 1n+(+r):
      SUBGE(p, r, k, h)

# Exported: x + q < y + q is x < y
def RADD(+x: Nat, +y: Nat, +q: Nat) -> {Nat.is_lt(Nat.add(x, q), Nat.add(y, q)) == Nat.is_lt(x, y) : Bool}:
  +e1 = Equal.cong(Nat, Bool, v => Nat.is_lt(v, Nat.add(y, q)), Nat.add(x, q), Nat.add(q, x), Arr.C4.Nat.add_comm(x, q))
  +e2 = Equal.cong(Nat, Bool, v => Nat.is_lt(Nat.add(q, x), v), Nat.add(y, q), Nat.add(q, y), Arr.C4.Nat.add_comm(y, q))
  Equal.trans(Bool, Nat.is_lt(Nat.add(x, q), Nat.add(y, q)), Nat.is_lt(Nat.add(q, x), Nat.add(y, q)), Nat.is_lt(x, y), e1,
    Equal.trans(Bool, Nat.is_lt(Nat.add(q, x), Nat.add(y, q)), Nat.is_lt(Nat.add(q, x), Nat.add(q, y)), Nat.is_lt(x, y), e2, Wc.ADDLT(q, x, y)))

# The reader's first unused byte
# ------------------------------

# Exported: N > 4079 in a full window (16 + N == Bd(d) > 4095)
def N4(+N: Nat, +d: Nat, +hNB: {Nat.add(16n, N) == Lk.Bd(d) : Nat}, +h4k: {Nat.is_lt(4095n, Lk.Bd(d)) == True{} : Bool}) -> {Nat.is_lt(4079n, N) == True{} : Bool}:
  +h1 = Equal.trans(Bool, Nat.is_lt(4095n, Nat.add(16n, N)), Nat.is_lt(4095n, Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, v => Nat.is_lt(4095n, v), Nat.add(16n, N), Lk.Bd(d), hNB), h4k)
  Equal.trans(Bool, Nat.is_lt(4079n, N), Nat.is_lt(Nat.add(16n, 4079n), Nat.add(16n, N)), True{}, Equal.sym(Bool, Nat.is_lt(Nat.add(16n, 4079n), Nat.add(16n, N)), Nat.is_lt(4079n, N), Wc.ADDLT(16n, 4079n, N)), h1)

# Exported: N below P + 1024 (N - P below 1024, P at most N)
def PN(+N: Nat, +P: Nat, +hP: {Nat.is_lt(N, P) == False{} : Bool}, +hnear: {Nat.is_lt(Nat.sub(N, P), 1024n) == True{} : Bool}) -> {Nat.is_lt(N, Nat.add(P, 1024n)) == True{} : Bool}:
  +e = Equal.cong(Nat, Bool, v => Nat.is_lt(v, Nat.add(P, 1024n)), N, Nat.add(P, Nat.sub(N, P)), Equal.sym(Nat, Nat.add(P, Nat.sub(N, P)), N, DM.add_sub(P, N, hP)))
  Equal.trans(Bool, Nat.is_lt(N, Nat.add(P, 1024n)), Nat.is_lt(Nat.add(P, Nat.sub(N, P)), Nat.add(P, 1024n)), True{}, e, Equal.trans(Bool, Nat.is_lt(Nat.add(P, Nat.sub(N, P)), Nat.add(P, 1024n)), Nat.is_lt(Nat.sub(N, P), 1024n), True{}, Wc.ADDLT(P, Nat.sub(N, P), 1024n), hnear))

# Exported: P > 3055 (N > 4079, N below P + 1024)
def P3(+N: Nat, +P: Nat, +hN4: {Nat.is_lt(4079n, N) == True{} : Bool}, +hPN: {Nat.is_lt(N, Nat.add(P, 1024n)) == True{} : Bool}) -> {Nat.is_lt(3055n, P) == True{} : Bool}:
  +h1 = Nt.lelt(4079n, N, Nat.add(P, 1024n), Nt.lt.le1(4079n, N, hN4), hPN)
  +h2 = Equal.trans(Bool, Nat.is_lt(Nat.add(3055n, 1024n), Nat.add(P, 1024n)), Nat.is_lt(4079n, Nat.add(P, 1024n)), True{}, {==}, h1)
  Equal.trans(Bool, Nat.is_lt(3055n, P), Nat.is_lt(Nat.add(3055n, 1024n), Nat.add(P, 1024n)), True{}, Equal.sym(Bool, Nat.is_lt(Nat.add(3055n, 1024n), Nat.add(P, 1024n)), Nat.is_lt(3055n, P), RADD(3055n, P, 1024n)), h2)

# Exported: q (below 33) at most P (above 3055)
def QP(+q: Nat, +P: Nat, +hq: {Nat.is_lt(q, 33n) == True{} : Bool}, +hP: {Nat.is_lt(3055n, P) == True{} : Bool}) -> {Nat.is_lt(P, q) == False{} : Bool}:
  Nt.le.nlt(q, P, Nt.lt.succ(q, P, Nt.LTLE(q, 33n, P, hq, Nt.lt.succ(33n, P, Nt.lelt(33n, 3055n, P, {==}, hP)))))

# Exported: P at least q + 4
def Q4P(+q: Nat, +P: Nat, +hq: {Nat.is_lt(q, 33n) == True{} : Bool}, +hP: {Nat.is_lt(3055n, P) == True{} : Bool}) -> {Nat.is_lt(P, Nat.add(q, 4n)) == False{} : Bool}:
  +h1 = Equal.trans(Bool, Nat.is_lt(Nat.add(q, 4n), Nat.add(33n, 4n)), Nat.is_lt(q, 33n), True{}, RADD(q, 33n, 4n), hq)
  +h2 = Equal.trans(Bool, Nat.is_lt(Nat.add(q, 4n), 37n), Nat.is_lt(Nat.add(q, 4n), Nat.add(33n, 4n)), True{}, {==}, h1)
  Nt.le.nlt(Nat.add(q, 4n), P, Nt.lt.succ(Nat.add(q, 4n), P, Nt.LTLE(Nat.add(q, 4n), 37n, P, h2, Nt.lt.succ(37n, P, Nt.lelt(37n, 3055n, P, {==}, hP)))))

# Exported: the feed's room: 20 + (N - U) at most 16 + N == Bd(d), U >= 4
def H20(+N: Nat, +U: Nat, +d: Nat, +hU4: {Nat.is_lt(U, 4n) == False{} : Bool}, +hUN: {Nat.is_lt(N, U) == False{} : Bool}, +hNB: {Nat.add(16n, N) == Lk.Bd(d) : Nat}) -> {Nat.is_lt(Nat.add(20n, Nat.sub(N, U)), 1n+Lk.Bd(d)) == True{} : Bool}:
  +h1 = Nt.add.le.l(20n, Nat.add(16n, U), Nat.sub(N, U), Nt.nlt.le(4n, U, hU4))
  +e1 = Equal.trans(Nat, Nat.add(Nat.add(16n, U), Nat.sub(N, U)), Nat.add(16n, Nat.add(U, Nat.sub(N, U))), Nat.add(16n, N), Arr.C4.Nat.add_assoc(16n, U, Nat.sub(N, U)),
    Equal.cong(Nat, Nat, v => Nat.add(16n, v), Nat.add(U, Nat.sub(N, U)), N, DM.add_sub(U, N, hUN)))
  Nt.le.rwb(Nat.add(20n, Nat.sub(N, U)), Nat.add(Nat.add(16n, U), Nat.sub(N, U)), Lk.Bd(d), Equal.trans(Nat, Nat.add(Nat.add(16n, U), Nat.sub(N, U)), Nat.add(16n, N), Lk.Bd(d), e1, hNB), h1)

# Exported: the trailer byte B in the slid window: I + S at most B, from
# I + P at most B + q (gse's UAB), q at most P, S at most U = P - q
def BI2(+I: Nat, +P: Nat, +q: Nat, +B: Nat, +Sx: Nat, +hge: {Nat.is_lt(P, q) == False{} : Bool}, +hab: {Nat.is_lt(Nat.add(B, q), Nat.add(I, P)) == False{} : Bool}, +hS: {Nat.is_lt(Nat.sub(P, q), Sx) == False{} : Bool})
    -> {Nat.is_lt(B, Nat.add(I, Sx)) == False{} : Bool}:
  +eP = Equal.trans(Nat, Nat.add(I, P), Nat.add(I, Nat.add(q, Nat.sub(P, q))), Nat.add(Nat.add(I, Nat.sub(P, q)), q), Equal.cong(Nat, Nat, v => Nat.add(I, v), P, Nat.add(q, Nat.sub(P, q)), Equal.sym(Nat, Nat.add(q, Nat.sub(P, q)), P, DM.add_sub(q, P, hge))),
    Equal.trans(Nat, Nat.add(I, Nat.add(q, Nat.sub(P, q))), Nat.add(I, Nat.add(Nat.sub(P, q), q)), Nat.add(Nat.add(I, Nat.sub(P, q)), q), Equal.cong(Nat, Nat, v => Nat.add(I, v), Nat.add(q, Nat.sub(P, q)), Nat.add(Nat.sub(P, q), q), Arr.C4.Nat.add_comm(q, Nat.sub(P, q))), Equal.sym(Nat, Nat.add(Nat.add(I, Nat.sub(P, q)), q), Nat.add(I, Nat.add(Nat.sub(P, q), q)), Arr.C4.Nat.add_assoc(I, Nat.sub(P, q), q))))
  +h1 = Equal.trans(Bool, Nat.is_lt(Nat.add(B, q), Nat.add(Nat.add(I, Nat.sub(P, q)), q)), Nat.is_lt(Nat.add(B, q), Nat.add(I, P)), False{}, Equal.cong(Nat, Bool, v => Nat.is_lt(Nat.add(B, q), v), Nat.add(Nat.add(I, Nat.sub(P, q)), q), Nat.add(I, P), Equal.sym(Nat, Nat.add(I, P), Nat.add(Nat.add(I, Nat.sub(P, q)), q), eP)), hab)
  +h2 = Equal.trans(Bool, Nat.is_lt(B, Nat.add(I, Nat.sub(P, q))), Nat.is_lt(Nat.add(B, q), Nat.add(Nat.add(I, Nat.sub(P, q)), q)), False{}, Equal.sym(Bool, Nat.is_lt(Nat.add(B, q), Nat.add(Nat.add(I, Nat.sub(P, q)), q)), Nat.is_lt(B, Nat.add(I, Nat.sub(P, q))), RADD(B, Nat.add(I, Nat.sub(P, q)), q)), h1)
  +h3 = Equal.trans(Bool, Nat.is_lt(Nat.add(I, Nat.sub(P, q)), Nat.add(I, Sx)), Nat.is_lt(Nat.sub(P, q), Sx), False{}, Wc.ADDLT(I, Nat.sub(P, q), Sx), hS)
  NLTT(B, Nat.add(I, Nat.sub(P, q)), Nat.add(I, Sx), h2, h3)

# GI after a fill (wfill's GIF, any xb): the reader moved back by Sx, the window from I2 = I + Sx
def GIFX(+mfl: U32, +xb: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +I2: Nat, +N2: Nat, +eof2: Bool, +T: List<&2, Bool>, +Q: Nat, +F: List<&2, U32>, +m: Wm.Mp, +r: Hb.RS, +sw: U32, +Sx: Nat, +os: List<&2, U32>, +G: List<&2, U32>, +pos: U32,
    +g: Wh.GI(mfl, xb, z, I, N, False{}, T, Q, F, m, r, os, G, pos), +hs: {U32.to_nat((Hb.rpos(r) - sw : U32)) == Nat.sub(Hb.rP(r), Sx) : Nat}, +hP2: {Nat.is_lt(N2, Nat.sub(Hb.rP(r), Sx)) == False{} : Bool}, +eV: {Nat.add(I2, Nat.sub(Hb.rP(r), Sx)) == Nat.add(I, Hb.rP(r)) : Nat})
    -> Wh.GI(mfl, xb, z, I2, N2, eof2, T, Q, F, m, Wf.rsh(r, sw, Sx), os, G, pos):
  match g:
    case (+hi, +g1):
      match g1:
        case (+hP, +g2):
          match g2:
            case (+hV, +g3):
              (Wf.RINV(r, sw, Sx, hi, hs), (Wf.PF(eof2, N2, Nat.sub(Hb.rP(r), Sx), hP2), (Equal.trans(List<&2, Bool>, Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), xb), Nat.add(I2, Nat.sub(Hb.rP(r), Sx)), Hb.rC(r), Hb.rbuf(r)), Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), xb), Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r)), S.app(Wm.menc(m), T),
                Equal.cong(Nat, List<&2, Bool>, v => Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), xb), v, Hb.rC(r), Hb.rbuf(r)), Nat.add(I2, Nat.sub(Hb.rP(r), Sx)), Nat.add(I, Hb.rP(r)), eV), hV), g3)))

# Exported: INV after a fill, at any eof (wfill's INV.F, any view margin
# xb)
def INV.FX(+mfl: U32, +xb: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +I2: Nat, +N2: Nat, +eof2: Bool, +T: List<&2, Bool>, +Q: Nat, +F: List<&2, U32>, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +sw: U32, +Sx: Nat, +s: Ws.Sp,
    +hI: Ws.INV(mfl, xb, z, I, N, False{}, T, Q, F, G, os, pos, s), +hs: {U32.to_nat((Hb.rpos(Ws.srd(s)) - sw : U32)) == Nat.sub(Hb.rP(Ws.srd(s)), Sx) : Nat}, +hP2: {Nat.is_lt(N2, Nat.sub(Hb.rP(Ws.srd(s)), Sx)) == False{} : Bool}, +eV: {Nat.add(I2, Nat.sub(Hb.rP(Ws.srd(s)), Sx)) == Nat.add(I, Hb.rP(Ws.srd(s))) : Nat})
    -> Ws.INV(mfl, xb, z, I2, N2, eof2, T, Q, F, G, os, pos, Wf.ssh(s, sw, Sx)):
  match s:
    case Ws.SH{+r, +o, +fs, +ps, +last}:
      match hI:
        case (+g, +q):
          (GIFX(mfl, xb, z, I, N, I2, N2, eof2, T, Q, F, Wm.MH{o, fs, ps}, r, sw, Sx, os, G, pos, g, hs, hP2, eV), q)
    case Ws.SU{+r, +l1, +l2, +ts, +fin, +o, +fs, +ps, +dl1, +Lt1, +nU1, +dl2, +Lt2, +nU2}:
      match hI:
        case (+g, +q):
          (GIFX(mfl, xb, z, I, N, I2, N2, eof2, T, Q, F, Wm.MU{l1, l2, ts, fin, o, fs, ps}, r, sw, Sx, os, G, pos, g, hs, hP2, eV), q)
    case Ws.SS{+p, +P, +bs, +fin, +o, +fs, +ps, +left}:
      match hI:
        case (+g, +q):
          (GIFX(mfl, xb, z, I, N, I2, N2, eof2, T, Q, F, Wm.MS{bs, fin, o, fs, ps}, Hb.RS{p, 0, 0, P, 0n}, sw, Sx, os, G, pos, g, hs, hP2, eV), q)
    case Ws.SE{+r, +o, +ps}:
      match hI:
        case (+g, +q):
          (GIFX(mfl, xb, z, I, N, I2, N2, eof2, T, Q, F, Wm.MH{o, [], ps}, r, sw, Sx, os, G, pos, g, hs, hP2, eV), q)
