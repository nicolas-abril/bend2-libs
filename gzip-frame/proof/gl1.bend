# Liveness (S6, source_ends; xgs 24; hand-written): the drive's
# lengths-only invariant and its measure. Between requests the drive is
# DQ{gs_after(R, Gi{inb, |z|, cin}), ss, base, acc} with R a reader that
# go left stopped (ST): done, damage, a full output window (AMem, a live
# reader with c bits as lwr's SQ / PQ, no room for a symbol) or short of
# input before the input's end (a byte reader, or AMem with PIn, within
# 1024 bytes of the window's end N). The window holds z's N bytes from I
# (gx9's WI). The measure (mu) is
#   Q (|z| - (I + N)) + 766 (8 (|z| + 1100) - X) + pos
# (Q = 2^15 by FQ, X = 8 (I + P) - C the reader's absolute bit); the drive
# goes on while it is below FQ(Q, f) for its fuel f.
# - NX: what one drive step leaves from a full window or a short input: a
#   reader R1 that more() takes next (LS: a byte reader, or AMem resumable
#   from PFull / PIn), the next window, and a measure bound M1 with M1 + Q
#   <= M (NXF: the window shown, a drop d >= Q by all_ge, pos - d; the
#   feed, gl2).
# - DEND: done and damage end the drive at once (dr_end).
import Base
import ../reader.bend as Rr
import ../drive.bend as Dr
import ../../deflate/deflate.bend as D
import ../../deflate/window.bend as W
import ../../deflate/wdrive.bend as Wd
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/hblock.bend as Hb
import ../../deflate/proof/outbuf.bend as Ob
import ../../deflate/proof/wput.bend as Wp
import ../../deflate/proof/wfill.bend as Wf
import ../../deflate/proof/wacc.bend as Wc
import ../../deflate/proof/wdrv.bend as Wdr
import ../../deflate/proof/wstep.bend as Ws
import ../../deflate/proof/lwa.bend as Lwa
import ../../deflate/proof/lwr.bend as Lwr
import ../../deflate/proof/ffm.bend as Fm
import ../../deflate/proof/topa.bend as Ta
import ./gd1.bend as G1
import ./gx9.bend as Gx9
import ./gch2.bend as H2
import ./gsj.bend as Gj
import ./gsg.bend as Gg
import ../../u64/u64.bend as U64
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/array.bend as Arr

# Definitions
# -----------

# the drive ended: done or a bad status (xsd 1's SDEFS.bend dr_end)
def dr_end(v: Dr.Dv) -> Bool:
  match v:
    case Dr.Dv{wins, end}:
      match end:
        case Rr.RDone{}:
          True{}
        case Rr.RBadCrc{}:
          True{}
        case Rr.RBadSize{}:
          True{}
        case Rr.RBadData{}:
          True{}
        case _:
          False{}

# a bad status
def bst(st: Rr.Rs) -> Bool:
  match st:
    case Rr.RBadCrc{}:
      True{}
    case Rr.RBadSize{}:
      True{}
    case Rr.RBadData{}:
      True{}
    case _:
      False{}

# a byte reader's status at more(): going on, or fed after RIn
def rgi(st: Rr.Rs) -> Bool:
  match st:
    case Rr.RGo{}:
      True{}
    case Rr.RIn{}:
      True{}
    case _:
      False{}

# Q f (the measure's bound for fuel f)
def FQ(+Q: Nat, +f: Nat) -> Nat:
  match f:
    case 0n:
      0n
    case 1n+p:
      Nat.add(Q, FQ(Q, p))

# the bits the measure pays for: 8 (|z| + 1100)
def TT(+zl: Nat) -> Nat:
  Ta.d8(Nat.add(zl, 1100n))

# the reader's absolute bit
def xb(+I: Nat, +P: Nat, +C: Nat) -> Nat:
  Nat.sub(Ta.d8(Nat.add(I, P)), C)

# the measure without pos
def mp(+Q: Nat, +zl: Nat, +I: Nat, +N: Nat, +X: Nat) -> Nat:
  Nat.add(FQ(Q, Nat.sub(zl, Nat.add(I, N))), Fm.W7(Nat.sub(TT(zl), X)))

def mu(+Q: Nat, +zl: Nat, +I: Nat, +N: Nat, +X: Nat, +pos: U32) -> Nat:
  Nat.add(mp(Q, zl, I, N, X), U32.to_nat(pos))

# where go left the reader (see above)
type ST<-d: Nat, -z: List<&2, U32>, -I: Nat, -N: Nat, -n: U32, -eof: Bool, -Q: Nat, -lim: U32, -M: Nat, -R: Rr.Rd> is Type:
  SDone{zz: W.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, +e2: Bool, he: {R == Rr.Rd{zz, crc, cnt, total, from, at, e2, Rr.RDone{}} : Rr.Rd}}
  SBad{-zz: W.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, +e2: Bool, st: Rr.Rs, +hb: {bst(st) == True{} : Bool}, he: {R == Rr.Rd{zz, crc, cnt, total, from, at, e2, st} : Rr.Rd}}
  SFull{+r: Hb.RS, out: Array<U32>, +pos: U32, +last: Bool, -ph: W.Ph, k: Lwr.PQ<Q, ph>, +crc: U32, +cnt: U32, +total: U32, +from: U32, +seen: U32,
    +hi: {Hb.rinv(r) == True{} : Bool}, +hX: {Nat.is_lt(Hb.rC(r), 1n+Ta.d8(Nat.add(I, Hb.rP(r)))) == True{} : Bool}, +hCw: {Nat.is_lt(Hb.rC(r), Ta.d8(1n+Hb.rP(r))) == True{} : Bool}, +hP: {Nat.is_lt(Hb.rP(r), 1n+Nat.add(N, Lwa.GV(eof))) == True{} : Bool}, +hf: {U32.is_eq((W.room(pos, lim) / 258 : U32), 0) == True{} : Bool},
    +hm: {Nat.is_lt(mu(Q, Pk.lenn(z), I, N, xb(I, Hb.rP(r), Hb.rC(r)), pos), 1n+M) == True{} : Bool},
    he: {R == Rr.Rd{W.Wz{Hb.BR(d, Wp.win(z, I, N), n, r), out, pos, W.PFull{ph}, last}, crc, cnt, total, from, Rr.AMem{seen}, eof, Rr.RFull{}} : Rr.Rd}}
  SInB{+p: U32, +P: Nat, +hp: {U32.to_nat(p) == P : Nat}, +hPN: {Nat.is_lt(N, P) == False{} : Bool}, +hnear: {Nat.is_lt(Nat.sub(N, P), 1024n) == True{} : Bool}, out: Array<U32>, +pos: U32, +crc: U32, +cnt: U32, +total: U32, +from: U32, +ak: G1.AK,
    +he0: {eof == False{} : Bool}, +hm: {Nat.is_lt(mu(Q, Pk.lenn(z), I, N, xb(I, P, 0n), pos), 1n+M) == True{} : Bool},
    he: {R == Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, out, pos), crc, cnt, total, from, G1.akat(ak), eof, Rr.RIn{}} : Rr.Rd}}
  SInM{+r: Hb.RS, out: Array<U32>, +pos: U32, +last: Bool, -ph: W.Ph, k: Lwr.PQ<Q, ph>, +crc: U32, +cnt: U32, +total: U32, +from: U32, +seen: U32,
    +hi: {Hb.rinv(r) == True{} : Bool}, +hX: {Nat.is_lt(Hb.rC(r), 1n+Ta.d8(Nat.add(I, Hb.rP(r)))) == True{} : Bool}, +hCw: {Nat.is_lt(Hb.rC(r), Ta.d8(1n+Hb.rP(r))) == True{} : Bool}, +hPN: {Nat.is_lt(N, Hb.rP(r)) == False{} : Bool}, +hnear: {Nat.is_lt(Nat.sub(N, Hb.rP(r)), 1024n) == True{} : Bool},
    +he0: {eof == False{} : Bool}, +hm: {Nat.is_lt(mu(Q, Pk.lenn(z), I, N, xb(I, Hb.rP(r), Hb.rC(r)), pos), 1n+M) == True{} : Bool},
    he: {R == Rr.Rd{W.Wz{Hb.BR(d, Wp.win(z, I, N), n, r), out, pos, W.PIn{ph}, last}, crc, cnt, total, from, Rr.AMem{seen}, eof, Rr.RIn{}} : Rr.Rd}}

# a reader more() takes: a byte reader in the window (going on, or fed),
# or a member's data resumable from a full window or a short input
type LS<-d: Nat, -z: List<&2, U32>, -I: Nat, -N: Nat, -n: U32, -eof: Bool, -Q: Nat, -M: Nat, -r: Rr.Rd> is Type:
  LB{+p: U32, +P: Nat, +hp: {U32.to_nat(p) == P : Nat}, +hPN: {Nat.is_lt(N, P) == False{} : Bool}, out: Array<U32>, +pos: U32, +crc: U32, +cnt: U32, +total: U32, +from: U32, +ak: G1.AK, st0: Rr.Rs, +hs: {rgi(st0) == True{} : Bool},
    +hm: {Nat.is_lt(mu(Q, Pk.lenn(z), I, N, xb(I, P, 0n), pos), 1n+M) == True{} : Bool},
    he: {r == Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, out, pos), crc, cnt, total, from, G1.akat(ak), eof, st0} : Rr.Rd}}
  LMF{+rr: Hb.RS, out: Array<U32>, +pos: U32, +last: Bool, -ph: W.Ph, k: Lwr.PQ<Q, ph>, +crc: U32, +cnt: U32, +total: U32, +from: U32, +seen: U32,
    +hi: {Hb.rinv(rr) == True{} : Bool}, +hX: {Nat.is_lt(Hb.rC(rr), 1n+Ta.d8(Nat.add(I, Hb.rP(rr)))) == True{} : Bool}, +hCw: {Nat.is_lt(Hb.rC(rr), Ta.d8(1n+Hb.rP(rr))) == True{} : Bool}, +hP: {Nat.is_lt(Hb.rP(rr), 1n+Nat.add(N, Lwa.GV(eof))) == True{} : Bool},
    +hm: {Nat.is_lt(mu(Q, Pk.lenn(z), I, N, xb(I, Hb.rP(rr), Hb.rC(rr)), pos), 1n+M) == True{} : Bool},
    he: {r == Rr.Rd{W.Wz{Hb.BR(d, Wp.win(z, I, N), n, rr), out, pos, W.PFull{ph}, last}, crc, cnt, total, from, Rr.AMem{seen}, eof, Rr.RFull{}} : Rr.Rd}}
  LMI{+rr: Hb.RS, out: Array<U32>, +pos: U32, +last: Bool, -ph: W.Ph, k: Lwr.PQ<Q, ph>, +crc: U32, +cnt: U32, +total: U32, +from: U32, +seen: U32,
    +hi: {Hb.rinv(rr) == True{} : Bool}, +hX: {Nat.is_lt(Hb.rC(rr), 1n+Ta.d8(Nat.add(I, Hb.rP(rr)))) == True{} : Bool}, +hCw: {Nat.is_lt(Hb.rC(rr), Ta.d8(1n+Hb.rP(rr))) == True{} : Bool}, +hP: {Nat.is_lt(Hb.rP(rr), 1n+Nat.add(N, Lwa.GV(eof))) == True{} : Bool},
    +hm: {Nat.is_lt(mu(Q, Pk.lenn(z), I, N, xb(I, Hb.rP(rr), Hb.rC(rr)), pos), 1n+M) == True{} : Bool},
    he: {r == Rr.Rd{W.Wz{Hb.BR(d, Wp.win(z, I, N), n, rr), out, pos, W.PIn{ph}, last}, crc, cnt, total, from, Rr.AMem{seen}, eof, Rr.RIn{}} : Rr.Rd}}

# what a drive step leaves (see above)
type NX<-d: Nat, -z: List<&2, U32>, -zs: U64.U64, -cin: U32, -w: Bool, -Q: Nat, -lim: U32, -M: Nat, -ds: Dr.Ds> is Type:
  NX{+I: Nat, +N: Nat, +n: U32, +inb: U64.U64, +eof: Bool, +wi: Gx9.WI(z, d, cin, w, I, N, n, inb, eof), +M1: Nat, +hM: {Nat.is_lt(Nat.add(M1, Q), 1n+M) == True{} : Bool},
    -R1: Rr.Rd, l: LS<d, z, I, N, n, eof, Q, M1, R1>, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Dr.Wv>, +hss: {Dr.all_ge(ss, 32768) == True{} : Bool},
    he: {ds == Dr.DQ{Rr.gs_after(Rr.more(R1, lim), Rr.Gi{inb, zs, cin}), ss, base, acc} : Dr.Ds}}

# Numbers
# -------

# Exported: a + Q <= b < Q + c gives a < c
def LTD(+a: Nat, +b: Nat, +c: Nat, +k: Nat, +h1: {Nat.is_lt(Nat.add(a, k), 1n+b) == True{} : Bool}, +h2: {Nat.is_lt(b, Nat.add(k, c)) == True{} : Bool}) -> {Nat.is_lt(a, c) == True{} : Bool}:
  +h3 = Nt.le.rw(Nat.add(k, a), Nat.add(a, k), b, Nt.add.comm(k, a), h1)
  Nt.lt.addl.inv(k, a, c, Nt.le.lt(Nat.add(k, a), b, Nat.add(k, c), h3, h2))

# the measure with pos lowered by Q or more
def MUD(+A: Nat, +y: Nat, +Y: Nat, +Q: Nat, +h: {Nat.is_lt(Nat.add(y, Q), 1n+Y) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.add(A, y), Q), 1n+Nat.add(A, Y)) == True{} : Bool}:
  Nt.le.rw(Nat.add(Nat.add(A, y), Q), Nat.add(A, Nat.add(y, Q)), Nat.add(A, Y), Arr.C4.Nat.add_assoc(A, y, Q), Nt.add.le.r(A, Nat.add(y, Q), Y, h))

# a < 0 is absurd
def LT0(-T: Type, +M: Nat, +h: {Nat.is_lt(M, FQ(0n, 0n)) == True{} : Bool}) -> T:
  Nt.lt0.no(T, M, h)

# the full window's drop: Q + (Q + 3) < pos from no room (lim < pos + 258)
def BIG(+Q: Nat, +pos: U32, +lim: U32, +hl1: {Nat.is_lt(Nat.add(Nat.add(Q, Nat.add(Q, 3n)), 258n), U32.to_nat(lim)) == True{} : Bool}, +hf: {U32.is_eq((W.room(pos, lim) / 258 : U32), 0) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Q, Nat.add(Q, 3n)), U32.to_nat(pos)) == True{} : Bool}:
  +a = Nat.add(Q, Nat.add(Q, 3n))
  +h1 = Nt.lelt(Nat.add(a, 258n), U32.to_nat(lim), Nat.add(U32.to_nat(pos), 258n), Nt.lt.le1(Nat.add(a, 258n), U32.to_nat(lim), hl1), Ws.KR0(pos, lim, hf))
  +h2 = Nt.lt.rw(Nat.add(258n, a), Nat.add(a, 258n), Nat.add(U32.to_nat(pos), 258n), Nt.add.comm(258n, a), h1)
  +h3 = Equal.trans(Bool, Nat.is_lt(Nat.add(258n, a), Nat.add(258n, U32.to_nat(pos))), Nat.is_lt(Nat.add(258n, a), Nat.add(U32.to_nat(pos), 258n)), True{}, Equal.cong(Nat, Bool, v => Nat.is_lt(Nat.add(258n, a), v), Nat.add(258n, U32.to_nat(pos)), Nat.add(U32.to_nat(pos), 258n), Nt.add.comm(258n, U32.to_nat(pos))), h2)
  Nt.lt.addl.inv(258n, a, U32.to_nat(pos), h3)

# (P - X) + X = P for X <= P
def SUBADD(+P: Nat, +X: Nat, +h: {Nat.is_lt(X, 1n+P) == True{} : Bool}) -> {Nat.add(Nat.sub(P, X), X) == P : Nat}:
  match P X:
    case 0n 0n:
      {==}
    case 0n 1n+(+x):
      Nt.lt0.no({Nat.add(Nat.sub(0n, 1n+x), 1n+x) == 0n : Nat}, x, h)
    case 1n+(+p) 0n:
      Arr.C4.Nat.add_zero(1n+p)
    case 1n+(+p) 1n+(+x):
      +e = SUBADD(p, x, h)
      Equal.trans(Nat, Nat.add(Nat.sub(p, x), 1n+x), 1n+Nat.add(Nat.sub(p, x), x), 1n+p, Arr.C4.Nat.add_succ(Nat.sub(p, x), x), Equal.cong(Nat, Nat, v => 1n+v, Nat.add(Nat.sub(p, x), x), p, e))

def DRP.go(+Q: Nat, +pos: U32, +want: U32, +sm: U32, +es: {sm == Wd.drop_for(pos, want) : U32}, db: Sigma<&2, &2, {Nat.is_lt(U32.to_nat(Wd.drop_for(pos, want)), Q) == False{} : Bool}, _ => {Nat.is_lt(Nat.add(U32.to_nat(Wd.drop_for(pos, want)), Q), 1n+U32.to_nat(pos)) == True{} : Bool}>)
    -> {Nat.is_lt(Nat.add(U32.to_nat((pos - sm : U32)), Q), 1n+U32.to_nat(pos)) == True{} : Bool}:
  match db:
    case (+lo, +hi):
      +Pn = U32.to_nat(pos)
      +X = U32.to_nat(sm)
      +eX = Equal.cong(U32, Nat, v => U32.to_nat(v), sm, Wd.drop_for(pos, want), es)
      +hi2 = Nt.le.rw(Nat.add(X, Q), Nat.add(U32.to_nat(Wd.drop_for(pos, want)), Q), Pn, Equal.cong(Nat, Nat, v => Nat.add(v, Q), X, U32.to_nat(Wd.drop_for(pos, want)), eX), hi)
      +hXP = Nt.le.trans(X, Nat.add(X, Q), Pn, Nt.le.addr(X, Q), hi2)
      +eS = Wf.USUB(pos, sm, Pn, X, {==}, {==}, Nt.le.nlt(X, Pn, hXP))
      +hQX = Nt.nlt.le(Q, X, Wf.RWL(X, U32.to_nat(Wd.drop_for(pos, want)), Q, False{}, eX, lo))
      +h5 = Nt.add.le.r(Nat.sub(Pn, X), Q, X, hQX)
      +e6 = SUBADD(Pn, X, hXP)
      Nt.le.rw(Nat.add(U32.to_nat((pos - sm : U32)), Q), Nat.add(Nat.sub(Pn, X), Q), Pn, Equal.cong(Nat, Nat, v => Nat.add(v, Q), U32.to_nat((pos - sm : U32)), Nat.sub(Pn, X), eS),
        Nt.le.trans(Nat.add(Nat.sub(Pn, X), Q), Nat.add(Nat.sub(Pn, X), X), Pn, h5, Nt.le.rw(Nat.add(Nat.sub(Pn, X), X), Pn, Pn, e6, Nt.le.refl(Pn))))

# Exported: the drop after a full window, s = drop_for(pos, want) & ~3: pos
# - s + Q <= pos
def DRP(+Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +Q4: Nat, +hQ4: {Ob.dd(Q4) == Q : Nat}, +pos: U32, +lim: U32, +hl1: {Nat.is_lt(Nat.add(Nat.add(Q, Nat.add(Q, 3n)), 258n), U32.to_nat(lim)) == True{} : Bool}, +hf: {U32.is_eq((W.room(pos, lim) / 258 : U32), 0) == True{} : Bool}, +want: U32, +hw: {U32.is_le(32768, want) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(U32.to_nat((pos - (Rr.drop_for(pos, want) .&. 4294967292 : U32) : U32)), Q), 1n+U32.to_nat(pos)) == True{} : Bool}:
  +s = Rr.drop_for(pos, want)
  +es = Equal.trans(U32, U32.and(s, 4294967292), s, Wd.drop_for(pos, want), Wdr.M3(Rr.pick(U32.is_lt(want, Rr.pick(U32.is_lt(32768, pos), (pos - 32768 : U32), 0)), want, Rr.pick(U32.is_lt(32768, pos), (pos - 32768 : U32), 0))), Gg.DFE(pos, want))
  +Pn = U32.to_nat(pos)
  DRP.go(Q, pos, want, U32.and(s, 4294967292), es, Wc.DB(pos, Pn, {==}, want, hw, Q, hQ, Q4, hQ4, BIG(Q, pos, lim, hl1, hf)))

# The end
# -------

# a window shown at the input's end ends the drive done
def DWT(g: Dr.Gb, +p: Nat, +nn: U32, -s: Rr.Gs, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Dr.Wv>, +z: List<&2, U32>, +lim: U32) -> {dr_end(Dr.drive(p, Dr.dw_win(g, nn, True{}, s, ss, base, acc, lim), z, lim)) == True{} : Bool}:
  match g p:
    case Dr.Gb{a, bs} 0n:
      {==}
    case Dr.Gb{a, bs} 1n+(+q):
      {==}

# damage ends the drive
def DBE(+p: Nat, +acc: List<&2, Dr.Wv>, st: Rr.Rs, +hb: {bst(st) == True{} : Bool}, +z: List<&2, U32>, +lim: U32) -> {dr_end(Dr.drive(p, Dr.DEnd{acc, st}, z, lim)) == True{} : Bool}:
  match p st:
    case 0n Rr.RBadCrc{}:
      {==}
    case 0n Rr.RBadSize{}:
      {==}
    case 0n Rr.RBadData{}:
      {==}
    case 1n+(+q) Rr.RBadCrc{}:
      {==}
    case 1n+(+q) Rr.RBadSize{}:
      {==}
    case 1n+(+q) Rr.RBadData{}:
      {==}
    case k Rr.RGo{}:
      Nt.clash.ft({dr_end(Dr.drive(k, Dr.DEnd{acc, Rr.RGo{}}, z, lim)) == True{} : Bool}, hb)
    case k Rr.RFull{}:
      Nt.clash.ft({dr_end(Dr.drive(k, Dr.DEnd{acc, Rr.RFull{}}, z, lim)) == True{} : Bool}, hb)
    case k Rr.RIn{}:
      Nt.clash.ft({dr_end(Dr.drive(k, Dr.DEnd{acc, Rr.RIn{}}, z, lim)) == True{} : Bool}, hb)
    case k Rr.RDone{}:
      Nt.clash.ft({dr_end(Dr.drive(k, Dr.DEnd{acc, Rr.RDone{}}, z, lim)) == True{} : Bool}, hb)

# a bad status: gs_after asks to stop
def DBQ(+p: Nat, -zz: W.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, +e2: Bool, st: Rr.Rs, +hb: {bst(st) == True{} : Bool}, +g: Rr.Gi, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Dr.Wv>, +z: List<&2, U32>, +lim: U32)
    -> {dr_end(Dr.drive(1n+p, Dr.DQ{Rr.gs_after(Rr.Rd{zz, crc, cnt, total, from, at, e2, st}, g), ss, base, acc}, z, lim)) == True{} : Bool}:
  match st:
    case Rr.RBadCrc{}:
      DBE(p, acc, Rr.RBadCrc{}, {==}, z, lim)
    case Rr.RBadSize{}:
      DBE(p, acc, Rr.RBadSize{}, {==}, z, lim)
    case Rr.RBadData{}:
      DBE(p, acc, Rr.RBadData{}, {==}, z, lim)
    case Rr.RGo{}:
      Nt.clash.ft({dr_end(Dr.drive(1n+p, Dr.DQ{Rr.gs_after(Rr.Rd{zz, crc, cnt, total, from, at, e2, Rr.RGo{}}, g), ss, base, acc}, z, lim)) == True{} : Bool}, hb)
    case Rr.RFull{}:
      Nt.clash.ft({dr_end(Dr.drive(1n+p, Dr.DQ{Rr.gs_after(Rr.Rd{zz, crc, cnt, total, from, at, e2, Rr.RFull{}}, g), ss, base, acc}, z, lim)) == True{} : Bool}, hb)
    case Rr.RIn{}:
      Nt.clash.ft({dr_end(Dr.drive(1n+p, Dr.DQ{Rr.gs_after(Rr.Rd{zz, crc, cnt, total, from, at, e2, Rr.RIn{}}, g), ss, base, acc}, z, lim)) == True{} : Bool}, hb)
    case Rr.RDone{}:
      Nt.clash.ft({dr_end(Dr.drive(1n+p, Dr.DQ{Rr.gs_after(Rr.Rd{zz, crc, cnt, total, from, at, e2, Rr.RDone{}}, g), ss, base, acc}, z, lim)) == True{} : Bool}, hb)

# done: the last window shown, the drive ends done
def DDQ(+p: Nat, zz: W.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, +e2: Bool, +g: Rr.Gi, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Dr.Wv>, +z: List<&2, U32>, +lim: U32)
    -> {dr_end(Dr.drive(1n+p, Dr.DQ{Rr.gs_after(Rr.Rd{zz, crc, cnt, total, from, at, e2, Rr.RDone{}}, g), ss, base, acc}, z, lim)) == True{} : Bool}:
  match zz:
    case W.Wz{br, out, +pos, ph, last}:
      DWT(Dr.get_bytes(U32.to_nat(pos), Dr.Gb{out, []}, 0), p, pos, Rr.Gs{Rr.Rd{W.Wz{br, Array.new(U32, 0n, 0), pos, ph, last}, crc, cnt, total, from, at, e2, Rr.RDone{}}, g}, ss, base, acc, z, lim)
