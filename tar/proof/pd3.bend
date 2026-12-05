# tar c's plain batches from the world (pd.bend), part 3: one batch. A
# batch fills from a buffer acc0 of at most 32768 bytes, at pos0 = |acc0|,
# up to lim = pos0 + pay (the plain batches: acc0 = [], pos0 = 0; the
# gzip ones after the first: |acc0| = 32768). H.*: fi.bend's hypotheses
# for it. B.*: its steps' needs hold (pok), its end state's facts
# (bfacts, the stream's facts and bytes), k <= 16384, and progress: a
# batch that is not the last consumes dl bytes of the stream. P.*: the
# same for the plain batches, at PL.pr.
import Base
import ../../deflate/proof/array.bend as Arr
import ../../deflate/proof/packed.bend as Pk
import ../../deflate/proof/link.bend as Lk
import ../../deflate/proof/chunks2.bend as C2
import ../../deflate/proof/tar3.bend as T3
import ../../deflate/tar.bend as T
import ../core.bend as Tar
import ./fm.bend as M
import ./fi.bend as I
import ./fi2.bend as I2
import ./fi3.bend as I3
import ./fs1.bend as F1
import ./pl.bend as PL
import ./pl2.bend as PL2
import ./pc.bend as PC
import ./cf.bend as CF
import ./pd2.bend as A

# The batch's hypotheses
# ----------------------

# |acc0| + pay < 2^32
def H.U(+th: U32, +acc0: List<&2, U32>, +hA: {Nat.is_lt(Pk.lenn(acc0), 1n+32768n) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Pk.lenn(acc0), U32.to_nat(PC.pay(th))), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  +A0 = Pk.lenn(acc0)
  +PN = U32.to_nat(PC.pay(th))
  +h0 = C2.add.le.l(A0, 32768n, PN, hA)
  +h1 = C2.le.trans(Nat.add(A0, PN), Nat.add(32768n, PN), Arr.AR.P2(24n), h0, CF.p24(th))
  +h2 = I.ltR(Arr.AR.P2(24n), Arr.AR.P2(32n), Arr.C4.Nat.up(32n, 1n), True{}, A.p2u(32n), Arr.AR.p2.lt(24n, 32n, {==}))
  C2.lelt(Nat.add(A0, PN), Arr.AR.P2(24n), Arr.C4.Nat.up(32n, 1n), h1, h2)

# lim = |acc0| + pay
def H.L(+th: U32, +acc0: List<&2, U32>, +pos0: U32, +hP: {U32.to_nat(pos0) == Pk.lenn(acc0) : Nat}, +hA: {Nat.is_lt(Pk.lenn(acc0), 1n+32768n) == True{} : Bool})
    -> {U32.to_nat((pos0 + PC.pay(th) : U32)) == Nat.add(Pk.lenn(acc0), U32.to_nat(PC.pay(th))) : Nat}:
  +A0 = Pk.lenn(acc0)
  +PN = U32.to_nat(PC.pay(th))
  +Np = U32.to_nat(pos0)
  +eN = Equal.cong(Nat, Nat, z => Nat.add(z, PN), A0, Np, Equal.sym(Nat, Np, A0, hP))
  +h4 = I.ltL(Nat.add(A0, PN), Nat.add(Np, PN), Arr.C4.Nat.up(32n, 1n), True{}, eN, H.U(th, acc0, hA))
  Equal.trans(Nat, U32.to_nat((pos0 + PC.pay(th) : U32)), Nat.add(Np, PN), Nat.add(A0, PN), Arr.BP.U.add(pos0, PC.pay(th), h4), Equal.sym(Nat, Nat.add(A0, PN), Nat.add(Np, PN), eN))

# |acc0| <= lim
def H.PL(+th: U32, +acc0: List<&2, U32>, +pos0: U32, +hP: {U32.to_nat(pos0) == Pk.lenn(acc0) : Nat}, +hA: {Nat.is_lt(Pk.lenn(acc0), 1n+32768n) == True{} : Bool})
    -> {Nat.is_lt(U32.to_nat((pos0 + PC.pay(th) : U32)), Pk.lenn(acc0)) == False{} : Bool}:
  +A0 = Pk.lenn(acc0)
  +PN = U32.to_nat(PC.pay(th))
  +Lm = U32.to_nat((pos0 + PC.pay(th) : U32))
  I.ltL(Nat.add(A0, PN), Lm, A0, False{}, Equal.sym(Nat, Lm, Nat.add(A0, PN), H.L(th, acc0, pos0, hP, hA)), C2.le.flip(A0, Nat.add(A0, PN), C2.le.addr(A0, PN)))

# lim + 10256 < Bd(D)
def H.R(+th: U32, +acc0: List<&2, U32>, +pos0: U32, +hP: {U32.to_nat(pos0) == Pk.lenn(acc0) : Nat}, +hA: {Nat.is_lt(Pk.lenn(acc0), 1n+32768n) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(U32.to_nat((pos0 + PC.pay(th) : U32)), 10256n), Lk.Bd(U32.to_nat(PC.dep(th)))) == True{} : Bool}:
  +A0 = Pk.lenn(acc0)
  +PN = U32.to_nat(PC.pay(th))
  +X = Nat.add(A0, PN)
  +Lm = U32.to_nat((pos0 + PC.pay(th) : U32))
  +D = U32.to_nat(PC.dep(th))
  +h1 = C2.add.le(X, 10256n, Nat.add(32768n, PN), 16384n, C2.add.le.l(A0, 32768n, PN, hA), {==})
  +h2 = C2.lelt(Nat.add(X, 10256n), Nat.add(Nat.add(32768n, PN), 16384n), Lk.Bd(D), h1, CF.room(th))
  I.ltL(Nat.add(X, 10256n), Nat.add(Lm, 10256n), Lk.Bd(D), True{}, Equal.cong(Nat, Nat, z => Nat.add(z, 10256n), X, Lm, Equal.sym(Nat, Lm, X, H.L(th, acc0, pos0, hP, hA))), h2)

def HOK(g: M.GsD, +pos: U32, +lim: U32, +em: {U32.is_le((pos + 512 : U32), lim) == True{} : Bool}) -> {I.hok(True{}, g, pos, lim) == True{} : Bool}:
  match g:
    case M.DFiles{ts}:
      I.hokf.ok(ts, True{}, pos, lim, em)
    case M.DData{n, s, at, rest}:
      {==}
    case M.DPad{rest, l}:
      {==}
    case M.DZero{l}:
      {==}
    case M.DDone{}:
      {==}

# a header fits at pos0: pos0 + 512 <= lim
def H.h(+th: U32, +g: M.GsD, +acc0: List<&2, U32>, +pos0: U32, +hP: {U32.to_nat(pos0) == Pk.lenn(acc0) : Nat}, +hA: {Nat.is_lt(Pk.lenn(acc0), 1n+32768n) == True{} : Bool})
    -> {I.hok(True{}, g, pos0, (pos0 + PC.pay(th) : U32)) == True{} : Bool}:
  +A0 = Pk.lenn(acc0)
  +PN = U32.to_nat(PC.pay(th))
  +Np = U32.to_nat(pos0)
  +lim = (pos0 + PC.pay(th) : U32)
  +Lm = U32.to_nat(lim)
  +p5 = (pos0 + 512 : U32)
  +h512 = A.P512(th)
  +hge = I.ge.add.l(A0, PN, 512n, C2.le.flip(512n, PN, h512))
  +hb0 = C2.lelt(Nat.add(A0, 512n), Nat.add(A0, PN), Arr.C4.Nat.up(32n, 1n), C2.add.le.r(A0, 512n, PN, h512), H.U(th, acc0, hA))
  +e = Equal.trans(Nat, Nat.add(A0, 512n), Nat.add(Np, 512n), Nat.add(Np, U32.to_nat(512)),
    Equal.cong(Nat, Nat, z => Nat.add(z, 512n), A0, Np, Equal.sym(Nat, Np, A0, hP)),
    Equal.cong(Nat, Nat, z => Nat.add(Np, z), 512n, U32.to_nat(512), Equal.sym(Nat, U32.to_nat(512), 512n, I.n512())))
  +hb = I.ltL(Nat.add(A0, 512n), Nat.add(Np, U32.to_nat(512)), Arr.C4.Nat.up(32n, 1n), True{}, e, hb0)
  +e5 = Equal.trans(Nat, U32.to_nat(p5), Nat.add(Np, U32.to_nat(512)), Nat.add(A0, 512n), Arr.BP.U.add(pos0, 512, hb), Equal.sym(Nat, Nat.add(A0, 512n), Nat.add(Np, U32.to_nat(512)), e))
  +s1 = I.ltL(Nat.add(A0, PN), Lm, Nat.add(A0, 512n), False{}, Equal.sym(Nat, Lm, Nat.add(A0, PN), H.L(th, acc0, pos0, hP, hA)), hge)
  +s2 = I.ltR(Lm, Nat.add(A0, 512n), U32.to_nat(p5), False{}, Equal.sym(Nat, U32.to_nat(p5), Nat.add(A0, 512n), e5), s1)
  +em = Equal.trans(Bool, U32.is_le(p5, lim), Bool.not(Nat.is_lt(Lm, U32.to_nat(p5))), True{}, Arr.BP.U.le(p5, lim), Equal.cong(Bool, Bool, z => Bool.not(z), Nat.is_lt(Lm, U32.to_nat(p5)), False{}, s2))
  HOK(g, pos0, lim, em)

# Bytes
# -----

def bro.in(xs: List<&2, U32>, +acc: List<&2, U32>, +hx: {T.bytes_ok(xs) == True{} : Bool}, +ha: {T.bytes_ok(acc) == True{} : Bool}) -> {T.bytes_ok(Lk.rev_onto(xs, acc)) == True{} : Bool}:
  match xs:
    case Nil{}:
      ha
    case Con{+h, +t}:
      +hh = I.andl(U32.is_lt(h, 256), T.bytes_ok(t), hx)
      +ht = I.andr(U32.is_lt(h, 256), T.bytes_ok(t), hx)
      bro.in(t, Con{h, acc}, ht, I.andI(U32.is_lt(h, 256), T.bytes_ok(acc), hh, ha))

def bro.r(xs: List<&2, U32>, +acc: List<&2, U32>, +h: {T.bytes_ok(Lk.rev_onto(xs, acc)) == True{} : Bool}) -> {T.bytes_ok(acc) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{+x, +t}:
      I.andr(U32.is_lt(x, 256), T.bytes_ok(acc), bro.r(t, Con{x, acc}, h))

def bro.l(xs: List<&2, U32>, +acc: List<&2, U32>, +h: {T.bytes_ok(Lk.rev_onto(xs, acc)) == True{} : Bool}) -> {T.bytes_ok(xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +hc = bro.r(t, Con{x, acc}, h)
      I.andI(U32.is_lt(x, 256), T.bytes_ok(t), I.andl(U32.is_lt(x, 256), T.bytes_ok(acc), hc), bro.l(t, Con{x, acc}, h))

# bfacts from its parts
def BFM(r: M.PfR, +D: Nat, +hp: {U32.to_nat(M.pf.pos(r)) == Pk.lenn(M.pf.acc(r)) : Nat}, +hl: {Nat.is_lt(Pk.lenn(M.pf.acc(r)), Lk.Bd(D)) == True{} : Bool}, +hb: {T.bytes_ok(M.pf.acc(r)) == True{} : Bool}, +hd: {Bool.or(Bool.not(M.pf.done(r)), PL2.gdn(M.pf.g(r))) == True{} : Bool})
    -> {PL2.bfacts(r, D) == True{} : Bool}:
  match r:
    case M.PfR{+g, +a, +p, +d, k}:
      +Q = Bool.or(Bool.not(d), PL2.gdn(g))
      I.andI(Nat.is_eq(U32.to_nat(p), Pk.lenn(a)), Bool.and(Nat.is_lt(Pk.lenn(a), Lk.Bd(D)), Bool.and(T.bytes_ok(a), Q)), I.EQT(U32.to_nat(p), Pk.lenn(a), hp),
        I.andI(Nat.is_lt(Pk.lenn(a), Lk.Bd(D)), Bool.and(T.bytes_ok(a), Q), hl, I.andI(T.bytes_ok(a), Q, hb, hd)))

# One batch
# ---------

# its steps' needs
def B.pok(+th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +acc0: List<&2, U32>, +pos0: U32, +hP: {U32.to_nat(pos0) == Pk.lenn(acc0) : Nat}, +hA: {Nat.is_lt(Pk.lenn(acc0), 1n+32768n) == True{} : Bool}, +hg: {I.gok(W, g) == True{} : Bool})
    -> {M.pok(16384n, True{}, g, acc0, pos0, (pos0 + PC.pay(th) : U32), W, U32.to_nat(PC.dep(th))) == True{} : Bool}:
  I2.PI(16384n, True{}, g, acc0, pos0, (pos0 + PC.pay(th) : U32), W, U32.to_nat(PC.dep(th)), CF.h2(th), hP, H.PL(th, acc0, pos0, hP, hA), H.R(th, acc0, pos0, hP, hA), hg, H.h(th, g, acc0, pos0, hP, hA))

# at most 16384 fill requests
def B.k(+th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +acc0: List<&2, U32>, +pos0: U32)
    -> {Nat.is_lt(M.pf.k(M.pf(16384n, True{}, g, acc0, pos0, (pos0 + PC.pay(th) : U32), W)), 1n+16384n) == True{} : Bool}:
  +R = M.pf(16384n, True{}, g, acc0, pos0, (pos0 + PC.pay(th) : U32), W)
  C2.nlt.le(M.pf.k(R), 16384n, I2.PK(16384n, True{}, g, acc0, pos0, (pos0 + PC.pay(th) : U32), W))

# the stream after it keeps its facts
def B.gok(+th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +acc0: List<&2, U32>, +pos0: U32, +hP: {U32.to_nat(pos0) == Pk.lenn(acc0) : Nat}, +hA: {Nat.is_lt(Pk.lenn(acc0), 1n+32768n) == True{} : Bool}, +hg: {I.gok(W, g) == True{} : Bool})
    -> {I.gok(W, M.pf.g(M.pf(16384n, True{}, g, acc0, pos0, (pos0 + PC.pay(th) : U32), W))) == True{} : Bool}:
  I2.PO.g(16384n, True{}, g, acc0, pos0, (pos0 + PC.pay(th) : U32), W, U32.to_nat(PC.dep(th)), CF.h2(th), hP, H.PL(th, acc0, pos0, hP, hA), H.R(th, acc0, pos0, hP, hA), hg, H.h(th, g, acc0, pos0, hP, hA))

# the bytes written are the stream's (fs1's ST)
def B.st(+th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +acc0: List<&2, U32>, +pos0: U32, +hP: {U32.to_nat(pos0) == Pk.lenn(acc0) : Nat}, +hA: {Nat.is_lt(Pk.lenn(acc0), 1n+32768n) == True{} : Bool}, +hg: {I.gok(W, g) == True{} : Bool})
    -> {Lk.rev_onto(M.gs(W, g), acc0) == Lk.rev_onto(M.gs(W, M.pf.g(M.pf(16384n, True{}, g, acc0, pos0, (pos0 + PC.pay(th) : U32), W))), M.pf.acc(M.pf(16384n, True{}, g, acc0, pos0, (pos0 + PC.pay(th) : U32), W))) : List<&2, U32>}:
  F1.ST(16384n, True{}, g, acc0, pos0, (pos0 + PC.pay(th) : U32), W, U32.to_nat(PC.dep(th)), B.pok(th, W, g, acc0, pos0, hP, hA, hg))

# bytes in, bytes out: the batch's and the stream left's
def B.bb(+th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +acc0: List<&2, U32>, +pos0: U32, +hP: {U32.to_nat(pos0) == Pk.lenn(acc0) : Nat}, +hA: {Nat.is_lt(Pk.lenn(acc0), 1n+32768n) == True{} : Bool}, +hg: {I.gok(W, g) == True{} : Bool}, +hb0: {T.bytes_ok(acc0) == True{} : Bool}, +hbs: {T.bytes_ok(M.gs(W, g)) == True{} : Bool})
    -> {T.bytes_ok(Lk.rev_onto(M.gs(W, M.pf.g(M.pf(16384n, True{}, g, acc0, pos0, (pos0 + PC.pay(th) : U32), W))), M.pf.acc(M.pf(16384n, True{}, g, acc0, pos0, (pos0 + PC.pay(th) : U32), W)))) == True{} : Bool}:
  +R = M.pf(16384n, True{}, g, acc0, pos0, (pos0 + PC.pay(th) : U32), W)
  +X0 = Lk.rev_onto(M.gs(W, g), acc0)
  +X1 = Lk.rev_onto(M.gs(W, M.pf.g(R)), M.pf.acc(R))
  Equal.trans(Bool, T.bytes_ok(X1), T.bytes_ok(X0), True{}, Equal.cong(List<&2, U32>, Bool, z => T.bytes_ok(z), X1, X0, Equal.sym(List<&2, U32>, X0, X1, B.st(th, W, g, acc0, pos0, hP, hA, hg))), bro.in(M.gs(W, g), acc0, hbs, hb0))

def B.bg(+th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +acc0: List<&2, U32>, +pos0: U32, +hP: {U32.to_nat(pos0) == Pk.lenn(acc0) : Nat}, +hA: {Nat.is_lt(Pk.lenn(acc0), 1n+32768n) == True{} : Bool}, +hg: {I.gok(W, g) == True{} : Bool}, +hb0: {T.bytes_ok(acc0) == True{} : Bool}, +hbs: {T.bytes_ok(M.gs(W, g)) == True{} : Bool})
    -> {T.bytes_ok(M.gs(W, M.pf.g(M.pf(16384n, True{}, g, acc0, pos0, (pos0 + PC.pay(th) : U32), W)))) == True{} : Bool}:
  +R = M.pf(16384n, True{}, g, acc0, pos0, (pos0 + PC.pay(th) : U32), W)
  bro.l(M.gs(W, M.pf.g(R)), M.pf.acc(R), B.bb(th, W, g, acc0, pos0, hP, hA, hg, hb0, hbs))

def B.ba(+th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +acc0: List<&2, U32>, +pos0: U32, +hP: {U32.to_nat(pos0) == Pk.lenn(acc0) : Nat}, +hA: {Nat.is_lt(Pk.lenn(acc0), 1n+32768n) == True{} : Bool}, +hg: {I.gok(W, g) == True{} : Bool}, +hb0: {T.bytes_ok(acc0) == True{} : Bool}, +hbs: {T.bytes_ok(M.gs(W, g)) == True{} : Bool})
    -> {T.bytes_ok(M.pf.acc(M.pf(16384n, True{}, g, acc0, pos0, (pos0 + PC.pay(th) : U32), W))) == True{} : Bool}:
  +R = M.pf(16384n, True{}, g, acc0, pos0, (pos0 + PC.pay(th) : U32), W)
  bro.r(M.gs(W, M.pf.g(R)), M.pf.acc(R), B.bb(th, W, g, acc0, pos0, hP, hA, hg, hb0, hbs))

# done, the stream has ended
def B.dn(d: Bool, +th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +acc0: List<&2, U32>, +pos0: U32, +hP: {U32.to_nat(pos0) == Pk.lenn(acc0) : Nat}, +hA: {Nat.is_lt(Pk.lenn(acc0), 1n+32768n) == True{} : Bool}, +hg: {I.gok(W, g) == True{} : Bool},
    +ed: {M.pf.done(M.pf(16384n, True{}, g, acc0, pos0, (pos0 + PC.pay(th) : U32), W)) == d : Bool})
    -> {Bool.or(Bool.not(M.pf.done(M.pf(16384n, True{}, g, acc0, pos0, (pos0 + PC.pay(th) : U32), W))), PL2.gdn(M.pf.g(M.pf(16384n, True{}, g, acc0, pos0, (pos0 + PC.pay(th) : U32), W)))) == True{} : Bool}:
  match d:
    case True{}:
      +R = M.pf(16384n, True{}, g, acc0, pos0, (pos0 + PC.pay(th) : U32), W)
      +eg = I2.PO.done(16384n, True{}, g, acc0, pos0, (pos0 + PC.pay(th) : U32), W, U32.to_nat(PC.dep(th)), CF.h2(th), hP, H.PL(th, acc0, pos0, hP, hA), H.R(th, acc0, pos0, hP, hA), hg, H.h(th, g, acc0, pos0, hP, hA), ed)
      +gd = Equal.cong(M.GsD, Bool, z => PL2.gdn(z), M.pf.g(R), M.DDone{}, eg)
      Equal.trans(Bool, Bool.or(Bool.not(M.pf.done(R)), PL2.gdn(M.pf.g(R))), Bool.or(Bool.not(True{}), PL2.gdn(M.pf.g(R))), True{}, Equal.cong(Bool, Bool, z => Bool.or(Bool.not(z), PL2.gdn(M.pf.g(R))), M.pf.done(R), True{}, ed), gd)
    case False{}:
      +R = M.pf(16384n, True{}, g, acc0, pos0, (pos0 + PC.pay(th) : U32), W)
      Equal.trans(Bool, Bool.or(Bool.not(M.pf.done(R)), PL2.gdn(M.pf.g(R))), Bool.or(Bool.not(False{}), PL2.gdn(M.pf.g(R))), True{}, Equal.cong(Bool, Bool, z => Bool.or(Bool.not(z), PL2.gdn(M.pf.g(R))), M.pf.done(R), False{}, ed), {==})

# the end state's facts (pl2's bfacts: position, room, bytes, done at the end)
def B.bf(+th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +acc0: List<&2, U32>, +pos0: U32, +hP: {U32.to_nat(pos0) == Pk.lenn(acc0) : Nat}, +hA: {Nat.is_lt(Pk.lenn(acc0), 1n+32768n) == True{} : Bool}, +hg: {I.gok(W, g) == True{} : Bool}, +hb0: {T.bytes_ok(acc0) == True{} : Bool}, +hbs: {T.bytes_ok(M.gs(W, g)) == True{} : Bool})
    -> {PL2.bfacts(M.pf(16384n, True{}, g, acc0, pos0, (pos0 + PC.pay(th) : U32), W), U32.to_nat(PC.dep(th))) == True{} : Bool}:
  +lim = (pos0 + PC.pay(th) : U32)
  +R = M.pf(16384n, True{}, g, acc0, pos0, lim, W)
  +D = U32.to_nat(PC.dep(th))
  +hPL = H.PL(th, acc0, pos0, hP, hA)
  +hR = H.R(th, acc0, pos0, hP, hA)
  +hh = H.h(th, g, acc0, pos0, hP, hA)
  +hp = I2.PO.pos(16384n, True{}, g, acc0, pos0, lim, W, D, CF.h2(th), hP, hPL, hR, hg, hh)
  +hle = C2.nlt.le(Pk.lenn(M.pf.acc(R)), U32.to_nat(lim), I2.PO.le(16384n, True{}, g, acc0, pos0, lim, W, D, CF.h2(th), hP, hPL, hR, hg, hh))
  +hl = C2.lelt(Pk.lenn(M.pf.acc(R)), U32.to_nat(lim), Lk.Bd(D), hle, I.LB(U32.to_nat(lim), D, hR))
  +hd = B.dn(M.pf.done(R), th, W, g, acc0, pos0, hP, hA, hg, {==})
  BFM(R, D, hp, hl, B.ba(th, W, g, acc0, pos0, hP, hA, hg, hb0, hbs), hd)

# progress: not done, the stream left is at least dl bytes shorter (for
# any dl with dl + 10240 <= pay and 3 dl + 1537 <= 16384 512; pd2's PAY and
# K3 give dl = 2^19)
def B.prog(+th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +acc0: List<&2, U32>, +pos0: U32, +hP: {U32.to_nat(pos0) == Pk.lenn(acc0) : Nat}, +hA: {Nat.is_lt(Pk.lenn(acc0), 1n+32768n) == True{} : Bool}, +hg: {I.gok(W, g) == True{} : Bool},
    +dl: Nat, +hd1: {Nat.is_lt(Nat.add(dl, 10240n), 1n+U32.to_nat(PC.pay(th))) == True{} : Bool}, +hd2: {Nat.is_lt(Nat.add(Nat.mul(3n, dl), 1537n), 1n+Nat.mul(16384n, 512n)) == True{} : Bool},
    +hnd: {M.pf.done(M.pf(16384n, True{}, g, acc0, pos0, (pos0 + PC.pay(th) : U32), W)) == False{} : Bool})
    -> {Nat.is_lt(Nat.add(dl, Pk.lenn(M.gs(W, M.pf.g(M.pf(16384n, True{}, g, acc0, pos0, (pos0 + PC.pay(th) : U32), W))))), 1n+Pk.lenn(M.gs(W, g))) == True{} : Bool}:
  +lim = (pos0 + PC.pay(th) : U32)
  +R = M.pf(16384n, True{}, g, acc0, pos0, lim, W)
  +D = U32.to_nat(PC.dep(th))
  +A0 = Pk.lenn(acc0)
  +A1 = Pk.lenn(M.pf.acc(R))
  +L = U32.to_nat(lim)
  +G = Pk.lenn(M.gs(W, g))
  +G1 = Pk.lenn(M.gs(W, M.pf.g(R)))
  +S0 = Lk.rev_onto(M.gs(W, g), acc0)
  +S1 = Lk.rev_onto(M.gs(W, M.pf.g(R)), M.pf.acc(R))
  +F = Nat.mul(16384n, 512n)
  +pr = I3.PR(16384n, g, acc0, pos0, lim, W, D, CF.h2(th), hP, H.PL(th, acc0, pos0, hP, hA), H.R(th, acc0, pos0, hP, hA), hg, H.h(th, g, acc0, pos0, hP, hA))
  +pr1 = PL.orf(M.pf.done(R), Bool.or(Nat.is_lt(L, Nat.add(A1, 10240n)), Nat.is_lt(Nat.add(F, Nat.mul(3n, A0)), Nat.add(Nat.mul(3n, A1), 1537n))), hnd, pr)
  +ha = A.PROGA(Nat.is_lt(L, Nat.add(A1, 10240n)), A0, A1, L, U32.to_nat(PC.pay(th)), F, dl, H.L(th, acc0, pos0, hP, hA), hd1, hd2, {==}, pr1)
  +est = Equal.trans(Nat, Nat.add(G, A0), Pk.lenn(S0), Nat.add(G1, A1), Equal.sym(Nat, Pk.lenn(S0), Nat.add(G, A0), T3.ro.len(M.gs(W, g), acc0)),
    Equal.trans(Nat, Pk.lenn(S0), Pk.lenn(S1), Nat.add(G1, A1), Equal.cong(List<&2, U32>, Nat, z => Pk.lenn(z), S0, S1, B.st(th, W, g, acc0, pos0, hP, hA, hg)), T3.ro.len(M.gs(W, M.pf.g(R)), M.pf.acc(R))))
  A.LEFT(G, G1, A0, A1, dl, est, ha)

# The plain batches (acc0 = [], pos0 = 0)
# ---------------------------------------

def P.pok(+th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +hg: {I.gok(W, g) == True{} : Bool})
    -> {M.pok(16384n, True{}, g, [], 0, (0 + PC.pay(th) : U32), W, U32.to_nat(PC.dep(th))) == True{} : Bool}:
  B.pok(th, W, g, [], 0, {==}, {==}, hg)

def P.k(+th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD) -> {Nat.is_lt(M.pf.k(PL.pr(g, PC.pay(th), W)), 1n+16384n) == True{} : Bool}:
  B.k(th, W, g, [], 0)

def P.gok(+th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +hg: {I.gok(W, g) == True{} : Bool}) -> {I.gok(W, M.pf.g(PL.pr(g, PC.pay(th), W))) == True{} : Bool}:
  B.gok(th, W, g, [], 0, {==}, {==}, hg)

def P.bg(+th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +hg: {I.gok(W, g) == True{} : Bool}, +hbs: {T.bytes_ok(M.gs(W, g)) == True{} : Bool}) -> {T.bytes_ok(M.gs(W, M.pf.g(PL.pr(g, PC.pay(th), W)))) == True{} : Bool}:
  B.bg(th, W, g, [], 0, {==}, {==}, hg, {==}, hbs)

def P.bf(+th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +hg: {I.gok(W, g) == True{} : Bool}, +hbs: {T.bytes_ok(M.gs(W, g)) == True{} : Bool}) -> {PL2.bfacts(PL.pr(g, PC.pay(th), W), U32.to_nat(PC.dep(th))) == True{} : Bool}:
  B.bf(th, W, g, [], 0, {==}, {==}, hg, {==}, hbs)

def P.prog(+th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +hg: {I.gok(W, g) == True{} : Bool},
    +dl: Nat, +hd1: {Nat.is_lt(Nat.add(dl, 10240n), 1n+U32.to_nat(PC.pay(th))) == True{} : Bool}, +hd2: {Nat.is_lt(Nat.add(Nat.mul(3n, dl), 1537n), 1n+Nat.mul(16384n, 512n)) == True{} : Bool},
    +hnd: {M.pf.done(PL.pr(g, PC.pay(th), W)) == False{} : Bool})
    -> {Nat.is_lt(Nat.add(dl, Pk.lenn(M.gs(W, M.pf.g(PL.pr(g, PC.pay(th), W))))), 1n+Pk.lenn(M.gs(W, g))) == True{} : Bool}:
  B.prog(th, W, g, [], 0, {==}, {==}, hg, dl, hd1, hd2, hnd)
