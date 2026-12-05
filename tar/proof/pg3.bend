# tar cz's batches from the world (pg.bend), part 3: one gzip batch's
# facts (gzl2's bf) from its window (H's carry, dc its length, at most
# 32768 bytes) and its stream (gok, bytes, below the bound B29 with H).
# The batch is pd3's at acc0 = the window, pos0 = dc. B23, P24 and B29
# stay abstract (e23, e24 pin them).
import Base
import ../../deflate/proof/array.bend as Arr
import ../../deflate/proof/packed.bend as Pk
import ../../deflate/proof/link.bend as Lk
import ../../deflate/proof/chunks2.bend as C2
import ../../deflate/proof/bign.bend as Bn
import ../../deflate/proof/tar2.bend as T2
import ../../deflate/tar.bend as T
import ../../deflate/roundtrip.bend as R
import ../core.bend as Tar
import ./fm.bend as M
import ./fi.bend as I
import ./fi2.bend as I2
import ./pl2.bend as PL2
import ./pc.bend as PC
import ./cf.bend as CF
import ./gzm.bend as GZM
import ./gzl1.bend as G1
import ./gzl2.bend as G2
import ./gzl5.bend as G5
import ./pd2.bend as A
import ./pd3.bend as B
import ./pg2.bend as Q

# Lengths
# -------

# the buffer is at most lim
def Z.le(+th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +hP: {U32.to_nat(dc) == Pk.lenn(Lk.rev_onto(R.carry(H), [])) : Nat}, +hA: {Nat.is_lt(Pk.lenn(Lk.rev_onto(R.carry(H), [])), 1n+32768n) == True{} : Bool}, +hg: {I.gok(W, g) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W))), 1n+U32.to_nat((dc + PC.pay(th) : U32))) == True{} : Bool}:
  C2.nlt.le(Pk.lenn(M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W))), U32.to_nat((dc + PC.pay(th) : U32)), I2.PO.le(16384n, True{}, g, Lk.rev_onto(R.carry(H), []), dc, (dc + PC.pay(th) : U32), W, U32.to_nat(PC.dep(th)), CF.h2(th), hP, B.H.PL(th, Lk.rev_onto(R.carry(H), []), dc, hP, hA), B.H.R(th, Lk.rev_onto(R.carry(H), []), dc, hP, hA), hg, B.H.h(th, g, Lk.rev_onto(R.carry(H), []), dc, hP, hA)))

# the buffer is the payload onto the window
def Z.fa(+th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +H: List<&2, U32>, +dc: U32) -> {Pk.lenn(M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W))) == Nat.add(Pk.lenn(G1.pb(g, dc, PC.pay(th), W)), Pk.lenn(Lk.rev_onto(R.carry(H), []))) : Nat}:
  Equal.trans(Nat, Pk.lenn(M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W))), Pk.lenn(Lk.rev_onto(G1.pb(g, dc, PC.pay(th), W), Lk.rev_onto(R.carry(H), []))), Nat.add(Pk.lenn(G1.pb(g, dc, PC.pay(th), W)), Pk.lenn(Lk.rev_onto(R.carry(H), []))), Equal.cong(List<&2, U32>, Nat, z => Pk.lenn(z), M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W)), Lk.rev_onto(G1.pb(g, dc, PC.pay(th), W), Lk.rev_onto(R.carry(H), [])), G1.FA(g, H, dc, PC.pay(th), W)), GZM.lro(G1.pb(g, dc, PC.pay(th), W), Lk.rev_onto(R.carry(H), [])))

# the stream is the payload then the stream after
def Z.gs(+th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +hP: {U32.to_nat(dc) == Pk.lenn(Lk.rev_onto(R.carry(H), [])) : Nat}, +hA: {Nat.is_lt(Pk.lenn(Lk.rev_onto(R.carry(H), [])), 1n+32768n) == True{} : Bool}, +hg: {I.gok(W, g) == True{} : Bool}) -> {Pk.lenn(M.gs(W, g)) == Nat.add(Pk.lenn(G1.pb(g, dc, PC.pay(th), W)), Pk.lenn(M.gs(W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W))))) : Nat}:
  Equal.trans(Nat, Pk.lenn(M.gs(W, g)), Pk.lenn(T.app(G1.pb(g, dc, PC.pay(th), W), M.gs(W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W))))), Nat.add(Pk.lenn(G1.pb(g, dc, PC.pay(th), W)), Pk.lenn(M.gs(W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W))))), Equal.cong(List<&2, U32>, Nat, z => Pk.lenn(z), M.gs(W, g), T.app(G1.pb(g, dc, PC.pay(th), W), M.gs(W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)))), G5.GSB(g, H, dc, PC.pay(th), W, U32.to_nat(PC.dep(th)), B.B.pok(th, W, g, Lk.rev_onto(R.carry(H), []), dc, hP, hA, hg))), G1.lnapp(G1.pb(g, dc, PC.pay(th), W), M.gs(W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)))))

# the payload is at most the buffer
def Z.lb(+th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +H: List<&2, U32>, +dc: U32) -> {Nat.is_lt(Pk.lenn(G1.pb(g, dc, PC.pay(th), W)), 1n+Pk.lenn(M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W)))) == True{} : Bool}:
  C2.le.rwr(Pk.lenn(M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W))), Nat.add(Pk.lenn(G1.pb(g, dc, PC.pay(th), W)), Pk.lenn(Lk.rev_onto(R.carry(H), []))), Pk.lenn(G1.pb(g, dc, PC.pay(th), W)), Z.fa(th, W, g, H, dc), C2.le.addr(Pk.lenn(G1.pb(g, dc, PC.pay(th), W)), Pk.lenn(Lk.rev_onto(R.carry(H), []))))

# the buffer is at most 2^24
def Z.lp(+th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +hP: {U32.to_nat(dc) == Pk.lenn(Lk.rev_onto(R.carry(H), [])) : Nat}, +hA: {Nat.is_lt(Pk.lenn(Lk.rev_onto(R.carry(H), [])), 1n+32768n) == True{} : Bool}, +hg: {I.gok(W, g) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W))), 1n+Arr.AR.P2(24n)) == True{} : Bool}:
  +h1 = C2.le.trans(Nat.add(Pk.lenn(Lk.rev_onto(R.carry(H), [])), U32.to_nat(PC.pay(th))), Nat.add(32768n, U32.to_nat(PC.pay(th))), Arr.AR.P2(24n), C2.add.le.l(Pk.lenn(Lk.rev_onto(R.carry(H), [])), 32768n, U32.to_nat(PC.pay(th)), hA), CF.p24(th))
  C2.le.trans(Pk.lenn(M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W))), U32.to_nat((dc + PC.pay(th) : U32)), Arr.AR.P2(24n), Z.le(th, W, g, H, dc, hP, hA, hg), C2.le.rw(U32.to_nat((dc + PC.pay(th) : U32)), Nat.add(Pk.lenn(Lk.rev_onto(R.carry(H), [])), U32.to_nat(PC.pay(th))), Arr.AR.P2(24n), B.H.L(th, Lk.rev_onto(R.carry(H), []), dc, hP, hA), h1))

# the buffer is below Bd(D)
def Z.lD(+th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +hP: {U32.to_nat(dc) == Pk.lenn(Lk.rev_onto(R.carry(H), [])) : Nat}, +hA: {Nat.is_lt(Pk.lenn(Lk.rev_onto(R.carry(H), [])), 1n+32768n) == True{} : Bool}, +hg: {I.gok(W, g) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W))), Lk.Bd(U32.to_nat(PC.dep(th)))) == True{} : Bool}:
  C2.lelt(Pk.lenn(M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W))), U32.to_nat((dc + PC.pay(th) : U32)), Lk.Bd(U32.to_nat(PC.dep(th))), Z.le(th, W, g, H, dc, hP, hA, hg), I.LB(U32.to_nat((dc + PC.pay(th) : U32)), U32.to_nat(PC.dep(th)), B.H.R(th, Lk.rev_onto(R.carry(H), []), dc, hP, hA)))

# The facts
# ---------

def C1c(+th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +hP: {U32.to_nat(dc) == Pk.lenn(Lk.rev_onto(R.carry(H), [])) : Nat}, +hA: {Nat.is_lt(Pk.lenn(Lk.rev_onto(R.carry(H), [])), 1n+32768n) == True{} : Bool}, +hg: {I.gok(W, g) == True{} : Bool}) -> {Nat.is_eq(U32.to_nat(M.pf.pos(G1.fr(g, H, dc, PC.pay(th), W))), Pk.lenn(M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W)))) == True{} : Bool}:
  I.EQT(U32.to_nat(M.pf.pos(G1.fr(g, H, dc, PC.pay(th), W))), Pk.lenn(M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W))), I2.PO.pos(16384n, True{}, g, Lk.rev_onto(R.carry(H), []), dc, (dc + PC.pay(th) : U32), W, U32.to_nat(PC.dep(th)), CF.h2(th), hP, B.H.PL(th, Lk.rev_onto(R.carry(H), []), dc, hP, hA), B.H.R(th, Lk.rev_onto(R.carry(H), []), dc, hP, hA), hg, B.H.h(th, g, Lk.rev_onto(R.carry(H), []), dc, hP, hA)))

def C2c(+th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +hP: {U32.to_nat(dc) == Pk.lenn(Lk.rev_onto(R.carry(H), [])) : Nat}, +hA: {Nat.is_lt(Pk.lenn(Lk.rev_onto(R.carry(H), [])), 1n+32768n) == True{} : Bool}, +hg: {I.gok(W, g) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Pk.lenn(M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W))), 16n), Lk.Bd(U32.to_nat(PC.dep(th)))) == True{} : Bool}:
  +h1 = C2.add.le.l(Pk.lenn(M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W))), U32.to_nat((dc + PC.pay(th) : U32)), 16n, Z.le(th, W, g, H, dc, hP, hA, hg))
  +h2 = C2.add.le.r(U32.to_nat((dc + PC.pay(th) : U32)), 16n, 10256n, {==})
  C2.lelt(Nat.add(Pk.lenn(M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W))), 16n), Nat.add(U32.to_nat((dc + PC.pay(th) : U32)), 10256n), Lk.Bd(U32.to_nat(PC.dep(th))), C2.le.trans(Nat.add(Pk.lenn(M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W))), 16n), Nat.add(U32.to_nat((dc + PC.pay(th) : U32)), 16n), Nat.add(U32.to_nat((dc + PC.pay(th) : U32)), 10256n), h1, h2), B.H.R(th, Lk.rev_onto(R.carry(H), []), dc, hP, hA))

def C3c(+th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +hP: {U32.to_nat(dc) == Pk.lenn(Lk.rev_onto(R.carry(H), [])) : Nat}, +hA: {Nat.is_lt(Pk.lenn(Lk.rev_onto(R.carry(H), [])), 1n+32768n) == True{} : Bool}, +hg: {I.gok(W, g) == True{} : Bool}, +B23: Nat, +e23: {Lk.Bd(23n) == B23 : Nat}) -> {Nat.is_lt(Nat.add(Pk.lenn(M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W))), 16n), B23) == True{} : Bool}:
  T2.lt.sub2(Nat.add(Pk.lenn(M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W))), 16n), B23, Lk.Bd(23n), Equal.sym(Nat, Lk.Bd(23n), B23, e23), Q.B23(Pk.lenn(M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W))), Z.lp(th, W, g, H, dc, hP, hA, hg)))

def C6c(+th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +hP: {U32.to_nat(dc) == Pk.lenn(Lk.rev_onto(R.carry(H), [])) : Nat}, +hA: {Nat.is_lt(Pk.lenn(Lk.rev_onto(R.carry(H), [])), 1n+32768n) == True{} : Bool}, +hg: {I.gok(W, g) == True{} : Bool}, +P24: Nat, +e24: {1n+Arr.AR.P2(24n) == P24 : Nat}) -> {Nat.is_lt(Pk.lenn(M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W))), P24) == True{} : Bool}:
  T2.lt.sub2(Pk.lenn(M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W))), P24, 1n+Arr.AR.P2(24n), Equal.sym(Nat, 1n+Arr.AR.P2(24n), P24, e24), Z.lp(th, W, g, H, dc, hP, hA, hg))

def C8c(+th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +hP: {U32.to_nat(dc) == Pk.lenn(Lk.rev_onto(R.carry(H), [])) : Nat}, +hA: {Nat.is_lt(Pk.lenn(Lk.rev_onto(R.carry(H), [])), 1n+32768n) == True{} : Bool}, +hg: {I.gok(W, g) == True{} : Bool}) -> {U32.to_nat(R.len(G1.pb(g, dc, PC.pay(th), W))) == Pk.lenn(G1.pb(g, dc, PC.pay(th), W)) : Nat}:
  T2.len.v(G1.pb(g, dc, PC.pay(th), W), U32.to_nat(PC.dep(th)), CF.h2(th), C2.lelt(Pk.lenn(G1.pb(g, dc, PC.pay(th), W)), Pk.lenn(M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W))), Lk.Bd(U32.to_nat(PC.dep(th))), Z.lb(th, W, g, H, dc), Z.lD(th, W, g, H, dc, hP, hA, hg)))

def C9c(+th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +hP: {U32.to_nat(dc) == Pk.lenn(Lk.rev_onto(R.carry(H), [])) : Nat}, +hA: {Nat.is_lt(Pk.lenn(Lk.rev_onto(R.carry(H), [])), 1n+32768n) == True{} : Bool}, +hg: {I.gok(W, g) == True{} : Bool}) -> {U32.to_nat(R.len(R.carry(H))) == Pk.lenn(R.carry(H)) : Nat}:
  +h1 = C2.lelt(Pk.lenn(Lk.rev_onto(R.carry(H), [])), U32.to_nat((dc + PC.pay(th) : U32)), Lk.Bd(U32.to_nat(PC.dep(th))), C2.nlt.le(Pk.lenn(Lk.rev_onto(R.carry(H), [])), U32.to_nat((dc + PC.pay(th) : U32)), B.H.PL(th, Lk.rev_onto(R.carry(H), []), dc, hP, hA)), I.LB(U32.to_nat((dc + PC.pay(th) : U32)), U32.to_nat(PC.dep(th)), B.H.R(th, Lk.rev_onto(R.carry(H), []), dc, hP, hA)))
  T2.len.v(R.carry(H), U32.to_nat(PC.dep(th)), CF.h2(th), C2.lt.rw(Pk.lenn(R.carry(H)), Pk.lenn(Lk.rev_onto(R.carry(H), [])), Lk.Bd(U32.to_nat(PC.dep(th))), Equal.sym(Nat, Pk.lenn(Lk.rev_onto(R.carry(H), [])), Pk.lenn(R.carry(H)), GZM.lenro(R.carry(H))), h1))

def C10c(+th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +hP: {U32.to_nat(dc) == Pk.lenn(Lk.rev_onto(R.carry(H), [])) : Nat}, +hA: {Nat.is_lt(Pk.lenn(Lk.rev_onto(R.carry(H), [])), 1n+32768n) == True{} : Bool}, +hg: {I.gok(W, g) == True{} : Bool}, +B29: Nat, +hHG: {Nat.is_lt(Nat.add(Pk.lenn(H), Pk.lenn(M.gs(W, g))), B29) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Pk.lenn(H), Pk.lenn(G1.pb(g, dc, PC.pay(th), W))), B29) == True{} : Bool}:
  +h1 = C2.le.rwr(Pk.lenn(M.gs(W, g)), Nat.add(Pk.lenn(G1.pb(g, dc, PC.pay(th), W)), Pk.lenn(M.gs(W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W))))), Pk.lenn(G1.pb(g, dc, PC.pay(th), W)), Z.gs(th, W, g, H, dc, hP, hA, hg), C2.le.addr(Pk.lenn(G1.pb(g, dc, PC.pay(th), W)), Pk.lenn(M.gs(W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W))))))
  C2.lelt(Nat.add(Pk.lenn(H), Pk.lenn(G1.pb(g, dc, PC.pay(th), W))), Nat.add(Pk.lenn(H), Pk.lenn(M.gs(W, g))), B29, C2.add.le.r(Pk.lenn(H), Pk.lenn(G1.pb(g, dc, PC.pay(th), W)), Pk.lenn(M.gs(W, g)), h1), hHG)

# the payload is at most pay, so at most 15237120
def LEP(+LBv: Nat, +A0v: Nat, +A1v: Nat, +PNv: Nat, +Lv: Nat, +hfa: {A1v == Nat.add(LBv, A0v) : Nat}, +hL: {Lv == Nat.add(A0v, PNv) : Nat}, +hle: {Nat.is_lt(A1v, 1n+Lv) == True{} : Bool})
    -> {Nat.is_lt(LBv, 1n+PNv) == True{} : Bool}:
  +eL = Equal.trans(Nat, Lv, Nat.add(A0v, PNv), Nat.add(PNv, A0v), hL, Arr.C4.Nat.add_comm(A0v, PNv))
  +h1 = C2.le.rwb(A1v, Lv, Nat.add(PNv, A0v), eL, hle)
  +h2 = C2.le.rw(Nat.add(LBv, A0v), A1v, Nat.add(PNv, A0v), Equal.sym(Nat, A1v, Nat.add(LBv, A0v), hfa), h1)
  +h3 = I.ltR(Nat.add(LBv, A0v), 1n+Nat.add(PNv, A0v), Nat.add(1n+PNv, A0v), True{}, {==}, h2)
  Equal.trans(Bool, Nat.is_lt(LBv, 1n+PNv), Nat.is_lt(Nat.add(LBv, A0v), Nat.add(1n+PNv, A0v)), True{}, Equal.sym(Bool, Nat.is_lt(Nat.add(LBv, A0v), Nat.add(1n+PNv, A0v)), Nat.is_lt(LBv, 1n+PNv), A.rcancel(LBv, 1n+PNv, A0v)), h3)

# u <= p <= c as U32s, c abstract (a closed c's to_nat would unfold)
def ULE(+c: U32, +u: U32, +p: U32, +LBv: Nat, +eR: {U32.to_nat(u) == LBv : Nat}, +hab: {Nat.is_lt(LBv, 1n+U32.to_nat(p)) == True{} : Bool}, +hp: {U32.is_le(p, c) == True{} : Bool})
    -> {U32.is_le(u, c) == True{} : Bool}:
  +hQ = I.notT(Nat.is_lt(U32.to_nat(c), U32.to_nat(p)), Equal.trans(Bool, Bool.not(Nat.is_lt(U32.to_nat(c), U32.to_nat(p))), U32.is_le(p, c), True{}, Equal.sym(Bool, U32.is_le(p, c), Bool.not(Nat.is_lt(U32.to_nat(c), U32.to_nat(p))), Arr.BP.U.le(p, c)), hp))
  +h4 = Q.NLTM(Nat.is_lt(U32.to_nat(c), LBv), U32.to_nat(c), LBv, U32.to_nat(p), {==}, hab, hQ)
  +h5 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(c), U32.to_nat(u)), Nat.is_lt(U32.to_nat(c), LBv), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(c), z), U32.to_nat(u), LBv, eR), h4)
  Equal.trans(Bool, U32.is_le(u, c), Bool.not(Nat.is_lt(U32.to_nat(c), U32.to_nat(u))), True{}, Arr.BP.U.le(u, c), Equal.cong(Bool, Bool, z => Bool.not(z), Nat.is_lt(U32.to_nat(c), U32.to_nat(u)), False{}, h5))

def C11c(+th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +hP: {U32.to_nat(dc) == Pk.lenn(Lk.rev_onto(R.carry(H), [])) : Nat}, +hA: {Nat.is_lt(Pk.lenn(Lk.rev_onto(R.carry(H), [])), 1n+32768n) == True{} : Bool}, +hg: {I.gok(W, g) == True{} : Bool}) -> {R.batch_ok(G1.pb(g, dc, PC.pay(th), W)) == True{} : Bool}:
  ULE(15237120, R.len(G1.pb(g, dc, PC.pay(th), W)), PC.pay(th), Pk.lenn(G1.pb(g, dc, PC.pay(th), W)), C8c(th, W, g, H, dc, hP, hA, hg), LEP(Pk.lenn(G1.pb(g, dc, PC.pay(th), W)), Pk.lenn(Lk.rev_onto(R.carry(H), [])), Pk.lenn(M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W))), U32.to_nat(PC.pay(th)), U32.to_nat((dc + PC.pay(th) : U32)), Z.fa(th, W, g, H, dc), B.H.L(th, Lk.rev_onto(R.carry(H), []), dc, hP, hA), Z.le(th, W, g, H, dc, hP, hA, hg)), CF.pmax(th))

# not done: the payload holds at least dl bytes
def PRG(+th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +hP: {U32.to_nat(dc) == Pk.lenn(Lk.rev_onto(R.carry(H), [])) : Nat}, +hA: {Nat.is_lt(Pk.lenn(Lk.rev_onto(R.carry(H), [])), 1n+32768n) == True{} : Bool}, +hg: {I.gok(W, g) == True{} : Bool}, +dl: Nat, +hd1: {Nat.is_lt(Nat.add(dl, 10240n), 1n+U32.to_nat(PC.pay(th))) == True{} : Bool}, +hd2: {Nat.is_lt(Nat.add(Nat.mul(3n, dl), 1537n), 1n+Nat.mul(16384n, 512n)) == True{} : Bool}, +hnd: {M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)) == False{} : Bool}) -> {Nat.is_lt(dl, 1n+Pk.lenn(G1.pb(g, dc, PC.pay(th), W))) == True{} : Bool}:
  +p = B.B.prog(th, W, g, Lk.rev_onto(R.carry(H), []), dc, hP, hA, hg, dl, hd1, hd2, hnd)
  +h1 = I.ltR(Nat.add(dl, Pk.lenn(M.gs(W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W))))), 1n+Pk.lenn(M.gs(W, g)), Nat.add(1n+Pk.lenn(G1.pb(g, dc, PC.pay(th), W)), Pk.lenn(M.gs(W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W))))), True{}, Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(M.gs(W, g)), Nat.add(Pk.lenn(G1.pb(g, dc, PC.pay(th), W)), Pk.lenn(M.gs(W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W))))), Z.gs(th, W, g, H, dc, hP, hA, hg)), p)
  Equal.trans(Bool, Nat.is_lt(dl, 1n+Pk.lenn(G1.pb(g, dc, PC.pay(th), W))), Nat.is_lt(Nat.add(dl, Pk.lenn(M.gs(W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W))))), Nat.add(1n+Pk.lenn(G1.pb(g, dc, PC.pay(th), W)), Pk.lenn(M.gs(W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)))))), True{}, Equal.sym(Bool, Nat.is_lt(Nat.add(dl, Pk.lenn(M.gs(W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W))))), Nat.add(1n+Pk.lenn(G1.pb(g, dc, PC.pay(th), W)), Pk.lenn(M.gs(W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)))))), Nat.is_lt(dl, 1n+Pk.lenn(G1.pb(g, dc, PC.pay(th), W))), A.rcancel(dl, 1n+Pk.lenn(G1.pb(g, dc, PC.pay(th), W)), Pk.lenn(M.gs(W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)))))), h1)

# not done: the buffer holds at least 32768 bytes
def H32(+th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +hP: {U32.to_nat(dc) == Pk.lenn(Lk.rev_onto(R.carry(H), [])) : Nat}, +hA: {Nat.is_lt(Pk.lenn(Lk.rev_onto(R.carry(H), [])), 1n+32768n) == True{} : Bool}, +hg: {I.gok(W, g) == True{} : Bool}, +dl: Nat, +hd1: {Nat.is_lt(Nat.add(dl, 10240n), 1n+U32.to_nat(PC.pay(th))) == True{} : Bool}, +hd2: {Nat.is_lt(Nat.add(Nat.mul(3n, dl), 1537n), 1n+Nat.mul(16384n, 512n)) == True{} : Bool}, +h32: {Nat.is_lt(32768n, 1n+dl) == True{} : Bool}, +hnd: {M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)) == False{} : Bool}) -> {Nat.is_lt(32768n, 1n+Pk.lenn(M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W)))) == True{} : Bool}:
  C2.le.trans(32768n, dl, Pk.lenn(M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W))), h32, C2.le.trans(dl, Pk.lenn(G1.pb(g, dc, PC.pay(th), W)), Pk.lenn(M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W))), PRG(th, W, g, H, dc, hP, hA, hg, dl, hd1, hd2, hnd), Z.lb(th, W, g, H, dc)))

# the buffer is not empty: the stream and window were not, or the batch
# was not the last
def C5c(b: Bool, +th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +hP: {U32.to_nat(dc) == Pk.lenn(Lk.rev_onto(R.carry(H), [])) : Nat}, +hA: {Nat.is_lt(Pk.lenn(Lk.rev_onto(R.carry(H), [])), 1n+32768n) == True{} : Bool}, +hg: {I.gok(W, g) == True{} : Bool}, +hpos: {Nat.is_lt(0n, Nat.add(Pk.lenn(M.gs(W, g)), Pk.lenn(Lk.rev_onto(R.carry(H), [])))) == True{} : Bool}, +dl: Nat, +hd1: {Nat.is_lt(Nat.add(dl, 10240n), 1n+U32.to_nat(PC.pay(th))) == True{} : Bool}, +hd2: {Nat.is_lt(Nat.add(Nat.mul(3n, dl), 1537n), 1n+Nat.mul(16384n, 512n)) == True{} : Bool}, +h32: {Nat.is_lt(32768n, 1n+dl) == True{} : Bool}, +eb: {M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)) == b : Bool})
    -> {Nat.is_lt(0n, Pk.lenn(M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W)))) == True{} : Bool}:
  match b:
    case True{}:
      +gd = PL2.ornt(M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)), PL2.gdn(M.pf.g(G1.fr(g, H, dc, PC.pay(th), W))), eb, B.B.dn(M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)), th, W, g, Lk.rev_onto(R.carry(H), []), dc, hP, hA, hg, {==}))
      +e0 = Equal.cong(List<&2, U32>, Nat, z => Pk.lenn(z), M.gs(W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W))), [], PL2.GDN(W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)), gd))
      +e1 = Equal.trans(Nat, Pk.lenn(M.gs(W, g)), Nat.add(Pk.lenn(G1.pb(g, dc, PC.pay(th), W)), Pk.lenn(M.gs(W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W))))), Pk.lenn(G1.pb(g, dc, PC.pay(th), W)), Z.gs(th, W, g, H, dc, hP, hA, hg), Equal.trans(Nat, Nat.add(Pk.lenn(G1.pb(g, dc, PC.pay(th), W)), Pk.lenn(M.gs(W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W))))), Nat.add(Pk.lenn(G1.pb(g, dc, PC.pay(th), W)), 0n), Pk.lenn(G1.pb(g, dc, PC.pay(th), W)), Equal.cong(Nat, Nat, z => Nat.add(Pk.lenn(G1.pb(g, dc, PC.pay(th), W)), z), Pk.lenn(M.gs(W, M.pf.g(G1.fr(g, H, dc, PC.pay(th), W)))), 0n, e0), Arr.C4.Nat.add_zero(Pk.lenn(G1.pb(g, dc, PC.pay(th), W)))))
      +e2 = Equal.trans(Nat, Nat.add(Pk.lenn(M.gs(W, g)), Pk.lenn(Lk.rev_onto(R.carry(H), []))), Nat.add(Pk.lenn(G1.pb(g, dc, PC.pay(th), W)), Pk.lenn(Lk.rev_onto(R.carry(H), []))), Pk.lenn(M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W))), Equal.cong(Nat, Nat, z => Nat.add(z, Pk.lenn(Lk.rev_onto(R.carry(H), []))), Pk.lenn(M.gs(W, g)), Pk.lenn(G1.pb(g, dc, PC.pay(th), W)), e1), Equal.sym(Nat, Pk.lenn(M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W))), Nat.add(Pk.lenn(G1.pb(g, dc, PC.pay(th), W)), Pk.lenn(Lk.rev_onto(R.carry(H), []))), Z.fa(th, W, g, H, dc)))
      I.ltR(0n, Nat.add(Pk.lenn(M.gs(W, g)), Pk.lenn(Lk.rev_onto(R.carry(H), []))), Pk.lenn(M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W))), True{}, e2, hpos)
    case False{}:
      Bn.LTLE(0n, 32768n, Pk.lenn(M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W))), {==}, H32(th, W, g, H, dc, hP, hA, hg, dl, hd1, hd2, h32, eb))

def C12c(b: Bool, +th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +hP: {U32.to_nat(dc) == Pk.lenn(Lk.rev_onto(R.carry(H), [])) : Nat}, +hA: {Nat.is_lt(Pk.lenn(Lk.rev_onto(R.carry(H), [])), 1n+32768n) == True{} : Bool}, +hg: {I.gok(W, g) == True{} : Bool}, +dl: Nat, +hd1: {Nat.is_lt(Nat.add(dl, 10240n), 1n+U32.to_nat(PC.pay(th))) == True{} : Bool}, +hd2: {Nat.is_lt(Nat.add(Nat.mul(3n, dl), 1537n), 1n+Nat.mul(16384n, 512n)) == True{} : Bool}, +h32: {Nat.is_lt(32768n, 1n+dl) == True{} : Bool}, +eb: {M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)) == b : Bool})
    -> {Bool.or(M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)), Bool.not(Nat.is_lt(Pk.lenn(M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W))), 32768n))) == True{} : Bool}:
  match b:
    case True{}:
      +X = Bool.not(Nat.is_lt(Pk.lenn(M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W))), 32768n))
      Equal.trans(Bool, Bool.or(M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)), X), Bool.or(True{}, X), True{}, Equal.cong(Bool, Bool, z => Bool.or(z, X), M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)), True{}, eb), {==})
    case False{}:
      +X = Bool.not(Nat.is_lt(Pk.lenn(M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W))), 32768n))
      +hf = C2.le.flip(32768n, Pk.lenn(M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W))), H32(th, W, g, H, dc, hP, hA, hg, dl, hd1, hd2, h32, eb))
      Equal.trans(Bool, Bool.or(M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)), X), Bool.or(False{}, X), True{}, Equal.cong(Bool, Bool, z => Bool.or(z, X), M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)), False{}, eb), Equal.cong(Bool, Bool, z => Bool.not(z), Nat.is_lt(Pk.lenn(M.pf.acc(G1.fr(g, H, dc, PC.pay(th), W))), 32768n), False{}, hf))

def ORR(d: Bool, +x: Bool, +h: {x == True{} : Bool}) -> {Bool.or(d, x) == True{} : Bool}:
  match d:
    case True{}:
      {==}
    case False{}:
      h

# bf from its fourteen facts
def BFM2(+r: M.PfR, +b: List<&2, U32>, +H: List<&2, U32>, +dc: U32, +k: U32, +D: Nat, +B23: Nat, +P24: Nat, +B29: Nat,
    +h1: {Nat.is_eq(U32.to_nat(M.pf.pos(r)), Pk.lenn(M.pf.acc(r))) == True{} : Bool}, +h2: {Nat.is_lt(Nat.add(Pk.lenn(M.pf.acc(r)), 16n), Lk.Bd(D)) == True{} : Bool}, +h3: {Nat.is_lt(Nat.add(Pk.lenn(M.pf.acc(r)), 16n), B23) == True{} : Bool}, +h4: {T.bytes_ok(M.pf.acc(r)) == True{} : Bool}, +h5: {Nat.is_lt(0n, Pk.lenn(M.pf.acc(r))) == True{} : Bool}, +h6: {Nat.is_lt(Pk.lenn(M.pf.acc(r)), P24) == True{} : Bool}, +h7: {Nat.is_eq(U32.to_nat(dc), Pk.lenn(Lk.rev_onto(R.carry(H), []))) == True{} : Bool}, +h8: {Nat.is_eq(U32.to_nat(R.len(b)), Pk.lenn(b)) == True{} : Bool}, +h9: {Nat.is_eq(U32.to_nat(R.len(R.carry(H))), Pk.lenn(R.carry(H))) == True{} : Bool}, +h10: {Nat.is_lt(Nat.add(Pk.lenn(H), Pk.lenn(b)), B29) == True{} : Bool}, +h11: {R.batch_ok(b) == True{} : Bool}, +h12: {Bool.or(M.pf.done(r), Bool.not(Nat.is_lt(Pk.lenn(M.pf.acc(r)), 32768n))) == True{} : Bool}, +h13: {Bool.or(M.pf.done(r), U32.is_lt(k, R.pow2(13n))) == True{} : Bool}, +h14: {Bool.or(Bool.not(M.pf.done(r)), PL2.gdn(M.pf.g(r))) == True{} : Bool})
    -> {G2.bf(r, b, H, dc, k, D, B23, P24, B29) == True{} : Bool}:
  I.andI(Nat.is_eq(U32.to_nat(M.pf.pos(r)), Pk.lenn(M.pf.acc(r))), Bool.and(Nat.is_lt(Nat.add(Pk.lenn(M.pf.acc(r)), 16n), Lk.Bd(D)), Bool.and(Nat.is_lt(Nat.add(Pk.lenn(M.pf.acc(r)), 16n), B23), Bool.and(T.bytes_ok(M.pf.acc(r)), Bool.and(Nat.is_lt(0n, Pk.lenn(M.pf.acc(r))), Bool.and(Nat.is_lt(Pk.lenn(M.pf.acc(r)), P24), Bool.and(Nat.is_eq(U32.to_nat(dc), Pk.lenn(Lk.rev_onto(R.carry(H), []))), Bool.and(Nat.is_eq(U32.to_nat(R.len(b)), Pk.lenn(b)), Bool.and(Nat.is_eq(U32.to_nat(R.len(R.carry(H))), Pk.lenn(R.carry(H))), Bool.and(Nat.is_lt(Nat.add(Pk.lenn(H), Pk.lenn(b)), B29), Bool.and(R.batch_ok(b), Bool.and(Bool.or(M.pf.done(r), Bool.not(Nat.is_lt(Pk.lenn(M.pf.acc(r)), 32768n))), Bool.and(Bool.or(M.pf.done(r), U32.is_lt(k, R.pow2(13n))), Bool.or(Bool.not(M.pf.done(r)), PL2.gdn(M.pf.g(r))))))))))))))), h1, I.andI(Nat.is_lt(Nat.add(Pk.lenn(M.pf.acc(r)), 16n), Lk.Bd(D)), Bool.and(Nat.is_lt(Nat.add(Pk.lenn(M.pf.acc(r)), 16n), B23), Bool.and(T.bytes_ok(M.pf.acc(r)), Bool.and(Nat.is_lt(0n, Pk.lenn(M.pf.acc(r))), Bool.and(Nat.is_lt(Pk.lenn(M.pf.acc(r)), P24), Bool.and(Nat.is_eq(U32.to_nat(dc), Pk.lenn(Lk.rev_onto(R.carry(H), []))), Bool.and(Nat.is_eq(U32.to_nat(R.len(b)), Pk.lenn(b)), Bool.and(Nat.is_eq(U32.to_nat(R.len(R.carry(H))), Pk.lenn(R.carry(H))), Bool.and(Nat.is_lt(Nat.add(Pk.lenn(H), Pk.lenn(b)), B29), Bool.and(R.batch_ok(b), Bool.and(Bool.or(M.pf.done(r), Bool.not(Nat.is_lt(Pk.lenn(M.pf.acc(r)), 32768n))), Bool.and(Bool.or(M.pf.done(r), U32.is_lt(k, R.pow2(13n))), Bool.or(Bool.not(M.pf.done(r)), PL2.gdn(M.pf.g(r)))))))))))))), h2, I.andI(Nat.is_lt(Nat.add(Pk.lenn(M.pf.acc(r)), 16n), B23), Bool.and(T.bytes_ok(M.pf.acc(r)), Bool.and(Nat.is_lt(0n, Pk.lenn(M.pf.acc(r))), Bool.and(Nat.is_lt(Pk.lenn(M.pf.acc(r)), P24), Bool.and(Nat.is_eq(U32.to_nat(dc), Pk.lenn(Lk.rev_onto(R.carry(H), []))), Bool.and(Nat.is_eq(U32.to_nat(R.len(b)), Pk.lenn(b)), Bool.and(Nat.is_eq(U32.to_nat(R.len(R.carry(H))), Pk.lenn(R.carry(H))), Bool.and(Nat.is_lt(Nat.add(Pk.lenn(H), Pk.lenn(b)), B29), Bool.and(R.batch_ok(b), Bool.and(Bool.or(M.pf.done(r), Bool.not(Nat.is_lt(Pk.lenn(M.pf.acc(r)), 32768n))), Bool.and(Bool.or(M.pf.done(r), U32.is_lt(k, R.pow2(13n))), Bool.or(Bool.not(M.pf.done(r)), PL2.gdn(M.pf.g(r))))))))))))), h3, I.andI(T.bytes_ok(M.pf.acc(r)), Bool.and(Nat.is_lt(0n, Pk.lenn(M.pf.acc(r))), Bool.and(Nat.is_lt(Pk.lenn(M.pf.acc(r)), P24), Bool.and(Nat.is_eq(U32.to_nat(dc), Pk.lenn(Lk.rev_onto(R.carry(H), []))), Bool.and(Nat.is_eq(U32.to_nat(R.len(b)), Pk.lenn(b)), Bool.and(Nat.is_eq(U32.to_nat(R.len(R.carry(H))), Pk.lenn(R.carry(H))), Bool.and(Nat.is_lt(Nat.add(Pk.lenn(H), Pk.lenn(b)), B29), Bool.and(R.batch_ok(b), Bool.and(Bool.or(M.pf.done(r), Bool.not(Nat.is_lt(Pk.lenn(M.pf.acc(r)), 32768n))), Bool.and(Bool.or(M.pf.done(r), U32.is_lt(k, R.pow2(13n))), Bool.or(Bool.not(M.pf.done(r)), PL2.gdn(M.pf.g(r)))))))))))), h4, I.andI(Nat.is_lt(0n, Pk.lenn(M.pf.acc(r))), Bool.and(Nat.is_lt(Pk.lenn(M.pf.acc(r)), P24), Bool.and(Nat.is_eq(U32.to_nat(dc), Pk.lenn(Lk.rev_onto(R.carry(H), []))), Bool.and(Nat.is_eq(U32.to_nat(R.len(b)), Pk.lenn(b)), Bool.and(Nat.is_eq(U32.to_nat(R.len(R.carry(H))), Pk.lenn(R.carry(H))), Bool.and(Nat.is_lt(Nat.add(Pk.lenn(H), Pk.lenn(b)), B29), Bool.and(R.batch_ok(b), Bool.and(Bool.or(M.pf.done(r), Bool.not(Nat.is_lt(Pk.lenn(M.pf.acc(r)), 32768n))), Bool.and(Bool.or(M.pf.done(r), U32.is_lt(k, R.pow2(13n))), Bool.or(Bool.not(M.pf.done(r)), PL2.gdn(M.pf.g(r))))))))))), h5, I.andI(Nat.is_lt(Pk.lenn(M.pf.acc(r)), P24), Bool.and(Nat.is_eq(U32.to_nat(dc), Pk.lenn(Lk.rev_onto(R.carry(H), []))), Bool.and(Nat.is_eq(U32.to_nat(R.len(b)), Pk.lenn(b)), Bool.and(Nat.is_eq(U32.to_nat(R.len(R.carry(H))), Pk.lenn(R.carry(H))), Bool.and(Nat.is_lt(Nat.add(Pk.lenn(H), Pk.lenn(b)), B29), Bool.and(R.batch_ok(b), Bool.and(Bool.or(M.pf.done(r), Bool.not(Nat.is_lt(Pk.lenn(M.pf.acc(r)), 32768n))), Bool.and(Bool.or(M.pf.done(r), U32.is_lt(k, R.pow2(13n))), Bool.or(Bool.not(M.pf.done(r)), PL2.gdn(M.pf.g(r)))))))))), h6, I.andI(Nat.is_eq(U32.to_nat(dc), Pk.lenn(Lk.rev_onto(R.carry(H), []))), Bool.and(Nat.is_eq(U32.to_nat(R.len(b)), Pk.lenn(b)), Bool.and(Nat.is_eq(U32.to_nat(R.len(R.carry(H))), Pk.lenn(R.carry(H))), Bool.and(Nat.is_lt(Nat.add(Pk.lenn(H), Pk.lenn(b)), B29), Bool.and(R.batch_ok(b), Bool.and(Bool.or(M.pf.done(r), Bool.not(Nat.is_lt(Pk.lenn(M.pf.acc(r)), 32768n))), Bool.and(Bool.or(M.pf.done(r), U32.is_lt(k, R.pow2(13n))), Bool.or(Bool.not(M.pf.done(r)), PL2.gdn(M.pf.g(r))))))))), h7, I.andI(Nat.is_eq(U32.to_nat(R.len(b)), Pk.lenn(b)), Bool.and(Nat.is_eq(U32.to_nat(R.len(R.carry(H))), Pk.lenn(R.carry(H))), Bool.and(Nat.is_lt(Nat.add(Pk.lenn(H), Pk.lenn(b)), B29), Bool.and(R.batch_ok(b), Bool.and(Bool.or(M.pf.done(r), Bool.not(Nat.is_lt(Pk.lenn(M.pf.acc(r)), 32768n))), Bool.and(Bool.or(M.pf.done(r), U32.is_lt(k, R.pow2(13n))), Bool.or(Bool.not(M.pf.done(r)), PL2.gdn(M.pf.g(r)))))))), h8, I.andI(Nat.is_eq(U32.to_nat(R.len(R.carry(H))), Pk.lenn(R.carry(H))), Bool.and(Nat.is_lt(Nat.add(Pk.lenn(H), Pk.lenn(b)), B29), Bool.and(R.batch_ok(b), Bool.and(Bool.or(M.pf.done(r), Bool.not(Nat.is_lt(Pk.lenn(M.pf.acc(r)), 32768n))), Bool.and(Bool.or(M.pf.done(r), U32.is_lt(k, R.pow2(13n))), Bool.or(Bool.not(M.pf.done(r)), PL2.gdn(M.pf.g(r))))))), h9, I.andI(Nat.is_lt(Nat.add(Pk.lenn(H), Pk.lenn(b)), B29), Bool.and(R.batch_ok(b), Bool.and(Bool.or(M.pf.done(r), Bool.not(Nat.is_lt(Pk.lenn(M.pf.acc(r)), 32768n))), Bool.and(Bool.or(M.pf.done(r), U32.is_lt(k, R.pow2(13n))), Bool.or(Bool.not(M.pf.done(r)), PL2.gdn(M.pf.g(r)))))), h10, I.andI(R.batch_ok(b), Bool.and(Bool.or(M.pf.done(r), Bool.not(Nat.is_lt(Pk.lenn(M.pf.acc(r)), 32768n))), Bool.and(Bool.or(M.pf.done(r), U32.is_lt(k, R.pow2(13n))), Bool.or(Bool.not(M.pf.done(r)), PL2.gdn(M.pf.g(r))))), h11, I.andI(Bool.or(M.pf.done(r), Bool.not(Nat.is_lt(Pk.lenn(M.pf.acc(r)), 32768n))), Bool.and(Bool.or(M.pf.done(r), U32.is_lt(k, R.pow2(13n))), Bool.or(Bool.not(M.pf.done(r)), PL2.gdn(M.pf.g(r)))), h12, I.andI(Bool.or(M.pf.done(r), U32.is_lt(k, R.pow2(13n))), Bool.or(Bool.not(M.pf.done(r)), PL2.gdn(M.pf.g(r))), h13, h14)))))))))))))

# One batch's facts
# -----------------

def BF(+b: Bool, +th: U32, +W: List<&2, Tar.Wf>, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +hP: {U32.to_nat(dc) == Pk.lenn(Lk.rev_onto(R.carry(H), [])) : Nat}, +hA: {Nat.is_lt(Pk.lenn(Lk.rev_onto(R.carry(H), [])), 1n+32768n) == True{} : Bool}, +hg: {I.gok(W, g) == True{} : Bool}, +k: U32, +B23: Nat, +P24: Nat, +B29: Nat, +e23: {Lk.Bd(23n) == B23 : Nat}, +e24: {1n+Arr.AR.P2(24n) == P24 : Nat},
    +hb0: {T.bytes_ok(Lk.rev_onto(R.carry(H), [])) == True{} : Bool}, +hbs: {T.bytes_ok(M.gs(W, g)) == True{} : Bool}, +hpos: {Nat.is_lt(0n, Nat.add(Pk.lenn(M.gs(W, g)), Pk.lenn(Lk.rev_onto(R.carry(H), [])))) == True{} : Bool}, +hHG: {Nat.is_lt(Nat.add(Pk.lenn(H), Pk.lenn(M.gs(W, g))), B29) == True{} : Bool},
    +hK: {U32.is_lt(k, R.pow2(13n)) == True{} : Bool}, +dl: Nat, +hd1: {Nat.is_lt(Nat.add(dl, 10240n), 1n+U32.to_nat(PC.pay(th))) == True{} : Bool}, +hd2: {Nat.is_lt(Nat.add(Nat.mul(3n, dl), 1537n), 1n+Nat.mul(16384n, 512n)) == True{} : Bool}, +h32: {Nat.is_lt(32768n, 1n+dl) == True{} : Bool}, +eb: {M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)) == b : Bool})
    -> {G2.bf(G1.fr(g, H, dc, PC.pay(th), W), G1.pb(g, dc, PC.pay(th), W), H, dc, k, U32.to_nat(PC.dep(th)), B23, P24, B29) == True{} : Bool}:
  BFM2(G1.fr(g, H, dc, PC.pay(th), W), G1.pb(g, dc, PC.pay(th), W), H, dc, k, U32.to_nat(PC.dep(th)), B23, P24, B29,
    C1c(th, W, g, H, dc, hP, hA, hg), C2c(th, W, g, H, dc, hP, hA, hg), C3c(th, W, g, H, dc, hP, hA, hg, B23, e23), B.B.ba(th, W, g, Lk.rev_onto(R.carry(H), []), dc, hP, hA, hg, hb0, hbs),
    C5c(b, th, W, g, H, dc, hP, hA, hg, hpos, dl, hd1, hd2, h32, eb), C6c(th, W, g, H, dc, hP, hA, hg, P24, e24), I.EQT(U32.to_nat(dc), Pk.lenn(Lk.rev_onto(R.carry(H), [])), hP),
    I.EQT(U32.to_nat(R.len(G1.pb(g, dc, PC.pay(th), W))), Pk.lenn(G1.pb(g, dc, PC.pay(th), W)), C8c(th, W, g, H, dc, hP, hA, hg)), I.EQT(U32.to_nat(R.len(R.carry(H))), Pk.lenn(R.carry(H)), C9c(th, W, g, H, dc, hP, hA, hg)),
    C10c(th, W, g, H, dc, hP, hA, hg, B29, hHG), C11c(th, W, g, H, dc, hP, hA, hg), C12c(b, th, W, g, H, dc, hP, hA, hg, dl, hd1, hd2, h32, eb),
    ORR(M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)), U32.is_lt(k, R.pow2(13n)), hK), B.B.dn(M.pf.done(G1.fr(g, H, dc, PC.pay(th), W)), th, W, g, Lk.rev_onto(R.carry(H), []), dc, hP, hA, hg, {==}))
