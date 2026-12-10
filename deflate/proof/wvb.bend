# Step 5 of PROOF-PLAN.md's "Streaming": a run's fuel (wdrive's wfuel) is
# more than the bits of the window's view (VB), so wstep's RUN applies to
# every run of the drive.
import Base
import ./spec.bend as S
import ./reader.bend as Rd
import ./hblock.bend as Hb
import ./hb1.bend as Hb1
import ./sharp0.bend as Sh0
import ./topa.bend as Ta
import ./wput.bend as Wp
import ./wrun.bend as Wr
import ../wdrive.bend as Wd
import ../../proof-kit/nat.bend as Nt

# the view's end is at most N + 16 (xb <= 16)
def EWL(+xb: Nat, +hxb: {Nat.is_lt(16n, xb) == False{} : Bool}, +eof: Bool, +N: Nat) -> {Nat.is_lt(Wr.ew(xb, eof, N), 1n+Nat.add(16n, N)) == True{} : Bool}:
  match eof:
    case True{}:
      Equal.trans(Bool, Nat.is_lt(Nat.add(N, xb), 1n+Nat.add(16n, N)), Nat.is_lt(Nat.add(N, xb), 1n+Nat.add(N, 16n)), True{},
        Equal.cong(Nat, Bool, y => Nat.is_lt(Nat.add(N, xb), 1n+y), Nat.add(16n, N), Nat.add(N, 16n), Nt.add.comm(16n, N)), Wr.XLE(N, xb, hxb))
    case False{}:
      Nt.le.addl(16n, N)

# x * 8 is d8(x)
def M8(+x: Nat) -> {Nat.mul(x, 8n) == Ta.d8(x) : Nat}:
  Equal.trans(Nat, Nat.mul(x, 8n), Nat.mul(8n, x), Ta.d8(x), Sh0.MC(x, 8n), Sh0.MD8(x))

# d8 is monotone
def D8L(+a: Nat, +b: Nat, +h: {Nat.is_lt(a, 1n+b) == True{} : Bool}) -> {Nat.is_lt(Ta.d8(a), 1n+Ta.d8(b)) == True{} : Bool}:
  Nt.DM3(a, b, h)

# 160 + x is below K + x for K past 160 (here 4096)
def LTK(+x: Nat) -> {Nat.is_lt(Nat.add(32n, Nat.add(128n, x)), Nat.add(x, 4096n)) == True{} : Bool}:
  +e1 = Nt.add.comm(x, 4096n)
  Equal.trans(Bool, Nat.is_lt(Nat.add(32n, Nat.add(128n, x)), Nat.add(x, 4096n)), Nat.is_lt(Nat.add(32n, Nat.add(128n, x)), Nat.add(4096n, x)), True{},
    Equal.cong(Nat, Bool, y => Nat.is_lt(Nat.add(32n, Nat.add(128n, x)), y), Nat.add(x, 4096n), Nat.add(4096n, x), e1), Nt.le.addl(3935n, x))

# Exported: a run's fuel is more than the bits of the window's view
def VB(+xb: Nat, +hxb: {Nat.is_lt(16n, xb) == False{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +lim: U32, +r: Hb.RS, +hr: {Hb.rinv(r) == True{} : Bool})
    -> {Nat.is_lt(S.blen(Hb.rview(Wp.win(z, I, N), Wr.ew(xb, eof, N), r)), Wd.wfuel(n, lim)) == True{} : Bool}:
  +E = Wr.ew(xb, eof, N)
  +P = Hb.rP(r)
  +C = Hb.rC(r)
  +X = Nat.add(C, Ta.d8(Nat.sub(E, P)))
  +e1 = Equal.trans(Nat, S.blen(Hb.rview(Wp.win(z, I, N), E, r)), Nat.add(C, Nat.mul(Nat.sub(E, P), 8n)), X,
    Hb.vw.len(Wp.win(z, I, N), E, P, C, Hb.rbuf(r)), Equal.cong(Nat, Nat, y => Nat.add(C, y), Nat.mul(Nat.sub(E, P), 8n), Ta.d8(Nat.sub(E, P)), M8(Nat.sub(E, P))))
  +h1 = Nt.le.trans(Nat.sub(E, P), E, Nat.add(16n, N), Hb1.sub.le(E, P), EWL(xb, hxb, eof, N))
  +h2 = Nt.add.le(C, Ta.d8(Nat.sub(E, P)), 32n, Nat.add(128n, Ta.d8(N)), Hb.ri.c33(r, hr), D8L(Nat.sub(E, P), Nat.add(16n, N), h1))
  +h3 = Nt.LTLE(X, 1n+Nat.add(32n, Nat.add(128n, Ta.d8(N))), Nat.add(Ta.d8(N), 4096n), h2, LTK(Ta.d8(N)))
  +W = Nat.add(Nat.mul(8n, U32.to_nat(n)), 4096n)
  +e2 = Equal.trans(Nat, W, Nat.add(Nat.mul(8n, N), 4096n), Nat.add(Ta.d8(N), 4096n),
    Equal.cong(Nat, Nat, y => Nat.add(Nat.mul(8n, y), 4096n), U32.to_nat(n), N, hn), Equal.cong(Nat, Nat, y => Nat.add(y, 4096n), Nat.mul(8n, N), Ta.d8(N), Sh0.MD8(N)))
  +h4 = Nt.lt.le(Nat.add(Ta.d8(N), 4096n), X, W, h3,
    Equal.trans(Bool, Nat.is_lt(Nat.add(Ta.d8(N), 4096n), 1n+W), Nat.is_lt(W, 1n+W), True{}, Equal.cong(Nat, Bool, y => Nat.is_lt(y, 1n+W), Nat.add(Ta.d8(N), 4096n), W, Equal.sym(Nat, W, Nat.add(Ta.d8(N), 4096n), e2)), Nt.le.refl(W)))
  +h5 = Nt.lt.le(W, X, Wd.wfuel(n, lim), h4, Nt.le.addl(U32.to_nat(lim), W))
  Equal.trans(Bool, Nat.is_lt(S.blen(Hb.rview(Wp.win(z, I, N), E, r)), Wd.wfuel(n, lim)), Nat.is_lt(X, Wd.wfuel(n, lim)), True{},
    Equal.cong(Nat, Bool, y => Nat.is_lt(y, Wd.wfuel(n, lim)), S.blen(Hb.rview(Wp.win(z, I, N), E, r)), X, e1), h5)
