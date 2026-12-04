# tar's runs as their machines: run_create and run_extract unfold to the
# machine at Tar.fuel(). These conversions need the lazy delta (LAZY=1):
# without it the checker evaluates both sides and expands the fuel.
import Base
import ../../deflate/tar.bend as T
import ../core.bend as Tar
import ../world.bend as Wo
import ./cm.bend as CM
import ./pl.bend as PL
import ./pl2.bend as PL2
import ./pc.bend as PC
import ../../deflate/roundtrip.bend as R
import ../../deflate/proof/tar5.bend as T5
import ./wk1.bend as W1
import ./wk2.bend as W2
import ./xm.bend as XM

def RC(+W: List<&2, Tar.Wf>, ns: List<&2, String>, +gz: Bool, +level: U32, +th: U32) -> {Tar.run_create(W, ns, gz, level, th) == Tar.wc_go(Tar.fuel(), Tar.wc_turn(Tar.create_start(ns, gz, False{}, "out", level), [], W, th), W, th) : List<&2, U32>}:
  {==}

def PLAIN(+W: List<&2, Tar.Wf>, +level: U32, +th: U32, +nb: Nat,
    +hd: {Nat.is_lt(U32.to_nat(PC.dep(th)), 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+U32.to_nat(PC.dep(th)), 32n) == True{} : Bool},
    +hk: {PL.plok(nb, PC.g0(W), PC.dep(th), PC.pay(th), W) == True{} : Bool}, +hv: {PL2.plv(nb, PC.g0(W), PC.dep(th), PC.pay(th), W) == True{} : Bool},
    +hn: {PL.pldone(nb, PC.g0(W), PC.pay(th), W) == True{} : Bool}, +hW: {Wo.distinct(W) == True{} : Bool},
    +hF: {Nat.is_lt(1n+Nat.add(CM.nlen(Wo.names(W)), 1n+PL.plt(nb, PC.g0(W), PC.pay(th), W)), Tar.fuel()) == True{} : Bool})
    -> {Tar.run_create(W, Wo.names(W), False{}, level, th) == T.archive(Wo.members(W)) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, Tar.run_create(W, Wo.names(W), False{}, level, th), Tar.wc_go(Tar.fuel(), Tar.wc_turn(Tar.create_start(Wo.names(W), False{}, False{}, "out", level), [], W, th), W, th), T.archive(Wo.members(W)),
    RC(W, Wo.names(W), False{}, level, th),
    PC.PLAINF(W, level, th, nb, Tar.fuel(), hd, h2, hk, hv, hn, hW, hF))

def RX(+xs: List<&2, U32>) -> {Tar.run_extract(xs, False{}) == W2.RXF(U32.to_nat(4294967295), xs) : List<&2, Tar.Wf>}:
  {==}

# tar x of the world's plain archive gives the world back
def XPW(+W: List<&2, Tar.Wf>, +ok: {T.members_ok(Wo.members(W)) == True{} : Bool}, +big: {R.large(T.archive(Wo.members(W))) == True{} : Bool}, +nm: {Wo.no_magic(W) == True{} : Bool})
    -> {Tar.run_extract(T.archive(Wo.members(W)), False{}) == W : List<&2, Tar.Wf>}:
  -L = List<&2, Tar.Wf>
  -M = List<&1, T.Member>
  +c = XM.md(W)
  +F = U32.to_nat(4294967295)
  +mu = XM.MU(W)
  +okc = Equal.trans(Bool, T.members_ok(T5.mup(c)), T.members_ok(Wo.members(W)), True{}, Equal.cong(M, Bool, z => T.members_ok(z), T5.mup(c), Wo.members(W), mu), ok)
  +bigc = Equal.trans(Bool, R.large(T.archive(T5.mup(c))), R.large(T.archive(Wo.members(W))), True{}, Equal.cong(M, Bool, z => R.large(T.archive(z)), T5.mup(c), Wo.members(W), mu), big)
  +hmc = Equal.trans(Bool, XM.mg(T.archive(T5.mup(c))), XM.mg(T.archive(Wo.members(W))), False{}, Equal.cong(M, Bool, z => XM.mg(T.archive(z)), T5.mup(c), Wo.members(W), mu), XM.HMW(W, ok, nm))
  +X0 = Tar.run_extract(T.archive(Wo.members(W)), False{})
  +X1 = W2.RXF(F, T.archive(Wo.members(W)))
  +X2 = W2.RXF(F, T.archive(T5.mup(c)))
  +X3 = W1.wfs(T5.mup(c))
  +X4 = W1.wfs(Wo.members(W))
  +e1 = RX(T.archive(Wo.members(W)))
  +e2 = Equal.cong(M, L, z => W2.RXF(F, T.archive(z)), Wo.members(W), T5.mup(c), Equal.sym(M, T5.mup(c), Wo.members(W), mu))
  +e3 = W2.XPK(c, okc, bigc, hmc)
  +e4 = Equal.cong(M, L, z => W1.wfs(z), T5.mup(c), Wo.members(W), mu)
  Equal.trans(L, X0, X1, W, e1, Equal.trans(L, X1, X2, W, e2, Equal.trans(L, X2, X3, W, e3, Equal.trans(L, X3, X4, W, e4, XM.WM(W)))))
