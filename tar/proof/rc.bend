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
