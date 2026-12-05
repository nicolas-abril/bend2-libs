# tar c's plain batches from the world: the batch hypotheses of the plain
# create proof (pc.bend's PLAINF) hold for every world with world_ok, at
# 4096 batches. pd2: arithmetic; pd3: one batch (generic in its starting
# buffer, for gzip's); pd4: the first stream from the world; pd5: n
# batches. The stream is below Bd(29) = 4096 2^19 bytes and a batch that
# is not the last consumes 2^19 of it.
import Base
import ../../deflate/proof/array.bend as Arr
import ../../deflate/proof/packed.bend as Pk
import ../../deflate/proof/link.bend as Lk
import ../../deflate/proof/chunks2.bend as C2
import ../core.bend as Tar
import ../world.bend as Wo
import ./fm.bend as M
import ./fi.bend as I
import ./pl.bend as PL
import ./pl2.bend as PL2
import ./pc.bend as PC
import ./cm.bend as CM
import ./pd2.bend as A
import ./pd4.bend as D
import ./pd5.bend as P5

def ALL(+W: List<&2, Tar.Wf>, +th: U32, +ok: {Wo.world_ok(W) == True{} : Bool}) -> {P5.pall(4096n, PC.g0(W), th, W, 1n+16384n) == True{} : Bool}:
  +hm0 = I.ltR(Pk.lenn(M.gs(W, PC.g0(W))), Lk.Bd(29n), Nat.mul(4096n, Arr.AR.P2(19n)), True{}, Equal.sym(Nat, Nat.mul(4096n, Arr.AR.P2(19n)), Lk.Bd(29n), A.K4()), D.G0(W, ok))
  P5.PLI(4096n, M.pf.done(PL.pr(PC.g0(W), PC.pay(th), W)), PC.g0(W), th, W, 1n+16384n, {==}, Arr.AR.P2(19n), A.PAY(th), A.K3(), {==}, D.gok0(W, ok), D.bs0(W, ok), hm0)

def k(+W: List<&2, Tar.Wf>, +th: U32, +ok: {Wo.world_ok(W) == True{} : Bool}) -> {PL.plok(4096n, PC.g0(W), PC.dep(th), PC.pay(th), W) == True{} : Bool}:
  P5.X.k(4096n, PC.g0(W), th, W, 1n+16384n, ALL(W, th, ok))

def v(+W: List<&2, Tar.Wf>, +th: U32, +ok: {Wo.world_ok(W) == True{} : Bool}) -> {PL2.plv(4096n, PC.g0(W), PC.dep(th), PC.pay(th), W) == True{} : Bool}:
  P5.X.v(4096n, PC.g0(W), th, W, 1n+16384n, ALL(W, th, ok))

def n(+W: List<&2, Tar.Wf>, +th: U32, +ok: {Wo.world_ok(W) == True{} : Bool}) -> {PL.pldone(4096n, PC.g0(W), PC.pay(th), W) == True{} : Bool}:
  P5.X.n(4096n, PC.g0(W), th, W, 1n+16384n, ALL(W, th, ok))

# the fuel: names + requests + 2 < 2^32
def F(+W: List<&2, Tar.Wf>, +th: U32, +ok: {Wo.world_ok(W) == True{} : Bool})
    -> {Nat.is_lt(1n+Nat.add(CM.nlen(Wo.names(W)), 1n+PL.plt(4096n, PC.g0(W), PC.pay(th), W)), U32.to_nat(4294967295)) == True{} : Bool}:
  +NL = CM.nlen(Wo.names(W))
  +PT = PL.plt(4096n, PC.g0(W), PC.pay(th), W)
  +Y = Arr.AR.P2(1n+29n)
  +i4 = P5.X.t(4096n, PC.g0(W), th, W, 1n+16384n, ALL(W, th, ok))
  +h2 = C2.le.trans(PT, Nat.mul(4096n, 1n+16384n), Y, i4, A.K5())
  +fu = A.FU2(Y, NL, PT, D.NL(W, ok), h2, A.hY())
  +hf = I.ltR(2n+Nat.add(NL, 1n+PT), Nat.double(Nat.double(Y)), Arr.C4.Nat.up(32n, 1n), True{}, A.E32(), fu)
  +hg = I.ltL(2n+Nat.add(NL, 1n+PT), 1n+(1n+Nat.add(NL, 1n+PT)), Arr.C4.Nat.up(32n, 1n), True{}, {==}, hf)
  A.FUS(U32.to_nat(4294967295), 1n+Nat.add(NL, 1n+PT), A.ONEx(4294967295, {==}), hg)

# the same, verbose or not
def Fv(+vb: Bool, +W: List<&2, Tar.Wf>, +th: U32, +ok: {Wo.world_ok(W) == True{} : Bool})
    -> {Nat.is_lt(1n+Nat.add(CM.nlv(vb, Wo.names(W)), 1n+PL.plt(4096n, PC.g0(W), PC.pay(th), W)), U32.to_nat(4294967295)) == True{} : Bool}:
  +NL = CM.nlv(vb, Wo.names(W))
  +PT = PL.plt(4096n, PC.g0(W), PC.pay(th), W)
  +Y = Arr.AR.P2(1n+29n)
  +i4 = P5.X.t(4096n, PC.g0(W), th, W, 1n+16384n, ALL(W, th, ok))
  +h2 = C2.le.trans(PT, Nat.mul(4096n, 1n+16384n), Y, i4, A.K5())
  +fu = A.FU2(Y, NL, PT, D.NLv(vb, W, ok), h2, A.hY())
  +hf = I.ltR(2n+Nat.add(NL, 1n+PT), Nat.double(Nat.double(Y)), Arr.C4.Nat.up(32n, 1n), True{}, A.E32(), fu)
  +hg = I.ltL(2n+Nat.add(NL, 1n+PT), 1n+(1n+Nat.add(NL, 1n+PT)), Arr.C4.Nat.up(32n, 1n), True{}, {==}, hf)
  A.FUS(U32.to_nat(4294967295), 1n+Nat.add(NL, 1n+PT), A.ONEx(4294967295, {==}), hg)
