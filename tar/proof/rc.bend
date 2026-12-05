# tar's runs as their machines: run_create and run_extract are their
# one-step loops at fuel 2^32 (fu.bend). Only RC0 and RX0 unfold a run;
# 2^32 itself is never expanded, every other step matches syntactically.
import Base
import ../../deflate/proof/array.bend as Arr
import ../../byte-words/words.bend as Words
import ../../deflate/proof/link.bend as Lk
import ../../deflate/tar.bend as T
import ../core.bend as Tar
import ../world.bend as Wo
import ./cm.bend as CM
import ./gl.bend as GL
import ./pl.bend as PL
import ./pl2.bend as PL2
import ./pc.bend as PC
import ../../deflate/roundtrip.bend as R
import ../../deflate/proof/tar5.bend as T5
import ./wk1.bend as W1
import ./wk2.bend as W2
import ./xm.bend as XM
import ./fu.bend as FU

def RC0(+W: List<&2, Tar.Wf>, +ns: List<&2, String>, +gz: Bool, +level: U32, +th: U32) -> {Tar.run_create(W, ns, gz, level, th) == Tar.wc_out(Tar.wc_run(32n, Tar.wc_turn(Tar.create_start(ns, gz, False{}, "out", level), [], W, th), W, th)) : List<&2, U32>}:
  {==}

def RC(+W: List<&2, Tar.Wf>, +ns: List<&2, String>, +gz: Bool, +level: U32, +th: U32) -> {Tar.run_create(W, ns, gz, level, th) == Tar.wc_go(Arr.C4.Nat.up(32n, 1n), Tar.wc_turn(Tar.create_start(ns, gz, False{}, "out", level), [], W, th), W, th) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, Tar.run_create(W, ns, gz, level, th), Tar.wc_out(Tar.wc_run(32n, Tar.wc_turn(Tar.create_start(ns, gz, False{}, "out", level), [], W, th), W, th)), Tar.wc_go(Arr.C4.Nat.up(32n, 1n), Tar.wc_turn(Tar.create_start(ns, gz, False{}, "out", level), [], W, th), W, th),
    RC0(W, ns, gz, level, th),
    Equal.trans(List<&2, U32>, Tar.wc_out(Tar.wc_run(32n, Tar.wc_turn(Tar.create_start(ns, gz, False{}, "out", level), [], W, th), W, th)), Tar.wc_out(FU.wst(Arr.C4.Nat.up(32n, 1n), Tar.wc_turn(Tar.create_start(ns, gz, False{}, "out", level), [], W, th), W, th)), Tar.wc_go(Arr.C4.Nat.up(32n, 1n), Tar.wc_turn(Tar.create_start(ns, gz, False{}, "out", level), [], W, th), W, th),
      Equal.cong(Tar.Wt, List<&2, U32>, z => Tar.wc_out(z), Tar.wc_run(32n, Tar.wc_turn(Tar.create_start(ns, gz, False{}, "out", level), [], W, th), W, th), FU.wst(Arr.C4.Nat.up(32n, 1n), Tar.wc_turn(Tar.create_start(ns, gz, False{}, "out", level), [], W, th), W, th), FU.WRE(32n, Tar.wc_turn(Tar.create_start(ns, gz, False{}, "out", level), [], W, th), W, th, FU.WR(32n, Tar.wc_turn(Tar.create_start(ns, gz, False{}, "out", level), [], W, th), W, th))),
      Equal.sym(List<&2, U32>, Tar.wc_go(Arr.C4.Nat.up(32n, 1n), Tar.wc_turn(Tar.create_start(ns, gz, False{}, "out", level), [], W, th), W, th), Tar.wc_out(FU.wst(Arr.C4.Nat.up(32n, 1n), Tar.wc_turn(Tar.create_start(ns, gz, False{}, "out", level), [], W, th), W, th)), FU.WG(Arr.C4.Nat.up(32n, 1n), Tar.wc_turn(Tar.create_start(ns, gz, False{}, "out", level), [], W, th), W, th))))

def PLAIN(+W: List<&2, Tar.Wf>, +level: U32, +th: U32, +nb: Nat,
    +hd: {Nat.is_lt(U32.to_nat(PC.dep(th)), 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+U32.to_nat(PC.dep(th)), 32n) == True{} : Bool},
    +hk: {PL.plok(nb, PC.g0(W), PC.dep(th), PC.pay(th), W) == True{} : Bool}, +hv: {PL2.plv(nb, PC.g0(W), PC.dep(th), PC.pay(th), W) == True{} : Bool},
    +hn: {PL.pldone(nb, PC.g0(W), PC.pay(th), W) == True{} : Bool}, +hW: {Wo.distinct(W) == True{} : Bool},
    +hf: {CM.allf(W, Wo.names(W)) == True{} : Bool}, +hok: {CM.ckok(CM.mrev(W, Wo.names(W), []), [], [], 0, True{}) == True{} : Bool}, +hs: {GL.small(W, Wo.names(W)) == True{} : Bool},
    +hF: {Nat.is_lt(1n+Nat.add(CM.nlen(Wo.names(W)), 1n+PL.plt(nb, PC.g0(W), PC.pay(th), W)), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool})
    -> {Tar.run_create(W, Wo.names(W), False{}, level, th) == T.archive(Wo.members(W)) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, Tar.run_create(W, Wo.names(W), False{}, level, th), Tar.wc_go(Arr.C4.Nat.up(32n, 1n), Tar.wc_turn(Tar.create_start(Wo.names(W), False{}, False{}, "out", level), [], W, th), W, th), T.archive(Wo.members(W)),
    RC(W, Wo.names(W), False{}, level, th),
    PC.PLAINF(W, level, th, nb, Arr.C4.Nat.up(32n, 1n), hd, h2, hk, hv, hn, hW, hf, hok, hs, hF))

def RX0(+xs: List<&2, U32>, +gz: Bool) -> {Tar.run_extract(xs, gz) == Tar.xt_out(Tar.xt_run(32n, Tar.xt_turn(Tar.step(Tar.SXRead{gz, True{}, False{}}, Tar.AData{(Tar.wb_go(xs, Array.new(U32, Words.depth_for(((Tar.llen(xs, 0) >> 2n) + 4 : U32)), 0), 0), Tar.llen(xs, 0))}), []))) : List<&2, Tar.Wf>}:
  {==}

# run_extract is its loop at fuel 2^32
def RXG(+xs: List<&2, U32>, +gz: Bool) -> {Tar.run_extract(xs, gz) == Tar.xt_go(Arr.C4.Nat.up(32n, 1n), Tar.xt_turn(Tar.step(Tar.SXRead{gz, True{}, False{}}, Tar.AData{(Tar.wb_go(xs, Array.new(U32, Words.depth_for(((Tar.llen(xs, 0) >> 2n) + 4 : U32)), 0), 0), Tar.llen(xs, 0))}), [])) : List<&2, Tar.Wf>}:
  -L = List<&2, Tar.Wf>
  Equal.trans(L, Tar.run_extract(xs, gz), Tar.xt_out(Tar.xt_run(32n, Tar.xt_turn(Tar.step(Tar.SXRead{gz, True{}, False{}}, Tar.AData{(Tar.wb_go(xs, Array.new(U32, Words.depth_for(((Tar.llen(xs, 0) >> 2n) + 4 : U32)), 0), 0), Tar.llen(xs, 0))}), []))), Tar.xt_go(Arr.C4.Nat.up(32n, 1n), Tar.xt_turn(Tar.step(Tar.SXRead{gz, True{}, False{}}, Tar.AData{(Tar.wb_go(xs, Array.new(U32, Words.depth_for(((Tar.llen(xs, 0) >> 2n) + 4 : U32)), 0), 0), Tar.llen(xs, 0))}), [])),
    RX0(xs, gz),
    Equal.trans(L, Tar.xt_out(Tar.xt_run(32n, Tar.xt_turn(Tar.step(Tar.SXRead{gz, True{}, False{}}, Tar.AData{(Tar.wb_go(xs, Array.new(U32, Words.depth_for(((Tar.llen(xs, 0) >> 2n) + 4 : U32)), 0), 0), Tar.llen(xs, 0))}), []))), Tar.xt_out(FU.xst(Arr.C4.Nat.up(32n, 1n), Tar.xt_turn(Tar.step(Tar.SXRead{gz, True{}, False{}}, Tar.AData{(Tar.wb_go(xs, Array.new(U32, Words.depth_for(((Tar.llen(xs, 0) >> 2n) + 4 : U32)), 0), 0), Tar.llen(xs, 0))}), []))), Tar.xt_go(Arr.C4.Nat.up(32n, 1n), Tar.xt_turn(Tar.step(Tar.SXRead{gz, True{}, False{}}, Tar.AData{(Tar.wb_go(xs, Array.new(U32, Words.depth_for(((Tar.llen(xs, 0) >> 2n) + 4 : U32)), 0), 0), Tar.llen(xs, 0))}), [])),
      Equal.cong(Tar.Xt, L, z => Tar.xt_out(z), Tar.xt_run(32n, Tar.xt_turn(Tar.step(Tar.SXRead{gz, True{}, False{}}, Tar.AData{(Tar.wb_go(xs, Array.new(U32, Words.depth_for(((Tar.llen(xs, 0) >> 2n) + 4 : U32)), 0), 0), Tar.llen(xs, 0))}), [])), FU.xst(Arr.C4.Nat.up(32n, 1n), Tar.xt_turn(Tar.step(Tar.SXRead{gz, True{}, False{}}, Tar.AData{(Tar.wb_go(xs, Array.new(U32, Words.depth_for(((Tar.llen(xs, 0) >> 2n) + 4 : U32)), 0), 0), Tar.llen(xs, 0))}), [])), FU.XRE(32n, Tar.xt_turn(Tar.step(Tar.SXRead{gz, True{}, False{}}, Tar.AData{(Tar.wb_go(xs, Array.new(U32, Words.depth_for(((Tar.llen(xs, 0) >> 2n) + 4 : U32)), 0), 0), Tar.llen(xs, 0))}), []), FU.XR(32n, Tar.xt_turn(Tar.step(Tar.SXRead{gz, True{}, False{}}, Tar.AData{(Tar.wb_go(xs, Array.new(U32, Words.depth_for(((Tar.llen(xs, 0) >> 2n) + 4 : U32)), 0), 0), Tar.llen(xs, 0))}), [])))),
      Equal.sym(L, Tar.xt_go(Arr.C4.Nat.up(32n, 1n), Tar.xt_turn(Tar.step(Tar.SXRead{gz, True{}, False{}}, Tar.AData{(Tar.wb_go(xs, Array.new(U32, Words.depth_for(((Tar.llen(xs, 0) >> 2n) + 4 : U32)), 0), 0), Tar.llen(xs, 0))}), [])), Tar.xt_out(FU.xst(Arr.C4.Nat.up(32n, 1n), Tar.xt_turn(Tar.step(Tar.SXRead{gz, True{}, False{}}, Tar.AData{(Tar.wb_go(xs, Array.new(U32, Words.depth_for(((Tar.llen(xs, 0) >> 2n) + 4 : U32)), 0), 0), Tar.llen(xs, 0))}), []))), FU.XG(Arr.C4.Nat.up(32n, 1n), Tar.xt_turn(Tar.step(Tar.SXRead{gz, True{}, False{}}, Tar.AData{(Tar.wb_go(xs, Array.new(U32, Words.depth_for(((Tar.llen(xs, 0) >> 2n) + 4 : U32)), 0), 0), Tar.llen(xs, 0))}), [])))))

def RXFG(F: Nat, +xs: List<&2, U32>) -> {W2.RXF(F, xs) == Tar.xt_go(F, Tar.xt_turn(Tar.step(Tar.SXRead{False{}, True{}, False{}}, Tar.AData{(Tar.wb_go(xs, Array.new(U32, Words.depth_for(((Tar.llen(xs, 0) >> 2n) + 4 : U32)), 0), 0), Tar.llen(xs, 0))}), [])) : List<&2, Tar.Wf>}:
  {==}

def RX(+xs: List<&2, U32>) -> {Tar.run_extract(xs, False{}) == W2.RXF(Arr.C4.Nat.up(32n, 1n), xs) : List<&2, Tar.Wf>}:
  Equal.trans(List<&2, Tar.Wf>, Tar.run_extract(xs, False{}), Tar.xt_go(Arr.C4.Nat.up(32n, 1n), Tar.xt_turn(Tar.step(Tar.SXRead{False{}, True{}, False{}}, Tar.AData{(Tar.wb_go(xs, Array.new(U32, Words.depth_for(((Tar.llen(xs, 0) >> 2n) + 4 : U32)), 0), 0), Tar.llen(xs, 0))}), [])), W2.RXF(Arr.C4.Nat.up(32n, 1n), xs),
    RXG(xs, False{}),
    Equal.sym(List<&2, Tar.Wf>, W2.RXF(Arr.C4.Nat.up(32n, 1n), xs), Tar.xt_go(Arr.C4.Nat.up(32n, 1n), Tar.xt_turn(Tar.step(Tar.SXRead{False{}, True{}, False{}}, Tar.AData{(Tar.wb_go(xs, Array.new(U32, Words.depth_for(((Tar.llen(xs, 0) >> 2n) + 4 : U32)), 0), 0), Tar.llen(xs, 0))}), [])), RXFG(Arr.C4.Nat.up(32n, 1n), xs)))

# a bound below 4294967295 is below 2^32
def TOUP(+X: Nat, +h: {Nat.is_lt(X, U32.to_nat(4294967295)) == True{} : Bool}) -> {Nat.is_lt(X, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(X, Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(X, 1n+U32.to_nat(4294967295)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(X, z), Arr.C4.Nat.up(32n, 1n), 1n+U32.to_nat(4294967295), Equal.sym(Nat, 1n+U32.to_nat(4294967295), Arr.C4.Nat.up(32n, 1n), W2.ONEx(4294967295, {==}))),
    Arr.BP.lt.trans(X, U32.to_nat(4294967295), 1n+U32.to_nat(4294967295), h, Lk.lt.self(U32.to_nat(4294967295))))

# tar x of the world's plain archive gives the world back
def XPW(+W: List<&2, Tar.Wf>, +ok: {T.members_ok(Wo.members(W)) == True{} : Bool}, +big: {R.large(T.archive(Wo.members(W))) == True{} : Bool}, +nm: {Wo.no_magic(W) == True{} : Bool}, +sn: {W1.nm_ok(Wo.members(W)) == True{} : Bool})
    -> {Tar.run_extract(T.archive(Wo.members(W)), False{}) == W : List<&2, Tar.Wf>}:
  -L = List<&2, Tar.Wf>
  -M = List<&1, T.Member>
  +c = XM.md(W)
  +mu = XM.MU(W)
  +okc = Equal.trans(Bool, T.members_ok(T5.mup(c)), T.members_ok(Wo.members(W)), True{}, Equal.cong(M, Bool, z => T.members_ok(z), T5.mup(c), Wo.members(W), mu), ok)
  +snc = Equal.trans(Bool, W1.nm_ok(T5.mup(c)), W1.nm_ok(Wo.members(W)), True{}, Equal.cong(M, Bool, z => W1.nm_ok(z), T5.mup(c), Wo.members(W), mu), sn)
  +bigc = Equal.trans(Bool, R.large(T.archive(T5.mup(c))), R.large(T.archive(Wo.members(W))), True{}, Equal.cong(M, Bool, z => R.large(T.archive(z)), T5.mup(c), Wo.members(W), mu), big)
  +hmc = Equal.trans(Bool, XM.mg(T.archive(T5.mup(c))), XM.mg(T.archive(Wo.members(W))), False{}, Equal.cong(M, Bool, z => XM.mg(T.archive(z)), T5.mup(c), Wo.members(W), mu), XM.HMW(W, ok, nm))
  +X0 = Tar.run_extract(T.archive(Wo.members(W)), False{})
  +X1 = W2.RXF(Arr.C4.Nat.up(32n, 1n), T.archive(Wo.members(W)))
  +X2 = W2.RXF(Arr.C4.Nat.up(32n, 1n), T.archive(T5.mup(c)))
  +X3 = W1.wfs(T5.mup(c))
  +X4 = W1.wfs(Wo.members(W))
  +e1 = RX(T.archive(Wo.members(W)))
  +e2 = Equal.cong(M, L, z => W2.RXF(Arr.C4.Nat.up(32n, 1n), T.archive(z)), Wo.members(W), T5.mup(c), Equal.sym(M, T5.mup(c), Wo.members(W), mu))
  +e3 = W2.XPK(c, okc, snc, bigc, hmc)
  +e4 = Equal.cong(M, L, z => W1.wfs(z), T5.mup(c), Wo.members(W), mu)
  Equal.trans(L, X0, X1, W, e1, Equal.trans(L, X1, X2, W, e2, Equal.trans(L, X2, X3, W, e3, Equal.trans(L, X3, X4, W, e4, XM.WM(W)))))
