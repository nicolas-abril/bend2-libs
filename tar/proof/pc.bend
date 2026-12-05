# tar c, plain: with fuel for the manifest and the batches, and the
# batches' facts, run_create writes the world's archive (PLAIN).
import Base
import ../../deflate/proof/array.bend as Arr
import ../../deflate/proof/packed.bend as Pk
import ../../deflate/proof/link.bend as Lk
import ../../deflate/tar.bend as T
import ../../ustar/ustar.bend as Ustar
import ../core.bend as Tar
import ../world.bend as Wo
import ./cm.bend as CM
import ./fm.bend as M
import ./gl.bend as GL
import ./pl.bend as PL
import ./pl2.bend as PL2

def sub0(f: Nat) -> {Nat.sub(f, 0n) == f : Nat}:
  match f:
    case 0n:
      {==}
    case 1n+p:
      {==}

# a fuel past N is N, then the rest
def FU(N: Nat, F: Nat, h: {Nat.is_lt(N, F) == True{} : Bool}) -> {F == Nat.add(N, 1n+Nat.sub(F, 1n+N)) : Nat}:
  match N, F:
    case 0n, 0n:
      Arr.C1.Bool.clash.ft({0n == Nat.add(0n, 1n+Nat.sub(0n, 1n)) : Nat}, h)
    case 0n, 1n+f:
      Equal.cong(Nat, Nat, z => 1n+z, f, Nat.sub(f, 0n), Equal.sym(Nat, Nat.sub(f, 0n), f, sub0(f)))
    case 1n+n, 0n:
      Arr.C1.Bool.clash.ft({0n == Nat.add(1n+n, 1n+Nat.sub(0n, 2n+n)) : Nat}, h)
    case 1n+n, 1n+f:
      Equal.cong(Nat, Nat, z => 1n+z, f, Nat.add(n, 1n+Nat.sub(f, 1n+n)), FU(n, f, h))

def RV(xs: List<&2, U32>, +a: List<&2, U32>) -> {List.reverse.go(&2, U32, Lk.rev_onto(xs, a), []) == List.reverse.go(&2, U32, a, xs) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      RV(t, Con{h, a})

def dep(+th: U32) -> U32:
  Tar.batch_depth(Tar.batch_chunk_budget(th))

def pay(+th: U32) -> U32:
  (Tar.batch_chunk_budget(th) * 253952 : U32)

# the first batch's stream state
def g0(+W: List<&2, Tar.Wf>) -> M.GsD:
  M.DFiles{GL.tms(W, Wo.names(W))}

def PLAINF(+vb: Bool, +ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, +W: List<&2, Tar.Wf>, +level: U32, +th: U32, +nb: Nat, +F: Nat,
    +hd: {Nat.is_lt(U32.to_nat(dep(th)), 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+U32.to_nat(dep(th)), 32n) == True{} : Bool},
    +hk: {PL.plok(nb, g0(W), dep(th), pay(th), W) == True{} : Bool}, +hv: {PL2.plv(nb, g0(W), dep(th), pay(th), W) == True{} : Bool},
    +hn: {PL.pldone(nb, g0(W), pay(th), W) == True{} : Bool}, +hW: {Wo.distinct(W) == True{} : Bool},
    +hf: {CM.allf(W, Wo.names(W)) == True{} : Bool}, +hok: {CM.ckok(CM.mrev(W, Wo.names(W), []), [], [], 0, True{}) == True{} : Bool}, +hs: {GL.small(W, Wo.names(W)) == True{} : Bool},
    +hF: {Nat.is_lt(1n+Nat.add(CM.nlv(vb, Wo.names(W)), 1n+PL.plt(nb, g0(W), pay(th), W)), F) == True{} : Bool})
    -> {Tar.wc_go(F, Tar.wc_turn(Tar.create_start(Wo.names(W), False{}, vb, ot, level), [], W, th), W, th) == T.xarchive(Wo.members(W)) : List<&2, U32>}:
  -L = List<&2, U32>
  +ns = Wo.names(W)
  +D = dep(th)
  +P = pay(th)
  +c = CM.cfg(vb, ot, False{}, level, D, P)
  +g = g0(W)
  +NL = CM.nlv(vb, ns)
  +PT = PL.plt(nb, g, P, W)
  +X = Nat.add(1n, Nat.add(NL, 1n+PT))
  +Q = Nat.sub(F, 1n+X)
  +A = CM.mrev(W, ns, [])
  +ef = FU(X, F, hF)
  +er = Arr.C4.Nat.add_assoc(NL, 1n+PT, 1n+Q)
  +E1 = Nat.add(X, 1n+Q)
  +E2 = Nat.add(1n, Nat.add(NL, 1n+Nat.add(PT, 1n+Q)))
  +e0 = Equal.cong(Nat, L, z => Tar.wc_go(z, Tar.wc_turn(Tar.create_start(ns, False{}, vb, ot, level), [], W, th), W, th), F, E2, Equal.trans(Nat, F, E1, E2, ef, Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Nat.add(NL, 1n+PT), 1n+Q), Nat.add(NL, 1n+Nat.add(PT, 1n+Q)), er)))
  +e1 = CM.S0(vb, ot, hot, ns, False{}, level, W, th, Nat.add(NL, 1n+Nat.add(PT, 1n+Q)))
  +e2 = CM.MAN(vb, ot, hot, ns, [], False{}, level, D, P, [], W, th, 1n+Nat.add(PT, 1n+Q), hf)
  +e3 = CM.END(vb, ot, hot, A, False{}, level, D, P, [], W, th, Nat.add(PT, 1n+Q), hok)
  +em = Equal.cong(List<&2, M.TmD>, List<&1, Ustar.Tm>, z => M.tup(z), List.reverse(&2, M.TmD, A), GL.tms(W, ns), Equal.trans(List<&2, M.TmD>, List.reverse(&2, M.TmD, A), GL.tmsL(W, ns), GL.tms(W, ns), GL.MEM(W, ns), GL.TL(W, ns, hs)))
  +e4 = Equal.cong(List<&1, Ustar.Tm>, L, z => Tar.wc_go(Nat.add(PT, 1n+Q), Tar.wc_turn(Tar.fill_start(Ustar.GFiles{z}, Tar.batch_new(D, Tar.batch_cap(D)), 0, 0, 0, c), [], W, th), W, th), M.tup(List.reverse(&2, M.TmD, A)), M.tup(GL.tms(W, ns)), em)
  +e5 = PL.PL(vb, ot, hot, nb, M.pf.done(PL.pr(g, P, W)), g, level, D, P, [], W, th, Q, {==}, hd, h2, hk, hn)
  +e6 = Equal.cong(L, L, z => List.reverse(&2, U32, z), PL.plout(nb, g, D, P, W, []), Lk.rev_onto(M.gs(W, g), []), PL2.PLOUT(nb, M.pf.done(PL.pr(g, P, W)), g, D, P, W, [], {==}, hd, hv, hn))
  +e7 = RV(M.gs(W, g), [])
  +e8 = GL.GL(W, hW)
  +X0 = Tar.wc_go(F, Tar.wc_turn(Tar.create_start(ns, False{}, vb, ot, level), [], W, th), W, th)
  +X1 = Tar.wc_go(E2, Tar.wc_turn(Tar.create_start(ns, False{}, vb, ot, level), [], W, th), W, th)
  +X2 = Tar.wc_go(Nat.add(NL, 1n+Nat.add(PT, 1n+Q)), Tar.wc_turn(Tar.man_next(ns, [], c), [], W, th), W, th)
  +X3 = Tar.wc_go(1n+Nat.add(PT, 1n+Q), Tar.wc_turn(Tar.man_next([], M.tup(A), c), [], W, th), W, th)
  +X4 = Tar.wc_go(Nat.add(PT, 1n+Q), Tar.wc_turn(Tar.fill_start(Ustar.GFiles{M.tup(List.reverse(&2, M.TmD, A))}, Tar.batch_new(D, Tar.batch_cap(D)), 0, 0, 0, c), [], W, th), W, th)
  +X5 = Tar.wc_go(Nat.add(PT, 1n+Q), Tar.wc_turn(Tar.fill_start(M.gup(g), Tar.batch_new(D, Tar.batch_cap(D)), 0, 0, 0, c), [], W, th), W, th)
  +X6 = List.reverse(&2, U32, PL.plout(nb, g, D, P, W, []))
  +X7 = List.reverse(&2, U32, Lk.rev_onto(M.gs(W, g), []))
  +X8 = M.gs(W, g)
  +X9 = T.xarchive(Wo.members(W))
  Equal.trans(L, X0, X1, X9, e0, Equal.trans(L, X1, X2, X9, e1, Equal.trans(L, X2, X3, X9, e2, Equal.trans(L, X3, X4, X9, e3,
    Equal.trans(L, X4, X5, X9, e4, Equal.trans(L, X5, X6, X9, e5, Equal.trans(L, X6, X7, X9, e6, Equal.trans(L, X7, X8, X9, e7, e8))))))))


