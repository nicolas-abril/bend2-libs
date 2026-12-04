# tar cz's create loop, part 5: the batches in the model's terms. The
# payloads put together are the stream from the batch's state on (ALLB);
# the size the trailer gets counts them (TOT), below 2^31 (TB); and they
# are batches the gzip law covers (BOK).
import Base
import ../../deflate/proof/array.bend as Arr
import ../../deflate/proof/packed.bend as Pk
import ../../deflate/proof/link.bend as Lk
import ../../deflate/proof/tar1.bend as T1
import ../../deflate/proof/tar2.bend as T2
import ../../deflate/proof/tar5.bend as T5
import ../../deflate/tar.bend as T
import ../../deflate/roundtrip.bend as R
import ../core.bend as Tar
import ./fm.bend as M
import ./fs1.bend as F1
import ./pl.bend as PL
import ./pl2.bend as PL2
import ./wk1.bend as W1
import ./gzm.bend as GZM
import ./gzl1.bend as G1
import ./gzl2.bend as G2

# rev_onto onto w cancels
def rcan2(+X: List<&2, U32>, +Y: List<&2, U32>, +w: List<&2, U32>, +e: {Lk.rev_onto(X, w) == Lk.rev_onto(Y, w) : List<&2, U32>}) -> {X == Y : List<&2, U32>}:
  -L = List<&2, U32>
  +e1 = Equal.trans(L, Lk.rev_onto(w, T.app(X, [])), Lk.rev_onto(Lk.rev_onto(X, w), []), Lk.rev_onto(w, T.app(Y, [])),
    Equal.sym(L, Lk.rev_onto(Lk.rev_onto(X, w), []), Lk.rev_onto(w, T.app(X, [])), W1.roro(X, w, [])),
    Equal.trans(L, Lk.rev_onto(Lk.rev_onto(X, w), []), Lk.rev_onto(Lk.rev_onto(Y, w), []), Lk.rev_onto(w, T.app(Y, [])),
      Equal.cong(L, L, z => Lk.rev_onto(z, []), Lk.rev_onto(X, w), Lk.rev_onto(Y, w), e),
      W1.roro(Y, w, [])))
  +e2 = G1.rcan(w, T.app(X, []), T.app(Y, []), e1)
  Equal.trans(L, X, T.app(X, []), Y, Equal.sym(L, T.app(X, []), X, T1.app.nil(X)), Equal.trans(L, T.app(X, []), T.app(Y, []), Y, e2, T1.app.nil(Y)))

# a batch's stream: its payload, then the stream after it
def GSB(+g: M.GsD, +H: List<&2, U32>, +dc: U32, +pay: U32, +W: List<&2, Tar.Wf>, +D: Nat, +hp: {M.pok(16384n, True{}, g, Lk.rev_onto(R.carry(H), []), dc, (dc + pay : U32), W, D) == True{} : Bool})
    -> {M.gs(W, g) == T.app(G1.pb(g, dc, pay, W), M.gs(W, M.pf.g(G1.fr(g, H, dc, pay, W)))) : List<&2, U32>}:
  -L = List<&2, U32>
  +w = Lk.rev_onto(R.carry(H), [])
  +r = G1.fr(g, H, dc, pay, W)
  +b = G1.pb(g, dc, pay, W)
  +G = M.gs(W, M.pf.g(r))
  +e1 = F1.ST(16384n, True{}, g, w, dc, (dc + pay : U32), W, D, hp)
  +e2 = Equal.cong(L, L, z => Lk.rev_onto(G, z), M.pf.acc(r), Lk.rev_onto(b, w), G1.FA(g, H, dc, pay, W))
  +e3 = Equal.sym(L, Lk.rev_onto(T.app(b, G), w), Lk.rev_onto(G, Lk.rev_onto(b, w)), GZM.ROA(b, G, w))
  rcan2(M.gs(W, g), T.app(b, G), w, Equal.trans(L, Lk.rev_onto(M.gs(W, g), w), Lk.rev_onto(G, M.pf.acc(r)), Lk.rev_onto(T.app(b, G), w), e1, Equal.trans(L, Lk.rev_onto(G, M.pf.acc(r)), Lk.rev_onto(G, Lk.rev_onto(b, w)), Lk.rev_onto(T.app(b, G), w), e2, e3)))

# The payloads are the stream
# ---------------------------

def ALLB(nb: Nat, B: Bool, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +k: U32, +dep: U32, +pay: U32, +W: List<&2, Tar.Wf>,+B23: Nat, +P24: Nat, +B29: Nat, 
    +eb: {M.pf.done(G1.fr(g, H, dc, pay, W)) == B : Bool}, +hk: {G2.gzok(nb, g, H, dc, k, dep, pay, W, B23, P24, B29) == True{} : Bool})
    -> {R.all_bytes(G2.bsF(nb, g, H, dc, pay, W)) == M.gs(W, g) : List<&2, U32>}:
  match nb, B:
    case 0n, b:
      Arr.C1.Bool.clash.ft({R.all_bytes(G2.bsF(0n, g, H, dc, pay, W)) == M.gs(W, g) : List<&2, U32>}, hk)
    case 1n+(+n), True{}:
      -L = List<&2, U32>
      +D = U32.to_nat(dep)
      +r = G1.fr(g, H, dc, pay, W)
      +b = G1.pb(g, dc, pay, W)
      +d = M.pf.done(r)
      +g1 = M.pf.g(r)
      +H1 = R.push_bytes(b, H)
      +hb = G2.ok.bf(n, g, H, dc, k, dep, pay, W, B23, P24, B29, hk)
      +hg = PL2.ornt(d, PL2.gdn(g1), eb, G2.bf.c14(r, b, H, dc, k, D, B23, P24, B29, hb))
      +X0 = R.all_bytes(Con{b, G2.pick_bs(d, G2.bsF(n, g1, H1, 32768, pay, W))})
      +X1 = R.cat_bytes(b, [])
      +X2 = T.app(b, [])
      +X3 = T.app(b, M.gs(W, g1))
      +X4 = M.gs(W, g)
      +e1 = Equal.cong(Bool, L, z => R.all_bytes(Con{b, G2.pick_bs(z, G2.bsF(n, g1, H1, 32768, pay, W))}), d, True{}, eb)
      +e2 = G1.capp(b, [])
      +e3 = Equal.cong(L, L, z => T.app(b, z), [], M.gs(W, g1), Equal.sym(L, M.gs(W, g1), [], PL2.GDN(W, g1, hg)))
      +e4 = Equal.sym(L, M.gs(W, g), T.app(b, M.gs(W, g1)), GSB(g, H, dc, pay, W, D, G2.ok.pk(n, g, H, dc, k, dep, pay, W, B23, P24, B29, hk)))
      Equal.trans(L, X0, X1, X4, e1, Equal.trans(L, X1, X2, X4, e2, Equal.trans(L, X2, X3, X4, e3, e4)))
    case 1n+(+n), False{}:
      -L = List<&2, U32>
      +D = U32.to_nat(dep)
      +r = G1.fr(g, H, dc, pay, W)
      +b = G1.pb(g, dc, pay, W)
      +d = M.pf.done(r)
      +g1 = M.pf.g(r)
      +H1 = R.push_bytes(b, H)
      +A1 = R.all_bytes(G2.bsF(n, g1, H1, 32768, pay, W))
      +ih = ALLB(n, M.pf.done(G1.fr(g1, H1, 32768, pay, W)), g1, H1, 32768, (k + 1 : U32), dep, pay, W, B23, P24, B29, {==}, G2.ok.next(n, g, H, dc, k, dep, pay, W, B23, P24, B29, eb, hk))
      +X0 = R.all_bytes(Con{b, G2.pick_bs(d, G2.bsF(n, g1, H1, 32768, pay, W))})
      +X1 = R.cat_bytes(b, A1)
      +X2 = T.app(b, A1)
      +X3 = T.app(b, M.gs(W, g1))
      +X4 = M.gs(W, g)
      +e1 = Equal.cong(Bool, L, z => R.all_bytes(Con{b, G2.pick_bs(z, G2.bsF(n, g1, H1, 32768, pay, W))}), d, False{}, eb)
      +e2 = G1.capp(b, A1)
      +e3 = Equal.cong(L, L, z => T.app(b, z), A1, M.gs(W, g1), ih)
      +e4 = Equal.sym(L, M.gs(W, g), T.app(b, M.gs(W, g1)), GSB(g, H, dc, pay, W, D, G2.ok.pk(n, g, H, dc, k, dep, pay, W, B23, P24, B29, hk)))
      Equal.trans(L, X0, X1, X4, e1, Equal.trans(L, X1, X2, X4, e2, Equal.trans(L, X2, X3, X4, e3, e4)))

# The size
# --------

# the last payload
def LN1(+H: List<&2, U32>, +b: List<&2, U32>) -> {Nat.add(Pk.lenn(H), Pk.lenn(R.cat_bytes(b, []))) == Nat.add(Pk.lenn(H), Pk.lenn(b)) : Nat}:
  -L = List<&2, U32>
  Equal.cong(L, Nat, z => Nat.add(Pk.lenn(H), Pk.lenn(z)), R.cat_bytes(b, []), b, Equal.trans(L, R.cat_bytes(b, []), T.app(b, []), b, G1.capp(b, []), T1.app.nil(b)))

# the history's length after a payload
def LH(+H: List<&2, U32>, +b: List<&2, U32>) -> {Pk.lenn(R.push_bytes(b, H)) == Nat.add(Pk.lenn(b), Pk.lenn(H)) : Nat}:
  Equal.trans(Nat, Pk.lenn(R.push_bytes(b, H)), Pk.lenn(Lk.rev_onto(b, H)), Nat.add(Pk.lenn(b), Pk.lenn(H)), Equal.cong(List<&2, U32>, Nat, z => Pk.lenn(z), R.push_bytes(b, H), Lk.rev_onto(b, H), GZM.PB(b, H)), GZM.lro(b, H))

# a payload, then the rest
def LNX(+H: List<&2, U32>, +b: List<&2, U32>, +A: List<&2, U32>) -> {Nat.add(Pk.lenn(H), Pk.lenn(R.cat_bytes(b, A))) == Nat.add(Pk.lenn(R.push_bytes(b, H)), Pk.lenn(A)) : Nat}:
  -L = List<&2, U32>
  +h = Pk.lenn(H)
  +l = Pk.lenn(b)
  +x = Pk.lenn(A)
  +e1 = Equal.cong(L, Nat, z => Nat.add(h, Pk.lenn(z)), R.cat_bytes(b, A), T.app(b, A), G1.capp(b, A))
  +e2 = Equal.cong(Nat, Nat, z => Nat.add(h, z), Pk.lenn(T.app(b, A)), Nat.add(l, x), G1.lnapp(b, A))
  +e3 = Equal.sym(Nat, Nat.add(Nat.add(h, l), x), Nat.add(h, Nat.add(l, x)), Arr.C4.Nat.add_assoc(h, l, x))
  +e4 = Equal.cong(Nat, Nat, z => Nat.add(z, x), Nat.add(h, l), Nat.add(l, h), Arr.C4.Nat.add_comm(h, l))
  +e5 = Equal.cong(Nat, Nat, z => Nat.add(z, x), Nat.add(l, h), Pk.lenn(R.push_bytes(b, H)), Equal.sym(Nat, Pk.lenn(R.push_bytes(b, H)), Nat.add(l, h), LH(H, b)))
  Equal.trans(Nat, Nat.add(h, Pk.lenn(R.cat_bytes(b, A))), Nat.add(h, Pk.lenn(T.app(b, A))), Nat.add(Pk.lenn(R.push_bytes(b, H)), x), e1,
    Equal.trans(Nat, Nat.add(h, Pk.lenn(T.app(b, A))), Nat.add(h, Nat.add(l, x)), Nat.add(Pk.lenn(R.push_bytes(b, H)), x), e2,
      Equal.trans(Nat, Nat.add(h, Nat.add(l, x)), Nat.add(Nat.add(h, l), x), Nat.add(Pk.lenn(R.push_bytes(b, H)), x), e3,
        Equal.trans(Nat, Nat.add(Nat.add(h, l), x), Nat.add(Nat.add(l, h), x), Nat.add(Pk.lenn(R.push_bytes(b, H)), x), e4, e5))))

# the size after a batch
def TT1(+g: M.GsD, +H: List<&2, U32>, +dc: U32, +total: U32, +k: U32, +pay: U32, +W: List<&2, Tar.Wf>, +D: Nat,+B23: Nat, +P24: Nat, +B29: Nat, 
    +e0: {U32.to_nat(total) == Pk.lenn(H) : Nat}, +hb: {G2.bf(G1.fr(g, H, dc, pay, W), G1.pb(g, dc, pay, W), H, dc, k, D, B23, P24, B29) == True{} : Bool}, +e29: {Lk.Bd(29n) == B29 : Nat})
    -> {U32.to_nat((total + (M.pf.pos(G1.fr(g, H, dc, pay, W)) - dc : U32) : U32)) == Nat.add(Pk.lenn(H), Pk.lenn(G1.pb(g, dc, pay, W))) : Nat}:
  +r = G1.fr(g, H, dc, pay, W)
  +b = G1.pb(g, dc, pay, W)
  +n = (M.pf.pos(r) - dc : U32)
  +ep = Equal.trans(Nat, U32.to_nat(n), U32.to_nat(R.len(b)), Pk.lenn(b), Equal.cong(U32, Nat, z => U32.to_nat(z), n, R.len(b), G2.st.ep(g, H, dc, k, pay, W, D, B23, P24, B29, hb)), Pk.eq.true(U32.to_nat(R.len(b)), Pk.lenn(b), G2.bf.c8(r, b, H, dc, k, D, B23, P24, B29, hb)))
  T5.uadd(29n, {==}, total, n, Pk.lenn(H), Pk.lenn(b), e0, ep, T2.lt.sub2(Nat.add(Pk.lenn(H), Pk.lenn(b)), Lk.Bd(29n), B29, e29, G2.bf.c10(r, b, H, dc, k, D, B23, P24, B29, hb)))

def TOT(nb: Nat, B: Bool, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +total: U32, +k: U32, +dep: U32, +pay: U32, +W: List<&2, Tar.Wf>,+B23: Nat, +P24: Nat, +B29: Nat, 
    +eb: {M.pf.done(G1.fr(g, H, dc, pay, W)) == B : Bool}, +e0: {U32.to_nat(total) == Pk.lenn(H) : Nat}, +hk: {G2.gzok(nb, g, H, dc, k, dep, pay, W, B23, P24, B29) == True{} : Bool}, +e29: {Lk.Bd(29n) == B29 : Nat})
    -> {U32.to_nat(G2.totF(nb, g, H, dc, total, pay, W)) == Nat.add(Pk.lenn(H), Pk.lenn(R.all_bytes(G2.bsF(nb, g, H, dc, pay, W)))) : Nat}:
  match nb, B:
    case 0n, b:
      Arr.C1.Bool.clash.ft({U32.to_nat(G2.totF(0n, g, H, dc, total, pay, W)) == Nat.add(Pk.lenn(H), Pk.lenn(R.all_bytes(G2.bsF(0n, g, H, dc, pay, W)))) : Nat}, hk)
    case 1n+(+n), True{}:
      +D = U32.to_nat(dep)
      +r = G1.fr(g, H, dc, pay, W)
      +b = G1.pb(g, dc, pay, W)
      +d = M.pf.done(r)
      +g1 = M.pf.g(r)
      +H1 = R.push_bytes(b, H)
      +TT = (total + (M.pf.pos(r) - dc : U32) : U32)
      +hb = G2.ok.bf(n, g, H, dc, k, dep, pay, W, B23, P24, B29, hk)
      +X0 = U32.to_nat(G2.pick_u(d, TT, G2.totF(n, g1, H1, 32768, TT, pay, W)))
      +X1 = U32.to_nat(TT)
      +X2 = Nat.add(Pk.lenn(H), Pk.lenn(b))
      +X3 = Nat.add(Pk.lenn(H), Pk.lenn(R.cat_bytes(b, [])))
      +X4 = Nat.add(Pk.lenn(H), Pk.lenn(R.all_bytes(Con{b, G2.pick_bs(d, G2.bsF(n, g1, H1, 32768, pay, W))})))
      +e1 = Equal.cong(Bool, Nat, z => U32.to_nat(G2.pick_u(z, TT, G2.totF(n, g1, H1, 32768, TT, pay, W))), d, True{}, eb)
      +e2 = TT1(g, H, dc, total, k, pay, W, D, B23, P24, B29, e0, hb, e29)
      +e3 = Equal.sym(Nat, X3, X2, LN1(H, b))
      +e4 = Equal.cong(Bool, Nat, z => Nat.add(Pk.lenn(H), Pk.lenn(R.all_bytes(Con{b, G2.pick_bs(z, G2.bsF(n, g1, H1, 32768, pay, W))}))), True{}, d, Equal.sym(Bool, d, True{}, eb))
      Equal.trans(Nat, X0, X1, X4, e1, Equal.trans(Nat, X1, X2, X4, e2, Equal.trans(Nat, X2, X3, X4, e3, e4)))
    case 1n+(+n), False{}:
      +D = U32.to_nat(dep)
      +r = G1.fr(g, H, dc, pay, W)
      +b = G1.pb(g, dc, pay, W)
      +d = M.pf.done(r)
      +g1 = M.pf.g(r)
      +H1 = R.push_bytes(b, H)
      +TT = (total + (M.pf.pos(r) - dc : U32) : U32)
      +A1 = R.all_bytes(G2.bsF(n, g1, H1, 32768, pay, W))
      +hb = G2.ok.bf(n, g, H, dc, k, dep, pay, W, B23, P24, B29, hk)
      +e0n = Equal.trans(Nat, U32.to_nat(TT), Nat.add(Pk.lenn(H), Pk.lenn(b)), Pk.lenn(H1), TT1(g, H, dc, total, k, pay, W, D, B23, P24, B29, e0, hb, e29),
        Equal.trans(Nat, Nat.add(Pk.lenn(H), Pk.lenn(b)), Nat.add(Pk.lenn(b), Pk.lenn(H)), Pk.lenn(H1), Arr.C4.Nat.add_comm(Pk.lenn(H), Pk.lenn(b)), Equal.sym(Nat, Pk.lenn(H1), Nat.add(Pk.lenn(b), Pk.lenn(H)), LH(H, b))))
      +ih = TOT(n, M.pf.done(G1.fr(g1, H1, 32768, pay, W)), g1, H1, 32768, TT, (k + 1 : U32), dep, pay, W, B23, P24, B29, {==}, e0n, G2.ok.next(n, g, H, dc, k, dep, pay, W, B23, P24, B29, eb, hk), e29)
      +X0 = U32.to_nat(G2.pick_u(d, TT, G2.totF(n, g1, H1, 32768, TT, pay, W)))
      +X1 = U32.to_nat(G2.totF(n, g1, H1, 32768, TT, pay, W))
      +X2 = Nat.add(Pk.lenn(H1), Pk.lenn(A1))
      +X3 = Nat.add(Pk.lenn(H), Pk.lenn(R.cat_bytes(b, A1)))
      +X4 = Nat.add(Pk.lenn(H), Pk.lenn(R.all_bytes(Con{b, G2.pick_bs(d, G2.bsF(n, g1, H1, 32768, pay, W))})))
      +e1 = Equal.cong(Bool, Nat, z => U32.to_nat(G2.pick_u(z, TT, G2.totF(n, g1, H1, 32768, TT, pay, W))), d, False{}, eb)
      +e3 = Equal.sym(Nat, X3, X2, LNX(H, b, A1))
      +e4 = Equal.cong(Bool, Nat, z => Nat.add(Pk.lenn(H), Pk.lenn(R.all_bytes(Con{b, G2.pick_bs(z, G2.bsF(n, g1, H1, 32768, pay, W))}))), False{}, d, Equal.sym(Bool, d, False{}, eb))
      Equal.trans(Nat, X0, X1, X4, e1, Equal.trans(Nat, X1, X2, X4, ih, Equal.trans(Nat, X2, X3, X4, e3, e4)))

def TB(nb: Nat, B: Bool, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +k: U32, +dep: U32, +pay: U32, +W: List<&2, Tar.Wf>,+B23: Nat, +P24: Nat, +B29: Nat, 
    +eb: {M.pf.done(G1.fr(g, H, dc, pay, W)) == B : Bool}, +hk: {G2.gzok(nb, g, H, dc, k, dep, pay, W, B23, P24, B29) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(Pk.lenn(H), Pk.lenn(R.all_bytes(G2.bsF(nb, g, H, dc, pay, W)))), B29) == True{} : Bool}:
  match nb, B:
    case 0n, b:
      Arr.C1.Bool.clash.ft({Nat.is_lt(Nat.add(Pk.lenn(H), Pk.lenn(R.all_bytes(G2.bsF(0n, g, H, dc, pay, W)))), B29) == True{} : Bool}, hk)
    case 1n+(+n), True{}:
      +D = U32.to_nat(dep)
      +r = G1.fr(g, H, dc, pay, W)
      +b = G1.pb(g, dc, pay, W)
      +d = M.pf.done(r)
      +g1 = M.pf.g(r)
      +H1 = R.push_bytes(b, H)
      +hb = G2.ok.bf(n, g, H, dc, k, dep, pay, W, B23, P24, B29, hk)
      +X4 = Nat.add(Pk.lenn(H), Pk.lenn(R.all_bytes(Con{b, G2.pick_bs(d, G2.bsF(n, g1, H1, 32768, pay, W))})))
      +X3 = Nat.add(Pk.lenn(H), Pk.lenn(R.cat_bytes(b, [])))
      +X2 = Nat.add(Pk.lenn(H), Pk.lenn(b))
      +e1 = Equal.cong(Bool, Nat, z => Nat.add(Pk.lenn(H), Pk.lenn(R.all_bytes(Con{b, G2.pick_bs(z, G2.bsF(n, g1, H1, 32768, pay, W))}))), d, True{}, eb)
      T2.lt.sub(X4, X2, B29, Equal.trans(Nat, X4, X3, X2, e1, LN1(H, b)), G2.bf.c10(r, b, H, dc, k, D, B23, P24, B29, hb))
    case 1n+(+n), False{}:
      +r = G1.fr(g, H, dc, pay, W)
      +b = G1.pb(g, dc, pay, W)
      +d = M.pf.done(r)
      +g1 = M.pf.g(r)
      +H1 = R.push_bytes(b, H)
      +A1 = R.all_bytes(G2.bsF(n, g1, H1, 32768, pay, W))
      +ih = TB(n, M.pf.done(G1.fr(g1, H1, 32768, pay, W)), g1, H1, 32768, (k + 1 : U32), dep, pay, W, B23, P24, B29, {==}, G2.ok.next(n, g, H, dc, k, dep, pay, W, B23, P24, B29, eb, hk))
      +X4 = Nat.add(Pk.lenn(H), Pk.lenn(R.all_bytes(Con{b, G2.pick_bs(d, G2.bsF(n, g1, H1, 32768, pay, W))})))
      +X3 = Nat.add(Pk.lenn(H), Pk.lenn(R.cat_bytes(b, A1)))
      +X2 = Nat.add(Pk.lenn(H1), Pk.lenn(A1))
      +e1 = Equal.cong(Bool, Nat, z => Nat.add(Pk.lenn(H), Pk.lenn(R.all_bytes(Con{b, G2.pick_bs(z, G2.bsF(n, g1, H1, 32768, pay, W))}))), d, False{}, eb)
      T2.lt.sub(X4, X2, B29, Equal.trans(Nat, X4, X3, X2, e1, LNX(H, b, A1)), ih)

# The batches are the law's
# -------------------------

def bokt(+n: Nat, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +k: U32, +dep: U32, +pay: U32, +W: List<&2, Tar.Wf>,+B23: Nat, +P24: Nat, +B29: Nat, 
    +eb: {M.pf.done(G1.fr(g, H, dc, pay, W)) == True{} : Bool}, +hk: {G2.gzok(1n+n, g, H, dc, k, dep, pay, W, B23, P24, B29) == True{} : Bool})
    -> {R.batches_go(G2.bsF(1n+n, g, H, dc, pay, W), k) == True{} : Bool}:
  +D = U32.to_nat(dep)
  +r = G1.fr(g, H, dc, pay, W)
  +b = G1.pb(g, dc, pay, W)
  +d = M.pf.done(r)
  +g1 = M.pf.g(r)
  +H1 = R.push_bytes(b, H)
  +hb = G2.ok.bf(n, g, H, dc, k, dep, pay, W, B23, P24, B29, hk)
  Equal.trans(Bool, R.batches_go(Con{b, G2.pick_bs(d, G2.bsF(n, g1, H1, 32768, pay, W))}, k), R.batches_go(Con{b, []}, k), True{},
    Equal.cong(Bool, Bool, z => R.batches_go(Con{b, G2.pick_bs(z, G2.bsF(n, g1, H1, 32768, pay, W))}, k), d, True{}, eb),
    G2.bf.c11(r, b, H, dc, k, D, B23, P24, B29, hb))

def BOK(nb: Nat, B: Bool, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +k: U32, +dep: U32, +pay: U32, +W: List<&2, Tar.Wf>,+B23: Nat, +P24: Nat, +B29: Nat, 
    +eb: {M.pf.done(G1.fr(g, H, dc, pay, W)) == B : Bool}, +hk: {G2.gzok(nb, g, H, dc, k, dep, pay, W, B23, P24, B29) == True{} : Bool})
    -> {R.batches_go(G2.bsF(nb, g, H, dc, pay, W), k) == True{} : Bool}:
  match nb, B:
    case 0n, b:
      Arr.C1.Bool.clash.ft({R.batches_go(G2.bsF(0n, g, H, dc, pay, W), k) == True{} : Bool}, hk)
    case 1n, True{}:
      bokt(0n, g, H, dc, k, dep, pay, W, B23, P24, B29, eb, hk)
    case 1n, False{}:
      Arr.C1.Bool.clash.ft({R.batches_go(G2.bsF(1n, g, H, dc, pay, W), k) == True{} : Bool}, G2.ok.next(0n, g, H, dc, k, dep, pay, W, B23, P24, B29, eb, hk))
    case 2n+(+m), True{}:
      bokt(1n+m, g, H, dc, k, dep, pay, W, B23, P24, B29, eb, hk)
    case 2n+(+m), False{}:
      +D = U32.to_nat(dep)
      +r = G1.fr(g, H, dc, pay, W)
      +b = G1.pb(g, dc, pay, W)
      +d = M.pf.done(r)
      +g1 = M.pf.g(r)
      +H1 = R.push_bytes(b, H)
      +hb = G2.ok.bf(1n+m, g, H, dc, k, dep, pay, W, B23, P24, B29, hk)
      +ih = BOK(1n+m, M.pf.done(G1.fr(g1, H1, 32768, pay, W)), g1, H1, 32768, (k + 1 : U32), dep, pay, W, B23, P24, B29, {==}, G2.ok.next(1n+m, g, H, dc, k, dep, pay, W, B23, P24, B29, eb, hk))
      +hc = PL.orf(d, U32.is_lt(k, R.pow2(13n)), eb, G2.bf.c13(r, b, H, dc, k, D, B23, P24, B29, hb))
      +hr = G1.tt(U32.is_lt(k, R.pow2(13n)), R.batches_go(G2.bsF(1n+m, g1, H1, 32768, pay, W), (k + 1 : U32)), hc, ih)
      +ha = G1.tt(R.batch_ok(b), Bool.and(U32.is_lt(k, R.pow2(13n)), R.batches_go(G2.bsF(1n+m, g1, H1, 32768, pay, W), (k + 1 : U32))), G2.bf.c11(r, b, H, dc, k, D, B23, P24, B29, hb), hr)
      Equal.trans(Bool, R.batches_go(Con{b, G2.pick_bs(d, G2.bsF(1n+m, g1, H1, 32768, pay, W))}, k), R.batches_go(Con{b, G2.bsF(1n+m, g1, H1, 32768, pay, W)}, k), True{},
        Equal.cong(Bool, Bool, z => R.batches_go(Con{b, G2.pick_bs(z, G2.bsF(1n+m, g1, H1, 32768, pay, W))}, k), d, False{}, eb),
        ha)
