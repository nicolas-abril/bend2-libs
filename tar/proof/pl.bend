# tar c's plain batches: each batch's fill (FS), then its append (SK), then
# the next batch or the end (PB1); the batches one after another (PL).
import Base
import ../../deflate/proof/array.bend as Arr
import ../../deflate/proof/packed.bend as Pk
import ../../deflate/proof/link.bend as Lk
import ../../deflate/tar.bend as T
import ../../deflate/roundtrip.bend as R
import ../../ustar/ustar.bend as Ustar
import ../../byte-words/words.bend as Words
import ../core.bend as Tar
import ./cm.bend as CM
import ./fm.bend as M
import ./fs2.bend as F2
import ./sk1.bend as SK

# a plain batch's fill, from g
def pr(+g: M.GsD, +pay: U32, +W: List<&2, Tar.Wf>) -> M.PfR:
  M.pf(16384n, True{}, g, [], 0, (0 + pay : U32), W)

# the output after a batch's append
def pout(r: M.PfR, +dep: U32, +out: List<&2, U32>) -> List<&2, U32>:
  match r:
    case M.PfR{g, a, p, d, k}:
      Lk.rev_onto(R.sink_onto(Words.Sink{Arr.AR.toArr(Pk.packr(U32.to_nat(dep), a)), Tar.batch_cap(dep), p}, []), out)

# the machine after a batch's append
def FRP(+vb: Bool, +ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, r: M.PfR, +level: U32, +dep: U32, +pay: U32, +out: List<&2, U32>, +W: List<&2, Tar.Wf>, +th: U32, +q: Nat)
    -> {F2.FR(vb, ot, hot, r, False{}, level, dep, pay, 0, 0, 0, out, W, th, 1n+q) == Tar.wc_go(q, Tar.wc_turn(Tar.plain_next(M.pf.done(r), M.gup(M.pf.g(r)), CM.cfg(vb, ot, False{}, level, dep, pay)), pout(r, dep, out), W, th), W, th) : List<&2, U32>}:
  match r:
    case M.PfR{+g, +a, +p, +d, k}:
      Equal.cong(Tar.Rb, List<&2, U32>, z => Tar.wc_go(1n+q, Tar.Wt{Tar.SPlainW{M.gup(g), d, CM.cfg(vb, ot, False{}, level, dep, pay)}, Tar.wr_app(z)}, W, th),
        Tar.rb_go(U32.to_nat(p), Tar.Rb{Arr.AR.toArr(Pk.packr(U32.to_nat(dep), a)), out}, 0),
        Tar.Rb{Arr.AR.toArr(Pk.packr(U32.to_nat(dep), a)), Lk.rev_onto(R.sink_onto(Words.Sink{Arr.AR.toArr(Pk.packr(U32.to_nat(dep), a)), Tar.batch_cap(dep), p}, []), out)},
        SK.SK.t(Pk.packr(U32.to_nat(dep), a), Tar.batch_cap(dep), p, out))

# one plain batch
def PB1(+vb: Bool, +ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, +g: M.GsD, +level: U32, +dep: U32, +pay: U32, +out: List<&2, U32>, +W: List<&2, Tar.Wf>, +th: U32, +q: Nat, +hd: {Nat.is_lt(U32.to_nat(dep), 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+U32.to_nat(dep), 32n) == True{} : Bool}, +h: {M.pok(16384n, True{}, g, [], 0, (0 + pay : U32), W, U32.to_nat(dep)) == True{} : Bool})
    -> {Tar.wc_go(Nat.add(M.pf.k(pr(g, pay, W)), 1n+q), Tar.wc_turn(Tar.fill_start(M.gup(g), Tar.batch_new(dep, Tar.batch_cap(dep)), 0, 0, 0, CM.cfg(vb, ot, False{}, level, dep, pay)), out, W, th), W, th) == Tar.wc_go(q, Tar.wc_turn(Tar.plain_next(M.pf.done(pr(g, pay, W)), M.gup(M.pf.g(pr(g, pay, W))), CM.cfg(vb, ot, False{}, level, dep, pay)), pout(pr(g, pay, W), dep, out), W, th), W, th) : List<&2, U32>}:
  -L = List<&2, U32>
  +D = U32.to_nat(dep)
  +r = pr(g, pay, W)
  +c = CM.cfg(vb, ot, False{}, level, dep, pay)
  +K = Nat.add(M.pf.k(r), 1n+q)
  +e0 = Equal.cong(Array<U32>, L, z => Tar.wc_go(K, Tar.wc_turn(Tar.fill_next(Tar.fill_go(16384n, True{}, M.gup(g), Words.Sink{z, Tar.batch_cap(dep), 0}, (0 + pay : U32)), 0, 0, 0, c), out, W, th), W, th), Array.new(U32, D, 0), Arr.AR.toArr(Pk.Zt(D)), Pk.Zt.new(D))
  +e1 = F2.FS(vb, ot, hot, 16384n, True{}, g, [], 0, False{}, level, dep, pay, 0, 0, 0, out, W, th, 1n+q, hd, h2, h)
  +e2 = FRP(vb, ot, hot, r, level, dep, pay, out, W, th, q)
  +X0 = Tar.wc_go(K, Tar.wc_turn(Tar.fill_next(Tar.fill_go(16384n, True{}, M.gup(g), Words.Sink{Array.new(U32, D, 0), Tar.batch_cap(dep), 0}, (0 + pay : U32)), 0, 0, 0, c), out, W, th), W, th)
  +X1 = F2.FL(vb, ot, hot, 16384n, True{}, g, [], 0, False{}, level, dep, pay, 0, 0, 0, out, W, th, 1n+q)
  +X2 = F2.FR(vb, ot, hot, r, False{}, level, dep, pay, 0, 0, 0, out, W, th, 1n+q)
  +X3 = Tar.wc_go(q, Tar.wc_turn(Tar.plain_next(M.pf.done(r), M.gup(M.pf.g(r)), c), pout(r, dep, out), W, th), W, th)
  Equal.trans(L, X0, X1, X3, e0, Equal.trans(L, X1, X2, X3, e1, e2))

# The batches
# -----------

def pick_n(b: Bool, x: Nat) -> Nat:
  match b:
    case True{}:
      0n
    case False{}:
      x

def pick_l(b: Bool, x: List<&2, U32>, y: List<&2, U32>) -> List<&2, U32>:
  match b:
    case True{}:
      x
    case False{}:
      y

# the turns of nb batches from g (each its fill's requests, then its append)
def plt(nb: Nat, +g: M.GsD, +pay: U32, +W: List<&2, Tar.Wf>) -> Nat:
  match nb:
    case 0n:
      0n
    case 1n+n:
      Nat.add(M.pf.k(pr(g, pay, W)), 1n+pick_n(M.pf.done(pr(g, pay, W)), plt(n, M.pf.g(pr(g, pay, W)), pay, W)))

# the output after them
def plout(nb: Nat, +g: M.GsD, +dep: U32, +pay: U32, +W: List<&2, Tar.Wf>, +out: List<&2, U32>) -> List<&2, U32>:
  match nb:
    case 0n:
      out
    case 1n+n:
      pick_l(M.pf.done(pr(g, pay, W)), pout(pr(g, pay, W), dep, out), plout(n, M.pf.g(pr(g, pay, W)), dep, pay, W, pout(pr(g, pay, W), dep, out)))

# the last of them ends the stream
def pldone(nb: Nat, +g: M.GsD, +pay: U32, +W: List<&2, Tar.Wf>) -> Bool:
  match nb:
    case 0n:
      False{}
    case 1n+n:
      Bool.or(M.pf.done(pr(g, pay, W)), pldone(n, M.pf.g(pr(g, pay, W)), pay, W))

# and each has what its steps need
def plok(nb: Nat, +g: M.GsD, +dep: U32, +pay: U32, +W: List<&2, Tar.Wf>) -> Bool:
  match nb:
    case 0n:
      True{}
    case 1n+n:
      Bool.and(M.pok(16384n, True{}, g, [], 0, (0 + pay : U32), W, U32.to_nat(dep)), Bool.or(M.pf.done(pr(g, pay, W)), plok(n, M.pf.g(pr(g, pay, W)), dep, pay, W)))

def andl(a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      Arr.C1.Bool.clash.ft({False{} == True{} : Bool}, h)

def andr(a: Bool, +b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      Arr.C1.Bool.clash.ft({b == True{} : Bool}, h)

# Bool.or(a, x) with a known False is x
def orf(-a: Bool, +x: Bool, ea: {a == False{} : Bool}, h: {Bool.or(a, x) == True{} : Bool}) -> {x == True{} : Bool}:
  Equal.trans(Bool, x, Bool.or(a, x), True{}, Equal.cong(Bool, Bool, z => Bool.or(z, x), False{}, a, Equal.sym(Bool, a, False{}, ea)), h)

def PL(+vb: Bool, +ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, +nb: Nat, +b: Bool, +g: M.GsD, +level: U32, +dep: U32, +pay: U32, +out: List<&2, U32>, +W: List<&2, Tar.Wf>, +th: U32, +q: Nat, +eb: {M.pf.done(pr(g, pay, W)) == b : Bool}, +hd: {Nat.is_lt(U32.to_nat(dep), 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+U32.to_nat(dep), 32n) == True{} : Bool}, +hk: {plok(nb, g, dep, pay, W) == True{} : Bool}, +hn: {pldone(nb, g, pay, W) == True{} : Bool})
    -> {Tar.wc_go(Nat.add(plt(nb, g, pay, W), 1n+q), Tar.wc_turn(Tar.fill_start(M.gup(g), Tar.batch_new(dep, Tar.batch_cap(dep)), 0, 0, 0, CM.cfg(vb, ot, False{}, level, dep, pay)), out, W, th), W, th) == List.reverse(&2, U32, plout(nb, g, dep, pay, W, out)) : List<&2, U32>}:
  match nb, b:
    case 0n, b:
      Arr.C1.Bool.clash.ft({Tar.wc_go(Nat.add(0n, 1n+q), Tar.wc_turn(Tar.fill_start(M.gup(g), Tar.batch_new(dep, Tar.batch_cap(dep)), 0, 0, 0, CM.cfg(vb, ot, False{}, level, dep, pay)), out, W, th), W, th) == List.reverse(&2, U32, out) : List<&2, U32>}, hn)
    case 1n+n, True{}:
      -L = List<&2, U32>
      +r = pr(g, pay, W)
      +c = CM.cfg(vb, ot, False{}, level, dep, pay)
      +o1 = pout(r, dep, out)
      +P = pick_n(M.pf.done(r), plt(n, M.pf.g(r), pay, W))
      +ea = Equal.cong(Nat, L, z => Tar.wc_go(z, Tar.wc_turn(Tar.fill_start(M.gup(g), Tar.batch_new(dep, Tar.batch_cap(dep)), 0, 0, 0, c), out, W, th), W, th), Nat.add(Nat.add(M.pf.k(r), 1n+P), 1n+q), Nat.add(M.pf.k(r), Nat.add(1n+P, 1n+q)), Arr.C4.Nat.add_assoc(M.pf.k(r), 1n+P, 1n+q))
      +e1 = PB1(vb, ot, hot, g, level, dep, pay, out, W, th, Nat.add(P, 1n+q), hd, h2, andl(M.pok(16384n, True{}, g, [], 0, (0 + pay : U32), W, U32.to_nat(dep)), Bool.or(M.pf.done(r), plok(n, M.pf.g(r), dep, pay, W)), hk))
      +e2 = Equal.cong(Bool, L, z => Tar.wc_go(Nat.add(pick_n(z, plt(n, M.pf.g(r), pay, W)), 1n+q), Tar.wc_turn(Tar.plain_next(z, M.gup(M.pf.g(r)), c), o1, W, th), W, th), M.pf.done(r), True{}, eb)
      +e3 = Equal.cong(Bool, L, z => List.reverse(&2, U32, pick_l(z, o1, plout(n, M.pf.g(r), dep, pay, W, o1))), True{}, M.pf.done(r), Equal.sym(Bool, M.pf.done(r), True{}, eb))
      +X0 = Tar.wc_go(Nat.add(Nat.add(M.pf.k(r), 1n+P), 1n+q), Tar.wc_turn(Tar.fill_start(M.gup(g), Tar.batch_new(dep, Tar.batch_cap(dep)), 0, 0, 0, c), out, W, th), W, th)
      +X1 = Tar.wc_go(Nat.add(M.pf.k(r), Nat.add(1n+P, 1n+q)), Tar.wc_turn(Tar.fill_start(M.gup(g), Tar.batch_new(dep, Tar.batch_cap(dep)), 0, 0, 0, c), out, W, th), W, th)
      +X2 = Tar.wc_go(Nat.add(P, 1n+q), Tar.wc_turn(Tar.plain_next(M.pf.done(r), M.gup(M.pf.g(r)), c), o1, W, th), W, th)
      +X3 = List.reverse(&2, U32, o1)
      +X4 = List.reverse(&2, U32, pick_l(M.pf.done(r), o1, plout(n, M.pf.g(r), dep, pay, W, o1)))
      Equal.trans(L, X0, X1, X4, ea, Equal.trans(L, X1, X2, X4, e1, Equal.trans(L, X2, X3, X4, e2, e3)))
    case 1n+n, False{}:
      -L = List<&2, U32>
      +r = pr(g, pay, W)
      +c = CM.cfg(vb, ot, False{}, level, dep, pay)
      +o1 = pout(r, dep, out)
      +g1 = M.pf.g(r)
      +P = pick_n(M.pf.done(r), plt(n, g1, pay, W))
      +PK = M.pok(16384n, True{}, g, [], 0, (0 + pay : U32), W, U32.to_nat(dep))
      +ea = Equal.cong(Nat, L, z => Tar.wc_go(z, Tar.wc_turn(Tar.fill_start(M.gup(g), Tar.batch_new(dep, Tar.batch_cap(dep)), 0, 0, 0, c), out, W, th), W, th), Nat.add(Nat.add(M.pf.k(r), 1n+P), 1n+q), Nat.add(M.pf.k(r), Nat.add(1n+P, 1n+q)), Arr.C4.Nat.add_assoc(M.pf.k(r), 1n+P, 1n+q))
      +e1 = PB1(vb, ot, hot, g, level, dep, pay, out, W, th, Nat.add(P, 1n+q), hd, h2, andl(PK, Bool.or(M.pf.done(r), plok(n, g1, dep, pay, W)), hk))
      +e2 = Equal.cong(Bool, L, z => Tar.wc_go(Nat.add(pick_n(z, plt(n, g1, pay, W)), 1n+q), Tar.wc_turn(Tar.plain_next(z, M.gup(g1), c), o1, W, th), W, th), M.pf.done(r), False{}, eb)
      +hk1 = orf(M.pf.done(r), plok(n, g1, dep, pay, W), eb, andr(PK, Bool.or(M.pf.done(r), plok(n, g1, dep, pay, W)), hk))
      +hn1 = orf(M.pf.done(r), pldone(n, g1, pay, W), eb, hn)
      +ih = PL(vb, ot, hot, n, M.pf.done(pr(g1, pay, W)), g1, level, dep, pay, o1, W, th, q, {==}, hd, h2, hk1, hn1)
      +e3 = Equal.cong(Bool, L, z => List.reverse(&2, U32, pick_l(z, o1, plout(n, g1, dep, pay, W, o1))), False{}, M.pf.done(r), Equal.sym(Bool, M.pf.done(r), False{}, eb))
      +X0 = Tar.wc_go(Nat.add(Nat.add(M.pf.k(r), 1n+P), 1n+q), Tar.wc_turn(Tar.fill_start(M.gup(g), Tar.batch_new(dep, Tar.batch_cap(dep)), 0, 0, 0, c), out, W, th), W, th)
      +X1 = Tar.wc_go(Nat.add(M.pf.k(r), Nat.add(1n+P, 1n+q)), Tar.wc_turn(Tar.fill_start(M.gup(g), Tar.batch_new(dep, Tar.batch_cap(dep)), 0, 0, 0, c), out, W, th), W, th)
      +X2 = Tar.wc_go(Nat.add(P, 1n+q), Tar.wc_turn(Tar.plain_next(M.pf.done(r), M.gup(g1), c), o1, W, th), W, th)
      +X3 = Tar.wc_go(Nat.add(plt(n, g1, pay, W), 1n+q), Tar.wc_turn(Tar.fill_start(M.gup(g1), Tar.batch_new(dep, Tar.batch_cap(dep)), 0, 0, 0, c), o1, W, th), W, th)
      +X4 = List.reverse(&2, U32, plout(n, g1, dep, pay, W, o1))
      +X5 = List.reverse(&2, U32, pick_l(M.pf.done(r), o1, plout(n, g1, dep, pay, W, o1)))
      Equal.trans(L, X0, X1, X5, ea, Equal.trans(L, X1, X2, X5, e1, Equal.trans(L, X2, X3, X5, e2, Equal.trans(L, X3, X4, X5, ih, e3))))
