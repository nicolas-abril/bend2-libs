# tar c's plain batches, the output: a batch's append puts its bytes on
# the output (POUT); the batches put the whole stream (PLOUT).
import Base
import ../../deflate/proof/array.bend as Arr
import ../../deflate/proof/packed.bend as Pk
import ../../deflate/proof/link.bend as Lk
import ../../deflate/proof/tar1.bend as T1
import ../../deflate/proof/tar2.bend as T2
import ../../deflate/proof/tar3.bend as T3
import ../../deflate/tar.bend as T
import ../../deflate/roundtrip.bend as R
import ../../byte-words/words.bend as Words
import ../core.bend as Tar
import ./fm.bend as M
import ./fs1.bend as F1
import ./pl.bend as PL

# masking bytes below 256 changes nothing
def RMb(rs: List<&2, U32>, +acc: List<&2, U32>, +h: {T.bytes_ok(rs) == True{} : Bool}) -> {Lk.RM(rs, acc) == Lk.rev_onto(rs, acc) : List<&2, U32>}:
  match rs:
    case Nil{}:
      {==}
    case Con{+b, +r}:
      +hb = F1.andl(U32.is_lt(b, 256), T.bytes_ok(r), h)
      Equal.trans(List<&2, U32>, Lk.RM(r, Con{U32.and(b, 255), acc}), Lk.RM(r, Con{b, acc}), Lk.rev_onto(r, Con{b, acc}),
        Equal.cong(U32, List<&2, U32>, z => Lk.RM(r, Con{z, acc}), U32.and(b, 255), b, T2.M255(b, hb)),
        RMb(r, Con{b, acc}, F1.andr(U32.is_lt(b, 256), T.bytes_ok(r), h)))

# reversing twice
def rr(xs: List<&2, U32>, +acc: List<&2, U32>, +out: List<&2, U32>) -> {Lk.rev_onto(Lk.rev_onto(xs, acc), out) == Lk.rev_onto(acc, T.app(xs, out)) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      rr(t, Con{h, acc}, out)

# a packed batch read back
def SNK(+D: Nat, +hd: {Nat.is_lt(D, 32n) == True{} : Bool}, +rs: List<&2, U32>, +cap: U32, +p: U32, +hP: {U32.to_nat(p) == Pk.lenn(rs) : Nat}, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(D)) == True{} : Bool}, +hb: {T.bytes_ok(rs) == True{} : Bool})
    -> {R.sink_onto(Words.Sink{Arr.AR.toArr(Pk.packr(D, rs)), cap, p}, []) == Lk.rev_onto(rs, []) : List<&2, U32>}:
  -L = List<&2, U32>
  +K = Pk.lenn(rs)
  +e1 = Lk.unpack.ok(D, hd, Pk.packr(D, rs), Pk.packr.perf(D, rs), p, K, hP, Arr.V.Lt.succ(K, Lk.Bd(D), hl))
  +e2 = Lk.US(D, rs, K, [], Arr.V.Lt.succ(K, Lk.Bd(D), hl), hl)
  +e3 = Lk.SR(rs, [])
  Equal.trans(L, R.unpack(Arr.AR.toArr(Pk.packr(D, rs)), p), Lk.UL(D, Pk.packr(D, rs), K, []), Lk.rev_onto(rs, []), e1,
    Equal.trans(L, Lk.UL(D, Pk.packr(D, rs), K, []), Lk.SL(rs, K, []), Lk.rev_onto(rs, []), e2,
      Equal.trans(L, Lk.SL(rs, K, []), Lk.RM(rs, []), Lk.rev_onto(rs, []), e3, RMb(rs, [], hb))))

# a batch's append
def POUT(r: M.PfR, +dep: U32, +out: List<&2, U32>, +hd: {Nat.is_lt(U32.to_nat(dep), 32n) == True{} : Bool}, +hP: {U32.to_nat(M.pf.pos(r)) == Pk.lenn(M.pf.acc(r)) : Nat}, +hl: {Nat.is_lt(Pk.lenn(M.pf.acc(r)), Lk.Bd(U32.to_nat(dep))) == True{} : Bool}, +hb: {T.bytes_ok(M.pf.acc(r)) == True{} : Bool})
    -> {PL.pout(r, dep, out) == T.app(M.pf.acc(r), out) : List<&2, U32>}:
  match r:
    case M.PfR{g, +a, +p, d, k}:
      -L = List<&2, U32>
      +D = U32.to_nat(dep)
      Equal.trans(L, Lk.rev_onto(R.sink_onto(Words.Sink{Arr.AR.toArr(Pk.packr(D, a)), Tar.batch_cap(dep), p}, []), out), Lk.rev_onto(Lk.rev_onto(a, []), out), T.app(a, out),
        Equal.cong(L, L, z => Lk.rev_onto(z, out), R.sink_onto(Words.Sink{Arr.AR.toArr(Pk.packr(D, a)), Tar.batch_cap(dep), p}, []), Lk.rev_onto(a, []), SNK(D, hd, a, Tar.batch_cap(dep), p, hP, hl, hb)),
        rr(a, [], out))

# The stream
# ----------

def gdn(g: M.GsD) -> Bool:
  match g:
    case M.DDone{}:
      True{}
    case _:
      False{}

def GDN(+W: List<&2, Tar.Wf>, g: M.GsD, +h: {gdn(g) == True{} : Bool}) -> {M.gs(W, g) == [] : List<&2, U32>}:
  match g:
    case M.DDone{}:
      {==}
    case M.DFiles{ts}:
      Arr.C1.Bool.clash.ft({M.gs(W, M.DFiles{ts}) == [] : List<&2, U32>}, h)
    case M.DData{n, s, at, rest}:
      Arr.C1.Bool.clash.ft({M.gs(W, M.DData{n, s, at, rest}) == [] : List<&2, U32>}, h)
    case M.DPad{rest, l}:
      Arr.C1.Bool.clash.ft({M.gs(W, M.DPad{rest, l}) == [] : List<&2, U32>}, h)
    case M.DZero{l}:
      Arr.C1.Bool.clash.ft({M.gs(W, M.DZero{l}) == [] : List<&2, U32>}, h)

def ro.app2(xs: List<&2, U32>, +a: List<&2, U32>, +b: List<&2, U32>) -> {Lk.rev_onto(xs, T.app(a, b)) == T.app(Lk.rev_onto(xs, a), b) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      ro.app2(t, Con{h, a}, b)

# a batch's facts: its position, room and bytes; done, the stream is over
def bfacts(r: M.PfR, +D: Nat) -> Bool:
  match r:
    case M.PfR{+g, +a, +p, +d, k}:
      Bool.and(Nat.is_eq(U32.to_nat(p), Pk.lenn(a)), Bool.and(Nat.is_lt(Pk.lenn(a), Lk.Bd(D)), Bool.and(T.bytes_ok(a), Bool.or(Bool.not(d), gdn(g)))))

def bf.pos(r: M.PfR, +D: Nat, +h: {bfacts(r, D) == True{} : Bool}) -> {U32.to_nat(M.pf.pos(r)) == Pk.lenn(M.pf.acc(r)) : Nat}:
  match r:
    case M.PfR{+g, +a, +p, +d, k}:
      Pk.eq.true(U32.to_nat(p), Pk.lenn(a), F1.andl(Nat.is_eq(U32.to_nat(p), Pk.lenn(a)), Bool.and(Nat.is_lt(Pk.lenn(a), Lk.Bd(D)), Bool.and(T.bytes_ok(a), Bool.or(Bool.not(d), gdn(g)))), h))

def bf.room(r: M.PfR, +D: Nat, +h: {bfacts(r, D) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(M.pf.acc(r)), Lk.Bd(D)) == True{} : Bool}:
  match r:
    case M.PfR{+g, +a, +p, +d, k}:
      +h1 = F1.andr(Nat.is_eq(U32.to_nat(p), Pk.lenn(a)), Bool.and(Nat.is_lt(Pk.lenn(a), Lk.Bd(D)), Bool.and(T.bytes_ok(a), Bool.or(Bool.not(d), gdn(g)))), h)
      F1.andl(Nat.is_lt(Pk.lenn(a), Lk.Bd(D)), Bool.and(T.bytes_ok(a), Bool.or(Bool.not(d), gdn(g))), h1)

def bf.bytes(r: M.PfR, +D: Nat, +h: {bfacts(r, D) == True{} : Bool}) -> {T.bytes_ok(M.pf.acc(r)) == True{} : Bool}:
  match r:
    case M.PfR{+g, +a, +p, +d, k}:
      +h1 = F1.andr(Nat.is_eq(U32.to_nat(p), Pk.lenn(a)), Bool.and(Nat.is_lt(Pk.lenn(a), Lk.Bd(D)), Bool.and(T.bytes_ok(a), Bool.or(Bool.not(d), gdn(g)))), h)
      +h2 = F1.andr(Nat.is_lt(Pk.lenn(a), Lk.Bd(D)), Bool.and(T.bytes_ok(a), Bool.or(Bool.not(d), gdn(g))), h1)
      F1.andl(T.bytes_ok(a), Bool.or(Bool.not(d), gdn(g)), h2)

def ornt(d: Bool, +x: Bool, +ed: {d == True{} : Bool}, h: {Bool.or(Bool.not(d), x) == True{} : Bool}) -> {x == True{} : Bool}:
  match d:
    case True{}:
      h
    case False{}:
      Arr.C1.Bool.clash.ft({x == True{} : Bool}, ed)

def bf.done(r: M.PfR, +D: Nat, +h: {bfacts(r, D) == True{} : Bool}, +ed: {M.pf.done(r) == True{} : Bool}) -> {gdn(M.pf.g(r)) == True{} : Bool}:
  match r:
    case M.PfR{+g, +a, +p, +d, k}:
      +h1 = F1.andr(Nat.is_eq(U32.to_nat(p), Pk.lenn(a)), Bool.and(Nat.is_lt(Pk.lenn(a), Lk.Bd(D)), Bool.and(T.bytes_ok(a), Bool.or(Bool.not(d), gdn(g)))), h)
      +h2 = F1.andr(Nat.is_lt(Pk.lenn(a), Lk.Bd(D)), Bool.and(T.bytes_ok(a), Bool.or(Bool.not(d), gdn(g))), h1)
      ornt(d, gdn(g), ed, F1.andr(T.bytes_ok(a), Bool.or(Bool.not(d), gdn(g)), h2))

# every batch's facts, and what its steps need
def plv(nb: Nat, +g: M.GsD, +dep: U32, +pay: U32, +W: List<&2, Tar.Wf>) -> Bool:
  match nb:
    case 0n:
      True{}
    case 1n+n:
      Bool.and(Bool.and(bfacts(PL.pr(g, pay, W), U32.to_nat(dep)), M.pok(16384n, True{}, g, [], 0, (0 + pay : U32), W, U32.to_nat(dep))), Bool.or(M.pf.done(PL.pr(g, pay, W)), plv(n, M.pf.g(PL.pr(g, pay, W)), dep, pay, W)))

def PLOUT(+nb: Nat, +b: Bool, +g: M.GsD, +dep: U32, +pay: U32, +W: List<&2, Tar.Wf>, +out: List<&2, U32>, +eb: {M.pf.done(PL.pr(g, pay, W)) == b : Bool}, +hd: {Nat.is_lt(U32.to_nat(dep), 32n) == True{} : Bool}, +hv: {plv(nb, g, dep, pay, W) == True{} : Bool}, +hn: {PL.pldone(nb, g, pay, W) == True{} : Bool})
    -> {PL.plout(nb, g, dep, pay, W, out) == Lk.rev_onto(M.gs(W, g), out) : List<&2, U32>}:
  match nb, b:
    case 0n, b:
      Arr.C1.Bool.clash.ft({out == Lk.rev_onto(M.gs(W, g), out) : List<&2, U32>}, hn)
    case 1n+n, True{}:
      -L = List<&2, U32>
      +D = U32.to_nat(dep)
      +r = PL.pr(g, pay, W)
      +a = M.pf.acc(r)
      +g1 = M.pf.g(r)
      +BF = bfacts(r, D)
      +PK = M.pok(16384n, True{}, g, [], 0, (0 + pay : U32), W, D)
      +h0 = F1.andl(Bool.and(BF, PK), Bool.or(M.pf.done(r), plv(n, g1, dep, pay, W)), hv)
      +hbf = F1.andl(BF, PK, h0)
      +hpk = F1.andr(BF, PK, h0)
      +o1 = PL.pout(r, dep, out)
      +e1 = Equal.cong(Bool, L, z => PL.pick_l(z, o1, PL.plout(n, g1, dep, pay, W, o1)), M.pf.done(r), True{}, eb)
      +e2 = POUT(r, dep, out, hd, bf.pos(r, D, hbf), bf.room(r, D, hbf), bf.bytes(r, D, hbf))
      +est = F1.ST(16384n, True{}, g, [], 0, (0 + pay : U32), W, D, hpk)
      +eg = Equal.cong(L, L, z => Lk.rev_onto(z, a), M.gs(W, g1), [], GDN(W, g1, bf.done(r, D, hbf, eb)))
      +e3 = Equal.trans(L, Lk.rev_onto(M.gs(W, g), []), Lk.rev_onto(M.gs(W, g1), a), a, est, eg)
      +e4 = Equal.cong(L, L, z => T.app(z, out), a, Lk.rev_onto(M.gs(W, g), []), Equal.sym(L, Lk.rev_onto(M.gs(W, g), []), a, e3))
      +e5 = Equal.sym(L, Lk.rev_onto(M.gs(W, g), T.app([], out)), T.app(Lk.rev_onto(M.gs(W, g), []), out), ro.app2(M.gs(W, g), [], out))
      +X0 = PL.plout(1n+n, g, dep, pay, W, out)
      +X1 = PL.pick_l(True{}, o1, PL.plout(n, g1, dep, pay, W, o1))
      +X2 = T.app(a, out)
      +X3 = T.app(Lk.rev_onto(M.gs(W, g), []), out)
      +X4 = Lk.rev_onto(M.gs(W, g), out)
      Equal.trans(L, X0, X1, X4, e1, Equal.trans(L, X1, X2, X4, e2, Equal.trans(L, X2, X3, X4, e4, e5)))
    case 1n+n, False{}:
      -L = List<&2, U32>
      +D = U32.to_nat(dep)
      +r = PL.pr(g, pay, W)
      +a = M.pf.acc(r)
      +g1 = M.pf.g(r)
      +BF = bfacts(r, D)
      +PK = M.pok(16384n, True{}, g, [], 0, (0 + pay : U32), W, D)
      +h0 = F1.andl(Bool.and(BF, PK), Bool.or(M.pf.done(r), plv(n, g1, dep, pay, W)), hv)
      +hbf = F1.andl(BF, PK, h0)
      +hpk = F1.andr(BF, PK, h0)
      +hv1 = PL.orf(M.pf.done(r), plv(n, g1, dep, pay, W), eb, F1.andr(Bool.and(BF, PK), Bool.or(M.pf.done(r), plv(n, g1, dep, pay, W)), hv))
      +hn1 = PL.orf(M.pf.done(r), PL.pldone(n, g1, pay, W), eb, hn)
      +o1 = PL.pout(r, dep, out)
      +e1 = Equal.cong(Bool, L, z => PL.pick_l(z, o1, PL.plout(n, g1, dep, pay, W, o1)), M.pf.done(r), False{}, eb)
      +ih = PLOUT(n, M.pf.done(PL.pr(g1, pay, W)), g1, dep, pay, W, o1, {==}, hd, hv1, hn1)
      +e2 = Equal.cong(L, L, z => Lk.rev_onto(M.gs(W, g1), z), o1, T.app(a, out), POUT(r, dep, out, hd, bf.pos(r, D, hbf), bf.room(r, D, hbf), bf.bytes(r, D, hbf)))
      +e3 = ro.app2(M.gs(W, g1), a, out)
      +est = F1.ST(16384n, True{}, g, [], 0, (0 + pay : U32), W, D, hpk)
      +e4 = Equal.cong(L, L, z => T.app(z, out), Lk.rev_onto(M.gs(W, g1), a), Lk.rev_onto(M.gs(W, g), []), Equal.sym(L, Lk.rev_onto(M.gs(W, g), []), Lk.rev_onto(M.gs(W, g1), a), est))
      +e5 = Equal.sym(L, Lk.rev_onto(M.gs(W, g), T.app([], out)), T.app(Lk.rev_onto(M.gs(W, g), []), out), ro.app2(M.gs(W, g), [], out))
      +X0 = PL.plout(1n+n, g, dep, pay, W, out)
      +X1 = PL.plout(n, g1, dep, pay, W, o1)
      +X2 = Lk.rev_onto(M.gs(W, g1), o1)
      +X3 = Lk.rev_onto(M.gs(W, g1), T.app(a, out))
      +X4 = T.app(Lk.rev_onto(M.gs(W, g1), a), out)
      +X5 = T.app(Lk.rev_onto(M.gs(W, g), []), out)
      +X6 = Lk.rev_onto(M.gs(W, g), out)
      Equal.trans(L, X0, X1, X6, e1, Equal.trans(L, X1, X2, X6, ih, Equal.trans(L, X2, X3, X6, e2, Equal.trans(L, X3, X4, X6, e3, Equal.trans(L, X4, X5, X6, e4, e5)))))
