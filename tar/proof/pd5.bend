# tar c's plain batches from the world (pd.bend), part 5: n batches. If
# the stream is shorter than n dl bytes (a batch that is not the last
# consumes dl, pd3's B.prog), its batches' facts hold (plok, plv), the
# last one is done within n (pldone) and they make fewer than n C + 1
# fill requests (plt), for C = 16384 + 1 the requests of one batch. C is
# kept abstract: unfolding plt's bound with the literal in it would
# expand it.
import Base
import ../../deflate/proof/array.bend as Arr
import ../../deflate/proof/packed.bend as Pk
import ../../deflate/proof/chunks2.bend as C2
import ../../deflate/tar.bend as T
import ../core.bend as Tar
import ./fm.bend as M
import ./fi.bend as I
import ./pl.bend as PL
import ./pl2.bend as PL2
import ./pc.bend as PC
import ./pd2.bend as A
import ./pd3.bend as B

def pall(+n: Nat, +g: M.GsD, +th: U32, +W: List<&2, Tar.Wf>, +C: Nat) -> Bool:
  Bool.and(PL.plok(n, g, PC.dep(th), PC.pay(th), W), Bool.and(PL2.plv(n, g, PC.dep(th), PC.pay(th), W), Bool.and(PL.pldone(n, g, PC.pay(th), W), Nat.is_lt(PL.plt(n, g, PC.pay(th), W), 1n+Nat.mul(n, C)))))

# the requests bound, the last batch: k + 1 <= C + B
def LT(+k: Nat, +P0: Nat, +C: Nat, +B: Nat, +eP: {P0 == 0n : Nat}, +hk: {Nat.is_lt(k, C) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(k, 1n+P0), 1n+Nat.add(C, B)) == True{} : Bool}:
  +ex = Equal.trans(Nat, Nat.add(k, 1n+P0), Nat.add(k, 1n), 1n+k, Equal.cong(Nat, Nat, z => Nat.add(k, 1n+z), P0, 0n, eP), Arr.C4.Nat.add_comm(k, 1n))
  +h1 = C2.le.trans(1n+k, C, Nat.add(C, B), A.ltS(k, C, hk), C2.le.addr(C, B))
  I.ltL(1n+k, Nat.add(k, 1n+P0), 1n+Nat.add(C, B), True{}, Equal.sym(Nat, Nat.add(k, 1n+P0), 1n+k, ex), h1)

# not the last: k + 1 + t <= C + B, for t <= B
def LF(+k: Nat, +P0: Nat, +t: Nat, +C: Nat, +B: Nat, +eP: {P0 == t : Nat}, +hk: {Nat.is_lt(k, C) == True{} : Bool}, +ht: {Nat.is_lt(t, 1n+B) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(k, 1n+P0), 1n+Nat.add(C, B)) == True{} : Bool}:
  +h1 = C2.add.le(1n+k, t, C, B, A.ltS(k, C, hk), ht)
  +ex = Equal.trans(Nat, Nat.add(1n+k, t), Nat.add(k, 1n+t), Nat.add(k, 1n+P0), Equal.sym(Nat, Nat.add(k, 1n+t), 1n+Nat.add(k, t), Arr.C4.Nat.add_succ(k, t)),
    Equal.cong(Nat, Nat, z => Nat.add(k, 1n+z), t, P0, Equal.sym(Nat, P0, t, eP)))
  I.ltL(Nat.add(1n+k, t), Nat.add(k, 1n+P0), 1n+Nat.add(C, B), True{}, ex, h1)

# from the bound on the first batch's terms to plt's
def LBD(+m: Nat, +g: M.GsD, +th: U32, +W: List<&2, Tar.Wf>, +C: Nat, +h: {Nat.is_lt(Nat.add(M.pf.k(PL.pr(g, PC.pay(th), W)), 1n+PL.pick_n(M.pf.done(PL.pr(g, PC.pay(th), W)), PL.plt(m, M.pf.g(PL.pr(g, PC.pay(th), W)), PC.pay(th), W))), 1n+Nat.add(C, Nat.mul(m, C))) == True{} : Bool})
    -> {Nat.is_lt(PL.plt(1n+m, g, PC.pay(th), W), 1n+Nat.mul(1n+m, C)) == True{} : Bool}:
  +r = PL.pr(g, PC.pay(th), W)
  +X = Nat.add(M.pf.k(r), 1n+PL.pick_n(M.pf.done(r), PL.plt(m, M.pf.g(r), PC.pay(th), W)))
  I.ltL(X, PL.plt(1n+m, g, PC.pay(th), W), 1n+Nat.mul(1n+m, C), True{}, {==}, I.ltR(X, 1n+Nat.add(C, Nat.mul(m, C)), 1n+Nat.mul(1n+m, C), True{}, {==}, h))

# pall at 1 + m from its four parts
def SA(+m: Nat, +g: M.GsD, +th: U32, +W: List<&2, Tar.Wf>, +C: Nat,
    +hk: {PL.plok(1n+m, g, PC.dep(th), PC.pay(th), W) == True{} : Bool}, +hv: {PL2.plv(1n+m, g, PC.dep(th), PC.pay(th), W) == True{} : Bool},
    +hn: {PL.pldone(1n+m, g, PC.pay(th), W) == True{} : Bool}, +hL: {Nat.is_lt(PL.plt(1n+m, g, PC.pay(th), W), 1n+Nat.mul(1n+m, C)) == True{} : Bool})
    -> {pall(1n+m, g, th, W, C) == True{} : Bool}:
  +Lb = Nat.is_lt(PL.plt(1n+m, g, PC.pay(th), W), 1n+Nat.mul(1n+m, C))
  +K = PL.plok(1n+m, g, PC.dep(th), PC.pay(th), W)
  +V = PL2.plv(1n+m, g, PC.dep(th), PC.pay(th), W)
  +N = PL.pldone(1n+m, g, PC.pay(th), W)
  I.andI(K, Bool.and(V, Bool.and(N, Lb)), hk, I.andI(V, Bool.and(N, Lb), hv, I.andI(N, Lb, hn, hL)))

# n batches, for a stream shorter than n dl
def PLI(n: Nat, b: Bool, +g: M.GsD, +th: U32, +W: List<&2, Tar.Wf>, +C: Nat, +hC: {1n+16384n == C : Nat},
    +dl: Nat, +hd1: {Nat.is_lt(Nat.add(dl, 10240n), 1n+U32.to_nat(PC.pay(th))) == True{} : Bool}, +hd2: {Nat.is_lt(Nat.add(Nat.mul(3n, dl), 1537n), 1n+Nat.mul(16384n, 512n)) == True{} : Bool},
    +eb: {M.pf.done(PL.pr(g, PC.pay(th), W)) == b : Bool}, +hg: {I.gok(W, g) == True{} : Bool}, +hbs: {T.bytes_ok(M.gs(W, g)) == True{} : Bool},
    +hm: {Nat.is_lt(Pk.lenn(M.gs(W, g)), Nat.mul(n, dl)) == True{} : Bool})
    -> {pall(n, g, th, W, C) == True{} : Bool}:
  match n, b:
    case 0n, b:
      Arr.C1.Bool.clash.ft({pall(0n, g, th, W, C) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(Pk.lenn(M.gs(W, g)), 0n), True{}, Equal.sym(Bool, Nat.is_lt(Pk.lenn(M.gs(W, g)), 0n), False{}, Arr.V.Lt.no0(Pk.lenn(M.gs(W, g)))), hm))
    case 1n+(+m), True{}:
      +r = PL.pr(g, PC.pay(th), W)
      +d = M.pf.done(r)
      +g1 = M.pf.g(r)
      +PK = M.pok(16384n, True{}, g, [], 0, (0 + PC.pay(th) : U32), W, U32.to_nat(PC.dep(th)))
      +BF = PL2.bfacts(r, U32.to_nat(PC.dep(th)))
      +ok = PL.plok(m, g1, PC.dep(th), PC.pay(th), W)
      +v = PL2.plv(m, g1, PC.dep(th), PC.pay(th), W)
      +dn = PL.pldone(m, g1, PC.pay(th), W)
      +t = PL.plt(m, g1, PC.pay(th), W)
      +hP = B.P.pok(th, W, g, hg)
      +hB = B.P.bf(th, W, g, hg, hbs)
      +hkC = I.ltR(M.pf.k(r), 1n+16384n, C, True{}, hC, B.P.k(th, W, g))
      +hk = Equal.trans(Bool, Bool.and(PK, Bool.or(d, ok)), Bool.and(PK, Bool.or(True{}, ok)), True{}, Equal.cong(Bool, Bool, z => Bool.and(PK, Bool.or(z, ok)), d, True{}, eb), I.andI(PK, Bool.or(True{}, ok), hP, {==}))
      +hv = Equal.trans(Bool, Bool.and(Bool.and(BF, PK), Bool.or(d, v)), Bool.and(Bool.and(BF, PK), Bool.or(True{}, v)), True{}, Equal.cong(Bool, Bool, z => Bool.and(Bool.and(BF, PK), Bool.or(z, v)), d, True{}, eb), I.andI(Bool.and(BF, PK), Bool.or(True{}, v), I.andI(BF, PK, hB, hP), {==}))
      +hn = Equal.trans(Bool, Bool.or(d, dn), Bool.or(True{}, dn), True{}, Equal.cong(Bool, Bool, z => Bool.or(z, dn), d, True{}, eb), {==})
      +P0 = PL.pick_n(d, t)
      +eP = Equal.cong(Bool, Nat, z => PL.pick_n(z, t), d, True{}, eb)
      SA(m, g, th, W, C, hk, hv, hn, LBD(m, g, th, W, C, LT(M.pf.k(r), P0, C, Nat.mul(m, C), eP, hkC)))
    case 1n+(+m), False{}:
      +r = PL.pr(g, PC.pay(th), W)
      +d = M.pf.done(r)
      +g1 = M.pf.g(r)
      +PK = M.pok(16384n, True{}, g, [], 0, (0 + PC.pay(th) : U32), W, U32.to_nat(PC.dep(th)))
      +BF = PL2.bfacts(r, U32.to_nat(PC.dep(th)))
      +ok = PL.plok(m, g1, PC.dep(th), PC.pay(th), W)
      +v = PL2.plv(m, g1, PC.dep(th), PC.pay(th), W)
      +dn = PL.pldone(m, g1, PC.pay(th), W)
      +t = PL.plt(m, g1, PC.pay(th), W)
      +Bm = Nat.mul(m, C)
      +hP = B.P.pok(th, W, g, hg)
      +hB = B.P.bf(th, W, g, hg, hbs)
      +hkC = I.ltR(M.pf.k(r), 1n+16384n, C, True{}, hC, B.P.k(th, W, g))
      +G = Pk.lenn(M.gs(W, g))
      +G1 = Pk.lenn(M.gs(W, g1))
      +Md = Nat.mul(m, dl)
      +pg = B.P.prog(th, W, g, hg, dl, hd1, hd2, eb)
      +hm1 = Equal.trans(Bool, Nat.is_lt(G1, Md), Nat.is_lt(Nat.add(dl, G1), Nat.add(dl, Md)), True{}, Equal.sym(Bool, Nat.is_lt(Nat.add(dl, G1), Nat.add(dl, Md)), Nat.is_lt(G1, Md), Arr.V.Lt.sh(dl, G1, Md)),
        C2.lelt(Nat.add(dl, G1), G, Nat.add(dl, Md), pg, hm))
      +ih = PLI(m, M.pf.done(PL.pr(g1, PC.pay(th), W)), g1, th, W, C, hC, dl, hd1, hd2, {==}, B.P.gok(th, W, g, hg), B.P.bg(th, W, g, hg, hbs), hm1)
      +R1 = Bool.and(v, Bool.and(dn, Nat.is_lt(t, 1n+Bm)))
      +R2 = Bool.and(dn, Nat.is_lt(t, 1n+Bm))
      +hok = I.andl(ok, R1, ih)
      +hvv = I.andl(v, R2, I.andr(ok, R1, ih))
      +hdn = I.andl(dn, Nat.is_lt(t, 1n+Bm), I.andr(v, R2, I.andr(ok, R1, ih)))
      +ht = I.andr(dn, Nat.is_lt(t, 1n+Bm), I.andr(v, R2, I.andr(ok, R1, ih)))
      +hk = Equal.trans(Bool, Bool.and(PK, Bool.or(d, ok)), Bool.and(PK, Bool.or(False{}, ok)), True{}, Equal.cong(Bool, Bool, z => Bool.and(PK, Bool.or(z, ok)), d, False{}, eb), I.andI(PK, Bool.or(False{}, ok), hP, hok))
      +hv = Equal.trans(Bool, Bool.and(Bool.and(BF, PK), Bool.or(d, v)), Bool.and(Bool.and(BF, PK), Bool.or(False{}, v)), True{}, Equal.cong(Bool, Bool, z => Bool.and(Bool.and(BF, PK), Bool.or(z, v)), d, False{}, eb), I.andI(Bool.and(BF, PK), Bool.or(False{}, v), I.andI(BF, PK, hB, hP), hvv))
      +hn = Equal.trans(Bool, Bool.or(d, dn), Bool.or(False{}, dn), True{}, Equal.cong(Bool, Bool, z => Bool.or(z, dn), d, False{}, eb), hdn)
      +P0 = PL.pick_n(d, t)
      +eP = Equal.cong(Bool, Nat, z => PL.pick_n(z, t), d, False{}, eb)
      SA(m, g, th, W, C, hk, hv, hn, LBD(m, g, th, W, C, LF(M.pf.k(r), P0, t, C, Bm, eP, hkC, ht)))

# its parts, for any n and C
def X.k(+n: Nat, +g: M.GsD, +th: U32, +W: List<&2, Tar.Wf>, +C: Nat, +h: {pall(n, g, th, W, C) == True{} : Bool}) -> {PL.plok(n, g, PC.dep(th), PC.pay(th), W) == True{} : Bool}:
  +R = Bool.and(PL2.plv(n, g, PC.dep(th), PC.pay(th), W), Bool.and(PL.pldone(n, g, PC.pay(th), W), Nat.is_lt(PL.plt(n, g, PC.pay(th), W), 1n+Nat.mul(n, C))))
  I.andl(PL.plok(n, g, PC.dep(th), PC.pay(th), W), R, h)

def X.v(+n: Nat, +g: M.GsD, +th: U32, +W: List<&2, Tar.Wf>, +C: Nat, +h: {pall(n, g, th, W, C) == True{} : Bool}) -> {PL2.plv(n, g, PC.dep(th), PC.pay(th), W) == True{} : Bool}:
  +R2 = Bool.and(PL.pldone(n, g, PC.pay(th), W), Nat.is_lt(PL.plt(n, g, PC.pay(th), W), 1n+Nat.mul(n, C)))
  +R = Bool.and(PL2.plv(n, g, PC.dep(th), PC.pay(th), W), R2)
  I.andl(PL2.plv(n, g, PC.dep(th), PC.pay(th), W), R2, I.andr(PL.plok(n, g, PC.dep(th), PC.pay(th), W), R, h))

def X.n(+n: Nat, +g: M.GsD, +th: U32, +W: List<&2, Tar.Wf>, +C: Nat, +h: {pall(n, g, th, W, C) == True{} : Bool}) -> {PL.pldone(n, g, PC.pay(th), W) == True{} : Bool}:
  +L = Nat.is_lt(PL.plt(n, g, PC.pay(th), W), 1n+Nat.mul(n, C))
  +R2 = Bool.and(PL.pldone(n, g, PC.pay(th), W), L)
  +R = Bool.and(PL2.plv(n, g, PC.dep(th), PC.pay(th), W), R2)
  I.andl(PL.pldone(n, g, PC.pay(th), W), L, I.andr(PL2.plv(n, g, PC.dep(th), PC.pay(th), W), R2, I.andr(PL.plok(n, g, PC.dep(th), PC.pay(th), W), R, h)))

def X.t(+n: Nat, +g: M.GsD, +th: U32, +W: List<&2, Tar.Wf>, +C: Nat, +h: {pall(n, g, th, W, C) == True{} : Bool}) -> {Nat.is_lt(PL.plt(n, g, PC.pay(th), W), 1n+Nat.mul(n, C)) == True{} : Bool}:
  +L = Nat.is_lt(PL.plt(n, g, PC.pay(th), W), 1n+Nat.mul(n, C))
  +R2 = Bool.and(PL.pldone(n, g, PC.pay(th), W), L)
  +R = Bool.and(PL2.plv(n, g, PC.dep(th), PC.pay(th), W), R2)
  I.andr(PL.pldone(n, g, PC.pay(th), W), L, I.andr(PL2.plv(n, g, PC.dep(th), PC.pay(th), W), R2, I.andr(PL.plok(n, g, PC.dep(th), PC.pay(th), W), R, h)))
