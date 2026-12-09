# The stored path on a chunk tree, part 3 (PROOF-PLAN.md, "DFP stored"):
# DFP's stored obligations (PB's hso, hsv, hwi, hss, hwf, hne) for a block
# with tokens ks from B to kend(B, ks) == to_nat(iend), the stored choice
# being aso = SB.aloopS(..) and fso = SB.fslS(..) over TA.TLd(d, t), the
# bytes of the chunk tree t. Glue: kend(B, ks) == B + to_nat(mcov ks),
# to_nat(iend - mcov ks) == B, the bytes of t from B onto pre(d, t, B), and
# wfc of the stored blocks for any final flag.
import Base
import ./spec.bend as S
import ./stream.bend as St
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ./sink.bend as Sk
import ./writer.bend as Wr
import ./decoder.bend as Dc
import ../../proof-kit/divmod.bend as DM
import ./chunks.bend as Ch
import ./header.bend as H
import ./reader.bend as Rd
import ./tables.bend as Tb
import ./level0.bend as L0
import ./l0loop.bend as L0l
import ./top0.bend as T0
import ./topa.bend as Ta
import ./sbany.bend as SB
import ./lzp.bend as Lp
import ./lzs.bend as Z
import ./enloop.bend as El
import ./dfsa.bend as TA
import ./dfsb.bend as TB
import ../deflate.bend as D
import ../../proof-kit/nat.bend as Nt

# Arithmetic
# ----------

# a <= b + a
def le.addl(+a: Nat, +b: Nat) -> {Nat.is_lt(Nat.add(b, a), a) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Nat.add(b, a), a), Nat.is_lt(Nat.add(a, b), a), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, a), Nat.add(b, a), Nat.add(a, b), Arr.C4.Nat.add_comm(b, a)), Arr.V.Ge.add(a, b))

# (c + b) - c == b
def suba(c: Nat, +b: Nat) -> {Nat.sub(Nat.add(c, b), c) == b : Nat}:
  match c:
    case 0n:
      Lk.sub0(b)
    case 1n+(+p):
      suba(p, b)

# x - c without wrap, x = B + c
def SUBB(+x: U32, +c: U32, +B: Nat, +hx: {U32.to_nat(x) == Nat.add(B, U32.to_nat(c)) : Nat}) -> {U32.to_nat((x - c : U32)) == B : Nat}:
  +C = U32.to_nat(c)
  +hl = Equal.trans(Bool, Nat.is_lt(U32.to_nat(x), C), Nat.is_lt(Nat.add(B, C), C), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, C), U32.to_nat(x), Nat.add(B, C), hx), le.addl(C, B))
  +hg = Equal.trans(Bool, Cmp.is_ge(Nat.cmp(U32.to_nat(x), C)), Bool.not(Nat.is_lt(U32.to_nat(x), C)), True{}, DM.ge_lt(U32.to_nat(x), C), Equal.cong(Bool, Bool, z => Bool.not(z), Nat.is_lt(U32.to_nat(x), C), False{}, hl))
  Equal.trans(Nat, U32.to_nat((x - c : U32)), Nat.sub(U32.to_nat(x), C), B, H.tn.sub(x, c, hg),
    Equal.trans(Nat, Nat.sub(U32.to_nat(x), C), Nat.sub(Nat.add(B, C), C), B, Equal.cong(Nat, Nat, z => Nat.sub(z, C), U32.to_nat(x), Nat.add(B, C), hx),
      Equal.trans(Nat, Nat.sub(Nat.add(B, C), C), Nat.sub(Nat.add(C, B), C), B, Equal.cong(Nat, Nat, z => Nat.sub(z, C), Nat.add(B, C), Nat.add(C, B), Arr.C4.Nat.add_comm(B, C)), suba(C, B))))

# the tokens cover mcov bytes: kend(B, ks) == B + mcov (no wrap below Bd(d))
def KC(ks: List<&2, Lp.TkM>, +B: Nat, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hX: {Nat.is_lt(Z.kend(B, ks), Lk.Bd(d)) == True{} : Bool}) -> {Nat.add(B, U32.to_nat(Z.mcov(ks))) == Z.kend(B, ks) : Nat}:
  match ks:
    case Nil{}:
      Arr.C4.Nat.add_zero(B)
    case Con{k, +r}:
      match k:
        case Lp.TML{+b}:
          +X = Z.kend(B, r)
          +m = U32.to_nat(Z.mcov(r))
          +hXr = Pk.lt.pred(X, Lk.Bd(d), hX)
          +ih = KC(r, B, d, h2, hXr)
          +hmX = Equal.trans(Bool, Nat.is_lt(X, m), Nat.is_lt(Nat.add(B, m), m), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, m), X, Nat.add(B, m), Equal.sym(Nat, Nat.add(B, m), X, ih)), le.addl(m, B))
          +hm = Arr.BP.le.lt.trans(m, X, Lk.Bd(d), hmX, hXr)
          +e1 = Ch.inc.ok(Z.mcov(r), Lk.Bd(d), Lk.Bd.lt(d, h2), hm)
          Equal.trans(Nat, Nat.add(B, U32.to_nat((Z.mcov(r) + 1 : U32))), Nat.add(B, 1n+m), 1n+X, Equal.cong(Nat, Nat, z => Nat.add(B, z), U32.to_nat((Z.mcov(r) + 1 : U32)), 1n+m, e1),
            Equal.trans(Nat, Nat.add(B, 1n+m), 1n+Nat.add(B, m), 1n+X, Arr.C4.Nat.add_succ(B, m), Equal.cong(Nat, Nat, z => 1n+z, Nat.add(B, m), X, ih)))
        case Lp.TMC{+l, +dd}:
          +X = Z.kend(B, r)
          +m = U32.to_nat(Z.mcov(r))
          +L = U32.to_nat(l)
          +hXr = Arr.BP.le.lt.trans(X, Nat.add(X, L), Lk.Bd(d), Arr.V.Ge.add(X, L), hX)
          +ih = KC(r, B, d, h2, hXr)
          +Y = Nat.add(m, L)
          +eA = Equal.trans(Nat, Nat.add(B, Y), Nat.add(Nat.add(B, m), L), Nat.add(X, L), Equal.sym(Nat, Nat.add(Nat.add(B, m), L), Nat.add(B, Y), Arr.C4.Nat.add_assoc(B, m, L)), Equal.cong(Nat, Nat, z => Nat.add(z, L), Nat.add(B, m), X, ih))
          +hYX = Equal.trans(Bool, Nat.is_lt(Nat.add(X, L), Y), Nat.is_lt(Nat.add(B, Y), Y), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Y), Nat.add(X, L), Nat.add(B, Y), Equal.sym(Nat, Nat.add(B, Y), Nat.add(X, L), eA)), le.addl(Y, B))
          +hY = Arr.BP.le.lt.trans(Y, Nat.add(X, L), Lk.Bd(d), hYX, hX)
          +e1 = Lp.add.ok(2n+d, h2, Z.mcov(r), l, m, L, {==}, {==}, hY)
          Equal.trans(Nat, Nat.add(B, U32.to_nat((Z.mcov(r) + l : U32))), Nat.add(B, Y), Nat.add(X, L), Equal.cong(Nat, Nat, z => Nat.add(B, z), U32.to_nat((Z.mcov(r) + l : U32)), Y, e1), eA)

# The bytes of the chunk tree from J
# ---------------------------------

def ONTO(n: Nat, +d: Nat, +t: Arr.D.BT, +J: Nat, +hb: {Nat.is_lt(Nat.add(J, n), Lk.Bd(d)) == True{} : Bool}) -> {St.onto(L0.sl(n, TA.TLd(d, t), J), Lp.pre(d, t, J)) == Lp.pre(d, t, Nat.add(J, n)) : List<&2, U32>}:
  match n:
    case 0n:
      Equal.cong(Nat, List<&2, U32>, x => Lp.pre(d, t, x), J, Nat.add(J, 0n), Equal.sym(Nat, Nat.add(J, 0n), J, Arr.C4.Nat.add_zero(J)))
    case 1n+(+p):
      +es = Arr.C4.Nat.add_succ(J, p)
      +hb1 = Equal.trans(Bool, Nat.is_lt(1n+Nat.add(J, p), Lk.Bd(d)), Nat.is_lt(Nat.add(J, 1n+p), Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(d)), 1n+Nat.add(J, p), Nat.add(J, 1n+p), Equal.sym(Nat, Nat.add(J, 1n+p), 1n+Nat.add(J, p), es)), hb)
      +hJ = Nt.lt.addr(1n+p, J, Lk.Bd(d), Equal.trans(Bool, Nat.is_lt(Nat.add(1n+p, J), Lk.Bd(d)), Nat.is_lt(Nat.add(J, 1n+p), Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(d)), Nat.add(1n+p, J), Nat.add(J, 1n+p), Arr.C4.Nat.add_comm(1n+p, J)), hb))
      +e1 = Equal.cong(U32, List<&2, U32>, x => Con{x, Lp.pre(d, t, J)}, Pk.Sp(TA.TLd(d, t), J), Pk.M.byte(d, t, J), TA.SpT(Lk.Bd(d), d, t, J, hJ))
      Equal.trans(List<&2, U32>, St.onto(L0.sl(p, TA.TLd(d, t), 1n+J), Con{Pk.Sp(TA.TLd(d, t), J), Lp.pre(d, t, J)}), St.onto(L0.sl(p, TA.TLd(d, t), 1n+J), Lp.pre(d, t, 1n+J)), Lp.pre(d, t, Nat.add(J, 1n+p)),
        Equal.cong(List<&2, U32>, List<&2, U32>, x => St.onto(L0.sl(p, TA.TLd(d, t), 1n+J), x), Con{Pk.Sp(TA.TLd(d, t), J), Lp.pre(d, t, J)}, Lp.pre(d, t, 1n+J), e1),
        Equal.trans(List<&2, U32>, St.onto(L0.sl(p, TA.TLd(d, t), 1n+J), Lp.pre(d, t, 1n+J)), Lp.pre(d, t, 1n+Nat.add(J, p)), Lp.pre(d, t, Nat.add(J, 1n+p)), ONTO(p, d, t, 1n+J, hb1),
          Equal.cong(Nat, List<&2, U32>, x => Lp.pre(d, t, x), 1n+Nat.add(J, p), Nat.add(J, 1n+p), Equal.sym(Nat, Nat.add(J, 1n+p), 1n+Nat.add(J, p), es))))

# Well formed stored blocks (top0's WF for any start and final flag)
# -----------------------------------------------------------------

def BQS(p: Nat, +K: Nat, +Qn: Nat, +hpq: {Nat.add(K, p) == Qn : Nat}, +k: U32, +S0: U32, +cov: U32, +count: U32, +fl: Bool, +rs: List<&2, U32>) -> {Dc.beq(Nat.is_eq(K, Qn), Dc.isnilF(SB.fslS(p, k, S0, cov, count, fl, rs))) == True{} : Bool}:
  match p:
    case 0n:
      +e = Equal.trans(Nat, K, Nat.add(K, 0n), Qn, Equal.sym(Nat, Nat.add(K, 0n), K, Arr.C4.Nat.add_zero(K)), hpq)
      Equal.trans(Bool, Dc.beq(Nat.is_eq(K, Qn), True{}), Dc.beq(Nat.is_eq(K, K), True{}), True{}, Equal.cong(Nat, Bool, z => Dc.beq(Nat.is_eq(K, z), True{}), Qn, K, Equal.sym(Nat, K, Qn, e)), Equal.cong(Bool, Bool, c => Dc.beq(c, True{}), Nat.is_eq(K, K), True{}, Pk.eq.refl(K)))
    case 1n+(+q):
      +f = Equal.trans(Bool, Nat.is_eq(K, Qn), Nat.is_eq(K, Nat.add(K, 1n+q)), False{}, Equal.cong(Nat, Bool, z => Nat.is_eq(K, z), Qn, Nat.add(K, 1n+q), Equal.sym(Nat, Nat.add(K, 1n+q), Qn, hpq)), T0.neq.k(K, q))
      Equal.cong(Bool, Bool, c => Dc.beq(c, False{}), Nat.is_eq(K, Qn), False{}, f)

def FINS(fl: Bool, +k: U32, +K: Nat, +hk1: {U32.to_nat((k + 1 : U32)) == 1n+K : Nat}, +count: U32, +Qn: Nat, +hc: {U32.to_nat(count) == 1n+Qn : Nat}, +r: List<&2, St.Fb>, +hbq: {Dc.beq(Nat.is_eq(K, Qn), Dc.isnilF(r)) == True{} : Bool}) -> {Dc.beq(L0l.bfin(k, count, fl), Bool.and(fl, Dc.isnilF(r))) == True{} : Bool}:
  match fl:
    case True{}:
      Equal.trans(Bool, Dc.beq(L0l.bfin(k, count, True{}), Dc.isnilF(r)), Dc.beq(Nat.is_eq(K, Qn), Dc.isnilF(r)), True{}, Equal.cong(Bool, Bool, c => Dc.beq(c, Dc.isnilF(r)), L0l.bfin(k, count, True{}), Nat.is_eq(K, Qn), T0.fin.eq(k, K, hk1, count, Qn, hc)), hbq)
    case False{}:
      {==}

def BLKS(+k: U32, +K: Nat, +hK: {U32.to_nat(k) == K : Nat}, +Qn: Nat, +Bb: Nat, +hB: {Nat.is_lt(Bb, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +hQB: {Nat.is_lt(Qn, Bb) == True{} : Bool}, +hKQ: {Nat.is_lt(Qn, K) == False{} : Bool}, +count: U32, +hc: {U32.to_nat(count) == 1n+Qn : Nat}, +S0: U32, +cov: U32, +fl: Bool, +rs: List<&2, U32>, +W: Nat, +eW: {U32.to_nat(65535) == W : Nat}, +h: List<&2, U32>, +Qh: Nat, +r: List<&2, St.Fb>, +hbq: {Dc.beq(Nat.is_eq(K, Qn), Dc.isnilF(r)) == True{} : Bool}, +hr: {El.wfc(r, St.onto(L0.sl(U32.to_nat(L0l.blen(k, cov)), rs, U32.to_nat(SB.bjS(S0, k))), h), Qh, fl) == True{} : Bool}) -> {El.wfc(Con{St.Fb{L0l.bfin(k, count, fl), St.BS{L0.sl(U32.to_nat(L0l.blen(k, cov)), rs, U32.to_nat(SB.bjS(S0, k)))}}, r}, h, Qh, fl) == True{} : Bool}:
  +bs = L0.sl(U32.to_nat(L0l.blen(k, cov)), rs, U32.to_nat(SB.bjS(S0, k)))
  +LEN = Nat.is_eq(S.val(S.bitsn(16n, U32.from_nat(St.lenb(bs)))), St.lenb(bs))
  +hok = T0.and.tt(Dc.bok(bs), LEN, T0.bok.sl(U32.to_nat(L0l.blen(k, cov)), rs, U32.to_nat(SB.bjS(S0, k))), T0.okL(L0l.blen(k, cov), rs, U32.to_nat(SB.bjS(S0, k)), T0.bl16(W, eW, k, cov)))
  +hkB = Equal.trans(Bool, Nat.is_lt(U32.to_nat(k), Bb), Nat.is_lt(K, Bb), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Bb), U32.to_nat(k), K, hK), Arr.BP.le.lt.trans(K, Qn, Bb, hKQ, hQB))
  +hk1 = Equal.trans(Nat, U32.to_nat((k + 1 : U32)), 1n+U32.to_nat(k), 1n+K, Ch.inc.ok(k, Bb, hB, hkB), Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(k), K, hK))
  +hbe = FINS(fl, k, K, hk1, count, Qn, hc, r, hbq)
  T0.and.tt(Bool.and(Bool.and(Dc.bok(bs), LEN), True{}), Bool.and(Dc.beq(L0l.bfin(k, count, fl), Bool.and(fl, Dc.isnilF(r))), El.wfc(r, St.onto(bs, h), Qh, fl)), T0.and.tt(Bool.and(Dc.bok(bs), LEN), True{}, hok, {==}),
    T0.and.tt(Dc.beq(L0l.bfin(k, count, fl), Bool.and(fl, Dc.isnilF(r))), El.wfc(r, St.onto(bs, h), Qh, fl), hbe, hr))

def WFS(p: Nat, +k: U32, +K: Nat, +hK: {U32.to_nat(k) == K : Nat}, +Qn: Nat, +hpq: {Nat.add(K, p) == Qn : Nat}, +Bb: Nat, +hB: {Nat.is_lt(Bb, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +hQB: {Nat.is_lt(Qn, Bb) == True{} : Bool}, +count: U32, +hc: {U32.to_nat(count) == 1n+Qn : Nat}, +S0: U32, +cov: U32, +fl: Bool, +rs: List<&2, U32>, +W: Nat, +eW: {U32.to_nat(65535) == W : Nat}, +h: List<&2, U32>, +Qh: Nat) -> {El.wfc(SB.fslS(1n+p, k, S0, cov, count, fl, rs), h, Qh, fl) == True{} : Bool}:
  match p:
    case 0n:
      +hKQ = Equal.trans(Bool, Nat.is_lt(Qn, K), Nat.is_lt(Nat.add(K, 0n), K), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, K), Qn, Nat.add(K, 0n), Equal.sym(Nat, Nat.add(K, 0n), Qn, hpq)), Arr.V.Ge.add(K, 0n))
      BLKS(k, K, hK, Qn, Bb, hB, hQB, hKQ, count, hc, S0, cov, fl, rs, W, eW, h, Qh, SB.fslS(0n, (k + 1 : U32), S0, cov, count, fl, rs), BQS(0n, K, Qn, hpq, (k + 1 : U32), S0, cov, count, fl, rs), {==})
    case 1n+(+q):
      +hKQ = Equal.trans(Bool, Nat.is_lt(Qn, K), Nat.is_lt(Nat.add(K, 1n+q), K), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, K), Qn, Nat.add(K, 1n+q), Equal.sym(Nat, Nat.add(K, 1n+q), Qn, hpq)), Arr.V.Ge.add(K, 1n+q))
      +hkB = Equal.trans(Bool, Nat.is_lt(U32.to_nat(k), Bb), Nat.is_lt(K, Bb), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Bb), U32.to_nat(k), K, hK), Arr.BP.le.lt.trans(K, Qn, Bb, hKQ, hQB))
      +hk1 = Equal.trans(Nat, U32.to_nat((k + 1 : U32)), 1n+U32.to_nat(k), 1n+K, Ch.inc.ok(k, Bb, hB, hkB), Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(k), K, hK))
      +hpq2 = Equal.trans(Nat, 1n+Nat.add(K, q), Nat.add(K, 1n+q), Qn, Equal.sym(Nat, Nat.add(K, 1n+q), 1n+Nat.add(K, q), Arr.C4.Nat.add_succ(K, q)), hpq)
      +bs = L0.sl(U32.to_nat(L0l.blen(k, cov)), rs, U32.to_nat(SB.bjS(S0, k)))
      BLKS(k, K, hK, Qn, Bb, hB, hQB, hKQ, count, hc, S0, cov, fl, rs, W, eW, h, Qh, SB.fslS(1n+q, (k + 1 : U32), S0, cov, count, fl, rs), BQS(1n+q, K, Qn, hpq, (k + 1 : U32), S0, cov, count, fl, rs),
        WFS(q, (k + 1 : U32), 1n+K, hk1, Qn, hpq2, Bb, hB, hQB, count, hc, S0, cov, fl, rs, W, eW, St.onto(bs, h), Qh))

# stored_out's blocks are well formed after any history, with any final flag
def WFG(+cov: U32, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hNd: {Nat.is_lt(U32.to_nat(cov), Lk.Bd(d)) == True{} : Bool}, +S0: U32, +fl: Bool, +rs: List<&2, U32>, +h: List<&2, U32>, +Qh: Nat) -> {El.wfc(SB.fslS(1n+U32.to_nat((cov / 65535 : U32)), 0, S0, cov, (cov / 65535 + 1 : U32), fl, rs), h, Qh, fl) == True{} : Bool}:
  +W = U32.to_nat(65535)
  +Q = U32.to_nat((cov / 65535 : U32))
  +hc = L0l.OUT.cnt1(W, {==}, L0l.c.pos65(), cov, d, h2, hNd)
  +hMQ = Lk.ge.trans(U32.to_nat(cov), Nat.mul(Q, W), Q, T0.QM(W, {==}, cov), L0l.mle(Q, W, L0l.c.pos65()))
  +hQB = Arr.BP.le.lt.trans(Q, U32.to_nat(cov), Lk.Bd(d), hMQ, hNd)
  WFS(Q, 0, 0n, {==}, Q, {==}, Lk.Bd(d), Lk.Bd.lt(d, h2), hQB, (cov / 65535 + 1 : U32), hc, S0, cov, fl, rs, W, {==}, h, Qh)
