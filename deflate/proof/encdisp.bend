# Encoder dispatch (PROOF-PLAN.md, "Encoder dispatch"): df_1 and the
# df_* chain under it write stream.bend's encb of well-formed blocks. The
# dynamic path ends in encblock.bend's DYN.ok / DYN.view; this file
# discharges their hypotheses from the hufflens, header, hclen and hfc
# layers' results and states the BD lists as the HLIT / HDIST lengths sent.
import Base
import ./spec.bend as S
import ./stream.bend as St
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ./sink.bend as Sk
import ./writer.bend as Wr
import ./hcnt.bend as K
import ./hufflens.bend as HF
import ./header.bend as H
import ./hclen.bend as HC
import ./hfc.bend as FC
import ./encblock.bend as E
import ./tables.bend as T
import ../deflate.bend as D

# Small facts
# -----------

def nrefl(+x: Nat) -> {Nat.is_eq(x, x) == True{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+(+p):
      nrefl(p)

# Bridges from huff_lens
# ----------------------

# a tree mirrors the values read off it
def mirr.atl(k: Nat, +dl: Nat, +t: Arr.D.BT, +j: Nat) -> {K.mirr(dl, t, HF.mt(HF.atl(k, dl, t, j)), j) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Arr.BP.and.mk(Nat.is_eq(U32.to_nat(Arr.AR.A.at(dl, t, j)), U32.to_nat(Arr.AR.A.at(dl, t, j))), K.mirr(dl, t, HF.mt(HF.atl(p, dl, t, 1n+j)), 1n+j), nrefl(U32.to_nat(Arr.AR.A.at(dl, t, j))), mirr.atl(p, dl, t, 1n+j))

# huff_lens' tree mirrors its lengths list
def HL.mirr(+F: Arr.D.BT, +n: U32, +limit: U32, +hn: {Nat.is_lt(U32.to_nat(n), 1n+Arr.AR.P2(9n)) == True{} : Bool}) -> {K.mirr(9n, HF.OUT(F, n, limit), HF.mt(HF.VALS(F, n, limit)), 0n) == True{} : Bool}:
  %HF.HL.vals(F, n, limit, hn) : {K.mirr(9n, HF.OUT(F, n, limit), HF.mt(_), 0n) == True{} : Bool}
  mirr.atl(U32.to_nat(n), 9n, HF.OUT(F, n, limit), 0n)

# every value below B
def allB(+B: Nat, +xs: List<&2, Nat>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+h, +t}:
      Bool.and(Nat.is_lt(h, B), allB(B, t))

def allB.le7(+xs: List<&2, Nat>, +h: {allB(8n, xs) == True{} : Bool}) -> {E.le7(xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Arr.BP.and.mk(Nat.is_lt(x, 8n), E.le7(t), Arr.BP.and.l(Nat.is_lt(x, 8n), allB(8n, t), h), allB.le7(t, Arr.BP.and.r(Nat.is_lt(x, 8n), allB(8n, t), h)))

def AB1(live: Bool, +l: U32, +limit: U32, +hg: {D.hk_good(live, l, limit) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(l), 1n+U32.to_nat(limit)) == True{} : Bool}:
  match live:
    case True{}:
      K.le.lt(U32.to_nat(l), U32.to_nat(limit), HF.u.le(l, limit, Arr.BP.and.r(U32.is_ne(l, 0), U32.is_le(l, limit), hg)))
    case False{}:
      +e = Pk.eq.true(U32.to_nat(l), 0n, HF.u.eq(l, 0, hg))
      Equal.trans(Bool, Nat.is_lt(U32.to_nat(l), 1n+U32.to_nat(limit)), Nat.is_lt(0n, 1n+U32.to_nat(limit)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+U32.to_nat(limit)), U32.to_nat(l), 0n, e), {==})

# a passing check: every length <= limit
def VAB(k: Nat, +F: Arr.D.BT, +L: Arr.D.BT, +i: U32, +kr: U32, +limit: U32, +h: {HF.ok_of(HF.chk(HF.rl(k, F, i), HF.rl(k, L, i), HF.HK{kr, True{}}, limit)) == True{} : Bool}) -> {allB(1n+U32.to_nat(limit), HF.mt(HF.rl(k, L, i))) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +f = HF.gT(F, i)
      +l = HF.gT(L, i)
      +hg = HF.ext.g(f, l, kr, limit, HF.HB(p, F, L, i, kr, limit, h))
      Arr.BP.and.mk(Nat.is_lt(U32.to_nat(l), 1n+U32.to_nat(limit)), allB(1n+U32.to_nat(limit), HF.mt(HF.rl(p, L, (i + 1 : U32)))), AB1(U32.is_ne(f, 0), l, limit, hg), VAB(p, F, L, (i + 1 : U32), HF.kr_of(HF.kstep(f, l, kr, True{}, limit)), limit, HF.NX(p, F, L, i, kr, limit, h)))

def fab1(live: Bool, +limit: U32) -> {Nat.is_lt(U32.to_nat(D.pick(live, limit, 0)), 1n+U32.to_nat(limit)) == True{} : Bool}:
  match live:
    case True{}:
      Lk.lt.self(U32.to_nat(limit))
    case False{}:
      {==}

def FAB(k: Nat, +F: Arr.D.BT, +L: Arr.D.BT, +i: U32, +limit: U32) -> {allB(1n+U32.to_nat(limit), HF.mt(HF.sel(HF.rl(k, F, i), HF.rl(k, L, i), False{}, limit))) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +live = U32.is_ne(HF.gT(F, i), 0)
      Arr.BP.and.mk(Nat.is_lt(U32.to_nat(D.pick(live, limit, 0)), 1n+U32.to_nat(limit)), allB(1n+U32.to_nat(limit), HF.mt(HF.sel(HF.rl(p, F, (i + 1 : U32)), HF.rl(p, L, (i + 1 : U32)), False{}, limit))), fab1(live, limit), FAB(p, F, L, (i + 1 : U32), limit))

def VALB(ok0: Bool, +F: Arr.D.BT, +n: U32, +limit: U32, +e0: {HF.ok_of(HF.ST(F, n, limit)) == ok0 : Bool}) -> {allB(1n+U32.to_nat(limit), HF.mt(HF.sel(HF.rl(U32.to_nat(n), F, 0), HF.rl(U32.to_nat(n), HF.LB(F, n, limit), 0), ok0, limit))) == True{} : Bool}:
  match ok0:
    case True{}:
      +k = U32.to_nat(n)
      +L = HF.LB(F, n, limit)
      Equal.trans(Bool, allB(1n+U32.to_nat(limit), HF.mt(HF.sel(HF.rl(k, F, 0), HF.rl(k, L, 0), True{}, limit))), allB(1n+U32.to_nat(limit), HF.mt(HF.rl(k, L, 0))), True{}, Equal.cong(List<&2, U32>, Bool, z => allB(1n+U32.to_nat(limit), HF.mt(z)), HF.sel(HF.rl(k, F, 0), HF.rl(k, L, 0), True{}, limit), HF.rl(k, L, 0), HF.SEL1(k, F, L, 0, limit)), VAB(k, F, L, 0, 0, limit, e0))
    case False{}:
      FAB(U32.to_nat(n), F, HF.LB(F, n, limit), 0, limit)

# every length huff_lens keeps is at most its limit
def HL.le(+F: Arr.D.BT, +n: U32, +limit: U32) -> {allB(1n+U32.to_nat(limit), HF.mt(HF.VALS(F, n, limit))) == True{} : Bool}:
  VALB(HF.ok_of(HF.ST(F, n, limit)), F, n, limit, HF.rflB(HF.ok_of(HF.ST(F, n, limit))))

# the code-length code's lengths are at most 7
def HL.le7(+F: Arr.D.BT) -> {E.le7(HF.mt(HF.VALS(F, 19, 7))) == True{} : Bool}:
  allB.le7(HF.mt(HF.VALS(F, 19, 7)), HL.le(F, 19, 7))

# x <= y < z: x < z
def lt.ll(+x: Nat, +y: Nat, +z: Nat, +h1: {Nat.is_lt(x, 1n+y) == True{} : Bool}, +h2: {Nat.is_lt(y, z) == True{} : Bool}) -> {Nat.is_lt(x, z) == True{} : Bool}:
  match x y z:
    case 0n y 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, 0n) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(y, 0n), True{}, Equal.sym(Bool, Nat.is_lt(y, 0n), False{}, Arr.V.Lt.no0(y)), h2))
    case 0n y 1n+(+c):
      {==}
    case 1n+(+a) 0n z:
      Arr.C1.Bool.clash.ft({Nat.is_lt(1n+a, z) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(a, 0n), True{}, Equal.sym(Bool, Nat.is_lt(a, 0n), False{}, Arr.V.Lt.no0(a)), h1))
    case 1n+(+a) 1n+(+b) 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(1n+a, 0n) == True{} : Bool}, h2)
    case 1n+(+a) 1n+(+b) 1n+(+c):
      lt.ll(a, b, c, h1, h2)

# a list of at most 512 lengths is below 2^cd for cd > 9 (keep cd a
# variable: a closed P2(cd) under tbok's unfolding overflows the checker)
def l17(+x: Nat, +cd: Nat, +hcd: {Nat.is_lt(9n, cd) == True{} : Bool}, +h: {Nat.is_lt(x, 1n+Arr.AR.P2(9n)) == True{} : Bool}) -> {Nat.is_lt(x, Arr.AR.P2(cd)) == True{} : Bool}:
  lt.ll(x, Arr.AR.P2(9n), Arr.AR.P2(cd), h, H.p2k(9n, cd, hcd))


def vl9(+F: Arr.D.BT, +n: U32, +limit: U32, +hn9: {Nat.is_lt(U32.to_nat(n), 1n+Arr.AR.P2(9n)) == True{} : Bool}) -> {Nat.is_lt(S.lenl(HF.mt(HF.VALS(F, n, limit))), 1n+Arr.AR.P2(9n)) == True{} : Bool}:
  +l = HF.mt(HF.VALS(F, n, limit))
  Equal.trans(Bool, Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)), Nat.is_lt(U32.to_nat(n), 1n+Arr.AR.P2(9n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Arr.AR.P2(9n)), S.lenl(l), U32.to_nat(n), HF.HL.len(F, n, limit)), hn9)

def vvalid(+F: Arr.D.BT, +n: U32, +limit: U32, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hlim: {Nat.is_le(U32.to_nat(limit), 15n) == True{} : Bool}, +hl1: {Nat.is_eq(U32.to_nat(limit), 0n) == False{} : Bool}, +b: Nat, +hnb: {Nat.is_lt(S.p2(b), U32.to_nat(n)) == False{} : Bool}, +hb: {Nat.is_lt(U32.to_nat(limit), b) == False{} : Bool}) -> {S.hvalid(HF.mt(HF.VALS(F, n, limit)), P) == True{} : Bool}:
  HF.HL.valid(F, n, limit, P, hP, hlim, hl1, b, hnb, hb)

def tb.rest(+F: Arr.D.BT, +n: U32, +limit: U32, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hlim: {Nat.is_le(U32.to_nat(limit), 15n) == True{} : Bool}, +hl1: {Nat.is_eq(U32.to_nat(limit), 0n) == False{} : Bool}, +b: Nat, +hnb: {Nat.is_lt(S.p2(b), U32.to_nat(n)) == False{} : Bool}, +hb: {Nat.is_lt(U32.to_nat(limit), b) == False{} : Bool}, +hn9: {Nat.is_lt(U32.to_nat(n), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +cd: Nat, +hcd: {Nat.is_lt(9n, cd) == True{} : Bool}) -> {Bool.and(S.hvalid(HF.mt(HF.VALS(F, n, limit)), P), Bool.and(Nat.is_lt(S.lenl(HF.mt(HF.VALS(F, n, limit))), Arr.AR.P2(cd)), Nat.is_lt(S.lenl(HF.mt(HF.VALS(F, n, limit))), 1n+Arr.AR.P2(9n)))) == True{} : Bool}:
  +l = HF.mt(HF.VALS(F, n, limit))
  +h9 = vl9(F, n, limit, hn9)
  Arr.BP.and.mk(S.hvalid(l, P), Bool.and(Nat.is_lt(S.lenl(l), Arr.AR.P2(cd)), Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n))), vvalid(F, n, limit, P, hP, hlim, hl1, b, hnb, hb),
    Arr.BP.and.mk(Nat.is_lt(S.lenl(l), Arr.AR.P2(cd)), Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)), l17(S.lenl(l), cd, hcd, h9), h9))

# huff_lens' output is a table encblock can code with (any cd > 9)
def TBH(+F: Arr.D.BT, +n: U32, +limit: U32, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hlim: {Nat.is_le(U32.to_nat(limit), 15n) == True{} : Bool}, +hl1: {Nat.is_eq(U32.to_nat(limit), 0n) == False{} : Bool}, +b: Nat, +hnb: {Nat.is_lt(S.p2(b), U32.to_nat(n)) == False{} : Bool}, +hb: {Nat.is_lt(U32.to_nat(limit), b) == False{} : Bool}, +hn9: {Nat.is_lt(U32.to_nat(n), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +cd: Nat, +hcd: {Nat.is_lt(9n, cd) == True{} : Bool}) -> {E.tbok(HF.OUT(F, n, limit), HF.mt(HF.VALS(F, n, limit)), P, cd) == True{} : Bool}:
  Arr.BP.and.mk(Arr.AR.perf(9n, HF.OUT(F, n, limit)), Bool.and(K.mirr(9n, HF.OUT(F, n, limit), HF.mt(HF.VALS(F, n, limit)), 0n), Bool.and(S.hvalid(HF.mt(HF.VALS(F, n, limit)), P), Bool.and(Nat.is_lt(S.lenl(HF.mt(HF.VALS(F, n, limit))), Arr.AR.P2(cd)), Nat.is_lt(S.lenl(HF.mt(HF.VALS(F, n, limit))), 1n+Arr.AR.P2(9n))))), HF.HL.perf(F, n, limit),
    Arr.BP.and.mk(K.mirr(9n, HF.OUT(F, n, limit), HF.mt(HF.VALS(F, n, limit)), 0n), Bool.and(S.hvalid(HF.mt(HF.VALS(F, n, limit)), P), Bool.and(Nat.is_lt(S.lenl(HF.mt(HF.VALS(F, n, limit))), Arr.AR.P2(cd)), Nat.is_lt(S.lenl(HF.mt(HF.VALS(F, n, limit))), 1n+Arr.AR.P2(9n)))), HL.mirr(F, n, limit, hn9), tb.rest(F, n, limit, P, hP, hlim, hl1, b, hnb, hb, hn9, cd, hcd)))

# the three instances df_start and df_5 build
def TB.lit(+F: Arr.D.BT, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +cd: Nat, +hcd: {Nat.is_lt(9n, cd) == True{} : Bool}) -> {E.tbok(HF.OUT(F, 286, 15), HF.mt(HF.VALS(F, 286, 15)), P, cd) == True{} : Bool}:
  TBH(F, 286, 15, P, hP, {==}, {==}, 9n, {==}, {==}, {==}, cd, hcd)

def TB.dst(+F: Arr.D.BT, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +cd: Nat, +hcd: {Nat.is_lt(9n, cd) == True{} : Bool}) -> {E.tbok(HF.OUT(F, 30, 15), HF.mt(HF.VALS(F, 30, 15)), P, cd) == True{} : Bool}:
  TBH(F, 30, 15, P, hP, {==}, {==}, 5n, {==}, {==}, {==}, cd, hcd)

def TB.cl(+F: Arr.D.BT, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +cd: Nat, +hcd: {Nat.is_lt(9n, cd) == True{} : Bool}) -> {E.tbok(HF.OUT(F, 19, 7), HF.mt(HF.VALS(F, 19, 7)), P, cd) == True{} : Bool}:
  TBH(F, 19, 7, P, hP, {==}, {==}, 5n, {==}, {==}, {==}, cd, hcd)

# Live symbols
# ------------

# entry j of rl(k, F, i) is F's entry i + j
def rl.at(k: Nat, +F: Arr.D.BT, +i: U32, +j: Nat, +s: U32, +hs: {U32.to_nat(s) == Nat.add(U32.to_nat(i), j) : Nat}, +hj: {Nat.is_lt(j, k) == True{} : Bool}) -> {HF.nthU(HF.rl(k, F, i), j) == HF.gT(F, s) : U32}:
  match k j:
    case 0n j:
      Arr.C1.Bool.clash.ft({HF.nthU(HF.rl(0n, F, i), j) == HF.gT(F, s) : U32}, Equal.trans(Bool, False{}, Nat.is_lt(j, 0n), True{}, Equal.sym(Bool, Nat.is_lt(j, 0n), False{}, Arr.V.Lt.no0(j)), hj))
    case 1n+(+p) 0n:
      +e = Wr.uinj(i, s, Equal.sym(Nat, U32.to_nat(s), U32.to_nat(i), Equal.trans(Nat, U32.to_nat(s), Nat.add(U32.to_nat(i), 0n), U32.to_nat(i), hs, Arr.C4.Nat.add_zero(U32.to_nat(i)))))
      Equal.cong(U32, U32, z => HF.gT(F, z), i, s, e)
    case 1n+(+p) 1n+(+q):
      +X = U32.to_nat(i)
      +hs1 = Equal.trans(Nat, U32.to_nat(s), Nat.add(X, 1n+q), 1n+Nat.add(X, q), hs, Arr.C4.Nat.add_succ(X, q))
      +h1 = Equal.trans(Bool, Nat.is_lt(1n+X, 1n+U32.to_nat(s)), Nat.is_lt(1n+X, 2n+Nat.add(X, q)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(1n+X, 1n+z), U32.to_nat(s), 1n+Nat.add(X, q), hs1), H.le.addr(X, q))
      +hb = lt.ll(1n+X, U32.to_nat(s), Arr.C4.Nat.up(32n, 1n), h1, T.xb(s))
      +ei = H.tn.inc(i, X, {==}, hb)
      +hs2 = Equal.trans(Nat, U32.to_nat(s), 1n+Nat.add(X, q), Nat.add(U32.to_nat((i + 1 : U32)), q), hs1, Equal.cong(Nat, Nat, z => Nat.add(z, q), 1n+X, U32.to_nat((i + 1 : U32)), Equal.sym(Nat, U32.to_nat((i + 1 : U32)), 1n+X, ei)))
      rl.at(p, F, (i + 1 : U32), q, s, hs2, hj)

# a symbol with a nonzero count (as Array.get reads it) is live in
# huff_lens' lengths
def HL.live(+F: Arr.D.BT, +n: U32, +limit: U32, +hl1: {Nat.is_eq(U32.to_nat(limit), 0n) == False{} : Bool}, +s: U32, +hs: {Nat.is_lt(U32.to_nat(s), U32.to_nat(n)) == True{} : Bool}, +hc: {U32.is_ne(HF.gT(F, s), 0) == True{} : Bool}) -> {E.live(HF.mt(HF.VALS(F, n, limit)), s) == True{} : Bool}:
  +l = HF.mt(HF.VALS(F, n, limit))
  +k = U32.to_nat(n)
  +S0 = U32.to_nat(s)
  +h1 = Equal.trans(Bool, Nat.is_lt(S0, S.lenl(l)), Nat.is_lt(S0, k), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(S0, z), S.lenl(l), k, HF.HL.len(F, n, limit)), hs)
  +er = rl.at(k, F, 0, S0, s, Equal.sym(Nat, Nat.add(0n, S0), S0, {==}), hs)
  +hne = Equal.trans(Bool, U32.is_ne(HF.nthU(HF.rl(k, F, 0), S0), 0), U32.is_ne(HF.gT(F, s), 0), True{}, Equal.cong(U32, Bool, z => U32.is_ne(z, 0), HF.nthU(HF.rl(k, F, 0), S0), HF.gT(F, s), er), hc)
  +h0 = HF.cov.at(HF.rl(k, F, 0), l, S0, HF.HL.covers(F, n, limit, hl1), hne)
  +h2 = Equal.cong(Bool, Bool, b => Bool.not(b), Nat.is_eq(S.nth(l, S0), 0n), False{}, h0)
  Arr.BP.and.mk(Nat.is_lt(S0, S.lenl(l)), Bool.not(Nat.is_eq(S.nth(l, S0), 0n)), h1, h2)

# Run-length tokens
# -----------------

def pickF(c: Bool, +x: U32, +y: U32, +h: {c == False{} : Bool}) -> {D.pick(c, x, y) == y : U32}:
  match c:
    case True{}:
      Arr.C1.Bool.clash.ft({D.pick(True{}, x, y) == y : U32}, Equal.sym(Bool, True{}, False{}, h))
    case False{}:
      {==}

def une(+s: U32, +K: U32, +h: {Nat.is_lt(U32.to_nat(s), U32.to_nat(K)) == True{} : Bool}) -> {U32.is_eq(s, K) == False{} : Bool}:
  Equal.trans(Bool, U32.is_eq(s, K), Nat.is_eq(U32.to_nat(s), U32.to_nat(K)), False{}, Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), U32.cmp(s, K), Nat.cmp(U32.to_nat(s), U32.to_nat(K)), HF.ucmp(s, K)), Lk.lt.ne(U32.to_nat(s), U32.to_nat(K), h))

# what rtok asks of a token besides liveness, and its symbol below 19
def r4(+s: U32, +e: U32, +eb: U32) -> Bool:
  Bool.and(U32.is_eq(eb, E.rbU(s)), Bool.and(U32.is_lt(e, U32.shln(1, U32.to_nat(eb))), Bool.and(U32.is_lt(eb, 8), Nat.is_lt(U32.to_nat(s), 19n))))

def r4.lit(+s: U32, +h: {Nat.is_lt(U32.to_nat(s), 16n) == True{} : Bool}) -> {r4(s, 0, 0) == True{} : Bool}:
  +S0 = U32.to_nat(s)
  +h17 = lt.ll(S0, 15n, 17n, h, {==})
  +h18 = lt.ll(S0, 16n, 18n, h17, {==})
  +h19 = lt.ll(S0, 17n, 19n, h18, {==})
  +rz = Equal.trans(U32, E.rbU(s), D.pick(U32.is_eq(s, 17), 3, D.pick(U32.is_eq(s, 18), 7, 0)), 0, pickF(U32.is_eq(s, 16), 2, D.pick(U32.is_eq(s, 17), 3, D.pick(U32.is_eq(s, 18), 7, 0)), une(s, 16, h)),
    Equal.trans(U32, D.pick(U32.is_eq(s, 17), 3, D.pick(U32.is_eq(s, 18), 7, 0)), D.pick(U32.is_eq(s, 18), 7, 0), 0, pickF(U32.is_eq(s, 17), 3, D.pick(U32.is_eq(s, 18), 7, 0), une(s, 17, h17)), pickF(U32.is_eq(s, 18), 7, 0, une(s, 18, h18))))
  +r0 = Equal.trans(Bool, U32.is_eq(0, E.rbU(s)), U32.is_eq(0, 0), True{}, Equal.cong(U32, Bool, z => U32.is_eq(0, z), E.rbU(s), 0, rz), {==})
  Arr.BP.and.mk(U32.is_eq(0, E.rbU(s)), Bool.and(U32.is_lt(0, U32.shln(1, U32.to_nat(0))), Bool.and(U32.is_lt(0, 8), Nat.is_lt(S0, 19n))), r0, Arr.BP.and.mk(U32.is_lt(0, U32.shln(1, U32.to_nat(0))), Bool.and(U32.is_lt(0, 8), Nat.is_lt(S0, 19n)), {==}, Arr.BP.and.mk(U32.is_lt(0, 8), Nat.is_lt(S0, 19n), {==}, h19)))

def WR(c1: Bool, c2: Bool, c3: Bool, +s: U32, +e: U32, +eb: U32, +e1: {U32.is_lt(s, 16) == c1 : Bool}, +e2: {U32.is_eq(s, 16) == c2 : Bool}, +e3: {U32.is_eq(s, 17) == c3 : Bool}, +h: {Bool.pick(Bool, c1, Bool.and(U32.is_eq(e, 0), U32.is_eq(eb, 0)), Bool.pick(Bool, c2, Bool.and(U32.is_eq(eb, 2), U32.is_lt(e, 4)), Bool.pick(Bool, c3, Bool.and(U32.is_eq(eb, 3), U32.is_lt(e, 8)), Bool.and(U32.is_eq(s, 18), Bool.and(U32.is_eq(eb, 7), U32.is_lt(e, 128)))))) == True{} : Bool}) -> {r4(s, e, eb) == True{} : Bool}:
  match c1 c2 c3:
    case True{} c2 c3:
      %Equal.sym(U32, e, 0, H.ueq(e, 0, Arr.BP.and.l(U32.is_eq(e, 0), U32.is_eq(eb, 0), h))) : {r4(s, _, eb) == True{} : Bool}
      %Equal.sym(U32, eb, 0, H.ueq(eb, 0, Arr.BP.and.r(U32.is_eq(e, 0), U32.is_eq(eb, 0), h))) : {r4(s, 0, _) == True{} : Bool}
      r4.lit(s, H.lt.t(s, 16, e1))
    case False{} True{} c3:
      +he = Arr.BP.and.r(U32.is_eq(eb, 2), U32.is_lt(e, 4), h)
      %Equal.sym(U32, s, 16, H.ueq(s, 16, e2)) : {r4(_, e, eb) == True{} : Bool}
      %Equal.sym(U32, eb, 2, H.ueq(eb, 2, Arr.BP.and.l(U32.is_eq(eb, 2), U32.is_lt(e, 4), h))) : {r4(16, e, _) == True{} : Bool}
      Arr.BP.and.mk(True{}, Bool.and(U32.is_lt(e, 4), True{}), {==}, Arr.BP.and.mk(U32.is_lt(e, 4), True{}, he, {==}))
    case False{} False{} True{}:
      +he = Arr.BP.and.r(U32.is_eq(eb, 3), U32.is_lt(e, 8), h)
      %Equal.sym(U32, s, 17, H.ueq(s, 17, e3)) : {r4(_, e, eb) == True{} : Bool}
      %Equal.sym(U32, eb, 3, H.ueq(eb, 3, Arr.BP.and.l(U32.is_eq(eb, 3), U32.is_lt(e, 8), h))) : {r4(17, e, _) == True{} : Bool}
      Arr.BP.and.mk(True{}, Bool.and(U32.is_lt(e, 8), True{}), {==}, Arr.BP.and.mk(U32.is_lt(e, 8), True{}, he, {==}))
    case False{} False{} False{}:
      +h2 = Arr.BP.and.r(U32.is_eq(s, 18), Bool.and(U32.is_eq(eb, 7), U32.is_lt(e, 128)), h)
      +he = Arr.BP.and.r(U32.is_eq(eb, 7), U32.is_lt(e, 128), h2)
      %Equal.sym(U32, s, 18, H.ueq(s, 18, Arr.BP.and.l(U32.is_eq(s, 18), Bool.and(U32.is_eq(eb, 7), U32.is_lt(e, 128)), h))) : {r4(_, e, eb) == True{} : Bool}
      %Equal.sym(U32, eb, 7, H.ueq(eb, 7, Arr.BP.and.l(U32.is_eq(eb, 7), U32.is_lt(e, 128), h2))) : {r4(18, e, _) == True{} : Bool}
      Arr.BP.and.mk(True{}, Bool.and(U32.is_lt(e, 128), True{}), {==}, Arr.BP.and.mk(U32.is_lt(e, 128), True{}, he, {==}))

def wf.r4(+s: U32, +e: U32, +eb: U32, +ds: U32, +dx: U32, +db: U32, h: {H.wf1(D.Tok{s, e, eb, ds, dx, db}) == True{} : Bool}) -> {r4(s, e, eb) == True{} : Bool}:
  WR(U32.is_lt(s, 16), U32.is_eq(s, 16), U32.is_eq(s, 17), s, e, eb, {==}, {==}, {==}, h)

def tlt.perf(+F: Arr.D.BT, +hF: {Arr.AR.perf(5n, F) == True{} : Bool}, few: Bool) -> {Arr.AR.perf(5n, FC.TLT(F, few)) == True{} : Bool}:
  match few:
    case True{}:
      +F0 = FC.bmpT(F, 0)
      +hF0 = Arr.AR.perf.put(5n, F, 0n, (Arr.AR.A.at(5n, F, 0n) + 1 : U32), hF)
      Arr.AR.perf.put(5n, F0, 1n, (Arr.AR.A.at(5n, F0, 1n) + 1 : U32), hF0)
    case False{}:
      hF

# one token: a well-formed run-length token with a counted symbol is an
# rtok of the code-length code huff_lens builds from the counts G
def rtok.mk(+G: Arr.D.BT, +hG: {Arr.AR.perf(5n, G) == True{} : Bool}, +s: U32, +e: U32, +eb: U32, +ds: U32, +dx: U32, +db: U32, +hw: {H.wf1(D.Tok{s, e, eb, ds, dx, db}) == True{} : Bool}, +hc: {U32.is_ne(Arr.AR.A.at(5n, G, U32.to_nat(s)), 0) == True{} : Bool}) -> {E.rtok(HF.mt(HF.VALS(G, 19, 7)), D.Tok{s, e, eb, ds, dx, db}) == True{} : Bool}:
  +cl = HF.mt(HF.VALS(G, 19, 7))
  +h4 = wf.r4(s, e, eb, ds, dx, db, hw)
  +q1 = Arr.BP.and.r(U32.is_eq(eb, E.rbU(s)), Bool.and(U32.is_lt(e, U32.shln(1, U32.to_nat(eb))), Bool.and(U32.is_lt(eb, 8), Nat.is_lt(U32.to_nat(s), 19n))), h4)
  +q2 = Arr.BP.and.r(U32.is_lt(e, U32.shln(1, U32.to_nat(eb))), Bool.and(U32.is_lt(eb, 8), Nat.is_lt(U32.to_nat(s), 19n)), q1)
  +h19 = Arr.BP.and.r(U32.is_lt(eb, 8), Nat.is_lt(U32.to_nat(s), 19n), q2)
  +h32 = lt.ll(U32.to_nat(s), 18n, Arr.AR.P2(5n), h19, {==})
  +eg = HF.gT.perf(5n, G, hG, {==}, s, h32)
  +hc2 = Equal.trans(Bool, U32.is_ne(HF.gT(G, s), 0), U32.is_ne(Arr.AR.A.at(5n, G, U32.to_nat(s)), 0), True{}, Equal.cong(U32, Bool, z => U32.is_ne(z, 0), HF.gT(G, s), Arr.AR.A.at(5n, G, U32.to_nat(s)), eg), hc)
  +hl = HL.live(G, 19, 7, {==}, s, h19, hc2)
  Arr.BP.and.mk(U32.is_eq(eb, E.rbU(s)), Bool.and(U32.is_lt(e, U32.shln(1, U32.to_nat(eb))), Bool.and(U32.is_lt(eb, 8), E.live(cl, s))), Arr.BP.and.l(U32.is_eq(eb, E.rbU(s)), Bool.and(U32.is_lt(e, U32.shln(1, U32.to_nat(eb))), Bool.and(U32.is_lt(eb, 8), Nat.is_lt(U32.to_nat(s), 19n))), h4),
    Arr.BP.and.mk(U32.is_lt(e, U32.shln(1, U32.to_nat(eb))), Bool.and(U32.is_lt(eb, 8), E.live(cl, s)), Arr.BP.and.l(U32.is_lt(e, U32.shln(1, U32.to_nat(eb))), Bool.and(U32.is_lt(eb, 8), Nat.is_lt(U32.to_nat(s), 19n)), q1),
      Arr.BP.and.mk(U32.is_lt(eb, 8), E.live(cl, s), Arr.BP.and.l(U32.is_lt(eb, 8), Nat.is_lt(U32.to_nat(s), 19n), q2), hl)))

# the reversal of a token list: every token an rtok
def RTS(+G: Arr.D.BT, +hG: {Arr.AR.perf(5n, G) == True{} : Bool}, +x: List<&2, D.Tok>, +y: List<&2, D.Tok>, +hw: {H.allwf(D.trev(x, y)) == True{} : Bool}, +ha: {FC.apos(G, x) == True{} : Bool}, +hy: {E.rtoks(HF.mt(HF.VALS(G, 19, 7)), y) == True{} : Bool}) -> {E.rtoks(HF.mt(HF.VALS(G, 19, 7)), D.trev(x, y)) == True{} : Bool}:
  match x:
    case Nil{}:
      hy
    case Con{+tk, +t}:
      match tk:
        case D.Tok{+s, +e, +eb, +ds, +dx, +db}:
          +hxy = FC.allwf.trev(Con{D.Tok{s, e, eb, ds, dx, db}, t}, y, hw)
          +hx = Arr.BP.and.l(H.allwf(Con{D.Tok{s, e, eb, ds, dx, db}, t}), H.allwf(y), hxy)
          +h1 = Arr.BP.and.l(H.wf1(D.Tok{s, e, eb, ds, dx, db}), H.allwf(t), hx)
          +hc = Arr.BP.and.l(U32.is_ne(Arr.AR.A.at(5n, G, U32.to_nat(s)), 0), FC.apos(G, t), ha)
          +hr = rtok.mk(G, hG, s, e, eb, ds, dx, db, h1, hc)
          RTS(G, hG, t, Con{D.Tok{s, e, eb, ds, dx, db}, y}, hw, Arr.BP.and.r(U32.is_ne(Arr.AR.A.at(5n, G, U32.to_nat(s)), 0), FC.apos(G, t), ha), Arr.BP.and.mk(E.rtok(HF.mt(HF.VALS(G, 19, 7)), D.Tok{s, e, eb, ds, dx, db}), E.rtoks(HF.mt(HF.VALS(G, 19, 7)), y), hr, hy))

# df_5's run-length tokens T (newest first, as re_loop keeps them) meet
# DYN.ok's hr under the code-length code built from their counts
def RT.ok(+T: List<&2, D.Tok>, +hw: {H.allwf(D.trev(T, [])) == True{} : Bool}, +P: Nat, +hP: {Nat.is_lt(P, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +hb: {Nat.is_lt(FC.lent(T), P) == True{} : Bool}, +few: Bool) -> {E.rtoks(HF.mt(HF.VALS(FC.TLT(FC.FT(T), few), 19, 7)), D.trev(T, [])) == True{} : Bool}:
  +hT = Arr.BP.and.l(H.allwf(T), H.allwf([]), FC.allwf.trev(T, [], hw))
  RTS(FC.TLT(FC.FT(T), few), tlt.perf(FC.FT(T), FC.FT.perf(T), few), T, [], hw, FC.TLPOS(T, hT, P, hP, hb, few), {==})

# The code's passes over the token array (cost) keep the arrays
# -------------------------------------------------------------

def ctlen(+Dd: Arr.D.BT, +bits: U32, +ds: U32, +db: U32, islen: Bool) -> U32:
  match islen:
    case False{}:
      bits
    case True{}:
      (bits + HF.gT(Dd, ds) + db : U32)

def CTLEN(+T: Arr.D.BT, +L: Arr.D.BT, +Dd: Arr.D.BT, +bits: U32, +ds: U32, +db: U32, islen: Bool) -> {D.ct_len(Arr.AR.toArr(T), Arr.AR.toArr(L), Arr.AR.toArr(Dd), bits, ds, db, islen) == D.Ct{Arr.AR.toArr(T), Arr.AR.toArr(L), Arr.AR.toArr(Dd), ctlen(Dd, bits, ds, db, islen)} : D.Ct}:
  match islen:
    case False{}:
      {==}
    case True{}:
      Equal.cong(Array<U32> & U32, D.Ct, r => D.ct_dl(r, Arr.AR.toArr(T), Arr.AR.toArr(L), bits, db), Array.get(U32, Arr.AR.toArr(Dd), ds), (Arr.AR.toArr(Dd), HF.gT(Dd, ds)), HF.GT(Dd, ds))

# the bits after one token, word w0
def ct1(+L: Arr.D.BT, +Dd: Arr.D.BT, +bits: U32, +w0: U32) -> U32:
  ctlen(Dd, (bits + HF.gT(L, (w0 .&. 511 : U32)) + ((w0 >> 14n) .&. 7) : U32), ((w0 >> 17n) .&. 31 : U32), ((w0 >> 22n) .&. 15 : U32), U32.is_ge((w0 .&. 511 : U32), 257))

def ctm(k: Nat, +T: Arr.D.BT, +L: Arr.D.BT, +Dd: Arr.D.BT, +bits: U32, +j: U32) -> U32:
  match k:
    case 0n:
      bits
    case 1n+(+p):
      ctm(p, T, L, Dd, ct1(L, Dd, bits, HF.gT(T, (j << 1n : U32))), (j + 1 : U32))

def CTL(k: Nat, +T: Arr.D.BT, +L: Arr.D.BT, +Dd: Arr.D.BT, +bits: U32, +j: U32) -> {D.ct_loop(k, D.Ct{Arr.AR.toArr(T), Arr.AR.toArr(L), Arr.AR.toArr(Dd), bits}, j) == D.Ct{Arr.AR.toArr(T), Arr.AR.toArr(L), Arr.AR.toArr(Dd), ctm(k, T, L, Dd, bits, j)} : D.Ct}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +j1 = (j + 1 : U32)
      +w0 = HF.gT(T, (j << 1n : U32))
      +b1 = (bits + HF.gT(L, (w0 .&. 511 : U32)) + ((w0 >> 14n) .&. 7) : U32)
      +ds = ((w0 >> 17n) .&. 31 : U32)
      +db = ((w0 >> 22n) .&. 15 : U32)
      +isl = U32.is_ge((w0 .&. 511 : U32), 257)
      Equal.trans(D.Ct, D.ct_loop(p, D.ct_w0(Array.get(U32, Arr.AR.toArr(T), (j << 1n : U32)), Arr.AR.toArr(L), Arr.AR.toArr(Dd), bits), j1), D.ct_loop(p, D.ct_ll(Array.get(U32, Arr.AR.toArr(L), (w0 .&. 511 : U32)), Arr.AR.toArr(T), Arr.AR.toArr(Dd), bits, w0), j1), D.Ct{Arr.AR.toArr(T), Arr.AR.toArr(L), Arr.AR.toArr(Dd), ctm(p, T, L, Dd, ct1(L, Dd, bits, w0), j1)},
        Equal.cong(Array<U32> & U32, D.Ct, r => D.ct_loop(p, D.ct_w0(r, Arr.AR.toArr(L), Arr.AR.toArr(Dd), bits), j1), Array.get(U32, Arr.AR.toArr(T), (j << 1n : U32)), (Arr.AR.toArr(T), w0), HF.GT(T, (j << 1n : U32))),
        Equal.trans(D.Ct, D.ct_loop(p, D.ct_ll(Array.get(U32, Arr.AR.toArr(L), (w0 .&. 511 : U32)), Arr.AR.toArr(T), Arr.AR.toArr(Dd), bits, w0), j1), D.ct_loop(p, D.ct_len(Arr.AR.toArr(T), Arr.AR.toArr(L), Arr.AR.toArr(Dd), b1, ds, db, isl), j1), D.Ct{Arr.AR.toArr(T), Arr.AR.toArr(L), Arr.AR.toArr(Dd), ctm(p, T, L, Dd, ct1(L, Dd, bits, w0), j1)},
          Equal.cong(Array<U32> & U32, D.Ct, r => D.ct_loop(p, D.ct_ll(r, Arr.AR.toArr(T), Arr.AR.toArr(Dd), bits, w0), j1), Array.get(U32, Arr.AR.toArr(L), (w0 .&. 511 : U32)), (Arr.AR.toArr(L), HF.gT(L, (w0 .&. 511 : U32))), HF.GT(L, (w0 .&. 511 : U32))),
          Equal.trans(D.Ct, D.ct_loop(p, D.ct_len(Arr.AR.toArr(T), Arr.AR.toArr(L), Arr.AR.toArr(Dd), b1, ds, db, isl), j1), D.ct_loop(p, D.Ct{Arr.AR.toArr(T), Arr.AR.toArr(L), Arr.AR.toArr(Dd), ct1(L, Dd, bits, w0)}, j1), D.Ct{Arr.AR.toArr(T), Arr.AR.toArr(L), Arr.AR.toArr(Dd), ctm(p, T, L, Dd, ct1(L, Dd, bits, w0), j1)},
            Equal.cong(D.Ct, D.Ct, c => D.ct_loop(p, c, j1), D.ct_len(Arr.AR.toArr(T), Arr.AR.toArr(L), Arr.AR.toArr(Dd), b1, ds, db, isl), D.Ct{Arr.AR.toArr(T), Arr.AR.toArr(L), Arr.AR.toArr(Dd), ct1(L, Dd, bits, w0)}, CTLEN(T, L, Dd, b1, ds, db, isl)),
            CTL(p, T, L, Dd, ct1(L, Dd, bits, w0), j1))))

def CTE(+T: Arr.D.BT, +L: Arr.D.BT, +Dd: Arr.D.BT, +bits: U32) -> {D.ct_eob(D.Ct{Arr.AR.toArr(T), Arr.AR.toArr(L), Arr.AR.toArr(Dd), bits}) == D.Ct{Arr.AR.toArr(T), Arr.AR.toArr(L), Arr.AR.toArr(Dd), (bits + HF.gT(L, 256) + 0 : U32)} : D.Ct}:
  Equal.cong(Array<U32> & U32, D.Ct, r => D.ct_swap(r, Arr.AR.toArr(T), Arr.AR.toArr(Dd), bits, 0), Array.get(U32, Arr.AR.toArr(L), 256), (Arr.AR.toArr(L), HF.gT(L, 256)), HF.GT(L, 256))

def crm(+ts: List<&2, D.Tok>, +C: Arr.D.BT, +bits: U32) -> U32:
  match ts:
    case Nil{}:
      bits
    case Con{+t, +r}:
      match t:
        case D.Tok{+s, +e, +eb, +ds, +dx, +db}:
          crm(r, C, (bits + HF.gT(C, s) + eb : U32))

def CRL(+ts: List<&2, D.Tok>, +C: Arr.D.BT, +bits: U32) -> {D.cr_loop(ts, D.Cr{Arr.AR.toArr(C), bits}) == D.Cr{Arr.AR.toArr(C), crm(ts, C, bits)} : D.Cr}:
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +r}:
      match t:
        case D.Tok{+s, +e, +eb, +ds, +dx, +db}:
          Equal.trans(D.Cr, D.cr_loop(r, D.cr_at(Array.get(U32, Arr.AR.toArr(C), s), bits, eb)), D.cr_loop(r, D.Cr{Arr.AR.toArr(C), (bits + HF.gT(C, s) + eb : U32)}), D.Cr{Arr.AR.toArr(C), crm(r, C, (bits + HF.gT(C, s) + eb : U32))},
            Equal.cong(Array<U32> & U32, D.Cr, q => D.cr_loop(r, D.cr_at(q, bits, eb)), Array.get(U32, Arr.AR.toArr(C), s), (Arr.AR.toArr(C), HF.gT(C, s)), HF.GT(C, s)),
            CRL(r, C, (bits + HF.gT(C, s) + eb : U32)))

# df_6 with the code-length table chosen: the cost decides between the
# stored and the dynamic block
def stc(+Tt: Arr.D.BT, +nt: U32, +Ll: Arr.D.BT, +Dl: Arr.D.BT, +ctoks: List<&2, D.Tok>, +Lc: Arr.D.BT, +hc: U32, +cov: U32) -> Bool:
  U32.is_lt((8 * cov + 40 * (cov / 65535 + 1) + 8 : U32), (17 + 3 * hc + crm(ctoks, Lc, 0) + (ctm(U32.to_nat(nt), Tt, Ll, Dl, 0, 0) + HF.gT(Ll, 256) + 0 : U32) : U32))

def DF6(+Tt: Arr.D.BT, +nt: U32, +Ll: Arr.D.BT, +Dl: Arr.D.BT, +ctoks: List<&2, D.Tok>, +Lc: Arr.D.BT, +hl: U32, +hd: U32, +hc: U32, -bw: D.Bw, -w: Array<U32>, +start: U32, +cov: U32, +final: Bool) -> {D.df_6(Arr.AR.toArr(Tt), nt, Arr.AR.toArr(Ll), Arr.AR.toArr(Dl), ctoks, (Arr.AR.toArr(Lc), hc), hl, hd, bw, w, start, cov, final) == D.df_pick(Arr.AR.toArr(Tt), nt, Arr.AR.toArr(Ll), Arr.AR.toArr(Dl), ctoks, Arr.AR.toArr(Lc), hl, hd, hc, bw, w, start, cov, final, stc(Tt, nt, Ll, Dl, ctoks, Lc, hc, cov)) : Array<U32> & D.Bw}:
  +B = ctm(U32.to_nat(nt), Tt, Ll, Dl, 0, 0)
  Equal.trans(Array<U32> & D.Bw, D.df_cost(D.ct_eob(D.ct_loop(U32.to_nat(nt), D.Ct{Arr.AR.toArr(Tt), Arr.AR.toArr(Ll), Arr.AR.toArr(Dl), 0}, 0)), D.cr_of(D.cr_loop(ctoks, D.Cr{Arr.AR.toArr(Lc), 0})), ctoks, nt, hl, hd, hc, bw, w, start, cov, final), D.df_cost(D.ct_eob(D.Ct{Arr.AR.toArr(Tt), Arr.AR.toArr(Ll), Arr.AR.toArr(Dl), B}), D.cr_of(D.cr_loop(ctoks, D.Cr{Arr.AR.toArr(Lc), 0})), ctoks, nt, hl, hd, hc, bw, w, start, cov, final), D.df_pick(Arr.AR.toArr(Tt), nt, Arr.AR.toArr(Ll), Arr.AR.toArr(Dl), ctoks, Arr.AR.toArr(Lc), hl, hd, hc, bw, w, start, cov, final, stc(Tt, nt, Ll, Dl, ctoks, Lc, hc, cov)),
    Equal.cong(D.Ct, Array<U32> & D.Bw, c => D.df_cost(D.ct_eob(c), D.cr_of(D.cr_loop(ctoks, D.Cr{Arr.AR.toArr(Lc), 0})), ctoks, nt, hl, hd, hc, bw, w, start, cov, final), D.ct_loop(U32.to_nat(nt), D.Ct{Arr.AR.toArr(Tt), Arr.AR.toArr(Ll), Arr.AR.toArr(Dl), 0}, 0), D.Ct{Arr.AR.toArr(Tt), Arr.AR.toArr(Ll), Arr.AR.toArr(Dl), B}, CTL(U32.to_nat(nt), Tt, Ll, Dl, 0, 0)),
    Equal.trans(Array<U32> & D.Bw, D.df_cost(D.ct_eob(D.Ct{Arr.AR.toArr(Tt), Arr.AR.toArr(Ll), Arr.AR.toArr(Dl), B}), D.cr_of(D.cr_loop(ctoks, D.Cr{Arr.AR.toArr(Lc), 0})), ctoks, nt, hl, hd, hc, bw, w, start, cov, final), D.df_cost(D.Ct{Arr.AR.toArr(Tt), Arr.AR.toArr(Ll), Arr.AR.toArr(Dl), (B + HF.gT(Ll, 256) + 0 : U32)}, D.cr_of(D.cr_loop(ctoks, D.Cr{Arr.AR.toArr(Lc), 0})), ctoks, nt, hl, hd, hc, bw, w, start, cov, final), D.df_pick(Arr.AR.toArr(Tt), nt, Arr.AR.toArr(Ll), Arr.AR.toArr(Dl), ctoks, Arr.AR.toArr(Lc), hl, hd, hc, bw, w, start, cov, final, stc(Tt, nt, Ll, Dl, ctoks, Lc, hc, cov)),
      Equal.cong(D.Ct, Array<U32> & D.Bw, c => D.df_cost(c, D.cr_of(D.cr_loop(ctoks, D.Cr{Arr.AR.toArr(Lc), 0})), ctoks, nt, hl, hd, hc, bw, w, start, cov, final), D.ct_eob(D.Ct{Arr.AR.toArr(Tt), Arr.AR.toArr(Ll), Arr.AR.toArr(Dl), B}), D.Ct{Arr.AR.toArr(Tt), Arr.AR.toArr(Ll), Arr.AR.toArr(Dl), (B + HF.gT(Ll, 256) + 0 : U32)}, CTE(Tt, Ll, Dl, B)),
      Equal.cong(D.Cr, Array<U32> & D.Bw, c => D.df_cost(D.Ct{Arr.AR.toArr(Tt), Arr.AR.toArr(Ll), Arr.AR.toArr(Dl), (B + HF.gT(Ll, 256) + 0 : U32)}, D.cr_of(c), ctoks, nt, hl, hd, hc, bw, w, start, cov, final), D.cr_loop(ctoks, D.Cr{Arr.AR.toArr(Lc), 0}), D.Cr{Arr.AR.toArr(Lc), crm(ctoks, Lc, 0)}, CRL(ctoks, Lc, 0))))

# Counts at any depth
# -------------------

def bmpd(+d: Nat, +F: Arr.D.BT, +s: U32) -> Arr.D.BT:
  Arr.AR.A.put(d, F, U32.to_nat(s), (Arr.AR.A.at(d, F, U32.to_nat(s)) + 1 : U32))

def bump.okd(+d: Nat, +F: Arr.D.BT, +hF: {Arr.AR.perf(d, F) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +s: U32, +hs: {Nat.is_lt(U32.to_nat(s), Arr.AR.P2(d)) == True{} : Bool}) -> {D.bump(Arr.AR.toArr(F), s) == Arr.AR.toArr(bmpd(d, F, s)) : Array<U32>}:
  +v = Arr.AR.A.at(d, F, U32.to_nat(s))
  Equal.trans(Array<U32>, D.bump_put(Array.get(U32, Arr.AR.toArr(F), s), s), Array.set(U32, Arr.AR.toArr(F), s, (v + 1 : U32)), Arr.AR.toArr(bmpd(d, F, s)),
    Equal.cong(Array<U32> & U32, Array<U32>, r => D.bump_put(r, s), Array.get(U32, Arr.AR.toArr(F), s), (Arr.AR.toArr(F), v), Arr.AR.get.ok(d, Arr.AR.toArr(F), F, {==}, hF, hd, s, hs)),
    Arr.AR.set.ok(d, Arr.AR.toArr(F), F, {==}, hF, hd, s, (v + 1 : U32), hs))

def nzg(n: Nat, +F: Arr.D.BT, +c: U32, +i: U32) -> U32:
  match n:
    case 0n:
      c
    case 1n+(+p):
      nzg(p, F, (c + D.b2u(U32.is_ne(HF.gT(F, i), 0)) : U32), (i + 1 : U32))

def NZG(n: Nat, +F: Arr.D.BT, +c: U32, +i: U32) -> {D.nz_loop(n, D.Nz{Arr.AR.toArr(F), c}, i) == D.Nz{Arr.AR.toArr(F), nzg(n, F, c, i)} : D.Nz}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +c2 = (c + D.b2u(U32.is_ne(HF.gT(F, i), 0)) : U32)
      Equal.trans(D.Nz, D.nz_loop(p, D.nz_at(Array.get(U32, Arr.AR.toArr(F), i), c), (i + 1 : U32)), D.nz_loop(p, D.Nz{Arr.AR.toArr(F), c2}, (i + 1 : U32)), D.Nz{Arr.AR.toArr(F), nzg(p, F, c2, (i + 1 : U32))},
        Equal.cong(Array<U32> & U32, D.Nz, r => D.nz_loop(p, D.nz_at(r, c), (i + 1 : U32)), Array.get(U32, Arr.AR.toArr(F), i), (Arr.AR.toArr(F), HF.gT(F, i)), HF.GT(F, i)),
        NZG(p, F, c2, (i + 1 : U32)))

def TLd(+d: Nat, +F: Arr.D.BT, few: Bool) -> Arr.D.BT:
  match few:
    case True{}:
      bmpd(d, bmpd(d, F, 0), 1)
    case False{}:
      F

def nzgo.d(+d: Nat, +F: Arr.D.BT, +hF: {Arr.AR.perf(d, F) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h0: {Nat.is_lt(0n, Arr.AR.P2(d)) == True{} : Bool}, +h1: {Nat.is_lt(1n, Arr.AR.P2(d)) == True{} : Bool}, few: Bool) -> {D.nz_go(Arr.AR.toArr(F), few) == Arr.AR.toArr(TLd(d, F, few)) : Array<U32>}:
  match few:
    case False{}:
      {==}
    case True{}:
      +F0 = bmpd(d, F, 0)
      +hF0 = Arr.AR.perf.put(d, F, 0n, (Arr.AR.A.at(d, F, 0n) + 1 : U32), hF)
      Equal.trans(Array<U32>, D.bump(D.bump(Arr.AR.toArr(F), 0), 1), D.bump(Arr.AR.toArr(F0), 1), Arr.AR.toArr(bmpd(d, F0, 1)),
        Equal.cong(Array<U32>, Array<U32>, a => D.bump(a, 1), D.bump(Arr.AR.toArr(F), 0), Arr.AR.toArr(F0), bump.okd(d, F, hF, hd, 0, h0)),
        bump.okd(d, F0, hF0, hd, 1, h1))

def TWOd(+d: Nat, +F: Arr.D.BT, +hF: {Arr.AR.perf(d, F) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h0: {Nat.is_lt(0n, Arr.AR.P2(d)) == True{} : Bool}, +h1: {Nat.is_lt(1n, Arr.AR.P2(d)) == True{} : Bool}, +n: U32) -> {D.two_live(Arr.AR.toArr(F), n) == Arr.AR.toArr(TLd(d, F, U32.is_lt(nzg(U32.to_nat(n), F, 0, 0), 2))) : Array<U32>}:
  Equal.trans(Array<U32>, D.nz_fix(D.nz_loop(U32.to_nat(n), D.Nz{Arr.AR.toArr(F), 0}, 0)), D.nz_fix(D.Nz{Arr.AR.toArr(F), nzg(U32.to_nat(n), F, 0, 0)}), Arr.AR.toArr(TLd(d, F, U32.is_lt(nzg(U32.to_nat(n), F, 0, 0), 2))),
    Equal.cong(D.Nz, Array<U32>, s => D.nz_fix(s), D.nz_loop(U32.to_nat(n), D.Nz{Arr.AR.toArr(F), 0}, 0), D.Nz{Arr.AR.toArr(F), nzg(U32.to_nat(n), F, 0, 0)}, NZG(U32.to_nat(n), F, 0, 0)),
    nzgo.d(d, F, hF, hd, h0, h1, U32.is_lt(nzg(U32.to_nat(n), F, 0, 0), 2)))

def tld.perf(+d: Nat, +F: Arr.D.BT, +hF: {Arr.AR.perf(d, F) == True{} : Bool}, few: Bool) -> {Arr.AR.perf(d, TLd(d, F, few)) == True{} : Bool}:
  match few:
    case True{}:
      +F0 = bmpd(d, F, 0)
      +hF0 = Arr.AR.perf.put(d, F, 0n, (Arr.AR.A.at(d, F, 0n) + 1 : U32), hF)
      Arr.AR.perf.put(d, F0, 1n, (Arr.AR.A.at(d, F0, 1n) + 1 : U32), hF0)
    case False{}:
      hF

# The tables df_start builds
# --------------------------
# FL (depth 9) and FD (depth 5): the block's literal/length and distance
# counts as the token pass left them.

def GL(+FL: Arr.D.BT) -> Arr.D.BT:
  TLd(9n, bmpd(9n, FL, 256), U32.is_lt(nzg(U32.to_nat(286), bmpd(9n, FL, 256), 0, 0), 2))

def GD(+FD: Arr.D.BT) -> Arr.D.BT:
  TLd(5n, FD, U32.is_lt(nzg(U32.to_nat(30), FD, 0, 0), 2))

# The tables' names below are guarded: each body sits under a match on
# gd(t), which is stuck while t (the counts) is a variable. So a conversion
# never evaluates a name on the symbolic counts (the stock checker would
# re-evaluate the whole chain under it at every unfolding): the name stays a
# stuck call, compared by its arguments. Each name is unfolded once, by its
# .eq lemma: .g unfolds .k on a variable guard (one level of evaluation,
# the names inside stay stuck), .kx is the guard step (both sides stuck).
def gd(t: Arr.D.BT) -> Unit:
  match t:
    case Arr.BTL{x}:
      Unit{}
    case Arr.BTN{l, r}:
      Unit{}

# OUT.k is HF.OUT under the guard, its arguments variables: OUT.g unfolds
# it there, where HF.OUT is stuck on the variable n; LLt.g and DLt.g are
# its instances, rigidly the goal (HF.OUT is never run on the counts)
def OUT.k(u: Unit, f: @+x: Arr.D.BT -> Arr.D.BT, +F: Arr.D.BT, +n: U32, +limit: U32) -> Arr.D.BT:
  match u:
    case Unit{}:
      HF.OUT(f(F), n, limit)

def OUT.g(u: Unit, f: @+x: Arr.D.BT -> Arr.D.BT, +F: Arr.D.BT, +n: U32, +limit: U32) -> {HF.OUT(f(F), n, limit) == OUT.k(u, f, F, n, limit) : Arr.D.BT}:
  match u:
    case Unit{}:
      {==}

def LLt(+FL: Arr.D.BT) -> Arr.D.BT:
  OUT.k(gd(FL), GL, FL, 286, 15)

def LLt.g(+FL: Arr.D.BT) -> {HF.OUT(GL(FL), 286, 15) == OUT.k(gd(FL), GL, FL, 286, 15) : Arr.D.BT}:
  OUT.g(gd(FL), GL, FL, 286, 15)

def LLt.kx(+FL: Arr.D.BT) -> {OUT.k(gd(FL), GL, FL, 286, 15) == LLt(FL) : Arr.D.BT}:
  {==}

def LLt.eq(+FL: Arr.D.BT) -> {HF.OUT(GL(FL), 286, 15) == LLt(FL) : Arr.D.BT}:
  Equal.trans(Arr.D.BT, HF.OUT(GL(FL), 286, 15), OUT.k(gd(FL), GL, FL, 286, 15), LLt(FL), LLt.g(FL), LLt.kx(FL))

def DLt(+FD: Arr.D.BT) -> Arr.D.BT:
  OUT.k(gd(FD), GD, FD, 30, 15)

def DLt.g(+FD: Arr.D.BT) -> {HF.OUT(GD(FD), 30, 15) == OUT.k(gd(FD), GD, FD, 30, 15) : Arr.D.BT}:
  OUT.g(gd(FD), GD, FD, 30, 15)

def DLt.kx(+FD: Arr.D.BT) -> {OUT.k(gd(FD), GD, FD, 30, 15) == DLt(FD) : Arr.D.BT}:
  {==}

def DLt.eq(+FD: Arr.D.BT) -> {HF.OUT(GD(FD), 30, 15) == DLt(FD) : Arr.D.BT}:
  Equal.trans(Arr.D.BT, HF.OUT(GD(FD), 30, 15), OUT.k(gd(FD), GD, FD, 30, 15), DLt(FD), DLt.g(FD), DLt.kx(FD))

# LV.k: the header count under the guard, its arguments variables (as OUT.k)
def LV.k(u: Unit, +T: Arr.D.BT, +n: U32, +m: U32) -> U32:
  match u:
    case Unit{}:
      D.pick(U32.is_lt(H.lxm(U32.to_nat(n), 9n, T, 0, 0), m), m, H.lxm(U32.to_nat(n), 9n, T, 0, 0))

def LV.g(u: Unit, +T: Arr.D.BT, +n: U32, +m: U32) -> {D.pick(U32.is_lt(H.lxm(U32.to_nat(n), 9n, T, 0, 0), m), m, H.lxm(U32.to_nat(n), 9n, T, 0, 0)) == LV.k(u, T, n, m) : U32}:
  match u:
    case Unit{}:
      {==}

def HLv(+FL: Arr.D.BT) -> U32:
  LV.k(gd(FL), LLt(FL), 286, 257)

def HLv.g(+FL: Arr.D.BT) -> {D.pick(U32.is_lt(H.lxm(U32.to_nat(286), 9n, LLt(FL), 0, 0), 257), 257, H.lxm(U32.to_nat(286), 9n, LLt(FL), 0, 0)) == LV.k(gd(FL), LLt(FL), 286, 257) : U32}:
  LV.g(gd(FL), LLt(FL), 286, 257)

def HLv.kx(+FL: Arr.D.BT) -> {LV.k(gd(FL), LLt(FL), 286, 257) == HLv(FL) : U32}:
  {==}

def HLv.eq(+FL: Arr.D.BT) -> {D.pick(U32.is_lt(H.lxm(U32.to_nat(286), 9n, LLt(FL), 0, 0), 257), 257, H.lxm(U32.to_nat(286), 9n, LLt(FL), 0, 0)) == HLv(FL) : U32}:
  Equal.trans(U32, D.pick(U32.is_lt(H.lxm(U32.to_nat(286), 9n, LLt(FL), 0, 0), 257), 257, H.lxm(U32.to_nat(286), 9n, LLt(FL), 0, 0)), LV.k(gd(FL), LLt(FL), 286, 257), HLv(FL), HLv.g(FL), HLv.kx(FL))

def HDv(+FD: Arr.D.BT) -> U32:
  LV.k(gd(FD), DLt(FD), 30, 1)

def HDv.g(+FD: Arr.D.BT) -> {D.pick(U32.is_lt(H.lxm(U32.to_nat(30), 9n, DLt(FD), 0, 0), 1), 1, H.lxm(U32.to_nat(30), 9n, DLt(FD), 0, 0)) == LV.k(gd(FD), DLt(FD), 30, 1) : U32}:
  LV.g(gd(FD), DLt(FD), 30, 1)

def HDv.kx(+FD: Arr.D.BT) -> {LV.k(gd(FD), DLt(FD), 30, 1) == HDv(FD) : U32}:
  {==}

def HDv.eq(+FD: Arr.D.BT) -> {D.pick(U32.is_lt(H.lxm(U32.to_nat(30), 9n, DLt(FD), 0, 0), 1), 1, H.lxm(U32.to_nat(30), 9n, DLt(FD), 0, 0)) == HDv(FD) : U32}:
  Equal.trans(U32, D.pick(U32.is_lt(H.lxm(U32.to_nat(30), 9n, DLt(FD), 0, 0), 1), 1, H.lxm(U32.to_nat(30), 9n, DLt(FD), 0, 0)), LV.k(gd(FD), DLt(FD), 30, 1), HDv(FD), HDv.g(FD), HDv.kx(FD))

# the tables are perfect trees (through .eq, as the names do not unfold)
def LLt.perf(+FL: Arr.D.BT) -> {Arr.AR.perf(9n, LLt(FL)) == True{} : Bool}:
  Equal.trans(Bool, Arr.AR.perf(9n, LLt(FL)), Arr.AR.perf(9n, HF.OUT(GL(FL), 286, 15)), True{}, Equal.cong(Arr.D.BT, Bool, g => Arr.AR.perf(9n, g), LLt(FL), HF.OUT(GL(FL), 286, 15), Equal.sym(Arr.D.BT, HF.OUT(GL(FL), 286, 15), LLt(FL), LLt.eq(FL))), HF.HL.perf(GL(FL), 286, 15))

def DLt.perf(+FD: Arr.D.BT) -> {Arr.AR.perf(9n, DLt(FD)) == True{} : Bool}:
  Equal.trans(Bool, Arr.AR.perf(9n, DLt(FD)), Arr.AR.perf(9n, HF.OUT(GD(FD), 30, 15)), True{}, Equal.cong(Arr.D.BT, Bool, g => Arr.AR.perf(9n, g), DLt(FD), HF.OUT(GD(FD), 30, 15), Equal.sym(Arr.D.BT, HF.OUT(GD(FD), 30, 15), DLt(FD), DLt.eq(FD))), HF.HL.perf(GD(FD), 30, 15))

# each def unfolded once, by name: a conversion that has to unfold one of
# these evaluates its body on the symbolic counts, so it is done here once
# and the lemmas below use these equations (every other step is rigid)
def GL.eq(+FL: Arr.D.BT) -> {TLd(9n, bmpd(9n, FL, 256), U32.is_lt(nzg(U32.to_nat(286), bmpd(9n, FL, 256), 0, 0), 2)) == GL(FL) : Arr.D.BT}:
  {==}

def LIT(+FL: Arr.D.BT, +hF: {Arr.AR.perf(9n, FL) == True{} : Bool}) -> {D.used(D.huff_lens(D.two_live(D.bump(Arr.AR.toArr(FL), 256), 286), 286, 15), 286, 257) == (Arr.AR.toArr(LLt(FL)), HLv(FL)) : Array<U32> & U32}:
  +hLp = Equal.trans(Bool, Arr.AR.perf(9n, LLt(FL)), Arr.AR.perf(9n, HF.OUT(GL(FL), 286, 15)), True{}, Equal.cong(Arr.D.BT, Bool, g => Arr.AR.perf(9n, g), LLt(FL), HF.OUT(GL(FL), 286, 15), Equal.sym(Arr.D.BT, HF.OUT(GL(FL), 286, 15), LLt(FL), LLt.eq(FL))), HF.HL.perf(GL(FL), 286, 15))
  Equal.trans(Array<U32> & U32, D.used(D.huff_lens(D.two_live(D.bump(Arr.AR.toArr(FL), 256), 286), 286, 15), 286, 257), D.used(D.huff_lens(D.two_live(Arr.AR.toArr(bmpd(9n, FL, 256)), 286), 286, 15), 286, 257), (Arr.AR.toArr(LLt(FL)), HLv(FL)),
    Equal.cong(Array<U32>, Array<U32> & U32, a => D.used(D.huff_lens(D.two_live(a, 286), 286, 15), 286, 257), D.bump(Arr.AR.toArr(FL), 256), Arr.AR.toArr(bmpd(9n, FL, 256)), bump.okd(9n, FL, hF, {==}, 256, {==})),
    Equal.trans(Array<U32> & U32, D.used(D.huff_lens(D.two_live(Arr.AR.toArr(bmpd(9n, FL, 256)), 286), 286, 15), 286, 257), D.used(D.huff_lens(Arr.AR.toArr(TLd(9n, bmpd(9n, FL, 256), U32.is_lt(nzg(U32.to_nat(286), bmpd(9n, FL, 256), 0, 0), 2))), 286, 15), 286, 257), (Arr.AR.toArr(LLt(FL)), HLv(FL)),
      Equal.cong(Array<U32>, Array<U32> & U32, a => D.used(D.huff_lens(a, 286, 15), 286, 257), D.two_live(Arr.AR.toArr(bmpd(9n, FL, 256)), 286), Arr.AR.toArr(TLd(9n, bmpd(9n, FL, 256), U32.is_lt(nzg(U32.to_nat(286), bmpd(9n, FL, 256), 0, 0), 2))), TWOd(9n, bmpd(9n, FL, 256), Arr.AR.perf.put(9n, FL, U32.to_nat(256), (Arr.AR.A.at(9n, FL, U32.to_nat(256)) + 1 : U32), hF), {==}, {==}, {==}, 286)),
      Equal.trans(Array<U32> & U32, D.used(D.huff_lens(Arr.AR.toArr(TLd(9n, bmpd(9n, FL, 256), U32.is_lt(nzg(U32.to_nat(286), bmpd(9n, FL, 256), 0, 0), 2))), 286, 15), 286, 257), D.used(D.huff_lens(Arr.AR.toArr(GL(FL)), 286, 15), 286, 257), (Arr.AR.toArr(LLt(FL)), HLv(FL)),
        Equal.cong(Arr.D.BT, Array<U32> & U32, g => D.used(D.huff_lens(Arr.AR.toArr(g), 286, 15), 286, 257), TLd(9n, bmpd(9n, FL, 256), U32.is_lt(nzg(U32.to_nat(286), bmpd(9n, FL, 256), 0, 0), 2)), GL(FL), GL.eq(FL)),
        Equal.trans(Array<U32> & U32, D.used(D.huff_lens(Arr.AR.toArr(GL(FL)), 286, 15), 286, 257), D.used(Arr.AR.toArr(HF.OUT(GL(FL), 286, 15)), 286, 257), (Arr.AR.toArr(LLt(FL)), HLv(FL)),
          Equal.cong(Array<U32>, Array<U32> & U32, a => D.used(a, 286, 257), D.huff_lens(Arr.AR.toArr(GL(FL)), 286, 15), Arr.AR.toArr(HF.OUT(GL(FL), 286, 15)), HF.HL(GL(FL), 286, 15, {==})),
          Equal.trans(Array<U32> & U32, D.used(Arr.AR.toArr(HF.OUT(GL(FL), 286, 15)), 286, 257), D.used(Arr.AR.toArr(LLt(FL)), 286, 257), (Arr.AR.toArr(LLt(FL)), HLv(FL)),
            Equal.cong(Arr.D.BT, Array<U32> & U32, g => D.used(Arr.AR.toArr(g), 286, 257), HF.OUT(GL(FL), 286, 15), LLt(FL), LLt.eq(FL)),
            Equal.trans(Array<U32> & U32, D.used(Arr.AR.toArr(LLt(FL)), 286, 257), (Arr.AR.toArr(LLt(FL)), D.pick(U32.is_lt(H.lxm(U32.to_nat(286), 9n, LLt(FL), 0, 0), 257), 257, H.lxm(U32.to_nat(286), 9n, LLt(FL), 0, 0))), (Arr.AR.toArr(LLt(FL)), HLv(FL)),
              H.USED(9n, {==}, LLt(FL), hLp, 286, 257, {==}),
              Equal.cong(U32, Array<U32> & U32, z => (Arr.AR.toArr(LLt(FL)), z), D.pick(U32.is_lt(H.lxm(U32.to_nat(286), 9n, LLt(FL), 0, 0), 257), 257, H.lxm(U32.to_nat(286), 9n, LLt(FL), 0, 0)), HLv(FL), HLv.eq(FL))))))))

def DST(+FD: Arr.D.BT, +hF: {Arr.AR.perf(5n, FD) == True{} : Bool}) -> {D.used(D.huff_lens(D.two_live(Arr.AR.toArr(FD), 30), 30, 15), 30, 1) == (Arr.AR.toArr(DLt(FD)), HDv(FD)) : Array<U32> & U32}:
  +hDp = Equal.trans(Bool, Arr.AR.perf(9n, DLt(FD)), Arr.AR.perf(9n, HF.OUT(GD(FD), 30, 15)), True{}, Equal.cong(Arr.D.BT, Bool, g => Arr.AR.perf(9n, g), DLt(FD), HF.OUT(GD(FD), 30, 15), Equal.sym(Arr.D.BT, HF.OUT(GD(FD), 30, 15), DLt(FD), DLt.eq(FD))), HF.HL.perf(GD(FD), 30, 15))
  Equal.trans(Array<U32> & U32, D.used(D.huff_lens(D.two_live(Arr.AR.toArr(FD), 30), 30, 15), 30, 1), D.used(D.huff_lens(Arr.AR.toArr(GD(FD)), 30, 15), 30, 1), (Arr.AR.toArr(DLt(FD)), HDv(FD)),
    Equal.cong(Array<U32>, Array<U32> & U32, a => D.used(D.huff_lens(a, 30, 15), 30, 1), D.two_live(Arr.AR.toArr(FD), 30), Arr.AR.toArr(GD(FD)), TWOd(5n, FD, hF, {==}, {==}, {==}, 30)),
    Equal.trans(Array<U32> & U32, D.used(D.huff_lens(Arr.AR.toArr(GD(FD)), 30, 15), 30, 1), D.used(Arr.AR.toArr(HF.OUT(GD(FD), 30, 15)), 30, 1), (Arr.AR.toArr(DLt(FD)), HDv(FD)),
      Equal.cong(Array<U32>, Array<U32> & U32, a => D.used(a, 30, 1), D.huff_lens(Arr.AR.toArr(GD(FD)), 30, 15), Arr.AR.toArr(HF.OUT(GD(FD), 30, 15)), HF.HL(GD(FD), 30, 15, {==})),
      Equal.trans(Array<U32> & U32, D.used(Arr.AR.toArr(HF.OUT(GD(FD), 30, 15)), 30, 1), D.used(Arr.AR.toArr(DLt(FD)), 30, 1), (Arr.AR.toArr(DLt(FD)), HDv(FD)),
        Equal.cong(Arr.D.BT, Array<U32> & U32, g => D.used(Arr.AR.toArr(g), 30, 1), HF.OUT(GD(FD), 30, 15), DLt(FD), DLt.eq(FD)),
        Equal.trans(Array<U32> & U32, D.used(Arr.AR.toArr(DLt(FD)), 30, 1), (Arr.AR.toArr(DLt(FD)), D.pick(U32.is_lt(H.lxm(U32.to_nat(30), 9n, DLt(FD), 0, 0), 1), 1, H.lxm(U32.to_nat(30), 9n, DLt(FD), 0, 0))), (Arr.AR.toArr(DLt(FD)), HDv(FD)),
          H.USED(9n, {==}, DLt(FD), hDp, 30, 1, {==}),
          Equal.cong(U32, Array<U32> & U32, z => (Arr.AR.toArr(DLt(FD)), z), D.pick(U32.is_lt(H.lxm(U32.to_nat(30), 9n, DLt(FD), 0, 0), 1), 1, H.lxm(U32.to_nat(30), 9n, DLt(FD), 0, 0)), HDv(FD), HDv.eq(FD))))))

# HLIT and HDIST bounds
# ---------------------

def nirr(+x: Nat) -> {Nat.is_lt(x, x) == False{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+(+p):
      nirr(p)

def ult(+a: U32, +b: U32) -> {U32.is_lt(a, b) == Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), U32.cmp(a, b), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), HF.ucmp(a, b))

def pick.lo(c: Bool, +lo: U32, +L: U32, +hc: {U32.is_lt(L, lo) == c : Bool}) -> {Nat.is_lt(U32.to_nat(D.pick(c, lo, L)), U32.to_nat(lo)) == False{} : Bool}:
  match c:
    case True{}:
      nirr(U32.to_nat(lo))
    case False{}:
      Equal.trans(Bool, Nat.is_lt(U32.to_nat(L), U32.to_nat(lo)), U32.is_lt(L, lo), False{}, Equal.sym(Bool, U32.is_lt(L, lo), Nat.is_lt(U32.to_nat(L), U32.to_nat(lo)), ult(L, lo)), hc)

def HL.lo(+FL: Arr.D.BT) -> {Nat.is_lt(U32.to_nat(HLv(FL)), U32.to_nat(257)) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(HLv(FL)), U32.to_nat(257)), Nat.is_lt(U32.to_nat(D.pick(U32.is_lt(H.lxm(U32.to_nat(286), 9n, LLt(FL), 0, 0), 257), 257, H.lxm(U32.to_nat(286), 9n, LLt(FL), 0, 0))), U32.to_nat(257)), False{},
    Equal.cong(U32, Bool, z => Nat.is_lt(U32.to_nat(z), U32.to_nat(257)), HLv(FL), D.pick(U32.is_lt(H.lxm(U32.to_nat(286), 9n, LLt(FL), 0, 0), 257), 257, H.lxm(U32.to_nat(286), 9n, LLt(FL), 0, 0)), Equal.sym(U32, D.pick(U32.is_lt(H.lxm(U32.to_nat(286), 9n, LLt(FL), 0, 0), 257), 257, H.lxm(U32.to_nat(286), 9n, LLt(FL), 0, 0)), HLv(FL), HLv.eq(FL))),
    pick.lo(U32.is_lt(H.lxm(U32.to_nat(286), 9n, LLt(FL), 0, 0), 257), 257, H.lxm(U32.to_nat(286), 9n, LLt(FL), 0, 0), {==}))

def HD.lo(+FD: Arr.D.BT) -> {Nat.is_lt(U32.to_nat(HDv(FD)), U32.to_nat(1)) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(HDv(FD)), U32.to_nat(1)), Nat.is_lt(U32.to_nat(D.pick(U32.is_lt(H.lxm(U32.to_nat(30), 9n, DLt(FD), 0, 0), 1), 1, H.lxm(U32.to_nat(30), 9n, DLt(FD), 0, 0))), U32.to_nat(1)), False{},
    Equal.cong(U32, Bool, z => Nat.is_lt(U32.to_nat(z), U32.to_nat(1)), HDv(FD), D.pick(U32.is_lt(H.lxm(U32.to_nat(30), 9n, DLt(FD), 0, 0), 1), 1, H.lxm(U32.to_nat(30), 9n, DLt(FD), 0, 0)), Equal.sym(U32, D.pick(U32.is_lt(H.lxm(U32.to_nat(30), 9n, DLt(FD), 0, 0), 1), 1, H.lxm(U32.to_nat(30), 9n, DLt(FD), 0, 0)), HDv(FD), HDv.eq(FD))),
    pick.lo(U32.is_lt(H.lxm(U32.to_nat(30), 9n, DLt(FD), 0, 0), 1), 1, H.lxm(U32.to_nat(30), 9n, DLt(FD), 0, 0), {==}))

# J's first conjunct, generically (so J unfolds on variables only)
def Jl(+d: Nat, +t: Arr.D.BT, +L: Nat, +I: Nat, +h: {H.J(d, t, L, I) == True{} : Bool}) -> {Nat.is_lt(L, 1n+I) == True{} : Bool}:
  Arr.BP.and.l(Nat.is_lt(L, 1n+I), H.allz(H.seg(d, t, L, Nat.sub(I, L))), h)

def HL.hi(+FL: Arr.D.BT) -> {Nat.is_lt(U32.to_nat(HLv(FL)), 1n+U32.to_nat(286)) == True{} : Bool}:
  Jl(9n, LLt(FL), U32.to_nat(HLv(FL)), U32.to_nat(286), Equal.trans(Bool, H.J(9n, LLt(FL), U32.to_nat(HLv(FL)), U32.to_nat(286)), H.J(9n, LLt(FL), U32.to_nat(D.pick(U32.is_lt(H.lxm(U32.to_nat(286), 9n, LLt(FL), 0, 0), 257), 257, H.lxm(U32.to_nat(286), 9n, LLt(FL), 0, 0))), U32.to_nat(286)), True{},
    Equal.cong(U32, Bool, z => H.J(9n, LLt(FL), U32.to_nat(z), U32.to_nat(286)), HLv(FL), D.pick(U32.is_lt(H.lxm(U32.to_nat(286), 9n, LLt(FL), 0, 0), 257), 257, H.lxm(U32.to_nat(286), 9n, LLt(FL), 0, 0)), Equal.sym(U32, D.pick(U32.is_lt(H.lxm(U32.to_nat(286), 9n, LLt(FL), 0, 0), 257), 257, H.lxm(U32.to_nat(286), 9n, LLt(FL), 0, 0)), HLv(FL), HLv.eq(FL))),
    H.USEDZ(9n, {==}, LLt(FL), 286, 257, {==}, {==})))

def HD.hi(+FD: Arr.D.BT) -> {Nat.is_lt(U32.to_nat(HDv(FD)), 1n+U32.to_nat(30)) == True{} : Bool}:
  Jl(9n, DLt(FD), U32.to_nat(HDv(FD)), U32.to_nat(30), Equal.trans(Bool, H.J(9n, DLt(FD), U32.to_nat(HDv(FD)), U32.to_nat(30)), H.J(9n, DLt(FD), U32.to_nat(D.pick(U32.is_lt(H.lxm(U32.to_nat(30), 9n, DLt(FD), 0, 0), 1), 1, H.lxm(U32.to_nat(30), 9n, DLt(FD), 0, 0))), U32.to_nat(30)), True{},
    Equal.cong(U32, Bool, z => H.J(9n, DLt(FD), U32.to_nat(z), U32.to_nat(30)), HDv(FD), D.pick(U32.is_lt(H.lxm(U32.to_nat(30), 9n, DLt(FD), 0, 0), 1), 1, H.lxm(U32.to_nat(30), 9n, DLt(FD), 0, 0)), Equal.sym(U32, D.pick(U32.is_lt(H.lxm(U32.to_nat(30), 9n, DLt(FD), 0, 0), 1), 1, H.lxm(U32.to_nat(30), 9n, DLt(FD), 0, 0)), HDv(FD), HDv.eq(FD))),
    H.USEDZ(9n, {==}, DLt(FD), 30, 1, {==}, {==})))

def lt2(+y: Nat) -> {Nat.is_lt(y, 2n+y) == True{} : Bool}:
  match y:
    case 0n:
      {==}
    case 1n+(+q):
      lt2(q)

def add.le(+a: Nat, +A: Nat, +b: Nat, +B: Nat, +ha: {Nat.is_lt(a, 1n+A) == True{} : Bool}, +hb: {Nat.is_lt(b, 1n+B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(a, b), 1n+Nat.add(A, B)) == True{} : Bool}:
  match a A:
    case 0n 0n:
      hb
    case 0n 1n+(+A1):
      lt.ll(b, Nat.add(A1, B), 2n+Nat.add(A1, B), add.le(0n, A1, b, B, {==}, hb), lt2(Nat.add(A1, B)))
    case 1n+(+a1) 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(Nat.add(1n+a1, b), 1n+Nat.add(0n, B)) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(a1, 0n), True{}, Equal.sym(Bool, Nat.is_lt(a1, 0n), False{}, Arr.V.Lt.no0(a1)), ha))
    case 1n+(+a1) 1n+(+A1):
      add.le(a1, A1, b, B, ha, hb)

# the sum HLIT + HDIST, as Nats
def SN(+FL: Arr.D.BT, +FD: Arr.D.BT) -> Nat:
  Nat.add(U32.to_nat(HLv(FL)), U32.to_nat(HDv(FD)))

def SN.eq(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {Nat.add(U32.to_nat(HLv(FL)), U32.to_nat(HDv(FD))) == SN(FL, FD) : Nat}:
  {==}

def SN.le(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {Nat.is_lt(SN(FL, FD), 1n+Nat.add(U32.to_nat(286), U32.to_nat(30))) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(SN(FL, FD), 1n+Nat.add(U32.to_nat(286), U32.to_nat(30))), Nat.is_lt(Nat.add(U32.to_nat(HLv(FL)), U32.to_nat(HDv(FD))), 1n+Nat.add(U32.to_nat(286), U32.to_nat(30))), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Nat.add(U32.to_nat(286), U32.to_nat(30))), SN(FL, FD), Nat.add(U32.to_nat(HLv(FL)), U32.to_nat(HDv(FD))), Equal.sym(Nat, Nat.add(U32.to_nat(HLv(FL)), U32.to_nat(HDv(FD))), SN(FL, FD), SN.eq(FL, FD))),
    add.le(U32.to_nat(HLv(FL)), U32.to_nat(286), U32.to_nat(HDv(FD)), U32.to_nat(30), HL.hi(FL), HD.hi(FD)))

def SN.p9(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {Nat.is_lt(SN(FL, FD), Arr.AR.P2(9n)) == True{} : Bool}:
  lt.ll(SN(FL, FD), Nat.add(U32.to_nat(286), U32.to_nat(30)), Arr.AR.P2(9n), SN.le(FL, FD), {==})

def SN.q9(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {Nat.is_lt(SN(FL, FD), 1n+Arr.AR.P2(9n)) == True{} : Bool}:
  lt.ll(SN(FL, FD), Nat.add(U32.to_nat(286), U32.to_nat(30)), 1n+Arr.AR.P2(9n), SN.le(FL, FD), {==})

def TOT(+FL: Arr.D.BT, +FD: Arr.D.BT) -> U32:
  (HLv(FL) + HDv(FD) : U32)

def TOT.eq(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {(HLv(FL) + HDv(FD) : U32) == TOT(FL, FD) : U32}:
  {==}

def TOT.n(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {U32.to_nat(TOT(FL, FD)) == SN(FL, FD) : Nat}:
  +h9 = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(HLv(FL)), U32.to_nat(HDv(FD))), Arr.AR.P2(9n)), Nat.is_lt(SN(FL, FD), Arr.AR.P2(9n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(9n)), Nat.add(U32.to_nat(HLv(FL)), U32.to_nat(HDv(FD))), SN(FL, FD), SN.eq(FL, FD)), SN.p9(FL, FD))
  Equal.trans(Nat, U32.to_nat(TOT(FL, FD)), U32.to_nat((HLv(FL) + HDv(FD) : U32)), SN(FL, FD),
    Equal.cong(U32, Nat, z => U32.to_nat(z), TOT(FL, FD), (HLv(FL) + HDv(FD) : U32), Equal.sym(U32, (HLv(FL) + HDv(FD) : U32), TOT(FL, FD), TOT.eq(FL, FD))),
    Equal.trans(Nat, U32.to_nat((HLv(FL) + HDv(FD) : U32)), Nat.add(U32.to_nat(HLv(FL)), U32.to_nat(HDv(FD))), SN(FL, FD),
      Arr.BP.U.add(HLv(FL), HDv(FD), Arr.BP.lt.trans(Nat.add(U32.to_nat(HLv(FL)), U32.to_nat(HDv(FD))), Arr.AR.P2(9n), Arr.C4.Nat.up(32n, 1n), h9, Sk.p2.up(9n, 32n, {==}))),
      SN.eq(FL, FD)))

def pos.add(+x: Nat, +y: Nat, +h: {Nat.is_lt(x, 257n) == False{} : Bool}) -> {Nat.is_lt(0n, Nat.add(x, y)) == True{} : Bool}:
  match x:
    case 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, Nat.add(0n, y)) == True{} : Bool}, Equal.sym(Bool, Nat.is_lt(0n, 257n), False{}, h))
    case 1n+(+q):
      {==}

def pos.add2(+x: Nat, +y: Nat, +h: {Nat.is_lt(x, U32.to_nat(257)) == False{} : Bool}) -> {Nat.is_lt(U32.to_nat(0), Nat.add(x, y)) == True{} : Bool}:
  pos.add(x, y, h)

def TOT.pos(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {U32.is_lt(0, TOT(FL, FD)) == True{} : Bool}:
  Equal.trans(Bool, U32.is_lt(0, TOT(FL, FD)), Nat.is_lt(U32.to_nat(0), U32.to_nat(TOT(FL, FD))), True{}, ult(0, TOT(FL, FD)),
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(0), U32.to_nat(TOT(FL, FD))), Nat.is_lt(U32.to_nat(0), SN(FL, FD)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(0), z), U32.to_nat(TOT(FL, FD)), SN(FL, FD), TOT.n(FL, FD)),
      Equal.trans(Bool, Nat.is_lt(U32.to_nat(0), SN(FL, FD)), Nat.is_lt(U32.to_nat(0), Nat.add(U32.to_nat(HLv(FL)), U32.to_nat(HDv(FD)))), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(0), z), SN(FL, FD), Nat.add(U32.to_nat(HLv(FL)), U32.to_nat(HDv(FD))), Equal.sym(Nat, Nat.add(U32.to_nat(HLv(FL)), U32.to_nat(HDv(FD))), SN(FL, FD), SN.eq(FL, FD))),
        pos.add2(U32.to_nat(HLv(FL)), U32.to_nat(HDv(FD)), HL.lo(FL)))))
