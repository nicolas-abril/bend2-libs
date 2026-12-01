# Encoder dispatch (PROOF-PLAN.md, "Encoder dispatch"): df_1 and the
# df_* chain under it write stream.bend's encb of well-formed blocks. The
# dynamic path ends in encblock.bend's DYN.ok / DYN.view; this file
# discharges their hypotheses from the hufflens, header, hclen and hfc
# layers' results and states the BD lists as the HLIT / HDIST lengths sent.
import Base
import ./spec.bend as S
import ./stream.bend as St
import ./array.bend as Arr
import ./packed.bend as Pk
import ./link.bend as Lk
import ./sink.bend as Sk
import ./writer.bend as Wr
import ./hcnt.bend as K
import ./hufflens.bend as HF
import ./header.bend as H
import ./hclen.bend as HC
import ./hfc.bend as FC
import ./encblock.bend as E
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
