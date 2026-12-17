# Soundness S4 (xsd 9), the token inversion: any 48 bits or more, read
# under a block's two codes (valid tables, hblock's tbv), begin with a
# valid token's encoding (a literal, the end of block, or a copy whose
# distance + the member floor mfl is at most pos: hblock's tkC, stream's
# tkx, the checked decoders' U32 compare), or with what no valid token
# begins with (BW: no code, a symbol 286/287, 284 with extra bits 31, or a
# length whose distance part is no code, a symbol 30/31, or too far back).
# The canonical walk decides (sv1's DCW, on sf1's ub of the bits).
import Base
import ./spec.bend as S
import ./stream.bend as St
import ./rbits.bend as RB
import ./hbits.bend as B
import ./hblock.bend as Hb
import ./hcnt.bend as K
import ./fsym.bend as Fs
import ./cs4.bend as C4s
import ./lzs.bend as Lz
import ./sv1.bend as V1
import ./sf1.bend as F1
import ./cr5.bend as C5
import ./lzt.bend as T
import ./lzp.bend as LP
import ./hft.bend as Hf
import ./tables.bend as Tb
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk
import ../deflate.bend as D

# What no valid token begins with
# -------------------------------

# after a length: the distance part
type DW<-l2: List<&2, Nat>, -V3: List<&2, Bool>, -pos: U32, -mfl: U32> is Data:
  DNo{hg: {V1.gp(l2, U32.to_nat(F1.ub(15n, V3)), 15n) == True{} : Bool}}
  DBig{s: Nat, V4: List<&2, Bool>, hl: {Hb.live(l2, s) == True{} : Bool}, hb: {Nat.is_lt(s, 30n) == False{} : Bool}, hv: {V3 == S.app(S.hbits(l2, s), V4) : List<&2, Bool>}}
  DFar{dc: U32, dx: U32, V5: List<&2, Bool>, hl: {Hb.live(l2, U32.to_nat(dc)) == True{} : Bool}, hb: {Nat.is_lt(U32.to_nat(dc), 30n) == True{} : Bool}, hx: {Nat.is_lt(U32.to_nat(dx), S.p2(U32.to_nat(D.dist_extra(dc)))) == True{} : Bool}, hv: {V3 == S.app(S.hbits(l2, U32.to_nat(dc)), S.app(S.bitsn(U32.to_nat(D.dist_extra(dc)), dx), V5)) : List<&2, Bool>}, hm: {U32.is_le(((D.dist_base(dc) + dx : U32) + mfl : U32), pos) == False{} : Bool}}

# from the token's start
type BW<-l1: List<&2, Nat>, -l2: List<&2, Nat>, -V: List<&2, Bool>, -pos: U32, -mfl: U32> is Data:
  BNo{hg: {V1.gp(l1, U32.to_nat(F1.ub(15n, V)), 15n) == True{} : Bool}}
  BBig{s: Nat, V1: List<&2, Bool>, hl: {Hb.live(l1, s) == True{} : Bool}, hb: {Nat.is_lt(s, 286n) == False{} : Bool}, hv: {V == S.app(S.hbits(l1, s), V1) : List<&2, Bool>}}
  B284{V2: List<&2, Bool>, hl: {Hb.live(l1, 284n) == True{} : Bool}, hv: {V == S.app(S.hbits(l1, 284n), S.app(S.bitsn(5n, 31), V2)) : List<&2, Bool>}}
  BDst{lc: U32, lx: U32, V3: List<&2, Bool>, hc: {Nat.is_lt(U32.to_nat(lc), 29n) == True{} : Bool}, hl: {Hb.live(l1, Nat.add(257n, U32.to_nat(lc))) == True{} : Bool}, hx: {Nat.is_lt(U32.to_nat(lx), S.p2(U32.to_nat(D.len_extra(lc)))) == True{} : Bool}, hn: {Bool.not(Bool.and(U32.is_eq(lc, 27), U32.is_eq(lx, 31))) == True{} : Bool}, hv: {V == S.app(S.hbits(l1, Nat.add(257n, U32.to_nat(lc))), S.app(S.bitsn(U32.to_nat(D.len_extra(lc)), lx), V3)) : List<&2, Bool>}, dw: DW<l2, V3, pos, mfl>}

# the inversion: a valid token (V2 the bits after it, j of them left when
# V had 48 + j), or BW
type TI<-l1: List<&2, Nat>, -l2: List<&2, Nat>, -V: List<&2, Bool>, -os: List<&2, U32>, -pos: U32, -mfl: U32, -Mn: Nat, -j: Nat> is Data:
  ILit{b: U32, V2: List<&2, Bool>, hw: {Hb.tkL(l1, b) == True{} : Bool}, hv: {V == S.app(S.hbits(l1, U32.to_nat(b)), V2) : List<&2, Bool>}, hR: {Nat.is_lt(S.blen(V2), j) == False{} : Bool}}
  IEnd{V2: List<&2, Bool>, hl: {Hb.live(l1, 256n) == True{} : Bool}, hv: {V == S.app(S.hbits(l1, 256n), V2) : List<&2, Bool>}, hR: {Nat.is_lt(S.blen(V2), j) == False{} : Bool}}
  ICopy{lc: U32, lx: U32, dc: U32, dx: U32, V2: List<&2, Bool>, hw: {Hb.tkC(l1, l2, lc, lx, dc, dx, os) == True{} : Bool}, hx: {Bool.not(Bool.and(U32.is_eq(lc, 27), U32.is_eq(lx, 31))) == True{} : Bool}, hm: {U32.is_le(((D.dist_base(dc) + dx : U32) + mfl : U32), pos) == True{} : Bool}, hM: {Nat.is_lt(Mn, St.tdist(dc, dx)) == False{} : Bool}, hv: {V == S.app(St.enct(l1, l2, St.TC{lc, lx, dc, dx}), V2) : List<&2, Bool>}, hR: {Nat.is_lt(S.blen(V2), j) == False{} : Bool}}
  IBad{w: BW<l1, l2, V, pos, mfl>}

# Small facts
# -----------

# tbv's parts: the lengths are valid, at most 512 of them
def TBV(+dl: Nat, +Lt: Arr.D.BT, +l: List<&2, Nat>, +nU: U32, +Q: Nat, +ht: {Hb.tbv(dl, Lt, l, nU, Q) == True{} : Bool}) -> {Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)), Bool.and(Nat.is_eq(U32.to_nat(nU), S.lenl(l)), S.hvalid(l, Q))) == True{} : Bool}:
  +a1 = Arr.BP.and.r(Nat.is_lt(dl, 32n), Bool.and(Arr.AR.perf(dl, Lt), Bool.and(K.mirr(dl, Lt, l, 0n), Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)), Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)), Bool.and(Nat.is_eq(U32.to_nat(nU), S.lenl(l)), S.hvalid(l, Q)))))), ht)
  +a2 = Arr.BP.and.r(Arr.AR.perf(dl, Lt), Bool.and(K.mirr(dl, Lt, l, 0n), Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)), Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)), Bool.and(Nat.is_eq(U32.to_nat(nU), S.lenl(l)), S.hvalid(l, Q))))), a1)
  +a3 = Arr.BP.and.r(K.mirr(dl, Lt, l, 0n), Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)), Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)), Bool.and(Nat.is_eq(U32.to_nat(nU), S.lenl(l)), S.hvalid(l, Q)))), a2)
  Arr.BP.and.r(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)), Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)), Bool.and(Nat.is_eq(U32.to_nat(nU), S.lenl(l)), S.hvalid(l, Q))), a3)

def TB9(+dl: Nat, +Lt: Arr.D.BT, +l: List<&2, Nat>, +nU: U32, +Q: Nat, +ht: {Hb.tbv(dl, Lt, l, nU, Q) == True{} : Bool}) -> {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}:
  Arr.BP.and.l(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)), Bool.and(Nat.is_eq(U32.to_nat(nU), S.lenl(l)), S.hvalid(l, Q)), TBV(dl, Lt, l, nU, Q, ht))

def TBH(+dl: Nat, +Lt: Arr.D.BT, +l: List<&2, Nat>, +nU: U32, +Q: Nat, +ht: {Hb.tbv(dl, Lt, l, nU, Q) == True{} : Bool}) -> {S.hvalid(l, Q) == True{} : Bool}:
  Arr.BP.and.r(Nat.is_eq(U32.to_nat(nU), S.lenl(l)), S.hvalid(l, Q), Arr.BP.and.r(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)), Bool.and(Nat.is_eq(U32.to_nat(nU), S.lenl(l)), S.hvalid(l, Q)), TBV(dl, Lt, l, nU, Q, ht)))

def TB10(+dl: Nat, +Lt: Arr.D.BT, +l: List<&2, Nat>, +nU: U32, +Q: Nat, +ht: {Hb.tbv(dl, Lt, l, nU, Q) == True{} : Bool}) -> {Nat.is_lt(S.lenl(l), Arr.AR.P2(10n)) == True{} : Bool}:
  Nt.le.lt(S.lenl(l), Arr.AR.P2(9n), Arr.AR.P2(10n), TB9(dl, Lt, l, nU, Q, ht), Arr.AR.p2.lt(9n, 10n, {==}))

# a symbol with a code is live
def LIVE(+l: List<&2, Nat>, +s: Nat, +K: Nat, +hs: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, +hL: {S.nth(l, s) == 1n+K : Nat}) -> {Hb.live(l, s) == True{} : Bool}:
  Arr.BP.and.mk(Nat.is_lt(s, S.lenl(l)), Bool.not(Nat.is_eq(S.nth(l, s), 0n)), hs, Equal.cong(Nat, Bool, z => Bool.not(Nat.is_eq(z, 0n)), S.nth(l, s), 1n+K, hL))

# the bits begin with what the 15 ub bits begin with
def SPL(+V: List<&2, Bool>, +hV: {Nat.is_lt(S.blen(V), 15n) == False{} : Bool}, +A: List<&2, Bool>, +R: List<&2, Bool>, +hb: {S.bitsn(15n, F1.ub(15n, V)) == S.app(A, R) : List<&2, Bool>}) -> {V == S.app(A, S.app(R, F1.dpb(15n, V))) : List<&2, Bool>}:
  +e1 : {F1.tkb(15n, V) == S.app(A, R) : List<&2, Bool>} = Equal.trans(List<&2, Bool>, F1.tkb(15n, V), S.bitsn(15n, F1.ub(15n, V)), S.app(A, R), Equal.sym(List<&2, Bool>, S.bitsn(15n, F1.ub(15n, V)), F1.tkb(15n, V), F1.UB(15n, V, {==}, hV)), hb)
  Equal.trans(List<&2, Bool>, V, S.app(F1.tkb(15n, V), F1.dpb(15n, V)), S.app(A, S.app(R, F1.dpb(15n, V))), Equal.sym(List<&2, Bool>, S.app(F1.tkb(15n, V), F1.dpb(15n, V)), V, F1.TD(15n, V)), Equal.trans(List<&2, Bool>, S.app(F1.tkb(15n, V), F1.dpb(15n, V)), S.app(S.app(A, R), F1.dpb(15n, V)), S.app(A, S.app(R, F1.dpb(15n, V))), Equal.cong(List<&2, Bool>, List<&2, Bool>, z => S.app(z, F1.dpb(15n, V)), F1.tkb(15n, V), S.app(A, R), e1), RB.app.assoc(A, R, F1.dpb(15n, V))))

# lengths: V = A ++ R with |A| <= k
def LBL(+V: List<&2, Bool>, +A: List<&2, Bool>, +R: List<&2, Bool>, +hv: {V == S.app(A, R) : List<&2, Bool>}) -> {S.blen(V) == Nat.add(S.blen(A), S.blen(R)) : Nat}:
  Equal.trans(Nat, S.blen(V), S.blen(S.app(A, R)), Nat.add(S.blen(A), S.blen(R)), Equal.cong(List<&2, Bool>, Nat, z => S.blen(z), V, S.app(A, R), hv), RB.app.len(A, R))

# |V| <= k + |R|
def LENU(+V: List<&2, Bool>, +A: List<&2, Bool>, +R: List<&2, Bool>, +k: Nat, +hv: {V == S.app(A, R) : List<&2, Bool>}, +hA: {Nat.is_lt(S.blen(A), 1n+k) == True{} : Bool}) -> {Nat.is_lt(S.blen(V), Nat.add(1n+k, S.blen(R))) == True{} : Bool}:
  Nt.lt.rw(S.blen(V), Nat.add(S.blen(A), S.blen(R)), Nat.add(1n+k, S.blen(R)), LBL(V, A, R, hv), Nt.add.le.l(S.blen(A), k, S.blen(R), hA))

def ADDLT(a: Nat, +m: Nat, +j: Nat) -> {Nat.is_lt(Nat.add(a, m), Nat.add(a, j)) == Nat.is_lt(m, j) : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      ADDLT(p, m, j)

def LENR.c(c: Bool, +V: List<&2, Bool>, +A: List<&2, Bool>, +R: List<&2, Bool>, +k: Nat, +j: Nat, +hv: {V == S.app(A, R) : List<&2, Bool>}, +hA: {Nat.is_lt(S.blen(A), 1n+k) == True{} : Bool}, +hV: {Nat.is_lt(S.blen(V), Nat.add(k, j)) == False{} : Bool}, +e: {Nat.is_lt(S.blen(R), j) == c : Bool}) -> {Nat.is_lt(S.blen(R), j) == False{} : Bool}:
  match c:
    case False{}:
      e
    case True{}:
      +h1 : {Nat.is_lt(Nat.add(S.blen(A), S.blen(R)), 1n+Nat.add(k, S.blen(R))) == True{} : Bool} = Nt.add.le.l(S.blen(A), k, S.blen(R), hA)
      +h2 : {Nat.is_lt(Nat.add(k, S.blen(R)), Nat.add(k, j)) == True{} : Bool} = Equal.trans(Bool, Nat.is_lt(Nat.add(k, S.blen(R)), Nat.add(k, j)), Nat.is_lt(S.blen(R), j), True{}, ADDLT(k, S.blen(R), j), e)
      +h3 : {Nat.is_lt(S.blen(V), Nat.add(k, j)) == True{} : Bool} = Nt.lt.rw(S.blen(V), Nat.add(S.blen(A), S.blen(R)), Nat.add(k, j), LBL(V, A, R, hv), Nt.le.lt(Nat.add(S.blen(A), S.blen(R)), Nat.add(k, S.blen(R)), Nat.add(k, j), h1, h2))
      Arr.C1.Bool.clash.ft({Nat.is_lt(S.blen(R), j) == False{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(S.blen(V), Nat.add(k, j)), True{}, Equal.sym(Bool, Nat.is_lt(S.blen(V), Nat.add(k, j)), False{}, hV), h3))

# |R| >= j when |V| >= k + j
def LENR(+V: List<&2, Bool>, +A: List<&2, Bool>, +R: List<&2, Bool>, +k: Nat, +j: Nat, +hv: {V == S.app(A, R) : List<&2, Bool>}, +hA: {Nat.is_lt(S.blen(A), 1n+k) == True{} : Bool}, +hV: {Nat.is_lt(S.blen(V), Nat.add(k, j)) == False{} : Bool}) -> {Nat.is_lt(S.blen(R), j) == False{} : Bool}:
  LENR.c(Nat.is_lt(S.blen(R), j), V, A, R, k, j, hv, hA, hV, {==})

# a code is at most 15 bits
def HB15(+l: List<&2, Nat>, +s: Nat, +K: Nat, +hL: {S.nth(l, s) == 1n+K : Nat}, +hK: {Nat.is_lt(K, 15n) == True{} : Bool}) -> {Nat.is_lt(S.blen(S.hbits(l, s)), 16n) == True{} : Bool}:
  Nt.lt.rw(S.blen(S.hbits(l, s)), 1n+K, 16n, Equal.trans(Nat, S.blen(S.hbits(l, s)), S.nth(l, s), 1n+K, Fs.BHL(l, s), hL), hK)

# x >= 1 + k gives x >= k
def NLS.c(c: Bool, +x: Nat, +k: Nat, +h: {Nat.is_lt(x, 1n+k) == False{} : Bool}, +e: {Nat.is_lt(x, k) == c : Bool}) -> {Nat.is_lt(x, k) == False{} : Bool}:
  match c:
    case False{}:
      e
    case True{}:
      Arr.C1.Bool.clash.ft({Nat.is_lt(x, k) == False{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(x, 1n+k), True{}, Equal.sym(Bool, Nat.is_lt(x, 1n+k), False{}, h), Nt.lt.succ(x, k, e)))

def NLS(+x: Nat, +k: Nat, +h: {Nat.is_lt(x, 1n+k) == False{} : Bool}) -> {Nat.is_lt(x, k) == False{} : Bool}:
  NLS.c(Nat.is_lt(x, k), x, k, h, {==})

# x >= a + j gives x >= j
def GEW(+x: Nat, a: Nat, +j: Nat, +h: {Nat.is_lt(x, Nat.add(a, j)) == False{} : Bool}) -> {Nat.is_lt(x, j) == False{} : Bool}:
  match a:
    case 0n:
      h
    case 1n+(+p):
      GEW(x, p, j, NLS(x, Nat.add(p, j), h))

def Z1(X: Nat, +h: {Nat.is_lt(X, 1n) == True{} : Bool}) -> {Nat.is_eq(X, 0n) == True{} : Bool}:
  match X:
    case 0n:
      {==}
    case 1n+(+p):
      Arr.C1.Bool.clash.ft({Nat.is_eq(1n+p, 0n) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(p, 0n), True{}, Equal.sym(Bool, Nat.is_lt(p, 0n), False{}, Arr.V.Lt.no0(p)), h))

# a byte has nothing above bit 8 (dft's SH8)
def SH8(+b: U32, +h: {Nat.is_lt(U32.to_nat(b), Arr.AR.P2(8n)) == True{} : Bool}) -> {U32.is_eq(U32.shrn(b, 8n), 0) == True{} : Bool}:
  +x = U32.shrn(b, 8n)
  Equal.trans(Bool, U32.is_eq(x, 0), Nat.is_eq(U32.to_nat(x), U32.to_nat(0)), True{}, Equal.sym(Bool, Nat.is_eq(U32.to_nat(x), U32.to_nat(0)), U32.is_eq(x, 0), Tb.u.eq(x, 0)), Z1(U32.to_nat(x), T.shrn.lt(8n, b, 0n, h)))

# a small number as a U32
def UFN(+m: Nat, +k: Nat, +hk: {Nat.is_lt(k, 32n) == True{} : Bool}, +h: {Nat.is_lt(m, S.p2(k)) == True{} : Bool}) -> {U32.to_nat(U32.from_nat(m)) == m : Nat}:
  C5.tn.fn(m, Arr.C4.Nat.up(32n, 1n), {==}, F1.U32B(m, k, hk, h))

# a + c < b + c is a < b
def ADDLR(+a: Nat, +b: Nat, +c: Nat) -> {Nat.is_lt(Nat.add(a, c), Nat.add(b, c)) == Nat.is_lt(a, b) : Bool}:
  +e1 : {Nat.is_lt(Nat.add(a, c), Nat.add(b, c)) == Nat.is_lt(Nat.add(c, a), Nat.add(b, c)) : Bool} = Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.add(b, c)), Nat.add(a, c), Nat.add(c, a), Nt.add.comm(a, c))
  +e2 : {Nat.is_lt(Nat.add(c, a), Nat.add(b, c)) == Nat.is_lt(Nat.add(c, a), Nat.add(c, b)) : Bool} = Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(c, a), z), Nat.add(b, c), Nat.add(c, b), Nt.add.comm(b, c))
  Equal.trans(Bool, Nat.is_lt(Nat.add(a, c), Nat.add(b, c)), Nat.is_lt(Nat.add(c, a), Nat.add(c, b)), Nat.is_lt(a, b), Equal.trans(Bool, Nat.is_lt(Nat.add(a, c), Nat.add(b, c)), Nat.is_lt(Nat.add(c, a), Nat.add(b, c)), Nat.is_lt(Nat.add(c, a), Nat.add(c, b)), e1, e2), ADDLT(c, a, b))

# below 2^k, k < 32: a U32's range (k kept abstract: a literal k makes the
# checker expand both powers)
def U32P(+x: Nat, +k: Nat, +hk: {Nat.is_lt(k, 32n) == True{} : Bool}, +h: {Nat.is_lt(x, Arr.AR.P2(k)) == True{} : Bool}) -> {Nat.is_lt(x, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  Arr.BP.lt.trans(x, Arr.AR.P2(k), Arr.C4.Nat.up(32n, 1n), h, Nt.p2up(k, 32n, hk))

# a sum below 2^32
def UADD(+a: U32, +b: U32, +h: {Nat.is_lt(Nat.add(U32.to_nat(a), U32.to_nat(b)), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {U32.to_nat((a + b : U32)) == Nat.add(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  Arr.BP.U.add(a, b, h)

# A distance code below 30 and its extra bits: the distance is below 32770
def DE32(+dc: U32, +hdc: {Nat.is_lt(U32.to_nat(dc), 30n) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(D.dist_extra(dc)), 32n) == True{} : Bool}:
  Arr.BP.lt.trans(U32.to_nat(D.dist_extra(dc)), 14n, 32n, Hb.dcok(dc, hdc), {==})

def TDB(+dc: U32, +dx: U32, +hdc: {Nat.is_lt(U32.to_nat(dc), 30n) == True{} : Bool}, +hdx: {Nat.is_lt(U32.to_nat(dx), S.p2(U32.to_nat(D.dist_extra(dc)))) == True{} : Bool}) -> {Nat.is_lt(Nat.add(U32.to_nat(D.dist_base(dc)), U32.to_nat(dx)), 32770n) == True{} : Bool}:
  +de = U32.to_nat(D.dist_extra(dc))
  +bb = U32.to_nat(D.dist_base(dc))
  +hk : {U32.to_nat(U32.shln(1, de)) == S.p2(de) : Nat} = Fs.KP(de, U32.shln(1, de), DE32(dc, hdc), {==})
  +db : {Nat.is_lt(Nat.add(bb, S.p2(de)), 32770n) == True{} : Bool} = Nt.lt.rw(Nat.add(bb, S.p2(de)), Nat.add(bb, U32.to_nat(U32.shln(1, de))), 32770n, Equal.cong(Nat, Nat, z => Nat.add(bb, z), S.p2(de), U32.to_nat(U32.shln(1, de)), Equal.sym(Nat, U32.to_nat(U32.shln(1, de)), S.p2(de), hk)), Lz.dbB(dc, U32.to_nat(dc), {==}, hdc))
  +h1 : {Nat.is_lt(Nat.add(bb, U32.to_nat(dx)), Nat.add(bb, S.p2(de))) == True{} : Bool} = Equal.trans(Bool, Nat.is_lt(Nat.add(bb, U32.to_nat(dx)), Nat.add(bb, S.p2(de))), Nat.is_lt(U32.to_nat(dx), S.p2(de)), True{}, ADDLT(bb, U32.to_nat(dx), S.p2(de)), hdx)
  Arr.BP.lt.trans(Nat.add(bb, U32.to_nat(dx)), Nat.add(bb, S.p2(de)), 32770n, h1, db)

def TDN(+dc: U32, +dx: U32, +hdc: {Nat.is_lt(U32.to_nat(dc), 30n) == True{} : Bool}, +hdx: {Nat.is_lt(U32.to_nat(dx), S.p2(U32.to_nat(D.dist_extra(dc)))) == True{} : Bool}) -> {U32.to_nat((D.dist_base(dc) + dx : U32)) == St.tdist(dc, dx) : Nat}:
  +h16 = Arr.BP.lt.trans(Nat.add(U32.to_nat(D.dist_base(dc)), U32.to_nat(dx)), 32770n, Arr.AR.P2(16n), TDB(dc, dx, hdc, hdx), {==})
  LP.add.ok(16n, {==}, D.dist_base(dc), dx, U32.to_nat(D.dist_base(dc)), U32.to_nat(dx), {==}, {==}, h16)

# a + b below 2^(k+1) (k kept abstract: the checker would expand 2^31)
def SUMK(+k: Nat, +a: Nat, +b: Nat, +ha: {Nat.is_lt(a, Arr.AR.P2(k)) == True{} : Bool}, +hb: {Nat.is_lt(Arr.AR.P2(k), b) == False{} : Bool}) -> {Nat.is_lt(Nat.add(a, b), Arr.C4.Nat.up(1n+k, 1n)) == True{} : Bool}:
  Hf.add2(a, b, Arr.AR.P2(k), ha, hb)

# the member floor is at most pos
def MFP(+pos: U32, +mfl: U32, +Mn: Nat, +os: List<&2, U32>, +hP: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hMl: {Pk.lenn(os) == Nat.add(Mn, U32.to_nat(mfl)) : Nat}, +hPB: {Nat.is_lt(U32.to_nat(pos), Arr.AR.P2(31n)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(mfl), 1n+U32.to_nat(pos)) == True{} : Bool}:
  +ep : {U32.to_nat(pos) == Nat.add(Mn, U32.to_nat(mfl)) : Nat} = Equal.trans(Nat, U32.to_nat(pos), Pk.lenn(os), Nat.add(Mn, U32.to_nat(mfl)), hP, hMl)
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(mfl), 1n+U32.to_nat(pos)), Nat.is_lt(U32.to_nat(mfl), 1n+Nat.add(Mn, U32.to_nat(mfl))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(mfl), 1n+z), U32.to_nat(pos), Nat.add(Mn, U32.to_nat(mfl)), ep), Nt.le.addl(Mn, U32.to_nat(mfl)))

# the compared sum: no wrap
def XN(+pos: U32, +mfl: U32, +Mn: Nat, +os: List<&2, U32>, +hP: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hMl: {Pk.lenn(os) == Nat.add(Mn, U32.to_nat(mfl)) : Nat}, +hPB: {Nat.is_lt(U32.to_nat(pos), Arr.AR.P2(31n)) == True{} : Bool}, +dc: U32, +dx: U32, +hdc: {Nat.is_lt(U32.to_nat(dc), 30n) == True{} : Bool}, +hdx: {Nat.is_lt(U32.to_nat(dx), S.p2(U32.to_nat(D.dist_extra(dc)))) == True{} : Bool}) -> {U32.to_nat(((D.dist_base(dc) + dx : U32) + mfl : U32)) == Nat.add(St.tdist(dc, dx), U32.to_nat(mfl)) : Nat}:
  +T = Nat.add(U32.to_nat(D.dist_base(dc)), U32.to_nat(dx))
  +m = U32.to_nat(mfl)
  +hT16 = Arr.BP.lt.trans(T, 32770n, Arr.AR.P2(16n), TDB(dc, dx, hdc, hdx), {==})
  +hT31 = Arr.BP.lt.trans(T, Arr.AR.P2(16n), Arr.AR.P2(31n), hT16, Arr.AR.p2.lt(16n, 31n, {==}))
  +hb = Nt.le.nlt(T, Arr.AR.P2(31n), Nt.lt.succ(T, Arr.AR.P2(31n), hT31))
  +hm = Nt.lelt(m, U32.to_nat(pos), Arr.AR.P2(31n), MFP(pos, mfl, Mn, os, hP, hMl, hPB), hPB)
  +h2 = SUMK(31n, m, T, hm, hb)
  +eT : {Nat.add(U32.to_nat((D.dist_base(dc) + dx : U32)), m) == Nat.add(T, m) : Nat} = Equal.cong(Nat, Nat, z => Nat.add(z, m), U32.to_nat((D.dist_base(dc) + dx : U32)), T, TDN(dc, dx, hdc, hdx))
  +eS : {Nat.add(U32.to_nat((D.dist_base(dc) + dx : U32)), m) == Nat.add(m, T) : Nat} = Equal.trans(Nat, Nat.add(U32.to_nat((D.dist_base(dc) + dx : U32)), m), Nat.add(T, m), Nat.add(m, T), eT, Nt.add.comm(T, m))
  +hu = Nt.lt.rw(Nat.add(U32.to_nat((D.dist_base(dc) + dx : U32)), m), Nat.add(m, T), Arr.C4.Nat.up(32n, 1n), eS, h2)
  Equal.trans(Nat, U32.to_nat(((D.dist_base(dc) + dx : U32) + mfl : U32)), Nat.add(U32.to_nat((D.dist_base(dc) + dx : U32)), m), Nat.add(T, m), UADD((D.dist_base(dc) + dx : U32), mfl, hu), eT)

# the floor compare passed: the copy reaches no further back than the
# member's Mn bytes
def CPM(+pos: U32, +mfl: U32, +Mn: Nat, +os: List<&2, U32>, +hP: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hMl: {Pk.lenn(os) == Nat.add(Mn, U32.to_nat(mfl)) : Nat}, +hPB: {Nat.is_lt(U32.to_nat(pos), Arr.AR.P2(31n)) == True{} : Bool}, +dc: U32, +dx: U32, +hdc: {Nat.is_lt(U32.to_nat(dc), 30n) == True{} : Bool}, +hdx: {Nat.is_lt(U32.to_nat(dx), S.p2(U32.to_nat(D.dist_extra(dc)))) == True{} : Bool}, +hm: {U32.is_le(((D.dist_base(dc) + dx : U32) + mfl : U32), pos) == True{} : Bool}) -> {Nat.is_lt(Mn, St.tdist(dc, dx)) == False{} : Bool}:
  +X = ((D.dist_base(dc) + dx : U32) + mfl : U32)
  +T = St.tdist(dc, dx)
  +m = U32.to_nat(mfl)
  +h1 : {Nat.is_lt(U32.to_nat(pos), U32.to_nat(X)) == False{} : Bool} = Nt.not.t(Nat.is_lt(U32.to_nat(pos), U32.to_nat(X)), Equal.trans(Bool, True{}, U32.is_le(X, pos), Bool.not(Nat.is_lt(U32.to_nat(pos), U32.to_nat(X))), Equal.sym(Bool, U32.is_le(X, pos), True{}, hm), Arr.BP.U.le(X, pos)))
  +ep : {U32.to_nat(pos) == Nat.add(Mn, m) : Nat} = Equal.trans(Nat, U32.to_nat(pos), Pk.lenn(os), Nat.add(Mn, m), hP, hMl)
  +e1 : {Nat.is_lt(U32.to_nat(pos), U32.to_nat(X)) == Nat.is_lt(Nat.add(Mn, m), Nat.add(T, m)) : Bool} = Equal.trans(Bool, Nat.is_lt(U32.to_nat(pos), U32.to_nat(X)), Nat.is_lt(Nat.add(Mn, m), U32.to_nat(X)), Nat.is_lt(Nat.add(Mn, m), Nat.add(T, m)), Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(X)), U32.to_nat(pos), Nat.add(Mn, m), ep), Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(Mn, m), z), U32.to_nat(X), Nat.add(T, m), XN(pos, mfl, Mn, os, hP, hMl, hPB, dc, dx, hdc, hdx)))
  Equal.trans(Bool, Nat.is_lt(Mn, T), Nat.is_lt(U32.to_nat(pos), U32.to_nat(X)), False{}, Equal.trans(Bool, Nat.is_lt(Mn, T), Nat.is_lt(Nat.add(Mn, m), Nat.add(T, m)), Nat.is_lt(U32.to_nat(pos), U32.to_nat(X)), Equal.sym(Bool, Nat.is_lt(Nat.add(Mn, m), Nat.add(T, m)), Nat.is_lt(Mn, T), ADDLR(Mn, T, m)), Equal.sym(Bool, Nat.is_lt(U32.to_nat(pos), U32.to_nat(X)), Nat.is_lt(Nat.add(Mn, m), Nat.add(T, m)), e1)), h1)

# then also no further back than the window
def CPO(+os: List<&2, U32>, +mfl: U32, +Mn: Nat, +hMl: {Pk.lenn(os) == Nat.add(Mn, U32.to_nat(mfl)) : Nat}, +T: Nat, +hM: {Nat.is_lt(Mn, T) == False{} : Bool}) -> {Bool.not(Nat.is_lt(Pk.lenn(os), T)) == True{} : Bool}:
  +m = U32.to_nat(mfl)
  +h1 : {Nat.is_lt(Mn, 1n+Nat.add(Mn, m)) == True{} : Bool} = Equal.trans(Bool, Nat.is_lt(Mn, 1n+Nat.add(Mn, m)), Nat.is_lt(Mn, 1n+Nat.add(m, Mn)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Mn, 1n+z), Nat.add(Mn, m), Nat.add(m, Mn), Nt.add.comm(Mn, m)), Nt.le.addl(m, Mn))
  +h2 : {Nat.is_lt(Mn, 1n+Pk.lenn(os)) == True{} : Bool} = Equal.trans(Bool, Nat.is_lt(Mn, 1n+Pk.lenn(os)), Nat.is_lt(Mn, 1n+Nat.add(Mn, m)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Mn, 1n+z), Pk.lenn(os), Nat.add(Mn, m), hMl), h1)
  +h3 : {Nat.is_lt(Pk.lenn(os), T) == False{} : Bool} = Nt.le.nlt(T, Pk.lenn(os), Nt.le.trans(T, Mn, Pk.lenn(os), Nt.ge.lt(Mn, T, hM), h2))
  Equal.cong(Bool, Bool, z => Bool.not(z), Nat.is_lt(Pk.lenn(os), T), False{}, h3)

# x >= k + j and d <= k: x >= d
def GEK(+x: Nat, +d: Nat, +k: Nat, +j: Nat, +hd: {Nat.is_lt(d, 1n+k) == True{} : Bool}, +hx: {Nat.is_lt(x, Nat.add(k, j)) == False{} : Bool}) -> {Nat.is_lt(x, d) == False{} : Bool}:
  +hx2 : {Nat.is_lt(x, Nat.add(j, k)) == False{} : Bool} = Equal.trans(Bool, Nat.is_lt(x, Nat.add(j, k)), Nat.is_lt(x, Nat.add(k, j)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(x, z), Nat.add(j, k), Nat.add(k, j), Nt.add.comm(j, k)), hx)
  +h0 = GEW(x, j, k, hx2)
  Nt.le.nlt(d, x, Nt.le.trans(d, k, x, hd, Nt.ge.lt(x, k, h0)))

# a copy's bits regrouped
def CA(+h1: List<&2, Bool>, +b1: List<&2, Bool>, +h2: List<&2, Bool>, +b2: List<&2, Bool>, +R: List<&2, Bool>) -> {S.app(h1, S.app(b1, S.app(h2, S.app(b2, R)))) == S.app(S.app(h1, S.app(b1, S.app(h2, b2))), R) : List<&2, Bool>}:
  +e3 = RB.app.assoc(h2, b2, R)
  +e2 = Equal.trans(List<&2, Bool>, S.app(S.app(b1, S.app(h2, b2)), R), S.app(b1, S.app(S.app(h2, b2), R)), S.app(b1, S.app(h2, S.app(b2, R))), RB.app.assoc(b1, S.app(h2, b2), R), Equal.cong(List<&2, Bool>, List<&2, Bool>, z => S.app(b1, z), S.app(S.app(h2, b2), R), S.app(h2, S.app(b2, R)), e3))
  +e1 = Equal.trans(List<&2, Bool>, S.app(S.app(h1, S.app(b1, S.app(h2, b2))), R), S.app(h1, S.app(S.app(b1, S.app(h2, b2)), R)), S.app(h1, S.app(b1, S.app(h2, S.app(b2, R)))), RB.app.assoc(h1, S.app(b1, S.app(h2, b2)), R), Equal.cong(List<&2, Bool>, List<&2, Bool>, z => S.app(h1, z), S.app(S.app(b1, S.app(h2, b2)), R), S.app(b1, S.app(h2, S.app(b2, R))), e2))
  Equal.sym(List<&2, Bool>, S.app(S.app(h1, S.app(b1, S.app(h2, b2))), R), S.app(h1, S.app(b1, S.app(h2, S.app(b2, R)))), e1)

# The inversion, from the distance's floor compare back to the token's start
# ---------------------------------------------------------------------------

def DST.c(c: Bool, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +os: List<&2, U32>, +pos: U32, +mfl: U32, +Mn: Nat, +hP: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hMl: {Pk.lenn(os) == Nat.add(Mn, U32.to_nat(mfl)) : Nat}, +hPB: {Nat.is_lt(U32.to_nat(pos), Arr.AR.P2(31n)) == True{} : Bool}, +j: Nat, +V: List<&2, Bool>, +lc: U32, +lx: U32, +V3: List<&2, Bool>, +hc: {Nat.is_lt(U32.to_nat(lc), 29n) == True{} : Bool}, +hl: {Hb.live(l1, Nat.add(257n, U32.to_nat(lc))) == True{} : Bool}, +hxl: {Nat.is_lt(U32.to_nat(lx), S.p2(U32.to_nat(D.len_extra(lc)))) == True{} : Bool}, +hn: {Bool.not(Bool.and(U32.is_eq(lc, 27), U32.is_eq(lx, 31))) == True{} : Bool}, +hv: {V == S.app(S.hbits(l1, Nat.add(257n, U32.to_nat(lc))), S.app(S.bitsn(U32.to_nat(D.len_extra(lc)), lx), V3)) : List<&2, Bool>}, +dc: U32, +dx: U32, +V5: List<&2, Bool>, +hdc: {Nat.is_lt(U32.to_nat(dc), 30n) == True{} : Bool}, +hld: {Hb.live(l2, U32.to_nat(dc)) == True{} : Bool}, +hdx: {Nat.is_lt(U32.to_nat(dx), S.p2(U32.to_nat(D.dist_extra(dc)))) == True{} : Bool}, +hv3: {V3 == S.app(S.hbits(l2, U32.to_nat(dc)), S.app(S.bitsn(U32.to_nat(D.dist_extra(dc)), dx), V5)) : List<&2, Bool>}, +hR: {Nat.is_lt(S.blen(V5), j) == False{} : Bool}, +e: {U32.is_le(((D.dist_base(dc) + dx : U32) + mfl : U32), pos) == c : Bool}) -> TI<l1, l2, V, os, pos, mfl, Mn, j>:
  match c:
    case False{}:
      IBad{BDst{lc, lx, V3, hc, hl, hxl, hn, hv, DFar{dc, dx, V5, hld, hdc, hdx, hv3, e}}}
    case True{}:
      +hM = CPM(pos, mfl, Mn, os, hP, hMl, hPB, dc, dx, hdc, hdx, e)
      +hO = CPO(os, mfl, Mn, hMl, St.tdist(dc, dx), hM)
      +w6 = Arr.BP.and.mk(Hb.live(l2, U32.to_nat(dc)), Bool.not(Nat.is_lt(Pk.lenn(os), St.tdist(dc, dx))), hld, hO)
      +w5 = Arr.BP.and.mk(Hb.live(l1, Nat.add(257n, U32.to_nat(lc))), Bool.and(Hb.live(l2, U32.to_nat(dc)), Bool.not(Nat.is_lt(Pk.lenn(os), St.tdist(dc, dx)))), hl, w6)
      +w4 = Arr.BP.and.mk(Nat.is_lt(U32.to_nat(dx), S.p2(U32.to_nat(D.dist_extra(dc)))), Bool.and(Hb.live(l1, Nat.add(257n, U32.to_nat(lc))), Bool.and(Hb.live(l2, U32.to_nat(dc)), Bool.not(Nat.is_lt(Pk.lenn(os), St.tdist(dc, dx))))), hdx, w5)
      +w3 = Arr.BP.and.mk(Nat.is_lt(U32.to_nat(lx), S.p2(U32.to_nat(D.len_extra(lc)))), Bool.and(Nat.is_lt(U32.to_nat(dx), S.p2(U32.to_nat(D.dist_extra(dc)))), Bool.and(Hb.live(l1, Nat.add(257n, U32.to_nat(lc))), Bool.and(Hb.live(l2, U32.to_nat(dc)), Bool.not(Nat.is_lt(Pk.lenn(os), St.tdist(dc, dx)))))), hxl, w4)
      +w2 = Arr.BP.and.mk(Nat.is_lt(U32.to_nat(dc), 30n), Bool.and(Nat.is_lt(U32.to_nat(lx), S.p2(U32.to_nat(D.len_extra(lc)))), Bool.and(Nat.is_lt(U32.to_nat(dx), S.p2(U32.to_nat(D.dist_extra(dc)))), Bool.and(Hb.live(l1, Nat.add(257n, U32.to_nat(lc))), Bool.and(Hb.live(l2, U32.to_nat(dc)), Bool.not(Nat.is_lt(Pk.lenn(os), St.tdist(dc, dx))))))), hdc, w3)
      +hw : {Hb.tkC(l1, l2, lc, lx, dc, dx, os) == True{} : Bool} = Arr.BP.and.mk(Nat.is_lt(U32.to_nat(lc), 29n), Bool.and(Nat.is_lt(U32.to_nat(dc), 30n), Bool.and(Nat.is_lt(U32.to_nat(lx), S.p2(U32.to_nat(D.len_extra(lc)))), Bool.and(Nat.is_lt(U32.to_nat(dx), S.p2(U32.to_nat(D.dist_extra(dc)))), Bool.and(Hb.live(l1, Nat.add(257n, U32.to_nat(lc))), Bool.and(Hb.live(l2, U32.to_nat(dc)), Bool.not(Nat.is_lt(Pk.lenn(os), St.tdist(dc, dx)))))))), hc, w2)
      +H1 = S.hbits(l1, Nat.add(257n, U32.to_nat(lc)))
      +B1 = S.bitsn(U32.to_nat(D.len_extra(lc)), lx)
      +H2 = S.hbits(l2, U32.to_nat(dc))
      +B2 = S.bitsn(U32.to_nat(D.dist_extra(dc)), dx)
      +ev1 = Equal.trans(List<&2, Bool>, V, S.app(H1, S.app(B1, V3)), S.app(H1, S.app(B1, S.app(H2, S.app(B2, V5)))), hv, Equal.cong(List<&2, Bool>, List<&2, Bool>, z => S.app(H1, S.app(B1, z)), V3, S.app(H2, S.app(B2, V5)), hv3))
      +hvv : {V == S.app(St.enct(l1, l2, St.TC{lc, lx, dc, dx}), V5) : List<&2, Bool>} = Equal.trans(List<&2, Bool>, V, S.app(H1, S.app(B1, S.app(H2, S.app(B2, V5)))), S.app(S.app(H1, S.app(B1, S.app(H2, B2))), V5), ev1, CA(H1, B1, H2, B2, V5))
      ICopy{lc, lx, dc, dx, V5, hw, hn, e, hM, hvv, hR}

def DSD(+dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +os: List<&2, U32>, +pos: U32, +mfl: U32, +Mn: Nat, +hP: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hMl: {Pk.lenn(os) == Nat.add(Mn, U32.to_nat(mfl)) : Nat}, +hPB: {Nat.is_lt(U32.to_nat(pos), Arr.AR.P2(31n)) == True{} : Bool}, +j: Nat, +V: List<&2, Bool>, +lc: U32, +lx: U32, +V3: List<&2, Bool>, +hc: {Nat.is_lt(U32.to_nat(lc), 29n) == True{} : Bool}, +hl: {Hb.live(l1, Nat.add(257n, U32.to_nat(lc))) == True{} : Bool}, +hxl: {Nat.is_lt(U32.to_nat(lx), S.p2(U32.to_nat(D.len_extra(lc)))) == True{} : Bool}, +hn: {Bool.not(Bool.and(U32.is_eq(lc, 27), U32.is_eq(lx, 31))) == True{} : Bool}, +hv: {V == S.app(S.hbits(l1, Nat.add(257n, U32.to_nat(lc))), S.app(S.bitsn(U32.to_nat(D.len_extra(lc)), lx), V3)) : List<&2, Bool>}, +dc: U32, +hdc: {Nat.is_lt(U32.to_nat(dc), 30n) == True{} : Bool}, +hld: {Hb.live(l2, U32.to_nat(dc)) == True{} : Bool}, +V4: List<&2, Bool>, +hv3a: {V3 == S.app(S.hbits(l2, U32.to_nat(dc)), V4) : List<&2, Bool>}, +hV4: {Nat.is_lt(S.blen(V4), Nat.add(13n, j)) == False{} : Bool}) -> TI<l1, l2, V, os, pos, mfl, Mn, j>:
  +de = U32.to_nat(D.dist_extra(dc))
  +h14 = Hb.dcok(dc, hdc)
  +h32 = DE32(dc, hdc)
  +hVd = GEK(S.blen(V4), de, 13n, j, h14, hV4)
  +dx = F1.ub(de, V4)
  +V5 = F1.dpb(de, V4)
  +hs = F1.UBS(de, V4, h32, hVd)
  +hdx = Nt.lt.rw(U32.to_nat(dx), S.val(F1.tkb(de, V4)), S.p2(de), F1.UBN(de, V4, h32, hVd), F1.UBV(de, V4, h32, hVd))
  +hA = Nt.lt.rw(S.blen(S.bitsn(de, dx)), de, 14n, RB.bits.len(de, dx), h14)
  +hR = LENR(V4, S.bitsn(de, dx), V5, 13n, j, hs, hA, hV4)
  +hv3b = Equal.trans(List<&2, Bool>, V3, S.app(S.hbits(l2, U32.to_nat(dc)), V4), S.app(S.hbits(l2, U32.to_nat(dc)), S.app(S.bitsn(de, dx), V5)), hv3a, Equal.cong(List<&2, Bool>, List<&2, Bool>, z => S.app(S.hbits(l2, U32.to_nat(dc)), z), V4, S.app(S.bitsn(de, dx), V5), hs))
  DST.c(U32.is_le(((D.dist_base(dc) + dx : U32) + mfl : U32), pos), dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, Q, hQ, ht1, ht2, os, pos, mfl, Mn, hP, hMl, hPB, j, V, lc, lx, V3, hc, hl, hxl, hn, hv, dc, dx, V5, hdc, hld, hdx, hv3b, hR, {==})

def DSY.c(c: Bool, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +os: List<&2, U32>, +pos: U32, +mfl: U32, +Mn: Nat, +hP: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hMl: {Pk.lenn(os) == Nat.add(Mn, U32.to_nat(mfl)) : Nat}, +hPB: {Nat.is_lt(U32.to_nat(pos), Arr.AR.P2(31n)) == True{} : Bool}, +j: Nat, +V: List<&2, Bool>, +lc: U32, +lx: U32, +V3: List<&2, Bool>, +hc: {Nat.is_lt(U32.to_nat(lc), 29n) == True{} : Bool}, +hl: {Hb.live(l1, Nat.add(257n, U32.to_nat(lc))) == True{} : Bool}, +hxl: {Nat.is_lt(U32.to_nat(lx), S.p2(U32.to_nat(D.len_extra(lc)))) == True{} : Bool}, +hn: {Bool.not(Bool.and(U32.is_eq(lc, 27), U32.is_eq(lx, 31))) == True{} : Bool}, +hv: {V == S.app(S.hbits(l1, Nat.add(257n, U32.to_nat(lc))), S.app(S.bitsn(U32.to_nat(D.len_extra(lc)), lx), V3)) : List<&2, Bool>}, +s2: Nat, +V4: List<&2, Bool>, +hl2: {Hb.live(l2, s2) == True{} : Bool}, +hv3: {V3 == S.app(S.hbits(l2, s2), V4) : List<&2, Bool>}, +hV4: {Nat.is_lt(S.blen(V4), Nat.add(13n, j)) == False{} : Bool}, +e: {Nat.is_lt(s2, 30n) == c : Bool}) -> TI<l1, l2, V, os, pos, mfl, Mn, j>:
  match c:
    case False{}:
      IBad{BDst{lc, lx, V3, hc, hl, hxl, hn, hv, DBig{s2, V4, hl2, e, hv3}}}
    case True{}:
      +dc = U32.from_nat(s2)
      +edc = UFN(s2, 5n, {==}, Arr.BP.lt.trans(s2, 30n, S.p2(5n), e, {==}))
      +hdc = Nt.lt.rw(U32.to_nat(dc), s2, 30n, edc, e)
      +hld = Equal.trans(Bool, Hb.live(l2, U32.to_nat(dc)), Hb.live(l2, s2), True{}, Equal.cong(Nat, Bool, z => Hb.live(l2, z), U32.to_nat(dc), s2, edc), hl2)
      +hv3a = Equal.trans(List<&2, Bool>, V3, S.app(S.hbits(l2, s2), V4), S.app(S.hbits(l2, U32.to_nat(dc)), V4), hv3, Equal.cong(Nat, List<&2, Bool>, z => S.app(S.hbits(l2, z), V4), s2, U32.to_nat(dc), Equal.sym(Nat, U32.to_nat(dc), s2, edc)))
      DSD(dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, Q, hQ, ht1, ht2, os, pos, mfl, Mn, hP, hMl, hPB, j, V, lc, lx, V3, hc, hl, hxl, hn, hv, dc, hdc, hld, V4, hv3a, hV4)

def DSM(+dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +os: List<&2, U32>, +pos: U32, +mfl: U32, +Mn: Nat, +hP: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hMl: {Pk.lenn(os) == Nat.add(Mn, U32.to_nat(mfl)) : Nat}, +hPB: {Nat.is_lt(U32.to_nat(pos), Arr.AR.P2(31n)) == True{} : Bool}, +j: Nat, +V: List<&2, Bool>, +lc: U32, +lx: U32, +V3: List<&2, Bool>, +hc: {Nat.is_lt(U32.to_nat(lc), 29n) == True{} : Bool}, +hl: {Hb.live(l1, Nat.add(257n, U32.to_nat(lc))) == True{} : Bool}, +hxl: {Nat.is_lt(U32.to_nat(lx), S.p2(U32.to_nat(D.len_extra(lc)))) == True{} : Bool}, +hn: {Bool.not(Bool.and(U32.is_eq(lc, 27), U32.is_eq(lx, 31))) == True{} : Bool}, +hv: {V == S.app(S.hbits(l1, Nat.add(257n, U32.to_nat(lc))), S.app(S.bitsn(U32.to_nat(D.len_extra(lc)), lx), V3)) : List<&2, Bool>}, +hV3: {Nat.is_lt(S.blen(V3), Nat.add(28n, j)) == False{} : Bool}, +h15: {Nat.is_lt(S.blen(V3), 15n) == False{} : Bool}, +buf: U32, +eb: {F1.ub(15n, V3) == buf : U32}, w: V1.DC<l2, buf>) -> TI<l1, l2, V, os, pos, mfl, Mn, j>:
  match w:
    case V1.DNone{+hh, +hg}:
      IBad{BDst{lc, lx, V3, hc, hl, hxl, hn, hv, DNo{Equal.trans(Bool, V1.gp(l2, U32.to_nat(F1.ub(15n, V3)), 15n), V1.gp(l2, U32.to_nat(buf), 15n), True{}, Equal.cong(U32, Bool, z => V1.gp(l2, U32.to_nat(z), 15n), F1.ub(15n, V3), buf, eb), hg)}}}
    case V1.DSym{+s2, +K2, +rest2, +hs2, +hL2, +hK2, +hc2, +hb2}:
      +V4 = S.app(rest2, F1.dpb(15n, V3))
      +hv3 = SPL(V3, h15, S.hbits(l2, s2), rest2, Equal.trans(List<&2, Bool>, S.bitsn(15n, F1.ub(15n, V3)), S.bitsn(15n, buf), S.app(S.hbits(l2, s2), rest2), Equal.cong(U32, List<&2, Bool>, z => S.bitsn(15n, z), F1.ub(15n, V3), buf, eb), hb2))
      +hV4 = LENR(V3, S.hbits(l2, s2), V4, 15n, Nat.add(13n, j), hv3, HB15(l2, s2, K2, hL2, hK2), hV3)
      DSY.c(Nat.is_lt(s2, 30n), dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, Q, hQ, ht1, ht2, os, pos, mfl, Mn, hP, hMl, hPB, j, V, lc, lx, V3, hc, hl, hxl, hn, hv, s2, V4, LIVE(l2, s2, K2, hs2, hL2), hv3, hV4, {==})

# after the length code and its extra bits (lx): 284 with 31 is no length
def LI.c(c: Bool, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +os: List<&2, U32>, +pos: U32, +mfl: U32, +Mn: Nat, +hP: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hMl: {Pk.lenn(os) == Nat.add(Mn, U32.to_nat(mfl)) : Nat}, +hPB: {Nat.is_lt(U32.to_nat(pos), Arr.AR.P2(31n)) == True{} : Bool}, +j: Nat, +V: List<&2, Bool>, +lc: U32, +lx: U32, +V3: List<&2, Bool>, +hc: {Nat.is_lt(U32.to_nat(lc), 29n) == True{} : Bool}, +hl: {Hb.live(l1, Nat.add(257n, U32.to_nat(lc))) == True{} : Bool}, +hxl: {Nat.is_lt(U32.to_nat(lx), S.p2(U32.to_nat(D.len_extra(lc)))) == True{} : Bool}, +hv: {V == S.app(S.hbits(l1, Nat.add(257n, U32.to_nat(lc))), S.app(S.bitsn(U32.to_nat(D.len_extra(lc)), lx), V3)) : List<&2, Bool>}, +hV3: {Nat.is_lt(S.blen(V3), Nat.add(28n, j)) == False{} : Bool}, +e: {Bool.and(U32.is_eq(lc, 27), U32.is_eq(lx, 31)) == c : Bool}) -> TI<l1, l2, V, os, pos, mfl, Mn, j>:
  match c:
    case True{}:
      +elc = Nt.ueq(lc, 27, Arr.BP.and.l(U32.is_eq(lc, 27), U32.is_eq(lx, 31), e))
      +elx = Nt.ueq(lx, 31, Arr.BP.and.r(U32.is_eq(lc, 27), U32.is_eq(lx, 31), e))
      +hl2 : {Hb.live(l1, 284n) == True{} : Bool} = Equal.trans(Bool, Hb.live(l1, 284n), Hb.live(l1, Nat.add(257n, U32.to_nat(lc))), True{}, Equal.cong(U32, Bool, z => Hb.live(l1, Nat.add(257n, U32.to_nat(z))), 27, lc, Equal.sym(U32, lc, 27, elc)), hl)
      +ev1 = Equal.cong(U32, List<&2, Bool>, z => S.app(S.hbits(l1, Nat.add(257n, U32.to_nat(z))), S.app(S.bitsn(U32.to_nat(D.len_extra(z)), lx), V3)), lc, 27, elc)
      +ev2 = Equal.cong(U32, List<&2, Bool>, z => S.app(S.hbits(l1, 284n), S.app(S.bitsn(5n, z), V3)), lx, 31, elx)
      +hv2 : {V == S.app(S.hbits(l1, 284n), S.app(S.bitsn(5n, 31), V3)) : List<&2, Bool>} = Equal.trans(List<&2, Bool>, V, S.app(S.hbits(l1, 284n), S.app(S.bitsn(5n, lx), V3)), S.app(S.hbits(l1, 284n), S.app(S.bitsn(5n, 31), V3)), Equal.trans(List<&2, Bool>, V, S.app(S.hbits(l1, Nat.add(257n, U32.to_nat(lc))), S.app(S.bitsn(U32.to_nat(D.len_extra(lc)), lx), V3)), S.app(S.hbits(l1, 284n), S.app(S.bitsn(5n, lx), V3)), hv, ev1), ev2)
      IBad{B284{V3, hl2, hv2}}
    case False{}:
      +hn = Equal.cong(Bool, Bool, z => Bool.not(z), Bool.and(U32.is_eq(lc, 27), U32.is_eq(lx, 31)), False{}, e)
      +h15 = GEK(S.blen(V3), 15n, 28n, j, {==}, hV3)
      DSM(dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, Q, hQ, ht1, ht2, os, pos, mfl, Mn, hP, hMl, hPB, j, V, lc, lx, V3, hc, hl, hxl, hn, hv, hV3, h15, F1.ub(15n, V3), {==}, V1.DCW(10n, {==}, l2, Q, hQ, TBH(dl2, Lt2, l2, nU2, Q, ht2), TB10(dl2, Lt2, l2, nU2, Q, ht2), F1.ub(15n, V3)))

# a length code: its extra bits
def LI(+dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +os: List<&2, U32>, +pos: U32, +mfl: U32, +Mn: Nat, +hP: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hMl: {Pk.lenn(os) == Nat.add(Mn, U32.to_nat(mfl)) : Nat}, +hPB: {Nat.is_lt(U32.to_nat(pos), Arr.AR.P2(31n)) == True{} : Bool}, +j: Nat, +V: List<&2, Bool>, +lc: U32, +V1: List<&2, Bool>, +hc: {Nat.is_lt(U32.to_nat(lc), 29n) == True{} : Bool}, +hl: {Hb.live(l1, Nat.add(257n, U32.to_nat(lc))) == True{} : Bool}, +hv: {V == S.app(S.hbits(l1, Nat.add(257n, U32.to_nat(lc))), V1) : List<&2, Bool>}, +hV1: {Nat.is_lt(S.blen(V1), Nat.add(33n, j)) == False{} : Bool}) -> TI<l1, l2, V, os, pos, mfl, Mn, j>:
  +le = U32.to_nat(D.len_extra(lc))
  +h6 = Arr.BP.and.l(Nat.is_lt(U32.to_nat(D.len_extra(lc)), 6n), Nat.is_lt(0n, U32.to_nat(D.len_base(lc))), Hb.lcok(lc, hc))
  +h32 = Arr.BP.lt.trans(le, 6n, 32n, h6, {==})
  +hVl = GEK(S.blen(V1), le, 5n, Nat.add(28n, j), h6, hV1)
  +lx = F1.ub(le, V1)
  +V3 = F1.dpb(le, V1)
  +hs = F1.UBS(le, V1, h32, hVl)
  +hxl = Nt.lt.rw(U32.to_nat(lx), S.val(F1.tkb(le, V1)), S.p2(le), F1.UBN(le, V1, h32, hVl), F1.UBV(le, V1, h32, hVl))
  +hA = Nt.lt.rw(S.blen(S.bitsn(le, lx)), le, 6n, RB.bits.len(le, lx), h6)
  +hV3 = LENR(V1, S.bitsn(le, lx), V3, 5n, Nat.add(28n, j), hs, hA, hV1)
  +hv3 = Equal.trans(List<&2, Bool>, V, S.app(S.hbits(l1, Nat.add(257n, U32.to_nat(lc))), V1), S.app(S.hbits(l1, Nat.add(257n, U32.to_nat(lc))), S.app(S.bitsn(le, lx), V3)), hv, Equal.cong(List<&2, Bool>, List<&2, Bool>, z => S.app(S.hbits(l1, Nat.add(257n, U32.to_nat(lc))), z), V1, S.app(S.bitsn(le, lx), V3), hs))
  LI.c(Bool.and(U32.is_eq(lc, 27), U32.is_eq(lx, 31)), dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, Q, hQ, ht1, ht2, os, pos, mfl, Mn, hP, hMl, hPB, j, V, lc, lx, V3, hc, hl, hxl, hv3, hV3, {==})

# the first symbol s, of V = its code ++ V1
def SI3.c(c: Bool, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +os: List<&2, U32>, +pos: U32, +mfl: U32, +Mn: Nat, +hP: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hMl: {Pk.lenn(os) == Nat.add(Mn, U32.to_nat(mfl)) : Nat}, +hPB: {Nat.is_lt(U32.to_nat(pos), Arr.AR.P2(31n)) == True{} : Bool}, +j: Nat, +V: List<&2, Bool>, +s: Nat, +V1: List<&2, Bool>, +hl: {Hb.live(l1, s) == True{} : Bool}, +hv: {V == S.app(S.hbits(l1, s), V1) : List<&2, Bool>}, +hV1: {Nat.is_lt(S.blen(V1), Nat.add(33n, j)) == False{} : Bool}, +h257: {Nat.is_lt(s, 257n) == False{} : Bool}, +e: {Nat.is_lt(s, 286n) == c : Bool}) -> TI<l1, l2, V, os, pos, mfl, Mn, j>:
  match c:
    case False{}:
      IBad{BBig{s, V1, hl, e, hv}}
    case True{}:
      +m = Nat.sub(s, 257n)
      +ems = Fs.AS(257n, s, Nt.ge.lt(s, 257n, h257))
      +hm29 : {Nat.is_lt(m, 29n) == True{} : Bool} = Equal.trans(Bool, Nat.is_lt(m, 29n), Nat.is_lt(Nat.add(257n, m), Nat.add(257n, 29n)), True{}, Equal.sym(Bool, Nat.is_lt(Nat.add(257n, m), Nat.add(257n, 29n)), Nat.is_lt(m, 29n), ADDLT(257n, m, 29n)), Equal.trans(Bool, Nat.is_lt(Nat.add(257n, m), Nat.add(257n, 29n)), Nat.is_lt(s, Nat.add(257n, 29n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.add(257n, 29n)), Nat.add(257n, m), s, ems), e))
      +lc = U32.from_nat(m)
      +elc = UFN(m, 5n, {==}, Arr.BP.lt.trans(m, 29n, S.p2(5n), hm29, {==}))
      +hc = Nt.lt.rw(U32.to_nat(lc), m, 29n, elc, hm29)
      +es = Equal.trans(Nat, Nat.add(257n, U32.to_nat(lc)), Nat.add(257n, m), s, Equal.cong(Nat, Nat, z => Nat.add(257n, z), U32.to_nat(lc), m, elc), ems)
      +hl2 = Equal.trans(Bool, Hb.live(l1, Nat.add(257n, U32.to_nat(lc))), Hb.live(l1, s), True{}, Equal.cong(Nat, Bool, z => Hb.live(l1, z), Nat.add(257n, U32.to_nat(lc)), s, es), hl)
      +hv2 = Equal.trans(List<&2, Bool>, V, S.app(S.hbits(l1, s), V1), S.app(S.hbits(l1, Nat.add(257n, U32.to_nat(lc))), V1), hv, Equal.cong(Nat, List<&2, Bool>, z => S.app(S.hbits(l1, z), V1), s, Nat.add(257n, U32.to_nat(lc)), Equal.sym(Nat, Nat.add(257n, U32.to_nat(lc)), s, es)))
      LI(dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, Q, hQ, ht1, ht2, os, pos, mfl, Mn, hP, hMl, hPB, j, V, lc, V1, hc, hl2, hv2, hV1)

def SI2.c(c: Bool, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +os: List<&2, U32>, +pos: U32, +mfl: U32, +Mn: Nat, +hP: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hMl: {Pk.lenn(os) == Nat.add(Mn, U32.to_nat(mfl)) : Nat}, +hPB: {Nat.is_lt(U32.to_nat(pos), Arr.AR.P2(31n)) == True{} : Bool}, +j: Nat, +V: List<&2, Bool>, +s: Nat, +V1: List<&2, Bool>, +hl: {Hb.live(l1, s) == True{} : Bool}, +hv: {V == S.app(S.hbits(l1, s), V1) : List<&2, Bool>}, +hV1: {Nat.is_lt(S.blen(V1), Nat.add(33n, j)) == False{} : Bool}, +h256: {Nat.is_lt(s, 256n) == False{} : Bool}, +e: {Nat.is_lt(s, 257n) == c : Bool}) -> TI<l1, l2, V, os, pos, mfl, Mn, j>:
  match c:
    case True{}:
      +es = Nt.antisym(s, 256n, h256, Nt.le.nlt(s, 256n, e))
      +hl2 = Equal.trans(Bool, Hb.live(l1, 256n), Hb.live(l1, s), True{}, Equal.cong(Nat, Bool, z => Hb.live(l1, z), 256n, s, Equal.sym(Nat, s, 256n, es)), hl)
      +hv2 = Equal.trans(List<&2, Bool>, V, S.app(S.hbits(l1, s), V1), S.app(S.hbits(l1, 256n), V1), hv, Equal.cong(Nat, List<&2, Bool>, z => S.app(S.hbits(l1, z), V1), s, 256n, es))
      IEnd{V1, hl2, hv2, GEW(S.blen(V1), 33n, j, hV1)}
    case False{}:
      SI3.c(Nat.is_lt(s, 286n), dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, Q, hQ, ht1, ht2, os, pos, mfl, Mn, hP, hMl, hPB, j, V, s, V1, hl, hv, hV1, e, {==})

def SI1.c(c: Bool, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +os: List<&2, U32>, +pos: U32, +mfl: U32, +Mn: Nat, +hP: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hMl: {Pk.lenn(os) == Nat.add(Mn, U32.to_nat(mfl)) : Nat}, +hPB: {Nat.is_lt(U32.to_nat(pos), Arr.AR.P2(31n)) == True{} : Bool}, +j: Nat, +V: List<&2, Bool>, +s: Nat, +V1: List<&2, Bool>, +hl: {Hb.live(l1, s) == True{} : Bool}, +hv: {V == S.app(S.hbits(l1, s), V1) : List<&2, Bool>}, +hV1: {Nat.is_lt(S.blen(V1), Nat.add(33n, j)) == False{} : Bool}, +e: {Nat.is_lt(s, 256n) == c : Bool}) -> TI<l1, l2, V, os, pos, mfl, Mn, j>:
  match c:
    case True{}:
      +b = U32.from_nat(s)
      +eb = UFN(s, 9n, {==}, Arr.BP.lt.trans(s, 256n, S.p2(9n), e, {==}))
      +e8 : {Nat.is_lt(s, Arr.AR.P2(8n)) == True{} : Bool} = e
      +h8 = SH8(b, Nt.lt.rw(U32.to_nat(b), s, Arr.AR.P2(8n), eb, e8))
      +h256 = Nt.lt.rw(U32.to_nat(b), s, 256n, eb, e)
      +hlb = Equal.trans(Bool, Hb.live(l1, U32.to_nat(b)), Hb.live(l1, s), True{}, Equal.cong(Nat, Bool, z => Hb.live(l1, z), U32.to_nat(b), s, eb), hl)
      +hw : {Hb.tkL(l1, b) == True{} : Bool} = Arr.BP.and.mk(U32.is_eq(U32.shrn(b, 8n), 0), Bool.and(Nat.is_lt(U32.to_nat(b), 256n), Hb.live(l1, U32.to_nat(b))), h8, Arr.BP.and.mk(Nat.is_lt(U32.to_nat(b), 256n), Hb.live(l1, U32.to_nat(b)), h256, hlb))
      +hv2 = Equal.trans(List<&2, Bool>, V, S.app(S.hbits(l1, s), V1), S.app(S.hbits(l1, U32.to_nat(b)), V1), hv, Equal.cong(Nat, List<&2, Bool>, z => S.app(S.hbits(l1, z), V1), s, U32.to_nat(b), Equal.sym(Nat, U32.to_nat(b), s, eb)))
      ILit{b, V1, hw, hv2, GEW(S.blen(V1), 33n, j, hV1)}
    case False{}:
      SI2.c(Nat.is_lt(s, 257n), dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, Q, hQ, ht1, ht2, os, pos, mfl, Mn, hP, hMl, hPB, j, V, s, V1, hl, hv, hV1, e, {==})

def SDM(+dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +os: List<&2, U32>, +pos: U32, +mfl: U32, +Mn: Nat, +hP: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hMl: {Pk.lenn(os) == Nat.add(Mn, U32.to_nat(mfl)) : Nat}, +hPB: {Nat.is_lt(U32.to_nat(pos), Arr.AR.P2(31n)) == True{} : Bool}, +j: Nat, +V: List<&2, Bool>, +hV: {Nat.is_lt(S.blen(V), Nat.add(48n, j)) == False{} : Bool}, +h15: {Nat.is_lt(S.blen(V), 15n) == False{} : Bool}, +buf: U32, +eb: {F1.ub(15n, V) == buf : U32}, w: V1.DC<l1, buf>) -> TI<l1, l2, V, os, pos, mfl, Mn, j>:
  match w:
    case V1.DNone{+hh, +hg}:
      IBad{BNo{Equal.trans(Bool, V1.gp(l1, U32.to_nat(F1.ub(15n, V)), 15n), V1.gp(l1, U32.to_nat(buf), 15n), True{}, Equal.cong(U32, Bool, z => V1.gp(l1, U32.to_nat(z), 15n), F1.ub(15n, V), buf, eb), hg)}}
    case V1.DSym{+s, +K, +rest, +hs, +hL, +hK, +hc, +hb}:
      +V1 = S.app(rest, F1.dpb(15n, V))
      +hv = SPL(V, h15, S.hbits(l1, s), rest, Equal.trans(List<&2, Bool>, S.bitsn(15n, F1.ub(15n, V)), S.bitsn(15n, buf), S.app(S.hbits(l1, s), rest), Equal.cong(U32, List<&2, Bool>, z => S.bitsn(15n, z), F1.ub(15n, V), buf, eb), hb))
      +hV1 = LENR(V, S.hbits(l1, s), V1, 15n, Nat.add(33n, j), hv, HB15(l1, s, K, hL, hK), hV)
      SI1.c(Nat.is_lt(s, 256n), dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, Q, hQ, ht1, ht2, os, pos, mfl, Mn, hP, hMl, hPB, j, V, s, V1, LIVE(l1, s, K, hs, hL), hv, hV1, {==})

# Any 48 + j bits begin with a valid token, j bits or more after it, or BW
def TIW(+dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +os: List<&2, U32>, +pos: U32, +mfl: U32, +Mn: Nat, +hP: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hMl: {Pk.lenn(os) == Nat.add(Mn, U32.to_nat(mfl)) : Nat}, +hPB: {Nat.is_lt(U32.to_nat(pos), Arr.AR.P2(31n)) == True{} : Bool}, +j: Nat, +V: List<&2, Bool>, +hV: {Nat.is_lt(S.blen(V), Nat.add(48n, j)) == False{} : Bool}) -> TI<l1, l2, V, os, pos, mfl, Mn, j>:
  SDM(dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, Q, hQ, ht1, ht2, os, pos, mfl, Mn, hP, hMl, hPB, j, V, hV, GEK(S.blen(V), 15n, 48n, j, {==}, hV), F1.ub(15n, V), {==}, V1.DCW(10n, {==}, l1, Q, hQ, TBH(dl1, Lt1, l1, nU1, Q, ht1), TB10(dl1, Lt1, l1, nU1, Q, ht1), F1.ub(15n, V)))
