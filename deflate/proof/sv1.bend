# Soundness S2 (xsd 7): the canonical walk on any bits. hdec's WALK runs
# the walk over a buffer that begins with a live symbol's code; here it
# runs over any buffer (WIT). Either the walk ends without a hit, or after
# L = 1 + K bits at index osc(L) + rk, rk below the count of length L, the
# buffer's first L bits reading hfirst(L) + rk, the code of the length-L
# symbol of rank rk (RS). So the buffer's 15 bits begin with a live
# symbol's code, or the walk misses (DCW): the forward lemmas (hdec, hdcd,
# hrich) then say what every decoder of the table does.
import Base
import ./spec.bend as S
import ../../proof-kit/array.bend as Arr
import ./hmath.bend as H
import ./hbits.bend as B
import ./hcnt.bend as K
import ./hdec.bend as W
import ./hft.bend as Ft
import ../../proof-kit/divmod.bend as DM
import ../../proof-kit/packed.bend as Pk
import ../deflate.bend as D
import ../../proof-kit/nat.bend as Nt

# The walk's end
# --------------

def wh(+w: W.Wm) -> Bool:
  match w:
    case W.Wm{+len, +code, +first, +index, +at, +hit}:
      hit

def wl(+w: W.Wm) -> Nat:
  match w:
    case W.Wm{+len, +code, +first, +index, +at, +hit}:
      U32.to_nat(len)

def wa(+w: W.Wm) -> Nat:
  match w:
    case W.Wm{+len, +code, +first, +index, +at, +hit}:
      U32.to_nat(at)

# no code of length 1 .. n is a prefix of X: X's first k bits are not below
# Wd(k), the end of length k's codes
def gp(+l: List<&2, Nat>, +X: Nat, n: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+(+k):
      Bool.and(Nat.is_lt(H.Wd(l, 1n+k), 1n+W.rv(1n+k, X)), gp(l, X, k))

# how a walk over a buffer X ended: no hit, or a hit after 1 + K bits at
# index osc(1 + K) + rk, rk below the count of that length, X's first
# 1 + K bits reading hfirst(1 + K) + rk
type WH<-l: List<&2, Nat>, -X: Nat, -w: W.Wm> is Data:
  WMiss{hh: {wh(w) == False{} : Bool}, hg: {gp(l, X, 15n) == True{} : Bool}}
  WHit{K: Nat, rk: Nat, hK: {Nat.is_lt(K, 15n) == True{} : Bool}, hl: {wl(w) == 1n+K : Nat}, ha: {wa(w) == Nat.add(W.osc(l, 1n+K), rk) : Nat}, hr: {Nat.is_lt(rk, S.hcount(l, 1n+K)) == True{} : Bool}, hc: {W.rv(1n+K, X) == Nat.add(S.hfirst(l, 1n+K), rk) : Nat}, hh: {wh(w) == True{} : Bool}}

# Arithmetic
# ----------

def lt2(+a: Nat, +a2: Nat, +b: Nat, +b2: Nat, +ea: {a == a2 : Nat}, +eb: {b == b2 : Nat}) -> {Nat.is_lt(a, b) == Nat.is_lt(a2, b2) : Bool}:
  Equal.trans(Bool, Nat.is_lt(a, b), Nat.is_lt(a2, b), Nat.is_lt(a2, b2), Equal.cong(Nat, Bool, z => Nat.is_lt(z, b), a, a2, ea), Equal.cong(Nat, Bool, z => Nat.is_lt(a2, z), b, b2, eb))

def bup.ge(+b: Bool, +a: Nat) -> {Nat.is_lt(B.bup(b, a), Nat.double(a)) == False{} : Bool}:
  match b:
    case False{}:
      H.lt.irr(Nat.double(a))
    case True{}:
      W.succ.no(Nat.double(a))

# no shorter code matched (the first j bits at least Wd(j)): the first
# 1 + j bits are at least hfirst(1 + j)
def GE1(+l: List<&2, Nat>, +j: Nat, +X: Nat, +hW: {Nat.is_lt(W.rv(j, X), H.Wd(l, j)) == False{} : Bool}) -> {Nat.is_lt(W.rv(1n+j, X), S.hfirst(l, 1n+j)) == False{} : Bool}:
  +R = W.rv(j, X)
  +g = H.le.trans(Nat.double(H.Wd(l, j)), Nat.double(R), B.bup(B.odd(W.hj(j, X)), R), H.dbl.le(H.Wd(l, j), R, hW), bup.ge(B.odd(W.hj(j, X)), R))
  Equal.trans(Bool, Nat.is_lt(W.rv(1n+j, X), S.hfirst(l, 1n+j)), Nat.is_lt(W.rv(1n+j, X), Nat.double(H.Wd(l, j))), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(W.rv(1n+j, X), z), S.hfirst(l, 1n+j), Nat.double(H.Wd(l, j)), H.F.eq(l, j)), g)

# code2 - first in U32 is R - F when R >= F
def SUBV(+c2: U32, +fi: U32, +R: Nat, +F: Nat, +ec2: {U32.to_nat(c2) == R : Nat}, +efi: {U32.to_nat(fi) == F : Nat}, +hRF: {Nat.is_lt(R, F) == False{} : Bool}) -> {U32.to_nat((c2 - fi : U32)) == Nat.sub(R, F) : Nat}:
  +hs = Equal.trans(Bool, Nat.is_lt(U32.to_nat(c2), U32.to_nat(fi)), Nat.is_lt(R, F), False{}, lt2(U32.to_nat(c2), R, U32.to_nat(fi), F, ec2, efi), hRF)
  Equal.trans(Nat, U32.to_nat((c2 - fi : U32)), Nat.sub(U32.to_nat(c2), U32.to_nat(fi)), Nat.sub(R, F), Arr.BP.U.sub(c2, fi, hs),
    Equal.trans(Nat, Nat.sub(U32.to_nat(c2), U32.to_nat(fi)), Nat.sub(R, U32.to_nat(fi)), Nat.sub(R, F), Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(fi)), U32.to_nat(c2), R, ec2), Equal.cong(Nat, Nat, z => Nat.sub(R, z), U32.to_nat(fi), F, efi)))

# p + j = 14: j < 15
def hb.lt(+p: Nat, +j: Nat, +hb: {Nat.add(p, j) == 14n : Nat}) -> {Nat.is_lt(j, 15n) == True{} : Bool}:
  B.lt.add.r(p, j, 15n, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 15n), Nat.add(p, j), 14n, hb))

# one more length whose codes X does not begin with
def gp.up(+l: List<&2, Nat>, +X: Nat, +j: Nat, +hW: {Nat.is_lt(W.rv(1n+j, X), H.Wd(l, 1n+j)) == False{} : Bool}, +hG: {gp(l, X, j) == True{} : Bool}) -> {gp(l, X, 1n+j) == True{} : Bool}:
  Arr.BP.and.mk(Nat.is_lt(H.Wd(l, 1n+j), 1n+W.rv(1n+j, X)), gp(l, X, j), Nt.ge.lt(W.rv(1n+j, X), H.Wd(l, 1n+j), hW), hG)

# The walk's step on any bits
# ---------------------------
# the state after j bits without a hit: len j, code cp << 1 (cp the first
# j bits), first hfirst(1 + j), index osc(1 + j), and the first j bits not
# below Wd(j); the step reads bit j into code2 and tests code2 - first
# against the count of length 1 + j

# the step hits: a hit at length 1 + j, rank code2 - first
def WHT(+d0: Nat, +hd0: {Nat.is_lt(d0, 32n) == True{} : Bool}, +l: List<&2, Nat>, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +hn: {Nat.is_lt(S.lenl(l), Arr.AR.P2(d0)) == True{} : Bool}, +buf: U32, +j: Nat, +hj: {Nat.is_lt(j, 15n) == True{} : Bool}, +lenU: U32, +hlen: {U32.to_nat(lenU) == j : Nat}, +cp: U32, +hcp: {U32.to_nat(cp) == W.rv(j, U32.to_nat(buf)) : Nat}, +first: U32, +hfi: {U32.to_nat(first) == S.hfirst(l, 1n+j) : Nat}, +index: U32, +hix: {U32.to_nat(index) == W.osc(l, 1n+j) : Nat}, +hW: {Nat.is_lt(W.rv(j, U32.to_nat(buf)), H.Wd(l, j)) == False{} : Bool}, +eh: {U32.is_lt((U32.or(U32.shln(cp, 1n), U32.and(U32.shrn(buf, U32.to_nat(lenU)), 1)) - first : U32), Arr.AR.A.at(4n, K.Cz(l), U32.to_nat((lenU + 1 : U32)))) == True{} : Bool}, +c3: U32, +f3: U32, +i3: U32) -> WH<l, U32.to_nat(buf), W.Wm{(lenU + 1 : U32), c3, f3, i3, (index + (U32.or(U32.shln(cp, 1n), U32.and(U32.shrn(buf, U32.to_nat(lenU)), 1)) - first) : U32), True{}}>:
  +X = U32.to_nat(buf)
  +hl = H.hv.le15(l, P, hv)
  +R = W.rv(1n+j, X)
  +F = S.hfirst(l, 1n+j)
  +C2 = U32.or(U32.shln(cp, 1n), U32.and(U32.shrn(buf, U32.to_nat(lenU)), 1))
  +CC = Arr.AR.A.at(4n, K.Cz(l), U32.to_nat((lenU + 1 : U32)))
  +ec2 = W.cg.ok(cp, buf, lenU, j, hlen, hcp, Arr.BP.lt.trans(j, 15n, 31n, hj, {==}))
  +hRF = GE1(l, j, X, hW)
  +es = SUBV(C2, first, R, F, ec2, hfi, hRF)
  +rk = Nat.sub(R, F)
  +ecc = W.cc.ok(d0, hd0, l, hl, hn, lenU, j, hlen, hj)
  +hu = Equal.trans(Bool, Nat.is_lt(U32.to_nat((C2 - first : U32)), U32.to_nat(CC)), U32.is_lt((C2 - first : U32), CC), True{}, Equal.sym(Bool, U32.is_lt((C2 - first : U32), CC), Nat.is_lt(U32.to_nat((C2 - first : U32)), U32.to_nat(CC)), W.u.lt((C2 - first : U32), CC)), eh)
  +hr = Equal.trans(Bool, Nat.is_lt(rk, S.hcount(l, 1n+j)), Nat.is_lt(U32.to_nat((C2 - first : U32)), U32.to_nat(CC)), True{}, lt2(rk, U32.to_nat((C2 - first : U32)), S.hcount(l, 1n+j), U32.to_nat(CC), Equal.sym(Nat, U32.to_nat((C2 - first : U32)), rk, es), Equal.sym(Nat, U32.to_nat(CC), S.hcount(l, 1n+j), ecc)), hu)
  +hc = Equal.sym(Nat, Nat.add(F, rk), R, DM.add_sub(F, R, hRF))
  +e2 = Equal.trans(Nat, Nat.add(U32.to_nat(index), U32.to_nat((C2 - first : U32))), Nat.add(W.osc(l, 1n+j), U32.to_nat((C2 - first : U32))), Nat.add(W.osc(l, 1n+j), rk), Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat((C2 - first : U32))), U32.to_nat(index), W.osc(l, 1n+j), hix), Equal.cong(Nat, Nat, z => Nat.add(W.osc(l, 1n+j), z), U32.to_nat((C2 - first : U32)), rk, es))
  +hb0 = W.tb0(d0, hd0, l, hn, j, rk, hr)
  +hb2 = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(index), U32.to_nat((C2 - first : U32))), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(Nat.add(W.osc(l, 1n+j), rk), Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(U32.to_nat(index), U32.to_nat((C2 - first : U32))), Nat.add(W.osc(l, 1n+j), rk), e2), hb0)
  +ha = Equal.trans(Nat, U32.to_nat((index + (C2 - first) : U32)), Nat.add(U32.to_nat(index), U32.to_nat((C2 - first : U32))), Nat.add(W.osc(l, 1n+j), rk), Arr.BP.U.add(index, (C2 - first : U32), hb2), e2)
  WHit{j, rk, hj, W.len1(lenU, j, hlen, hj), ha, hr, hc, {==}}

# the step misses: the first 1 + j bits are not below Wd(1 + j)
def WNH(+d0: Nat, +hd0: {Nat.is_lt(d0, 32n) == True{} : Bool}, +l: List<&2, Nat>, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +hn: {Nat.is_lt(S.lenl(l), Arr.AR.P2(d0)) == True{} : Bool}, +buf: U32, +j: Nat, +hj: {Nat.is_lt(j, 15n) == True{} : Bool}, +lenU: U32, +hlen: {U32.to_nat(lenU) == j : Nat}, +cp: U32, +hcp: {U32.to_nat(cp) == W.rv(j, U32.to_nat(buf)) : Nat}, +first: U32, +hfi: {U32.to_nat(first) == S.hfirst(l, 1n+j) : Nat}, +hW: {Nat.is_lt(W.rv(j, U32.to_nat(buf)), H.Wd(l, j)) == False{} : Bool}, +eh: {U32.is_lt((U32.or(U32.shln(cp, 1n), U32.and(U32.shrn(buf, U32.to_nat(lenU)), 1)) - first : U32), Arr.AR.A.at(4n, K.Cz(l), U32.to_nat((lenU + 1 : U32)))) == False{} : Bool}) -> {Nat.is_lt(W.rv(1n+j, U32.to_nat(buf)), H.Wd(l, 1n+j)) == False{} : Bool}:
  +X = U32.to_nat(buf)
  +hl = H.hv.le15(l, P, hv)
  +R = W.rv(1n+j, X)
  +F = S.hfirst(l, 1n+j)
  +Cn = S.hcount(l, 1n+j)
  +C2 = U32.or(U32.shln(cp, 1n), U32.and(U32.shrn(buf, U32.to_nat(lenU)), 1))
  +CC = Arr.AR.A.at(4n, K.Cz(l), U32.to_nat((lenU + 1 : U32)))
  +ec2 = W.cg.ok(cp, buf, lenU, j, hlen, hcp, Arr.BP.lt.trans(j, 15n, 31n, hj, {==}))
  +hRF = GE1(l, j, X, hW)
  +es = SUBV(C2, first, R, F, ec2, hfi, hRF)
  +rk = Nat.sub(R, F)
  +ecc = W.cc.ok(d0, hd0, l, hl, hn, lenU, j, hlen, hj)
  +hu = Equal.trans(Bool, Nat.is_lt(U32.to_nat((C2 - first : U32)), U32.to_nat(CC)), U32.is_lt((C2 - first : U32), CC), False{}, Equal.sym(Bool, U32.is_lt((C2 - first : U32), CC), Nat.is_lt(U32.to_nat((C2 - first : U32)), U32.to_nat(CC)), W.u.lt((C2 - first : U32), CC)), eh)
  +nf = Equal.trans(Bool, Nat.is_lt(rk, Cn), Nat.is_lt(U32.to_nat((C2 - first : U32)), U32.to_nat(CC)), False{}, lt2(rk, U32.to_nat((C2 - first : U32)), Cn, U32.to_nat(CC), Equal.sym(Nat, U32.to_nat((C2 - first : U32)), rk, es), Equal.sym(Nat, U32.to_nat(CC), Cn, ecc)), hu)
  +h2 = Equal.trans(Bool, Nat.is_lt(Nat.add(F, rk), Nat.add(F, Cn)), Nat.is_lt(rk, Cn), False{}, Arr.V.Lt.sh(F, rk, Cn), nf)
  Equal.trans(Bool, Nat.is_lt(R, H.Wd(l, 1n+j)), Nat.is_lt(Nat.add(F, rk), Nat.add(F, Cn)), False{}, lt2(R, Nat.add(F, rk), H.Wd(l, 1n+j), Nat.add(F, Cn), Equal.sym(Nat, Nat.add(F, rk), R, DM.add_sub(F, R, hRF)), Equal.sym(Nat, Nat.add(F, Cn), H.Wd(l, 1n+j), H.W.eq(l, 1n+j))), h2)

# the walk from the state after j bits, whose next step's hit is h2, with
# p steps of fuel after it (p + j < 15)
def WIS(p: Nat, +d0: Nat, +hd0: {Nat.is_lt(d0, 32n) == True{} : Bool}, +l: List<&2, Nat>, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +hn: {Nat.is_lt(S.lenl(l), Arr.AR.P2(d0)) == True{} : Bool}, +buf: U32, +j: Nat, +hb: {Nat.add(p, j) == 14n : Nat}, +lenU: U32, +hlen: {U32.to_nat(lenU) == j : Nat}, +cp: U32, +hcp: {U32.to_nat(cp) == W.rv(j, U32.to_nat(buf)) : Nat}, +first: U32, +hfi: {U32.to_nat(first) == S.hfirst(l, 1n+j) : Nat}, +index: U32, +hix: {U32.to_nat(index) == W.osc(l, 1n+j) : Nat}, +hW: {Nat.is_lt(W.rv(j, U32.to_nat(buf)), H.Wd(l, j)) == False{} : Bool}, +hG: {gp(l, U32.to_nat(buf), j) == True{} : Bool}, h2: Bool, +eh: {U32.is_lt((U32.or(U32.shln(cp, 1n), U32.and(U32.shrn(buf, U32.to_nat(lenU)), 1)) - first : U32), Arr.AR.A.at(4n, K.Cz(l), U32.to_nat((lenU + 1 : U32)))) == h2 : Bool}) -> WH<l, U32.to_nat(buf), W.wlp(p, K.Cz(l), buf, W.Wm{(lenU + 1 : U32), U32.shln(U32.or(U32.shln(cp, 1n), U32.and(U32.shrn(buf, U32.to_nat(lenU)), 1)), 1n), U32.shln((first + Arr.AR.A.at(4n, K.Cz(l), U32.to_nat((lenU + 1 : U32))) : U32), 1n), (index + Arr.AR.A.at(4n, K.Cz(l), U32.to_nat((lenU + 1 : U32))) : U32), (index + (U32.or(U32.shln(cp, 1n), U32.and(U32.shrn(buf, U32.to_nat(lenU)), 1)) - first) : U32), h2})>:
  match p h2:
    case 0n True{}:
      WHT(d0, hd0, l, P, hP, hv, hn, buf, j, hb.lt(0n, j, hb), lenU, hlen, cp, hcp, first, hfi, index, hix, hW, eh, U32.shln(U32.or(U32.shln(cp, 1n), U32.and(U32.shrn(buf, U32.to_nat(lenU)), 1)), 1n), U32.shln((first + Arr.AR.A.at(4n, K.Cz(l), U32.to_nat((lenU + 1 : U32))) : U32), 1n), (index + Arr.AR.A.at(4n, K.Cz(l), U32.to_nat((lenU + 1 : U32))) : U32))
    case 1n+(+q) True{}:
      WHT(d0, hd0, l, P, hP, hv, hn, buf, j, hb.lt(1n+q, j, hb), lenU, hlen, cp, hcp, first, hfi, index, hix, hW, eh, U32.shln(U32.or(U32.shln(cp, 1n), U32.and(U32.shrn(buf, U32.to_nat(lenU)), 1)), 1n), U32.shln((first + Arr.AR.A.at(4n, K.Cz(l), U32.to_nat((lenU + 1 : U32))) : U32), 1n), (index + Arr.AR.A.at(4n, K.Cz(l), U32.to_nat((lenU + 1 : U32))) : U32))
    case 0n False{}:
      +hj = hb.lt(0n, j, hb)
      +hW2 = WNH(d0, hd0, l, P, hP, hv, hn, buf, j, hj, lenU, hlen, cp, hcp, first, hfi, hW, eh)
      +g1 = gp.up(l, U32.to_nat(buf), j, hW2, hG)
      WMiss{{==}, Equal.trans(Bool, gp(l, U32.to_nat(buf), 15n), gp(l, U32.to_nat(buf), 1n+j), True{}, Equal.cong(Nat, Bool, z => gp(l, U32.to_nat(buf), 1n+z), 14n, j, Equal.sym(Nat, j, 14n, hb)), g1)}
    case 1n+(+q) False{}:
      +hl = H.hv.le15(l, P, hv)
      +hb2 = Equal.trans(Nat, Nat.add(q, 1n+j), 1n+Nat.add(q, j), 14n, Arr.C4.Nat.add_succ(q, j), hb)
      +hj1 = hb.lt(q, 1n+j, hb2)
      +hj = Arr.BP.lt.trans(j, 1n+j, 15n, H.lt.self0(j), hj1)
      +C2 = U32.or(U32.shln(cp, 1n), U32.and(U32.shrn(buf, U32.to_nat(lenU)), 1))
      +CC = Arr.AR.A.at(4n, K.Cz(l), U32.to_nat((lenU + 1 : U32)))
      +ec2 = W.cg.ok(cp, buf, lenU, j, hlen, hcp, Arr.BP.lt.trans(j, 15n, 31n, hj, {==}))
      +ef = W.fi.ok(d0, hd0, l, P, hP, hv, hn, lenU, j, hlen, hj1, first, hfi)
      +ei = W.ix.ok(d0, hd0, l, hl, hn, lenU, j, hlen, hj, index, hix)
      +hW2 = WNH(d0, hd0, l, P, hP, hv, hn, buf, j, hj, lenU, hlen, cp, hcp, first, hfi, hW, eh)
      WIS(q, d0, hd0, l, P, hP, hv, hn, buf, 1n+j, hb2, (lenU + 1 : U32), W.len1(lenU, j, hlen, hj), C2, ec2, U32.shln((first + CC : U32), 1n), ef, (index + CC : U32), ei, hW2, gp.up(l, U32.to_nat(buf), j, hW2, hG), U32.is_lt((U32.or(U32.shln(C2, 1n), U32.and(U32.shrn(buf, U32.to_nat((lenU + 1 : U32))), 1)) - U32.shln((first + CC : U32), 1n) : U32), Arr.AR.A.at(4n, K.Cz(l), U32.to_nat(((lenU + 1 : U32) + 1 : U32)))), {==})

# The walk from the start, on any buffer
def WIT(+d0: Nat, +hd0: {Nat.is_lt(d0, 32n) == True{} : Bool}, +l: List<&2, Nat>, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +hn: {Nat.is_lt(S.lenl(l), Arr.AR.P2(d0)) == True{} : Bool}, +buf: U32) -> WH<l, U32.to_nat(buf), W.wlp(15n, K.Cz(l), buf, W.Wm{0, U32.shln(0, 1n), 0, 0, 0, False{}})>:
  WIS(14n, d0, hd0, l, P, hP, hv, hn, buf, 0n, {==}, 0, {==}, 0, {==}, 0, {==}, 0, Equal.sym(Nat, W.osc(l, 1n), 0n, W.os.one(l)), {==}, {==}, U32.is_lt((U32.or(U32.shln(0, 1n), U32.and(U32.shrn(buf, U32.to_nat(0)), 1)) - 0 : U32), Arr.AR.A.at(4n, K.Cz(l), U32.to_nat((0 + 1 : U32)))), {==})

# gp(n) for lengths 1 + k <= n
def GPK(+l: List<&2, Nat>, +X: Nat, +k: Nat, d: Nat, +hG: {gp(l, X, Nat.add(d, 1n+k)) == True{} : Bool}) -> {Nat.is_lt(W.rv(1n+k, X), H.Wd(l, 1n+k)) == False{} : Bool}:
  match d:
    case 0n:
      Arr.BP.lt.succ.flip(H.Wd(l, 1n+k), W.rv(1n+k, X), Arr.BP.and.l(Nat.is_lt(H.Wd(l, 1n+k), 1n+W.rv(1n+k, X)), gp(l, X, k), hG))
    case 1n+(+e):
      GPK(l, X, k, e, Arr.BP.and.r(Nat.is_lt(H.Wd(l, 1n+Nat.add(e, 1n+k)), 1n+W.rv(1n+Nat.add(e, 1n+k), X)), gp(l, X, Nat.add(e, 1n+k)), hG))

# Exported: when the walk misses, no code of length 1 + k <= 15 begins X
def GP15(+l: List<&2, Nat>, +X: Nat, +hG: {gp(l, X, 15n) == True{} : Bool}, +k: Nat, +hk: {Nat.is_lt(k, 15n) == True{} : Bool}) -> {Nat.is_lt(W.rv(1n+k, X), H.Wd(l, 1n+k)) == False{} : Bool}:
  +e1 = DM.add_sub(k, 14n, H.lt.le(k, 15n, hk))
  +e2 = Equal.trans(Nat, Nat.add(Nat.sub(14n, k), 1n+k), 1n+Nat.add(Nat.sub(14n, k), k), 15n, Arr.C4.Nat.add_succ(Nat.sub(14n, k), k), Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Nat.sub(14n, k), k), 14n, Equal.trans(Nat, Nat.add(Nat.sub(14n, k), k), Nat.add(k, Nat.sub(14n, k)), 14n, Arr.C4.Nat.add_comm(Nat.sub(14n, k), k), e1)))
  GPK(l, X, k, Nat.sub(14n, k), Equal.trans(Bool, gp(l, X, Nat.add(Nat.sub(14n, k), 1n+k)), gp(l, X, 15n), True{}, Equal.cong(Nat, Bool, z => gp(l, X, z), Nat.add(Nat.sub(14n, k), 1n+k), 15n, e2), hG))

# the walk's reads stay in the counts array: any state after j bits with
# f + j <= 15
def WOK(f: Nat, +C: Arr.D.BT, +buf: U32, +w: W.Wm, +j: Nat, +hl: {wl(w) == j : Nat}, +hb: {Nat.is_lt(Nat.add(f, j), 16n) == True{} : Bool}) -> {W.wok(f, C, buf, w) == True{} : Bool}:
  match f w:
    case 0n w:
      {==}
    case 1n+(+p) W.Wm{+len, +code, +first, +index, +at, +hit}:
      match hit:
        case True{}:
          {==}
        case False{}:
          +hb2 = Equal.trans(Bool, Nat.is_lt(Nat.add(p, 1n+j), 16n), Nat.is_lt(1n+Nat.add(p, j), 16n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 16n), Nat.add(p, 1n+j), 1n+Nat.add(p, j), Arr.C4.Nat.add_succ(p, j)), hb)
          +hj1 = B.lt.add.r(p, 1n+j, 16n, hb2)
          +el = W.len1(len, j, hl, hj1)
          +h16 = Equal.trans(Bool, Nat.is_lt(U32.to_nat((len + 1 : U32)), 16n), Nat.is_lt(1n+j, 16n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 16n), U32.to_nat((len + 1 : U32)), 1n+j, el), hj1)
          Arr.BP.and.mk(Nat.is_lt(U32.to_nat((len + 1 : U32)), 16n), W.wok(p, C, buf, W.wst(C, buf, len, code, first, index)), h16, WOK(p, C, buf, W.wst(C, buf, len, code, first, index), 1n+j, el, hb2))

# hl_loop from inflate's start state is the walk
def WLT(+l: List<&2, Nat>, +buf: U32) -> {D.hl_loop(15n, D.Hl{Arr.AR.toArr(K.Cz(l)), buf, 0, 0, 0, 0, 0, False{}}) == W.realw(K.Cz(l), buf, W.wlp(15n, K.Cz(l), buf, W.Wm{0, U32.shln(0, 1n), 0, 0, 0, False{}})) : D.Hl}:
  W.WL(15n, K.Cz(l), K.Cz.perf(l), buf, W.Wm{0, U32.shln(0, 1n), 0, 0, 0, False{}}, WOK(15n, K.Cz(l), buf, W.Wm{0, U32.shln(0, 1n), 0, 0, 0, False{}}, 0n, {==}, {==}))

# Ranks
# -----

def lhead(+l: List<&2, Nat>) -> Nat:
  match l:
    case Nil{}:
      0n
    case Con{+h, +t}:
      h

# the tail's witness, one symbol on
def RS.up(+h: Nat, +t: List<&2, Nat>, +L: Nat, +r: Nat, +rk: Nat, +c: Bool, +ec: {Nat.is_eq(h, L) == c : Bool}, +er: {Nat.add(Bool.pick(Nat, c, 1n, 0n), r) == rk : Nat}, +w: Sigma<&2, &2, Nat, s => Sigma<&2, &2, {Nat.is_lt(s, S.lenl(t)) == True{} : Bool}, _ => Sigma<&2, &2, {S.nth(t, s) == L : Nat}, _ => {S.hcnt(t, s, L) == r : Nat}>>>) -> Sigma<&2, &2, Nat, s => Sigma<&2, &2, {Nat.is_lt(s, S.lenl(Con{h, t})) == True{} : Bool}, _ => Sigma<&2, &2, {S.nth(Con{h, t}, s) == L : Nat}, _ => {S.hcnt(Con{h, t}, s, L) == rk : Nat}>>>:
  match w:
    case (+s2, +q):
      match q:
        case (+hs2, +q2):
          match q2:
            case (+hn2, +hc2):
              +e1 = Equal.cong(Bool, Nat, z => Nat.add(Bool.pick(Nat, z, 1n, 0n), S.hcnt(t, s2, L)), Nat.is_eq(h, L), c, ec)
              +e2 = Equal.cong(Nat, Nat, z => Nat.add(Bool.pick(Nat, c, 1n, 0n), z), S.hcnt(t, s2, L), r, hc2)
              (1n+s2, (hs2, (hn2, Equal.trans(Nat, Nat.add(Bool.pick(Nat, Nat.is_eq(h, L), 1n, 0n), S.hcnt(t, s2, L)), Nat.add(Bool.pick(Nat, c, 1n, 0n), S.hcnt(t, s2, L)), rk, e1, Equal.trans(Nat, Nat.add(Bool.pick(Nat, c, 1n, 0n), S.hcnt(t, s2, L)), Nat.add(Bool.pick(Nat, c, 1n, 0n), r), rk, e2, er)))))

# every rank rk below the count of length L is some symbol's: s with
# length L and rk symbols of length L before it
def RS(+l: List<&2, Nat>, +L: Nat, c: Bool, +ec: {Nat.is_eq(lhead(l), L) == c : Bool}, rk: Nat, +hr: {Nat.is_lt(rk, S.hcnt(l, S.lenl(l), L)) == True{} : Bool}) -> Sigma<&2, &2, Nat, s => Sigma<&2, &2, {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, _ => Sigma<&2, &2, {S.nth(l, s) == L : Nat}, _ => {S.hcnt(l, s, L) == rk : Nat}>>>:
  match l c rk:
    case Nil{} True{} 0n:
      Arr.C1.Bool.clash.ft(Sigma<&2, &2, Nat, s => Sigma<&2, &2, {Nat.is_lt(s, 0n) == True{} : Bool}, _ => Sigma<&2, &2, {S.nth([], s) == L : Nat}, _ => {S.hcnt([], s, L) == 0n : Nat}>>>, Equal.trans(Bool, False{}, Nat.is_lt(0n, 0n), True{}, Equal.sym(Bool, Nat.is_lt(0n, 0n), False{}, Arr.V.Lt.no0(0n)), hr))
    case Nil{} True{} 1n+(+r):
      Arr.C1.Bool.clash.ft(Sigma<&2, &2, Nat, s => Sigma<&2, &2, {Nat.is_lt(s, 0n) == True{} : Bool}, _ => Sigma<&2, &2, {S.nth([], s) == L : Nat}, _ => {S.hcnt([], s, L) == 1n+r : Nat}>>>, Equal.trans(Bool, False{}, Nat.is_lt(1n+r, 0n), True{}, Equal.sym(Bool, Nat.is_lt(1n+r, 0n), False{}, Arr.V.Lt.no0(1n+r)), hr))
    case Nil{} False{} 0n:
      Arr.C1.Bool.clash.ft(Sigma<&2, &2, Nat, s => Sigma<&2, &2, {Nat.is_lt(s, 0n) == True{} : Bool}, _ => Sigma<&2, &2, {S.nth([], s) == L : Nat}, _ => {S.hcnt([], s, L) == 0n : Nat}>>>, Equal.trans(Bool, False{}, Nat.is_lt(0n, 0n), True{}, Equal.sym(Bool, Nat.is_lt(0n, 0n), False{}, Arr.V.Lt.no0(0n)), hr))
    case Nil{} False{} 1n+(+r):
      Arr.C1.Bool.clash.ft(Sigma<&2, &2, Nat, s => Sigma<&2, &2, {Nat.is_lt(s, 0n) == True{} : Bool}, _ => Sigma<&2, &2, {S.nth([], s) == L : Nat}, _ => {S.hcnt([], s, L) == 1n+r : Nat}>>>, Equal.trans(Bool, False{}, Nat.is_lt(1n+r, 0n), True{}, Equal.sym(Bool, Nat.is_lt(1n+r, 0n), False{}, Arr.V.Lt.no0(1n+r)), hr))
    case Con{+h, +t} True{} 0n:
      (0n, ({==}, (Pk.eq.true(h, L, ec), {==})))
    case Con{+h, +t} True{} 1n+(+r):
      +H2 = S.hcnt(t, S.lenl(t), L)
      +hr2 = Equal.trans(Bool, Nat.is_lt(r, H2), Nat.is_lt(1n+r, Nat.add(Bool.pick(Nat, Nat.is_eq(h, L), 1n, 0n), H2)), True{}, Equal.cong(Bool, Bool, z => Nat.is_lt(1n+r, Nat.add(Bool.pick(Nat, z, 1n, 0n), H2)), True{}, Nat.is_eq(h, L), Equal.sym(Bool, Nat.is_eq(h, L), True{}, ec)), hr)
      RS.up(h, t, L, r, 1n+r, True{}, ec, {==}, RS(t, L, Nat.is_eq(lhead(t), L), {==}, r, hr2))
    case Con{+h, +t} False{} 0n:
      +H2 = S.hcnt(t, S.lenl(t), L)
      +hr2 = Equal.trans(Bool, Nat.is_lt(0n, H2), Nat.is_lt(0n, Nat.add(Bool.pick(Nat, Nat.is_eq(h, L), 1n, 0n), H2)), True{}, Equal.cong(Bool, Bool, z => Nat.is_lt(0n, Nat.add(Bool.pick(Nat, z, 1n, 0n), H2)), False{}, Nat.is_eq(h, L), Equal.sym(Bool, Nat.is_eq(h, L), False{}, ec)), hr)
      RS.up(h, t, L, 0n, 0n, False{}, ec, {==}, RS(t, L, Nat.is_eq(lhead(t), L), {==}, 0n, hr2))
    case Con{+h, +t} False{} 1n+(+r):
      +H2 = S.hcnt(t, S.lenl(t), L)
      +hr2 = Equal.trans(Bool, Nat.is_lt(1n+r, H2), Nat.is_lt(1n+r, Nat.add(Bool.pick(Nat, Nat.is_eq(h, L), 1n, 0n), H2)), True{}, Equal.cong(Bool, Bool, z => Nat.is_lt(1n+r, Nat.add(Bool.pick(Nat, z, 1n, 0n), H2)), False{}, Nat.is_eq(h, L), Equal.sym(Bool, Nat.is_eq(h, L), False{}, ec)), hr)
      RS.up(h, t, L, 1n+r, 1n+r, False{}, ec, {==}, RS(t, L, Nat.is_eq(lhead(t), L), {==}, 1n+r, hr2))

# The dichotomy
# -------------

# the buffer's 15 bits begin with a live symbol's code, or the walk misses
type DC<-l: List<&2, Nat>, -buf: U32> is Data:
  DSym{s: Nat, K: Nat, rest: List<&2, Bool>, hs: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, hL: {S.nth(l, s) == 1n+K : Nat}, hK: {Nat.is_lt(K, 15n) == True{} : Bool}, hc: {W.rv(1n+K, U32.to_nat(buf)) == S.hcode(l, s) : Nat}, hb: {S.bitsn(15n, buf) == S.app(S.hbits(l, s), rest) : List<&2, Bool>}}
  DNone{hh: {wh(W.wlp(15n, K.Cz(l), buf, W.Wm{0, U32.shln(0, 1n), 0, 0, 0, False{}})) == False{} : Bool}, hg: {gp(l, U32.to_nat(buf), 15n) == True{} : Bool}}

# the first 1 + K bits read s's code: the 15 bits are s's code then the rest
def BITS(+l: List<&2, Nat>, +s: Nat, +K: Nat, +hL: {S.nth(l, s) == 1n+K : Nat}, +hK: {Nat.is_lt(K, 15n) == True{} : Bool}, +buf: U32, +hc: {W.rv(1n+K, U32.to_nat(buf)) == S.hcode(l, s) : Nat}) -> {S.bitsn(15n, buf) == S.app(S.hbits(l, s), B.lsb(Nat.sub(14n, K), W.hj(1n+K, U32.to_nat(buf)))) : List<&2, Bool>}:
  +X = U32.to_nat(buf)
  +m = Nat.sub(14n, K)
  +e15 = Equal.cong(Nat, Nat, z => 1n+z, Nat.add(K, m), 14n, DM.add_sub(K, 14n, H.lt.le(K, 15n, hK)))
  +e1 = Equal.trans(List<&2, Bool>, S.bitsn(15n, buf), B.lsb(15n, X), B.lsb(Nat.add(1n+K, m), X), B.bitsn.lsb(15n, buf), Equal.cong(Nat, List<&2, Bool>, z => B.lsb(z, X), 15n, Nat.add(1n+K, m), Equal.sym(Nat, Nat.add(1n+K, m), 15n, e15)))
  +e2 = W.lsb.split(1n+K, m, X)
  +e3 = Equal.trans(List<&2, Bool>, B.lsb(1n+K, X), S.msb(1n+K, W.rv(1n+K, X)), S.hbits(l, s), Ft.LMR(1n+K, X),
    Equal.trans(List<&2, Bool>, S.msb(1n+K, W.rv(1n+K, X)), S.msb(1n+K, S.hcode(l, s)), S.hbits(l, s), Equal.cong(Nat, List<&2, Bool>, z => S.msb(1n+K, z), W.rv(1n+K, X), S.hcode(l, s), hc),
      Equal.cong(Nat, List<&2, Bool>, z => S.msb(z, S.hcode(l, s)), 1n+K, S.nth(l, s), Equal.sym(Nat, S.nth(l, s), 1n+K, hL))))
  Equal.trans(List<&2, Bool>, S.bitsn(15n, buf), B.lsb(Nat.add(1n+K, m), X), S.app(S.hbits(l, s), B.lsb(m, W.hj(1n+K, X))), e1,
    Equal.trans(List<&2, Bool>, B.lsb(Nat.add(1n+K, m), X), S.app(B.lsb(1n+K, X), B.lsb(m, W.hj(1n+K, X))), S.app(S.hbits(l, s), B.lsb(m, W.hj(1n+K, X))), e2,
      Equal.cong(List<&2, Bool>, List<&2, Bool>, z => S.app(z, B.lsb(m, W.hj(1n+K, X))), B.lsb(1n+K, X), S.hbits(l, s), e3)))

# a hit's rank is a symbol's: its code is the buffer's first 1 + K bits
def DCS(+l: List<&2, Nat>, +buf: U32, +K: Nat, +rk: Nat, +hK: {Nat.is_lt(K, 15n) == True{} : Bool}, +hc: {W.rv(1n+K, U32.to_nat(buf)) == Nat.add(S.hfirst(l, 1n+K), rk) : Nat}, +w: Sigma<&2, &2, Nat, s => Sigma<&2, &2, {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, _ => Sigma<&2, &2, {S.nth(l, s) == 1n+K : Nat}, _ => {S.hcnt(l, s, 1n+K) == rk : Nat}>>>) -> DC<l, buf>:
  match w:
    case (+s, +q):
      match q:
        case (+hs, +q2):
          match q2:
            case (+hL, +hR):
              +e1 = Equal.cong(Nat, Nat, z => Nat.add(S.hfirst(l, z), S.hcnt(l, s, z)), S.nth(l, s), 1n+K, hL)
              +e2 = Equal.cong(Nat, Nat, z => Nat.add(S.hfirst(l, 1n+K), z), S.hcnt(l, s, 1n+K), rk, hR)
              +hcs = Equal.trans(Nat, W.rv(1n+K, U32.to_nat(buf)), Nat.add(S.hfirst(l, 1n+K), rk), S.hcode(l, s), hc, Equal.sym(Nat, S.hcode(l, s), Nat.add(S.hfirst(l, 1n+K), rk), Equal.trans(Nat, S.hcode(l, s), Nat.add(S.hfirst(l, 1n+K), S.hcnt(l, s, 1n+K)), Nat.add(S.hfirst(l, 1n+K), rk), e1, e2)))
              DSym{s, K, B.lsb(Nat.sub(14n, K), W.hj(1n+K, U32.to_nat(buf))), hs, hL, hK, hcs, BITS(l, s, K, hL, hK, buf, hcs)}

def DCH(+l: List<&2, Nat>, +buf: U32, +K: Nat, +rk: Nat, +hK: {Nat.is_lt(K, 15n) == True{} : Bool}, +hr: {Nat.is_lt(rk, S.hcount(l, 1n+K)) == True{} : Bool}, +hc: {W.rv(1n+K, U32.to_nat(buf)) == Nat.add(S.hfirst(l, 1n+K), rk) : Nat}) -> DC<l, buf>:
  DCS(l, buf, K, rk, hK, hc, RS(l, 1n+K, Nat.is_eq(lhead(l), 1n+K), {==}, rk, hr))

# Exported: on any buffer, a valid code's 15 bits begin with a live
# symbol's code, or its canonical walk misses
def DCM(+l: List<&2, Nat>, +buf: U32, +x: WH<l, U32.to_nat(buf), W.wlp(15n, K.Cz(l), buf, W.Wm{0, U32.shln(0, 1n), 0, 0, 0, False{}})>) -> DC<l, buf>:
  match x:
    case WMiss{+hh, +hg}:
      DNone{hh, hg}
    case WHit{+K, +rk, +hK, +hl, +ha, +hr, +hc, +hh}:
      DCH(l, buf, K, rk, hK, hr, hc)

def DCW(+d0: Nat, +hd0: {Nat.is_lt(d0, 32n) == True{} : Bool}, +l: List<&2, Nat>, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +hn: {Nat.is_lt(S.lenl(l), Arr.AR.P2(d0)) == True{} : Bool}, +buf: U32) -> DC<l, buf>:
  DCM(l, buf, WIT(d0, hd0, l, P, hP, hv, hn, buf))
