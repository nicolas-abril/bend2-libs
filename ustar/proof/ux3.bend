# complete, part 3: a header SPEC accepts, read by header_at. Its
# checksum (CKS: the reader's sums are SPEC's checksum), its fields (each
# a string of the block's bytes, RDS), its path (prefix or not, PTH), its
# size (oct32, the size) and its kind; HG puts them through header_at.
import Base
import ../SPEC.bend as U
import ../ustar.bend as Ustar
import ../../byte-words/lists.bend as BL
import ../../byte-words/words.bend as UW
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ./sl.bend as SL
import ./tar5.bend as T5
import ./tar4.bend as T4
import ./hx.bend as HX
import ./ux1.bend as X1
import ./ux2.bend as X2

# Sums
# ----

# the reader's running sum over a list
def usum(l: List<&2, U32>, s: U32) -> U32:
  match l:
    case Nil{}:
      s
    case Con{x, t}:
      usum(t, (s + x : U32))

# sumI over the first K bytes of a block
def SIT(blk: List<&2, U32>, K: Nat, +W: List<&2, U32>, +s: U32, +hK: {Nat.is_lt(K, 1n+Pk.lenn(blk)) == True{} : Bool}, +hb: {U.is_bytes(blk) == True{} : Bool}) -> {T5.sumI(K, BL.app(blk, W), 0n, s) == usum(List.take(&2, U32, blk, K), s) : U32}:
  match blk:
    case Nil{}:
      match K:
        case 0n:
          {==}
        case 1n+(+k):
          Nt.lt0.no({T5.sumI(1n+k, BL.app([], W), 0n, s) == usum(List.take(&2, U32, [], 1n+k), s) : U32}, k, hK)
    case Con{+x, +t}:
      match K:
        case 0n:
          {==}
        case 1n+(+k):
          +hx = Arr.BP.and.l(U32.is_lt(x, 256), U.is_bytes(t), hb)
          %Equal.sym(U32, U32.and(x, 255), x, Nt.M255(x, hx)) : {T5.sumI(k, Con{x, BL.app(t, W)}, 1n, (s + _ : U32)) == usum(List.take(&2, U32, t, k), (s + x : U32)) : U32}
          Equal.trans(U32, T5.sumI(k, BL.app([x], BL.app(t, W)), 1n, (s + x : U32)), T5.sumI(k, BL.app(t, W), 0n, (s + x : U32)), usum(List.take(&2, U32, t, k), (s + x : U32)), T5.SIA(k, [x], BL.app(t, W), 0n, (s + x : U32)), SIT(t, k, W, (s + x : U32), hK, Arr.BP.and.r(U32.is_lt(x, 256), U.is_bytes(t), hb)))

# sumI from i: from 0 past the first i
def SDR(blk: List<&2, U32>, i: Nat, +K: Nat, +W: List<&2, U32>, +s: U32, +hi: {Nat.is_lt(i, 1n+Pk.lenn(blk)) == True{} : Bool}) -> {T5.sumI(K, BL.app(blk, W), i, s) == T5.sumI(K, BL.app(List.drop(&2, U32, blk, i), W), 0n, s) : U32}:
  match blk:
    case Nil{}:
      match i:
        case 0n:
          {==}
        case 1n+(+j):
          Nt.lt0.no({T5.sumI(K, BL.app([], W), 1n+j, s) == T5.sumI(K, BL.app(List.drop(&2, U32, [], 1n+j), W), 0n, s) : U32}, j, hi)
    case Con{+x, +t}:
      match i:
        case 0n:
          {==}
        case 1n+(+j):
          Equal.trans(U32, T5.sumI(K, BL.app([x], BL.app(t, W)), 1n+j, s), T5.sumI(K, BL.app(t, W), j, s), T5.sumI(K, BL.app(List.drop(&2, U32, t, j), W), 0n, s), T5.SIA(K, [x], BL.app(t, W), j, s), SDR(t, j, K, W, s, hi))

# take of the whole list
def TKW(l: List<&2, U32>, K: Nat, +h: {Nat.is_lt(Pk.lenn(l), 1n+K) == True{} : Bool}) -> {List.take(&2, U32, l, K) == l : List<&2, U32>}:
  match l:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      match K:
        case 0n:
          Nt.lt0.no({List.take(&2, U32, Con{x, t}, 0n) == Con{x, t} : List<&2, U32>}, Pk.lenn(t), h)
        case 1n+(+k):
          Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{x, z}, List.take(&2, U32, t, k), t, TKW(t, k, h))

# its value, while below Bd(D)
def ULV(l: List<&2, U32>, +s: U32, +S: Nat, +hs: {U32.to_nat(s) == S : Nat}, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(S, SL.sumN(l)), Lk.Bd(D)) == True{} : Bool}) -> {U32.to_nat(usum(l, s)) == Nat.add(S, SL.sumN(l)) : Nat}:
  match l:
    case Nil{}:
      Equal.trans(Nat, U32.to_nat(s), S, Nat.add(S, 0n), hs, Equal.sym(Nat, Nat.add(S, 0n), S, Arr.C4.Nat.add_zero(S)))
    case Con{+x, +t}:
      +X = U32.to_nat(x)
      +B = Lk.Bd(D)
      +ea = Arr.C4.Nat.add_assoc(S, X, SL.sumN(t))
      +h1 = Nt.ltB(Nat.add(S, X), Nat.add(S, Nat.add(X, SL.sumN(t))), B, Nt.le.add3(S, X, SL.sumN(t)), hb)
      +e1 = Lk.uadd(D, h2, s, x, S, X, hs, {==}, h1)
      Equal.trans(Nat, U32.to_nat(usum(t, (s + x : U32))), Nat.add(Nat.add(S, X), SL.sumN(t)), Nat.add(S, Nat.add(X, SL.sumN(t))), ULV(t, (s + x : U32), Nat.add(S, X), e1, D, h2, Nt.lt.sub(Nat.add(Nat.add(S, X), SL.sumN(t)), Nat.add(S, Nat.add(X, SL.sumN(t))), B, ea, hb)), ea)

# SPEC's checksum, valued
def CKV(+blk: List<&2, U32>, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(Nat.add(SL.sumN(List.take(&2, U32, blk, 148n)), 256n), SL.sumN(List.drop(&2, U32, blk, 156n))), Lk.Bd(D)) == True{} : Bool}) -> {U32.to_nat(U.checksum(blk)) == Nat.add(Nat.add(SL.sumN(List.take(&2, U32, blk, 148n)), 256n), SL.sumN(List.drop(&2, U32, blk, 156n))) : Nat}:
  +T = List.take(&2, U32, blk, 148n)
  +Dr = List.drop(&2, U32, blk, 156n)
  +sT = SL.sumN(T)
  +sD = SL.sumN(Dr)
  +B = Lk.Bd(D)
  +b1 = Nt.ltB(Nat.add(sT, 256n), Nat.add(Nat.add(sT, 256n), sD), B, Nt.le.addr(Nat.add(sT, 256n), sD), hb)
  +bT = Nt.ltB(sT, Nat.add(sT, 256n), B, Nt.le.addr(sT, 256n), b1)
  +bD = Nt.lt.addr(Nat.add(sT, 256n), sD, B, hb)
  +e1 = Lk.uadd(D, h2, U.sum(T), 256, sT, 256n, SL.SUMV(T, D, h2, bT), {==}, b1)
  Lk.uadd(D, h2, (U.sum(T) + 256 : U32), U.sum(Dr), Nat.add(sT, 256n), sD, e1, SL.SUMV(Dr, D, h2, bD), hb)

# a block's bytes sum below 255 each
def SNBL(l: List<&2, U32>, +h: {U.is_bytes(l) == True{} : Bool}) -> {Nat.is_lt(SL.sumN(l), 1n+Nat.mul(Pk.lenn(l), 255n)) == True{} : Bool}:
  match l:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +hx = Arr.BP.and.l(U32.is_lt(x, 256), U.is_bytes(t), h)
      +hxn = Equal.trans(Bool, Nat.is_lt(U32.to_nat(x), U32.to_nat(256)), U32.is_lt(x, 256), True{}, Equal.sym(Bool, U32.is_lt(x, 256), Nat.is_lt(U32.to_nat(x), U32.to_nat(256)), Arr.AR.u32.lt(x, 256)), hx)
      Nt.lt.add2(U32.to_nat(x), 256n, SL.sumN(t), Nat.mul(Pk.lenn(t), 255n), hxn, SNBL(t, Arr.BP.and.r(U32.is_lt(x, 256), U.is_bytes(t), h)))

def pr(p: Nat) -> Nat:
  match p:
    case 0n:
      0n
    case 1n+q:
      q

# k + x = k + y: x = y
def ADC(k: Nat, +x: Nat, +y: Nat, +h: {Nat.add(k, x) == Nat.add(k, y) : Nat}) -> {x == y : Nat}:
  match k:
    case 0n:
      h
    case 1n+(+p):
      ADC(p, x, y, Equal.cong(Nat, Nat, z => pr(z), 1n+Nat.add(p, x), 1n+Nat.add(p, y), h))

def ISB(+a: List<&2, U32>, +b: List<&2, U32>, +l: List<&2, U32>, +e: {BL.app(a, b) == l : List<&2, U32>}, +h: {U.is_bytes(l) == True{} : Bool}) -> {U.is_bytes(b) == True{} : Bool}:
  X1.IB.r(a, b, Equal.trans(Bool, U.is_bytes(BL.app(a, b)), U.is_bytes(l), True{}, Equal.cong(List<&2, U32>, Bool, z => U.is_bytes(z), BL.app(a, b), l, e), h))

# the reader's first 148 bytes summed
def HK1(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +blk: List<&2, U32>, +W: List<&2, U32>, +hx: {xs == BL.app(pre, BL.app(blk, W)) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +hbk: {U.is_bytes(blk) == True{} : Bool}, +h148: {Nat.is_lt(148n, 1n+Pk.lenn(blk)) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(Pk.lenn(pre), 148n), Lk.Bd(d)) == True{} : Bool}) -> {Ustar.hk_loop(148n, Ustar.Hk{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), 0}, off) == Ustar.Hk{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), usum(List.take(&2, U32, blk, 148n), 0)} : Ustar.Hk}:
  +rs = Lk.rev_onto(xs, [])
  +L = Pk.lenn(pre)
  +Z = BL.app(blk, W)
  +rz = Lk.rev_onto(BL.app(pre, Z), [])
  +E = Equal.trans(U32, T5.sumP(148n, rs, L, 0), T5.sumP(148n, rz, L, 0), usum(List.take(&2, U32, blk, 148n), 0), Equal.cong(List<&2, U32>, U32, l => T5.sumP(148n, Lk.rev_onto(l, []), L, 0), xs, BL.app(pre, Z), hx),
    Equal.trans(U32, T5.sumP(148n, rz, L, 0), T5.sumP(148n, rz, Nat.add(L, 0n), 0), usum(List.take(&2, U32, blk, 148n), 0), Equal.cong(Nat, U32, k => T5.sumP(148n, rz, k, 0), L, Nat.add(L, 0n), Equal.sym(Nat, Nat.add(L, 0n), L, Arr.C4.Nat.add_zero(L))),
      Equal.trans(U32, T5.sumP(148n, rz, Nat.add(L, 0n), 0), T5.sumI(148n, Z, 0n, 0), usum(List.take(&2, U32, blk, 148n), 0), T5.SPE(148n, pre, Z, 0n, 0), SIT(blk, 148n, W, 0, h148, hbk))))
  Equal.trans(Ustar.Hk, Ustar.hk_loop(148n, Ustar.Hk{Arr.AR.toArr(Pk.packr(d, rs)), 0}, off), Ustar.Hk{Arr.AR.toArr(Pk.packr(d, rs)), T5.sumP(148n, rs, L, 0)}, Ustar.Hk{Arr.AR.toArr(Pk.packr(d, rs)), usum(List.take(&2, U32, blk, 148n), 0)}, T5.HKL(d, hd, h2, rs, hl, 148n, L, 0, off, hoff, hB), Equal.cong(U32, Ustar.Hk, v => Ustar.Hk{Arr.AR.toArr(Pk.packr(d, rs)), v}, T5.sumP(148n, rs, L, 0), usum(List.take(&2, U32, blk, 148n), 0), E))

# the reader's last 356 bytes summed
def HK2(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +blk: List<&2, U32>, +W: List<&2, U32>, +hx: {xs == BL.app(pre, BL.app(blk, W)) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +hbk: {U.is_bytes(blk) == True{} : Bool}, +hlen: {Pk.lenn(blk) == 512n : Nat}, +s1: U32, +hB: {Nat.is_lt(Nat.add(Nat.add(Pk.lenn(pre), 156n), 356n), Lk.Bd(d)) == True{} : Bool}) -> {Ustar.hk_loop(356n, Ustar.Hk{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), s1}, (off + 156 : U32)) == Ustar.Hk{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), usum(List.drop(&2, U32, blk, 156n), s1)} : Ustar.Hk}:
  +rs = Lk.rev_onto(xs, [])
  +L = Pk.lenn(pre)
  +Z = BL.app(blk, W)
  +rz = Lk.rev_onto(BL.app(pre, Z), [])
  +Dr = List.drop(&2, U32, blk, 156n)
  +h156 = Equal.trans(Bool, Nat.is_lt(156n, 1n+Pk.lenn(blk)), Nat.is_lt(156n, 513n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(156n, 1n+z), Pk.lenn(blk), 512n, hlen), {==})
  +eDl = ADC(156n, Pk.lenn(Dr), 356n, Equal.trans(Nat, Nat.add(156n, Pk.lenn(Dr)), Pk.lenn(blk), 512n, X1.DRL(blk, 156n, h156), hlen))
  +hK = Equal.trans(Bool, Nat.is_lt(356n, 1n+Pk.lenn(Dr)), Nat.is_lt(356n, 357n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(356n, 1n+z), Pk.lenn(Dr), 356n, eDl), {==})
  +hDl = Equal.trans(Bool, Nat.is_lt(Pk.lenn(Dr), 357n), Nat.is_lt(356n, 357n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 357n), Pk.lenn(Dr), 356n, eDl), {==})
  +hbD = ISB(List.take(&2, U32, blk, 156n), Dr, blk, X1.TKD(blk, 156n), hbk)
  +b156 = Nt.ltB(Nat.add(L, 156n), Nat.add(Nat.add(L, 156n), 356n), Lk.Bd(d), Nt.le.addr(Nat.add(L, 156n), 356n), hB)
  +E = Equal.trans(U32, T5.sumP(356n, rs, Nat.add(L, 156n), s1), T5.sumP(356n, rz, Nat.add(L, 156n), s1), usum(Dr, s1), Equal.cong(List<&2, U32>, U32, l => T5.sumP(356n, Lk.rev_onto(l, []), Nat.add(L, 156n), s1), xs, BL.app(pre, Z), hx),
    Equal.trans(U32, T5.sumP(356n, rz, Nat.add(L, 156n), s1), T5.sumI(356n, Z, 156n, s1), usum(Dr, s1), T5.SPE(356n, pre, Z, 156n, s1),
      Equal.trans(U32, T5.sumI(356n, Z, 156n, s1), T5.sumI(356n, BL.app(Dr, W), 0n, s1), usum(Dr, s1), SDR(blk, 156n, 356n, W, s1, h156),
        Equal.trans(U32, T5.sumI(356n, BL.app(Dr, W), 0n, s1), usum(List.take(&2, U32, Dr, 356n), s1), usum(Dr, s1), SIT(Dr, 356n, W, s1, hK, hbD), Equal.cong(List<&2, U32>, U32, l => usum(l, s1), List.take(&2, U32, Dr, 356n), Dr, TKW(Dr, 356n, hDl))))))
  Equal.trans(Ustar.Hk, Ustar.hk_loop(356n, Ustar.Hk{Arr.AR.toArr(Pk.packr(d, rs)), s1}, (off + 156 : U32)), Ustar.Hk{Arr.AR.toArr(Pk.packr(d, rs)), T5.sumP(356n, rs, Nat.add(L, 156n), s1)}, Ustar.Hk{Arr.AR.toArr(Pk.packr(d, rs)), usum(Dr, s1)}, T5.HKL(d, hd, h2, rs, hl, 356n, Nat.add(L, 156n), s1, (off + 156 : U32), Lk.uadd(d, h2, off, 156, L, 156n, hoff, {==}, b156), hB), Equal.cong(U32, Ustar.Hk, v => Ustar.Hk{Arr.AR.toArr(Pk.packr(d, rs)), v}, T5.sumP(356n, rs, Nat.add(L, 156n), s1), usum(Dr, s1), E))

# the reader's sum is SPEC's checksum
def CKS(+blk: List<&2, U32>, +hbk: {U.is_bytes(blk) == True{} : Bool}, +L: Nat, +hlen: {Pk.lenn(blk) == L : Nat}, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hQ: {Nat.is_lt(Nat.add(1n+Nat.mul(L, 255n), 256n), Lk.Bd(D)) == True{} : Bool}) -> {usum(List.drop(&2, U32, blk, 156n), Ustar.ssum("        ", usum(List.take(&2, U32, blk, 148n), 0))) == U.checksum(blk) : U32}:
  +T = List.take(&2, U32, blk, 148n)
  +F = U.field(blk, 148n, 8n)
  +Dr = List.drop(&2, U32, blk, 156n)
  +sT = SL.sumN(T)
  +sF = SL.sumN(F)
  +sD = SL.sumN(Dr)
  +B = Lk.Bd(D)
  +M : Nat = 1n+Nat.mul(L, 255n)
  +eSp = Equal.trans(Nat, SL.sumN(blk), SL.sumN(BL.app(T, BL.app(F, Dr))), Nat.add(sT, Nat.add(sF, sD)), Equal.cong(List<&2, U32>, Nat, z => SL.sumN(z), blk, BL.app(T, BL.app(F, Dr)), Equal.sym(List<&2, U32>, BL.app(T, BL.app(F, Dr)), blk, X1.SPLF(blk, 148n, 8n))),
    Equal.trans(Nat, SL.sumN(BL.app(T, BL.app(F, Dr))), Nat.add(sT, SL.sumN(BL.app(F, Dr))), Nat.add(sT, Nat.add(sF, sD)), SL.SNA(T, BL.app(F, Dr)), Equal.cong(Nat, Nat, z => Nat.add(sT, z), SL.sumN(BL.app(F, Dr)), Nat.add(sF, sD), SL.SNA(F, Dr))))
  +le1 = Nt.lt.sub2(Nat.add(sT, sD), 1n+Nat.add(sT, Nat.add(sF, sD)), Nat.add(sT, 1n+Nat.add(sF, sD)), Equal.sym(Nat, Nat.add(sT, 1n+Nat.add(sF, sD)), 1n+Nat.add(sT, Nat.add(sF, sD)), Arr.C4.Nat.add_succ(sT, Nat.add(sF, sD))), Nt.lt.addl(sT, sD, 1n+Nat.add(sF, sD), Nt.le.addl(sF, sD)))
  +le2 = X2.LEQ(Nat.add(sT, sD), Nat.add(sT, Nat.add(sF, sD)), SL.sumN(blk), Equal.sym(Nat, SL.sumN(blk), Nat.add(sT, Nat.add(sF, sD)), eSp), le1)
  +sb = Equal.trans(Bool, Nat.is_lt(SL.sumN(blk), M), Nat.is_lt(SL.sumN(blk), 1n+Nat.mul(Pk.lenn(blk), 255n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(SL.sumN(blk), 1n+Nat.mul(z, 255n)), L, Pk.lenn(blk), Equal.sym(Nat, Pk.lenn(blk), L, hlen)), SNBL(blk, hbk))
  +s1 = Nt.ltB(Nat.add(sT, sD), SL.sumN(blk), M, le2, sb)
  +s2 = Nt.lt.add2(Nat.add(sT, sD), M, 256n, 256n, s1, {==})
  +s3 = Arr.BP.lt.trans(Nat.add(Nat.add(sT, sD), 256n), Nat.add(M, 256n), B, s2, hQ)
  +eA = Equal.trans(Nat, Nat.add(Nat.add(sT, 256n), sD), Nat.add(sT, Nat.add(256n, sD)), Nat.add(Nat.add(sT, sD), 256n), Arr.C4.Nat.add_assoc(sT, 256n, sD),
    Equal.trans(Nat, Nat.add(sT, Nat.add(256n, sD)), Nat.add(sT, Nat.add(sD, 256n)), Nat.add(Nat.add(sT, sD), 256n), Equal.cong(Nat, Nat, z => Nat.add(sT, z), Nat.add(256n, sD), Nat.add(sD, 256n), Arr.C4.Nat.add_comm(256n, sD)), Equal.sym(Nat, Nat.add(Nat.add(sT, sD), 256n), Nat.add(sT, Nat.add(sD, 256n)), Arr.C4.Nat.add_assoc(sT, sD, 256n))))
  +hb = Nt.lt.sub(Nat.add(Nat.add(sT, 256n), sD), Nat.add(Nat.add(sT, sD), 256n), B, eA, s3)
  +b2 = Nt.ltB(Nat.add(sT, 256n), Nat.add(Nat.add(sT, 256n), sD), B, Nt.le.addr(Nat.add(sT, 256n), sD), hb)
  +bT = Nt.ltB(sT, Nat.add(sT, 256n), B, Nt.le.addr(sT, 256n), b2)
  +X148 = usum(T, 0)
  +v1 = ULV(T, 0, 0n, {==}, D, h2, bT)
  +v2 = SL.SSV("        ", X148, sT, v1, D, h2, b2)
  +v3 = ULV(Dr, Ustar.ssum("        ", X148), Nat.add(sT, 256n), v2, D, h2, hb)
  Nt.uinj(usum(Dr, Ustar.ssum("        ", X148)), U.checksum(blk), Equal.trans(Nat, U32.to_nat(usum(Dr, Ustar.ssum("        ", X148))), Nat.add(Nat.add(sT, 256n), sD), U32.to_nat(U.checksum(blk)), v3, Equal.sym(Nat, U32.to_nat(U.checksum(blk)), Nat.add(Nat.add(sT, 256n), sD), CKV(blk, D, h2, hb))))
