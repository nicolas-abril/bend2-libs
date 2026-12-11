# complete, part 3: a header SPEC accepts, read by header_at. Its
# checksum (CKS: the reader's sums are SPEC's checksum), its fields (each
# a string of the block's bytes, RDS), its path (prefix or not, PTH), its
# size (oct32, the size) and its kind; HG puts them through header_at.
import Base
import ../SPEC.bend as U
import ../ustar.bend as Ustar
import ../../u64/u64.bend as U64
import ../../u64/PROOF.bend as UP
import ../../byte-words/lists.bend as BL
import ../../byte-words/words.bend as UW
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ./sl.bend as SL
import ./sz.bend as SZ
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

# Reading the block
# -----------------

def XS(+xs: List<&2, U32>, +pre: List<&2, U32>, +T: List<&2, U32>, +F: List<&2, U32>, +Dr: List<&2, U32>, +W: List<&2, U32>, +blk: List<&2, U32>, +eSp: {BL.app(T, BL.app(F, Dr)) == blk : List<&2, U32>}, +hx: {xs == BL.app(pre, BL.app(blk, W)) : List<&2, U32>}) -> {xs == BL.app(BL.app(pre, T), BL.app(BL.str_bytes(X1.bs(F)), BL.app(Dr, W))) : List<&2, U32>}:
  %Equal.sym(List<&2, U32>, BL.str_bytes(X1.bs(F)), F, X1.SBB(F)) : {xs == BL.app(BL.app(pre, T), BL.app(_, BL.app(Dr, W))) : List<&2, U32>}
  %Equal.sym(List<&2, U32>, BL.app(BL.app(pre, T), BL.app(F, BL.app(Dr, W))), BL.app(pre, BL.app(T, BL.app(F, BL.app(Dr, W)))), Lk.app.assoc(pre, T, BL.app(F, BL.app(Dr, W)))) : {xs == _ : List<&2, U32>}
  %Lk.app.assoc(F, Dr, W) : {xs == BL.app(pre, BL.app(T, _)) : List<&2, U32>}
  %Lk.app.assoc(T, BL.app(F, Dr), W) : {xs == BL.app(pre, _) : List<&2, U32>}
  %Equal.sym(List<&2, U32>, BL.app(T, BL.app(F, Dr)), blk, eSp) : {xs == BL.app(pre, BL.app(_, W)) : List<&2, U32>}
  hx

# a field of the block, read as a string
def FRD(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +blk: List<&2, U32>, +W: List<&2, U32>, +hx: {xs == BL.app(pre, BL.app(blk, W)) : List<&2, U32>}, +hbk: {U.is_bytes(blk) == True{} : Bool}, +O: Nat, +K: Nat, +hOK: {Nat.is_lt(Nat.add(O, K), 1n+Pk.lenn(blk)) == True{} : Bool}, +j: U32, +hj: {U32.to_nat(j) == Nat.add(Pk.lenn(pre), O) : Nat}, +k: U32, +hk: {U32.to_nat(k) == K : Nat}, +hB: {Nat.is_lt(Nat.add(Nat.add(Pk.lenn(pre), O), K), Lk.Bd(d)) == True{} : Bool}) -> {Ustar.bytes_str(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), j, k) == (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), X1.bs(U.field(blk, O, K))) : Array<U32> & String}:
  +T = List.take(&2, U32, blk, O)
  +F = U.field(blk, O, K)
  +Dr = List.drop(&2, U32, blk, Nat.add(O, K))
  +S = X1.bs(F)
  +L = Pk.lenn(pre)
  +hO = Nt.ltB(O, Nat.add(O, K), 1n+Pk.lenn(blk), Nt.le.addr(O, K), hOK)
  +eT = X1.TKL(blk, O, hO)
  +eS = Equal.trans(Nat, String.length(S), Pk.lenn(F), K, X1.BSL(F), X1.FLL(blk, O, K, hOK))
  +eSp = X1.SPLF(blk, O, K)
  +hbF = X1.IB.l(F, Dr, ISB(T, BL.app(F, Dr), blk, eSp, hbk))
  +ePL = Equal.trans(Nat, Pk.lenn(BL.app(pre, T)), Nat.add(L, Pk.lenn(T)), Nat.add(L, O), Lk.lenn.app(pre, T), Equal.cong(Nat, Nat, z => Nat.add(L, z), Pk.lenn(T), O, eT))
  +eB = Equal.trans(Nat, Nat.add(Pk.lenn(BL.app(pre, T)), String.length(S)), Nat.add(Nat.add(L, O), String.length(S)), Nat.add(Nat.add(L, O), K), Equal.cong(Nat, Nat, z => Nat.add(z, String.length(S)), Pk.lenn(BL.app(pre, T)), Nat.add(L, O), ePL), Equal.cong(Nat, Nat, z => Nat.add(Nat.add(L, O), z), String.length(S), K, eS))
  HX.RDS(d, hd, h2, xs, hl, BL.app(pre, T), S, BL.app(Dr, W), XS(xs, pre, T, F, Dr, W, blk, eSp, hx), j, Equal.trans(Nat, U32.to_nat(j), Nat.add(L, O), Pk.lenn(BL.app(pre, T)), hj, Equal.sym(Nat, Pk.lenn(BL.app(pre, T)), Nat.add(L, O), ePL)), k, Equal.trans(Nat, U32.to_nat(k), K, String.length(S), hk, Equal.sym(Nat, String.length(S), K, eS)), X1.BSC(F, hbF), Nt.lt.sub(Nat.add(Pk.lenn(BL.app(pre, T)), String.length(S)), Nat.add(Nat.add(L, O), K), Lk.Bd(d), eB, hB))

# a byte of the block
def BYTE(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +blk: List<&2, U32>, +W: List<&2, U32>, +hx: {xs == BL.app(pre, BL.app(blk, W)) : List<&2, U32>}, +hbk: {U.is_bytes(blk) == True{} : Bool}, +O: Nat, +hO: {Nat.is_lt(O, Pk.lenn(blk)) == True{} : Bool}, +j: U32, +hj: {U32.to_nat(j) == Nat.add(Pk.lenn(pre), O) : Nat}, +hB: {Nat.is_lt(Nat.add(Pk.lenn(pre), O), Lk.Bd(d)) == True{} : Bool}) -> {UW.byte_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), j) == (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), U.at(blk, O)) : Array<U32> & U32}:
  +rs = Lk.rev_onto(xs, [])
  +P = Nat.add(Pk.lenn(pre), O)
  Equal.trans(Array<U32> & U32, UW.byte_at(Arr.AR.toArr(Pk.packr(d, rs)), j), (Arr.AR.toArr(Pk.packr(d, rs)), Pk.Sp(rs, P)), (Arr.AR.toArr(Pk.packr(d, rs)), U.at(blk, O)), T4.RDU(d, hd, rs, hl, j, P, hj, hB),
    Equal.cong(U32, Array<U32> & U32, v => (Arr.AR.toArr(Pk.packr(d, rs)), v), Pk.Sp(rs, P), U.at(blk, O), Equal.trans(U32, Pk.Sp(rs, P), Lk.at(BL.app(blk, W), O), U.at(blk, O), T5.SPXh(xs, pre, BL.app(blk, W), hx, O), X1.ATB(blk, W, O, hbk, hO))))

# the word holding byte 148 (the checksum's first digit) is not zero
def HWg(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +Z: List<&2, U32>, +hx: {xs == BL.app(pre, Z) : List<&2, U32>}, +Q: Nat, +hQ: {Nat.double(Nat.double(Q)) == Pk.lenn(pre) : Nat}, +hb: {Nat.is_lt(Nat.add(Pk.lenn(pre), 148n), Lk.Bd(d)) == True{} : Bool}, +v: U32, +hv: {Lk.at(Z, 148n) == v : U32}, +hv0: {U32.is_eq(v, 0) == False{} : Bool}) -> {U32.is_eq(Arr.AR.A.at(d, Pk.packr(d, Lk.rev_onto(xs, [])), Nat.add(Q, 37n)), 0) == False{} : Bool}:
  +L = Pk.lenn(pre)
  +X = Nat.add(Q, 37n)
  +V = Arr.AR.A.at(d, Pk.packr(d, Lk.rev_onto(xs, [])), X)
  +pos = Equal.trans(Nat, Nat.double(Nat.double(X)), Nat.add(Nat.double(Nat.double(Q)), 148n), Nat.add(L, 148n), Nt.DDA(Q, 37n), Equal.cong(Nat, Nat, z => Nat.add(z, 148n), Nat.double(Nat.double(Q)), L, hQ))
  +hV = Equal.trans(U32, U32.and(U32.shrn(V, 0n), 255), Pk.M.byte(d, Pk.packr(d, Lk.rev_onto(xs, [])), Nat.double(Nat.double(X))), v, Equal.sym(U32, Pk.M.byte(d, Pk.packr(d, Lk.rev_onto(xs, [])), Nat.double(Nat.double(X))), U32.and(U32.shrn(V, U32.to_nat(U32.shln(Pk.c4(0n), 3n))), 255), T4.mb.eq(d, Pk.packr(d, Lk.rev_onto(xs, [])), Nat.double(Nat.double(X)), X, 0n, Pk.q4.c0(X), Pk.r4.c0(X))),
    Equal.trans(U32, Pk.M.byte(d, Pk.packr(d, Lk.rev_onto(xs, [])), Nat.double(Nat.double(X))), Pk.M.byte(d, Pk.packr(d, Lk.rev_onto(xs, [])), Nat.add(L, 148n)), v, Equal.cong(Nat, U32, k => Pk.M.byte(d, Pk.packr(d, Lk.rev_onto(xs, [])), k), Nat.double(Nat.double(X)), Nat.add(L, 148n), pos),
      Equal.trans(U32, Pk.M.byte(d, Pk.packr(d, Lk.rev_onto(xs, [])), Nat.add(L, 148n)), Lk.at(Z, 148n), v, T5.BYT(d, hd, h2, xs, hl, pre, Z, hx, 148n, Pk.q4.lt(Nat.add(L, 148n), Arr.AR.P2(d), hb)), hv)))
  X1.WNZg(V, v, hV, hv0)

# The path
# --------

def PFX.k(+c: U32, +R: List<&2, U32>, z: Bool, -arr: Array<U32>, +off: U32, +nm: String, +N: List<&2, U32>, +enm: {nm == X1.bs(N) : String}, +ez: {U32.is_eq(c, 0) == z : Bool}, +ePre: {Ustar.bytes_str(arr, (off + 345 : U32), 155) == (arr, X1.bs(Con{c, R})) : Array<U32> & String}) -> {Ustar.hdr_pre0(z, arr, nm, off) == Ustar.hdr_size(Ustar.bytes_str(arr, (off + 124 : U32), 12), X1.bs(U.path_of.if(N, List.take(&2, U32, Con{c, R}, U.nul_at.if(z, U.nul_at(R))), List.is_empty(&2, U32, List.take(&2, U32, Con{c, R}, U.nul_at.if(z, U.nul_at(R)))))), off) : Ustar.Hdr}:
  match z:
    case True{}:
      %Equal.sym(String, nm, X1.bs(N), enm) : {Ustar.hdr_size(Ustar.bytes_str(arr, (off + 124 : U32), 12), _, off) == Ustar.hdr_size(Ustar.bytes_str(arr, (off + 124 : U32), 12), X1.bs(N), off) : Ustar.Hdr}
      {==}
    case False{}:
      +P0 : List<&2, U32> = Con{c, List.take(&2, U32, R, U.nul_at(R))}
      %Equal.sym(Array<U32> & String, Ustar.bytes_str(arr, (off + 345 : U32), 155), (arr, X1.bs(Con{c, R})), ePre) : {Ustar.hdr_pre(_, nm, off) == Ustar.hdr_size(Ustar.bytes_str(arr, (off + 124 : U32), 12), X1.bs(U.path_of.if(N, P0, False{})), off) : Ustar.Hdr}
      %Equal.sym(String, Ustar.cstr(X1.bs(Con{c, R}), SNil{}, Ustar.head_is(X1.bs(Con{c, R}), 0)), X1.bs(U.cstr(Con{c, R})), X1.CS0(Con{c, R})) : {Ustar.hdr_size(Ustar.bytes_str(arr, (off + 124 : U32), 12), Ustar.hdr_path(nm, _), off) == Ustar.hdr_size(Ustar.bytes_str(arr, (off + 124 : U32), 12), X1.bs(U.path_of.if(N, P0, False{})), off) : Ustar.Hdr}
      %Equal.sym(Bool, U32.is_eq(c, 0), False{}, ez) : {Ustar.hdr_size(Ustar.bytes_str(arr, (off + 124 : U32), 12), Ustar.hdr_path(nm, X1.bs(List.take(&2, U32, Con{c, R}, U.nul_at.if(_, U.nul_at(R))))), off) == Ustar.hdr_size(Ustar.bytes_str(arr, (off + 124 : U32), 12), X1.bs(U.path_of.if(N, P0, False{})), off) : Ustar.Hdr}
      %Equal.sym(String, nm, X1.bs(N), enm) : {Ustar.hdr_size(Ustar.bytes_str(arr, (off + 124 : U32), 12), Ustar.hdr_path(_, X1.bs(P0)), off) == Ustar.hdr_size(Ustar.bytes_str(arr, (off + 124 : U32), 12), X1.bs(U.path_of.if(N, P0, False{})), off) : Ustar.Hdr}
      %Equal.sym(String, X1.bs(List.append(&2, U32, P0, Con{47, N})), String.append(X1.bs(P0), X1.bs(Con{47, N})), X1.BSA(P0, Con{47, N})) : {Ustar.hdr_size(Ustar.bytes_str(arr, (off + 124 : U32), 12), Ustar.hdr_path(X1.bs(N), X1.bs(P0)), off) == Ustar.hdr_size(Ustar.bytes_str(arr, (off + 124 : U32), 12), _, off) : Ustar.Hdr}
      {==}

# the prefix byte, then the prefix: SPEC's path
def PFX(-arr: Array<U32>, +off: U32, +blk: List<&2, U32>, +nm: String, +enm: {nm == X1.bs(U.cstr(U.field(blk, 0n, 100n))) : String}, +eP: {UW.byte_at(arr, (off + 345 : U32)) == (arr, U.at(blk, 345n)) : Array<U32> & U32}, +ePre: {Ustar.bytes_str(arr, (off + 345 : U32), 155) == (arr, X1.bs(U.field(blk, 345n, 155n))) : Array<U32> & String}, +h345: {Nat.is_lt(345n, Pk.lenn(blk)) == True{} : Bool}) -> {Ustar.hdr_pfx(UW.byte_at(arr, (off + 345 : U32)), nm, off) == Ustar.hdr_size(Ustar.bytes_str(arr, (off + 124 : U32), 12), X1.bs(U.path_of(blk)), off) : Ustar.Hdr}:
  +c = U.at(blk, 345n)
  +R = List.take(&2, U32, List.drop(&2, U32, blk, 346n), 154n)
  +N = U.cstr(U.field(blk, 0n, 100n))
  +eF = Equal.cong(List<&2, U32>, List<&2, U32>, l => List.take(&2, U32, l, 155n), List.drop(&2, U32, blk, 345n), Con{c, List.drop(&2, U32, blk, 346n)}, X1.DRP(blk, 345n, h345))
  +ePre2 = Equal.trans(Array<U32> & String, Ustar.bytes_str(arr, (off + 345 : U32), 155), (arr, X1.bs(U.field(blk, 345n, 155n))), (arr, X1.bs(Con{c, R})), ePre, Equal.cong(List<&2, U32>, Array<U32> & String, l => (arr, X1.bs(l)), U.field(blk, 345n, 155n), Con{c, R}, eF))
  %Equal.sym(Array<U32> & U32, UW.byte_at(arr, (off + 345 : U32)), (arr, c), eP) : {Ustar.hdr_pfx(_, nm, off) == Ustar.hdr_size(Ustar.bytes_str(arr, (off + 124 : U32), 12), X1.bs(U.path_of(blk)), off) : Ustar.Hdr}
  %Equal.sym(List<&2, U32>, U.field(blk, 345n, 155n), Con{c, R}, eF) : {Ustar.hdr_pre0(U32.is_eq(c, 0), arr, nm, off) == Ustar.hdr_size(Ustar.bytes_str(arr, (off + 124 : U32), 12), X1.bs(U.path_of.if(N, U.cstr(_), List.is_empty(&2, U32, U.cstr(_)))), off) : Ustar.Hdr}
  PFX.k(c, R, U32.is_eq(c, 0), arr, off, nm, N, enm, {==}, ePre2)

# header_at from its pieces (HDRM.g with any checksum field and prefix)
def HG(-arr: Array<U32>, +off: U32, +n: U32, +nmF: String, +nm: String, +Pth: String, +sz: U64.U64, +kind: U32, +Hm: Bool, +X148: U32, +X356: U32, +CK: String, +Z: String, +hge: {U32.is_ge((off + 512 : U32), (n + 1 : U32)) == False{} : Bool}, +hz1: {Ustar.hz_loop(128n, Ustar.Hz{arr, True{}}, (off >> 2n : U32)) == Ustar.Hz{arr, Hm} : Ustar.Hz}, +hz2: {Hm == False{} : Bool}, +e148: {Ustar.hk_loop(148n, Ustar.Hk{arr, 0}, off) == Ustar.Hk{arr, X148} : Ustar.Hk}, +e356: {Ustar.hk_loop(356n, Ustar.Hk{arr, Ustar.ssum("        ", X148)}, (off + 156 : U32)) == Ustar.Hk{arr, X356} : Ustar.Hk}, +eCK: {Ustar.bytes_str(arr, (off + 148 : U32), 8) == (arr, CK) : Array<U32> & String}, +eOK: {Ustar.sum_ok(CK, X356) == True{} : Bool}, +eN: {Ustar.bytes_str(arr, off, 100) == (arr, nmF) : Array<U32> & String}, +eNF: {Ustar.cstr(nmF, SNil{}, Ustar.head_is(nmF, 0)) == nm : String}, +ePF: {Ustar.hdr_pfx(UW.byte_at(arr, (off + 345 : U32)), nm, off) == Ustar.hdr_size(Ustar.bytes_str(arr, (off + 124 : U32), 12), Pth, off) : Ustar.Hdr}, +eSZ: {Ustar.bytes_str(arr, (off + 124 : U32), 12) == (arr, Z) : Array<U32> & String}, +eU: {Ustar.size_num(Ustar.head_digit(Z), Z) == sz : U64.U64}, +eK: {UW.byte_at(arr, (off + 156 : U32)) == (arr, kind) : Array<U32> & U32}) -> {Ustar.header_at(arr, off, n) == Ustar.Hdr{arr, Pth, sz, kind, off, False{}} : Ustar.Hdr}:
  %Equal.sym(Bool, U32.is_ge((off + 512 : U32), (n + 1 : U32)), False{}, hge) : {Ustar.hdr_go(arr, off, _) == Ustar.Hdr{arr, Pth, sz, kind, off, False{}} : Ustar.Hdr}
  %Equal.sym(Ustar.Hz, Ustar.hz_loop(128n, Ustar.Hz{arr, True{}}, (off >> 2n : U32)), Ustar.Hz{arr, Hm}, hz1) : {Ustar.hdr_live(Ustar.hz_of(_), off) == Ustar.Hdr{arr, Pth, sz, kind, off, False{}} : Ustar.Hdr}
  %Equal.sym(Bool, Hm, False{}, hz2) : {Ustar.hdr_live(Ustar.hz_of(Ustar.Hz{arr, _}), off) == Ustar.Hdr{arr, Pth, sz, kind, off, False{}} : Ustar.Hdr}
  %Equal.sym(Ustar.Hk, Ustar.hk_loop(148n, Ustar.Hk{arr, 0}, off), Ustar.Hk{arr, X148}, e148) : {Ustar.hdr_sum(Ustar.hk_of(Ustar.hk_loop(356n, Ustar.hk_field(_), (off + 156 : U32))), off) == Ustar.Hdr{arr, Pth, sz, kind, off, False{}} : Ustar.Hdr}
  %Equal.sym(Ustar.Hk, Ustar.hk_loop(356n, Ustar.Hk{arr, Ustar.ssum("        ", X148)}, (off + 156 : U32)), Ustar.Hk{arr, X356}, e356) : {Ustar.hdr_sum(Ustar.hk_of(_), off) == Ustar.Hdr{arr, Pth, sz, kind, off, False{}} : Ustar.Hdr}
  %Equal.sym(Array<U32> & String, Ustar.bytes_str(arr, (off + 148 : U32), 8), (arr, CK), eCK) : {Ustar.hdr_cmp(_, X356, off) == Ustar.Hdr{arr, Pth, sz, kind, off, False{}} : Ustar.Hdr}
  %Equal.sym(Bool, Ustar.sum_ok(CK, X356), True{}, eOK) : {Ustar.hdr_ok(_, arr, off) == Ustar.Hdr{arr, Pth, sz, kind, off, False{}} : Ustar.Hdr}
  %Equal.sym(Array<U32> & String, Ustar.bytes_str(arr, off, 100), (arr, nmF), eN) : {Ustar.hdr_name(_, off) == Ustar.Hdr{arr, Pth, sz, kind, off, False{}} : Ustar.Hdr}
  %Equal.sym(String, Ustar.cstr(nmF, SNil{}, Ustar.head_is(nmF, 0)), nm, eNF) : {Ustar.hdr_pfx(UW.byte_at(arr, (off + 345 : U32)), _, off) == Ustar.Hdr{arr, Pth, sz, kind, off, False{}} : Ustar.Hdr}
  %Equal.sym(Ustar.Hdr, Ustar.hdr_pfx(UW.byte_at(arr, (off + 345 : U32)), nm, off), Ustar.hdr_size(Ustar.bytes_str(arr, (off + 124 : U32), 12), Pth, off), ePF) : {_ == Ustar.Hdr{arr, Pth, sz, kind, off, False{}} : Ustar.Hdr}
  %Equal.sym(Array<U32> & String, Ustar.bytes_str(arr, (off + 124 : U32), 12), (arr, Z), eSZ) : {Ustar.hdr_size(_, Pth, off) == Ustar.Hdr{arr, Pth, sz, kind, off, False{}} : Ustar.Hdr}
  %Equal.sym(U64.U64, Ustar.size_num(Ustar.head_digit(Z), Z), sz, eU) : {Ustar.hdr_kind(UW.byte_at(arr, (off + 156 : U32)), Pth, _, off) == Ustar.Hdr{arr, Pth, sz, kind, off, False{}} : Ustar.Hdr}
  %Equal.sym(Array<U32> & U32, UW.byte_at(arr, (off + 156 : U32)), (arr, kind), eK) : {Ustar.hdr_kind(_, Pth, sz, off) == Ustar.Hdr{arr, Pth, sz, kind, off, False{}} : Ustar.Hdr}
  {==}

# A header SPEC accepts
# ---------------------

def hdl(l: List<&2, U32>) -> U32:
  match l:
    case Nil{}:
      0
    case Con{h, t}:
      h

# byte O of the block heads its fields at O
def FHD(+blk: List<&2, U32>, +O: Nat, +K: Nat, +h: {Nat.is_lt(O, Pk.lenn(blk)) == True{} : Bool}) -> {hdl(U.field(blk, O, 1n+K)) == U.at(blk, O) : U32}:
  Equal.cong(List<&2, U32>, U32, l => hdl(List.take(&2, U32, l, 1n+K)), List.drop(&2, U32, blk, O), Con{U.at(blk, O), List.drop(&2, U32, blk, 1n+O)}, X1.DRP(blk, O, h))

def CKO.k1(+blk: List<&2, U32>, +c: U32, +cs: List<&2, U32>, +t: U32, +u: List<&2, U32>, +hf: {U.field(blk, 148n, 8n) == List.append(&2, U32, Con{c, cs}, Con{t, u}) : List<&2, U32>}, +hd: {U.odigits(Con{c, cs}) == True{} : Bool}, +ht: {Bool.or(U32.is_eq(t, 32), U32.is_eq(t, 0)) == True{} : Bool}, +S: U32, +hS: {U.oct32(Con{c, cs}) == S : U32}, +h148: {Nat.is_lt(148n, Pk.lenn(blk)) == True{} : Bool}) -> {Ustar.sum_ok(X1.bs(U.field(blk, 148n, 8n)), S) == True{} : Bool}:
  +F = U.field(blk, 148n, 8n)
  +ok = Equal.trans(Bool, Ustar.sum_ok(X1.bs(F), S), Ustar.sum_ok(X1.bs(List.append(&2, U32, Con{c, cs}, Con{t, u})), S), True{}, Equal.cong(List<&2, U32>, Bool, l => Ustar.sum_ok(X1.bs(l), S), F, List.append(&2, U32, Con{c, cs}, Con{t, u}), hf), X1.SOK2(c, cs, t, u, S, hd, X1.TRH(t, X1.bs(u), ht), hS))
  +ec = Equal.trans(U32, U.at(blk, 148n), hdl(F), c, Equal.sym(U32, hdl(F), U.at(blk, 148n), FHD(blk, 148n, 7n, h148)), Equal.cong(List<&2, U32>, U32, l => hdl(l), F, List.append(&2, U32, Con{c, cs}, Con{t, u}), hf))
  +nz = Equal.trans(Bool, U32.is_eq(U.at(blk, 148n), 0), U32.is_eq(c, 0), False{}, Equal.cong(U32, Bool, x => U32.is_eq(x, 0), U.at(blk, 148n), c, ec), X1.OD0(c, Arr.BP.and.l(U.is_odigit(c), U.odigits(cs), hd)))
  ok

def CKO.k2(+blk: List<&2, U32>, +c: U32, +cs: List<&2, U32>, +t: U32, +u: List<&2, U32>, +hf: {U.field(blk, 148n, 8n) == List.append(&2, U32, Con{c, cs}, Con{t, u}) : List<&2, U32>}, +hd: {U.odigits(Con{c, cs}) == True{} : Bool}, +ht: {Bool.or(U32.is_eq(t, 32), U32.is_eq(t, 0)) == True{} : Bool}, +S: U32, +hS: {U.oct32(Con{c, cs}) == S : U32}, +h148: {Nat.is_lt(148n, Pk.lenn(blk)) == True{} : Bool}) -> {U32.is_eq(U.at(blk, 148n), 0) == False{} : Bool}:
  +F = U.field(blk, 148n, 8n)
  +ok = Equal.trans(Bool, Ustar.sum_ok(X1.bs(F), S), Ustar.sum_ok(X1.bs(List.append(&2, U32, Con{c, cs}, Con{t, u})), S), True{}, Equal.cong(List<&2, U32>, Bool, l => Ustar.sum_ok(X1.bs(l), S), F, List.append(&2, U32, Con{c, cs}, Con{t, u}), hf), X1.SOK2(c, cs, t, u, S, hd, X1.TRH(t, X1.bs(u), ht), hS))
  +ec = Equal.trans(U32, U.at(blk, 148n), hdl(F), c, Equal.sym(U32, hdl(F), U.at(blk, 148n), FHD(blk, 148n, 7n, h148)), Equal.cong(List<&2, U32>, U32, l => hdl(l), F, List.append(&2, U32, Con{c, cs}, Con{t, u}), hf))
  +nz = Equal.trans(Bool, U32.is_eq(U.at(blk, 148n), 0), U32.is_eq(c, 0), False{}, Equal.cong(U32, Bool, x => U32.is_eq(x, 0), U.at(blk, 148n), c, ec), X1.OD0(c, Arr.BP.and.l(U.is_odigit(c), U.odigits(cs), hd)))
  nz

# the checksum field agrees with S, and its first byte is not 0
def CKO1(+blk: List<&2, U32>, cd: List<&2, U32>, o: U.Octal<U.field(blk, 148n, 8n), cd>, +S: U32, +hS: {U.oct32(cd) == S : U32}, +h148: {Nat.is_lt(148n, Pk.lenn(blk)) == True{} : Bool}) -> {Ustar.sum_ok(X1.bs(U.field(blk, 148n, 8n)), S) == True{} : Bool}:
  match cd o:
    case Nil{} U.Octal{+ts, +hf, +hd, +ht}:
      Arr.C1.Bool.clash.ft({Ustar.sum_ok(X1.bs(U.field(blk, 148n, 8n)), S) == True{} : Bool}, hd)
    case Con{+c, +cs} U.Octal{+ts, +hf, +hd, +ht}:
      match ts:
        case Nil{}:
          Arr.C1.Bool.clash.ft({Ustar.sum_ok(X1.bs(U.field(blk, 148n, 8n)), S) == True{} : Bool}, ht)
        case Con{+t, +u}:
          CKO.k1(blk, c, cs, t, u, hf, Arr.BP.and.r(Bool.not(List.is_empty(&2, U32, Con{c, cs})), U.odigits(Con{c, cs}), hd), Arr.BP.and.l(Bool.or(U32.is_eq(t, 32), U32.is_eq(t, 0)), U.terms(u), Arr.BP.and.r(Bool.not(List.is_empty(&2, U32, Con{t, u})), U.terms(Con{t, u}), ht)), S, hS, h148)

# the checksum field agrees with S, and its first byte is not 0
def CKO2(+blk: List<&2, U32>, cd: List<&2, U32>, o: U.Octal<U.field(blk, 148n, 8n), cd>, +S: U32, +hS: {U.oct32(cd) == S : U32}, +h148: {Nat.is_lt(148n, Pk.lenn(blk)) == True{} : Bool}) -> {U32.is_eq(U.at(blk, 148n), 0) == False{} : Bool}:
  match cd o:
    case Nil{} U.Octal{+ts, +hf, +hd, +ht}:
      Arr.C1.Bool.clash.ft({U32.is_eq(U.at(blk, 148n), 0) == False{} : Bool}, hd)
    case Con{+c, +cs} U.Octal{+ts, +hf, +hd, +ht}:
      match ts:
        case Nil{}:
          Arr.C1.Bool.clash.ft({U32.is_eq(U.at(blk, 148n), 0) == False{} : Bool}, ht)
        case Con{+t, +u}:
          CKO.k2(blk, c, cs, t, u, hf, Arr.BP.and.r(Bool.not(List.is_empty(&2, U32, Con{c, cs})), U.odigits(Con{c, cs}), hd), Arr.BP.and.l(Bool.or(U32.is_eq(t, 32), U32.is_eq(t, 0)), U.terms(u), Arr.BP.and.r(Bool.not(List.is_empty(&2, U32, Con{t, u})), U.terms(Con{t, u}), ht)), S, hS, h148)

# an octal field's digits, then a space or NUL: unoctn reads octn
def UNN(ds: List<&2, U32>, +t: U32, +u: List<&2, U32>, +acc: Nat, +hd: {U.odigits(ds) == True{} : Bool}, +ht: {Ustar.head_digit(SCon{Chr{t}, X1.bs(u)}) == False{} : Bool}) -> {Ustar.unoctn(X1.bs(List.append(&2, U32, ds, Con{t, u})), acc, Ustar.head_digit(X1.bs(List.append(&2, U32, ds, Con{t, u})))) == U.octn.go(ds, acc) : Nat}:
  match ds:
    case Nil{}:
      %Equal.sym(Bool, Ustar.head_digit(SCon{Chr{t}, X1.bs(u)}), False{}, ht) : {Ustar.unoctn(SCon{Chr{t}, X1.bs(u)}, acc, _) == acc : Nat}
      {==}
    case Con{+d, +r}:
      +h1 = Arr.BP.and.l(U.is_odigit(d), U.odigits(r), hd)
      +h2 = Arr.BP.and.r(U.is_odigit(d), U.odigits(r), hd)
      +X = X1.bs(List.append(&2, U32, r, Con{t, u}))
      %Equal.sym(Bool, Ustar.head_digit(SCon{Chr{d}, X}), True{}, X1.ODH(d, X, h1)) : {Ustar.unoctn(SCon{Chr{d}, X}, acc, _) == U.octn.go(r, Nat.add(Nat.mul(acc, 8n), U32.to_nat((d - 48 : U32)))) : Nat}
      UNN(r, t, u, Nat.add(Nat.mul(acc, 8n), U32.to_nat((d - 48 : U32))), h2, ht)

# the size field reads as sz
def SZV.k(+blk: List<&2, U32>, +sd: List<&2, U32>, +t: U32, +u: List<&2, U32>, +hf: {U.field(blk, 124n, 12n) == List.append(&2, U32, sd, Con{t, u}) : List<&2, U32>}, +hd: {U.odigits(sd) == True{} : Bool}, +ht: {Bool.or(U32.is_eq(t, 32), U32.is_eq(t, 0)) == True{} : Bool}, +size: Nat, +hs: {U.octn(sd) == size : Nat}, +sz: U32, +hsz: {U32.to_nat(sz) == size : Nat}, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hsb: {Nat.is_lt(size, Lk.Bd(D)) == True{} : Bool}) -> {U64.from_nat(Ustar.unoctn(X1.bs(U.field(blk, 124n, 12n)), 0n, Ustar.head_digit(X1.bs(U.field(blk, 124n, 12n))))) == U64.from_u32(sz) : U64.U64}:
  +Fz = List.append(&2, U32, sd, Con{t, u})
  +eN = Equal.trans(Nat, Ustar.unoctn(X1.bs(U.field(blk, 124n, 12n)), 0n, Ustar.head_digit(X1.bs(U.field(blk, 124n, 12n)))), Ustar.unoctn(X1.bs(Fz), 0n, Ustar.head_digit(X1.bs(Fz))), U32.to_nat(sz), Equal.cong(List<&2, U32>, Nat, l => Ustar.unoctn(X1.bs(l), 0n, Ustar.head_digit(X1.bs(l))), U.field(blk, 124n, 12n), Fz, hf),
    Equal.trans(Nat, Ustar.unoctn(X1.bs(Fz), 0n, Ustar.head_digit(X1.bs(Fz))), U.octn.go(sd, 0n), U32.to_nat(sz), UNN(sd, t, u, 0n, hd, X1.TRH(t, X1.bs(u), ht)), Equal.trans(Nat, U.octn.go(sd, 0n), size, U32.to_nat(sz), hs, Equal.sym(Nat, U32.to_nat(sz), size, hsz))))
  Equal.trans(U64.U64, U64.from_nat(Ustar.unoctn(X1.bs(U.field(blk, 124n, 12n)), 0n, Ustar.head_digit(X1.bs(U.field(blk, 124n, 12n))))), U64.from_nat(U64.to_nat(U64.from_u32(sz))), U64.from_u32(sz), Equal.cong(Nat, U64.U64, z => U64.from_nat(z), Ustar.unoctn(X1.bs(U.field(blk, 124n, 12n)), 0n, Ustar.head_digit(X1.bs(U.field(blk, 124n, 12n)))), U64.to_nat(U64.from_u32(sz)), eN), UP.FROMTO(U64.from_u32(sz)))

# the size field's head is a digit
def SZH(+blk: List<&2, U32>, sd: List<&2, U32>, +t: U32, +u: List<&2, U32>, +hf: {U.field(blk, 124n, 12n) == List.append(&2, U32, sd, Con{t, u}) : List<&2, U32>}, +hd: {Bool.and(Bool.not(List.is_empty(&2, U32, sd)), U.odigits(sd)) == True{} : Bool}) -> {Ustar.head_digit(X1.bs(U.field(blk, 124n, 12n))) == True{} : Bool}:
  match sd:
    case Nil{}:
      Arr.C1.Bool.clash.ft({Ustar.head_digit(X1.bs(U.field(blk, 124n, 12n))) == True{} : Bool}, hd)
    case Con{+d, +r}:
      %Equal.sym(List<&2, U32>, U.field(blk, 124n, 12n), List.append(&2, U32, Con{d, r}, Con{t, u}), hf) : {Ustar.head_digit(X1.bs(_)) == True{} : Bool}
      X1.ODH(d, X1.bs(List.append(&2, U32, r, Con{t, u})), Arr.BP.and.l(U.is_odigit(d), U.odigits(r), Arr.BP.and.r(Bool.not(List.is_empty(&2, U32, Con{d, r})), U.odigits(Con{d, r}), hd)))

def SZV(+blk: List<&2, U32>, +sd: List<&2, U32>, o: U.Octal<U.field(blk, 124n, 12n), sd>, +size: Nat, +hs: {U.octn(sd) == size : Nat}, +sz: U32, +hsz: {U32.to_nat(sz) == size : Nat}, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hsb: {Nat.is_lt(size, Lk.Bd(D)) == True{} : Bool}) -> {Ustar.size_num(Ustar.head_digit(X1.bs(U.field(blk, 124n, 12n))), X1.bs(U.field(blk, 124n, 12n))) == U64.from_u32(sz) : U64.U64}:
  match o:
    case U.Octal{+ts, +hf, +hd, +ht}:
      match ts:
        case Nil{}:
          Arr.C1.Bool.clash.ft({Ustar.size_num(Ustar.head_digit(X1.bs(U.field(blk, 124n, 12n))), X1.bs(U.field(blk, 124n, 12n))) == U64.from_u32(sz) : U64.U64}, ht)
        case Con{+t, +u}:
          Equal.trans(U64.U64, Ustar.size_num(Ustar.head_digit(X1.bs(U.field(blk, 124n, 12n))), X1.bs(U.field(blk, 124n, 12n))), U64.from_nat(Ustar.unoctn(X1.bs(U.field(blk, 124n, 12n)), 0n, Ustar.head_digit(X1.bs(U.field(blk, 124n, 12n))))), U64.from_u32(sz), SZ.SN(X1.bs(U.field(blk, 124n, 12n)), SZH(blk, sd, t, u, hf, hd)),
            SZV.k(blk, sd, t, u, hf, Arr.BP.and.r(Bool.not(List.is_empty(&2, U32, sd)), U.odigits(sd), hd), Arr.BP.and.l(Bool.or(U32.is_eq(t, 32), U32.is_eq(t, 0)), U.terms(u), Arr.BP.and.r(Bool.not(List.is_empty(&2, U32, Con{t, u})), U.terms(Con{t, u}), ht)), size, hs, sz, hsz, D, h2, hsb))

def BND(+d: Nat, +L: Nat, +k: Nat, +hk: {Nat.is_lt(k, 512n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(L, 512n), Lk.Bd(d)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(L, k), Lk.Bd(d)) == True{} : Bool}:
  Arr.BP.lt.trans(Nat.add(L, k), Nat.add(L, 512n), Lk.Bd(d), Nt.lt.addl(L, k, 512n, hk), hB)

def BND2(+d: Nat, +L: Nat, +O: Nat, +K: Nat, +hk: {Nat.is_lt(Nat.add(O, K), 512n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(L, 512n), Lk.Bd(d)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.add(L, O), K), Lk.Bd(d)) == True{} : Bool}:
  Nt.lt.sub(Nat.add(Nat.add(L, O), K), Nat.add(L, Nat.add(O, K)), Lk.Bd(d), Arr.C4.Nat.add_assoc(L, O, K), BND(d, L, Nat.add(O, K), hk, hB))

def LB0(+blk: List<&2, U32>, +hlen: {Pk.lenn(blk) == 512n : Nat}, +x: Nat, +hx: {Nat.is_lt(x, 512n) == True{} : Bool}) -> {Nat.is_lt(x, Pk.lenn(blk)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(x, Pk.lenn(blk)), Nat.is_lt(x, 512n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(x, z), Pk.lenn(blk), 512n, hlen), hx)

def LB1(+blk: List<&2, U32>, +hlen: {Pk.lenn(blk) == 512n : Nat}, +x: Nat, +hx: {Nat.is_lt(x, 513n) == True{} : Bool}) -> {Nat.is_lt(x, 1n+Pk.lenn(blk)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(x, 1n+Pk.lenn(blk)), Nat.is_lt(x, 513n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(x, 1n+z), Pk.lenn(blk), 512n, hlen), hx)

# header_at on a header SPEC accepts: its path, size and kind
def HDR(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +blk: List<&2, U32>, +W: List<&2, U32>, +hx: {xs == BL.app(pre, BL.app(blk, W)) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +Q: Nat, +hQ: {Nat.double(Nat.double(Q)) == Pk.lenn(pre) : Nat}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +hM: {Nat.is_lt(Nat.add(Pk.lenn(pre), 512n), 1n+Pk.lenn(xs)) == True{} : Bool}, +hbk: {U.is_bytes(blk) == True{} : Bool}, +kind: U32, +path: List<&2, U32>, +size: Nat, h: U.Header<blk, kind, path, size>, +sz: U32, +hsz: {U32.to_nat(sz) == size : Nat}, +D: Nat, +h2D: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hsb: {Nat.is_lt(size, Lk.Bd(D)) == True{} : Bool}, +Lb: Nat, +hLb: {512n == Lb : Nat}, +Dc: Nat, +h2c: {Nat.is_lt(2n+Dc, 32n) == True{} : Bool}, +hQc: {Nat.is_lt(Nat.add(1n+Nat.mul(Lb, 255n), 256n), Lk.Bd(Dc)) == True{} : Bool}) -> {Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), X1.bs(path), U64.from_u32(sz), kind, off, False{}} : Ustar.Hdr}:
  match h:
    case U.Header{+hl0, +hm, +hv, +sd, +szo, +hs, +cd, +cko, +hc, +hk, +hp}:
      +L = Pk.lenn(pre)
      +rs = Lk.rev_onto(xs, [])
      +hB = Nt.ltB(Nat.add(L, 512n), Pk.lenn(xs), Lk.Bd(d), hM, Pk.lt.pred(Pk.lenn(xs), Lk.Bd(d), hN))
      +hlen = Equal.trans(Nat, Pk.lenn(blk), List.length(&2, U32, blk), 512n, Equal.sym(Nat, List.length(&2, U32, blk), Pk.lenn(blk), SL.LEN(blk)), hl0)
      +eS = CKS(blk, hbk, Lb, Equal.trans(Nat, Pk.lenn(blk), 512n, Lb, hlen, hLb), Dc, h2c, hQc)
      +hS = Equal.trans(U32, U.oct32(cd), U.checksum(blk), usum(List.drop(&2, U32, blk, 156n), Ustar.ssum("        ", usum(List.take(&2, U32, blk, 148n), 0))), hc, Equal.sym(U32, usum(List.drop(&2, U32, blk, 156n), Ustar.ssum("        ", usum(List.take(&2, U32, blk, 148n), 0))), U.checksum(blk), eS))
      +hge = T5.geb(d, h2, off, n, L, Pk.lenn(xs), hoff, hn, hN, hM)
      +hz1 = T4.HZL(d, hd, h2, rs, 128n, True{}, (off >> 2n : U32), Q, T5.qoff(off, L, Q, hoff, hQ), T5.hzb(d, L, Q, hQ, hB))
      +e148 = HK1(d, hd, h2, xs, hl, pre, blk, W, hx, off, hoff, hbk, LB1(blk, hlen, 148n, {==}), BND(d, L, 148n, {==}, hB))
      +e356 = HK2(d, hd, h2, xs, hl, pre, blk, W, hx, off, hoff, hbk, hlen, Ustar.ssum("        ", usum(List.take(&2, U32, blk, 148n), 0)), Nt.lt.sub(Nat.add(Nat.add(L, 156n), 356n), Nat.add(L, 512n), Lk.Bd(d), Arr.C4.Nat.add_assoc(L, 156n, 356n), hB))
      +eCK = FRD(d, hd, h2, xs, hl, pre, blk, W, hx, hbk, 148n, 8n, LB1(blk, hlen, 156n, {==}), (off + 148 : U32), Lk.uadd(d, h2, off, 148, L, 148n, hoff, {==}, BND(d, L, 148n, {==}, hB)), 8, {==}, BND2(d, L, 148n, 8n, {==}, hB))
      +eN = FRD(d, hd, h2, xs, hl, pre, blk, W, hx, hbk, 0n, 100n, LB1(blk, hlen, 100n, {==}), off, Equal.trans(Nat, U32.to_nat(off), L, Nat.add(L, 0n), hoff, Equal.sym(Nat, Nat.add(L, 0n), L, Arr.C4.Nat.add_zero(L))), 100, {==}, BND2(d, L, 0n, 100n, {==}, hB))
      +eP = BYTE(d, hd, xs, hl, pre, blk, W, hx, hbk, 345n, LB0(blk, hlen, 345n, {==}), (off + 345 : U32), Lk.uadd(d, h2, off, 345, L, 345n, hoff, {==}, BND(d, L, 345n, {==}, hB)), BND(d, L, 345n, {==}, hB))
      +ePre = FRD(d, hd, h2, xs, hl, pre, blk, W, hx, hbk, 345n, 155n, LB1(blk, hlen, 500n, {==}), (off + 345 : U32), Lk.uadd(d, h2, off, 345, L, 345n, hoff, {==}, BND(d, L, 345n, {==}, hB)), 155, {==}, BND2(d, L, 345n, 155n, {==}, hB))
      +ePF = PFX(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, blk, X1.bs(U.cstr(U.field(blk, 0n, 100n))), {==}, eP, ePre, LB0(blk, hlen, 345n, {==}))
      +eSZ = FRD(d, hd, h2, xs, hl, pre, blk, W, hx, hbk, 124n, 12n, LB1(blk, hlen, 136n, {==}), (off + 124 : U32), Lk.uadd(d, h2, off, 124, L, 124n, hoff, {==}, BND(d, L, 124n, {==}, hB)), 12, {==}, BND2(d, L, 124n, 12n, {==}, hB))
      +eU = SZV(blk, sd, szo, size, hs, sz, hsz, D, h2D, hsb)
      +eK = Equal.trans(Array<U32> & U32, UW.byte_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), (off + 156 : U32)), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), U.at(blk, 156n)), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), kind), BYTE(d, hd, xs, hl, pre, blk, W, hx, hbk, 156n, LB0(blk, hlen, 156n, {==}), (off + 156 : U32), Lk.uadd(d, h2, off, 156, L, 156n, hoff, {==}, BND(d, L, 156n, {==}, hB)), BND(d, L, 156n, {==}, hB)), Equal.cong(U32, Array<U32> & U32, v => (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), v), U.at(blk, 156n), kind, hk))
      +ep = Equal.cong(List<&2, U32>, Ustar.Hdr, p => Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), X1.bs(p), U64.from_u32(sz), kind, off, False{}}, U.path_of(blk), path, hp)
      +eOK = CKO1(blk, cd, cko, usum(List.drop(&2, U32, blk, 156n), Ustar.ssum("        ", usum(List.take(&2, U32, blk, 148n), 0))), hS, LB0(blk, hlen, 148n, {==}))
      +nz = CKO2(blk, cd, cko, usum(List.drop(&2, U32, blk, 156n), Ustar.ssum("        ", usum(List.take(&2, U32, blk, 148n), 0))), hS, LB0(blk, hlen, 148n, {==}))
      +hz2 = T4.HZ.f(d, Pk.packr(d, rs), 128n, True{}, Q, 37n, {==}, HWg(d, hd, h2, xs, hl, pre, BL.app(blk, W), hx, Q, hQ, BND(d, L, 148n, {==}, hB), U.at(blk, 148n), X1.ATB(blk, W, 148n, hbk, LB0(blk, hlen, 148n, {==})), nz))
      Equal.trans(Ustar.Hdr, Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n), Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), X1.bs(U.path_of(blk)), U64.from_u32(sz), kind, off, False{}}, Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), X1.bs(path), U64.from_u32(sz), kind, off, False{}}, HG(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n, X1.bs(U.field(blk, 0n, 100n)), X1.bs(U.cstr(U.field(blk, 0n, 100n))), X1.bs(U.path_of(blk)), U64.from_u32(sz), kind, T4.HZm(d, Pk.packr(d, rs), 128n, True{}, Q), usum(List.take(&2, U32, blk, 148n), 0), usum(List.drop(&2, U32, blk, 156n), Ustar.ssum("        ", usum(List.take(&2, U32, blk, 148n), 0))), X1.bs(U.field(blk, 148n, 8n)), X1.bs(U.field(blk, 124n, 12n)), hge, hz1, hz2, e148, e356, eCK, eOK, eN, X1.CS0(U.field(blk, 0n, 100n)), ePF, eSZ, eU, eK), ep)


# the size a HeaderP's field reads as (a pax size record overrides it)
def zs(+blk: List<&2, U32>) -> U64.U64:
  Ustar.size_num(Ustar.head_digit(X1.bs(U.field(blk, 124n, 12n))), X1.bs(U.field(blk, 124n, 12n)))

def HDRP(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +blk: List<&2, U32>, +W: List<&2, U32>, +hx: {xs == BL.app(pre, BL.app(blk, W)) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +Q: Nat, +hQ: {Nat.double(Nat.double(Q)) == Pk.lenn(pre) : Nat}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +hM: {Nat.is_lt(Nat.add(Pk.lenn(pre), 512n), 1n+Pk.lenn(xs)) == True{} : Bool}, +hbk: {U.is_bytes(blk) == True{} : Bool}, +kind: U32, +path: List<&2, U32>, h: U.HeaderP<blk, kind, path>, +Lb: Nat, +hLb: {512n == Lb : Nat}, +Dc: Nat, +h2c: {Nat.is_lt(2n+Dc, 32n) == True{} : Bool}, +hQc: {Nat.is_lt(Nat.add(1n+Nat.mul(Lb, 255n), 256n), Lk.Bd(Dc)) == True{} : Bool}) -> {Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), X1.bs(path), zs(blk), kind, off, False{}} : Ustar.Hdr}:
  match h:
    case U.HeaderP{+hl0, +hm, +hv, +cd, +cko, +hc, +hk, +hp}:
      +L = Pk.lenn(pre)
      +rs = Lk.rev_onto(xs, [])
      +hB = Nt.ltB(Nat.add(L, 512n), Pk.lenn(xs), Lk.Bd(d), hM, Pk.lt.pred(Pk.lenn(xs), Lk.Bd(d), hN))
      +hlen = Equal.trans(Nat, Pk.lenn(blk), List.length(&2, U32, blk), 512n, Equal.sym(Nat, List.length(&2, U32, blk), Pk.lenn(blk), SL.LEN(blk)), hl0)
      +eS = CKS(blk, hbk, Lb, Equal.trans(Nat, Pk.lenn(blk), 512n, Lb, hlen, hLb), Dc, h2c, hQc)
      +hS = Equal.trans(U32, U.oct32(cd), U.checksum(blk), usum(List.drop(&2, U32, blk, 156n), Ustar.ssum("        ", usum(List.take(&2, U32, blk, 148n), 0))), hc, Equal.sym(U32, usum(List.drop(&2, U32, blk, 156n), Ustar.ssum("        ", usum(List.take(&2, U32, blk, 148n), 0))), U.checksum(blk), eS))
      +hge = T5.geb(d, h2, off, n, L, Pk.lenn(xs), hoff, hn, hN, hM)
      +hz1 = T4.HZL(d, hd, h2, rs, 128n, True{}, (off >> 2n : U32), Q, T5.qoff(off, L, Q, hoff, hQ), T5.hzb(d, L, Q, hQ, hB))
      +e148 = HK1(d, hd, h2, xs, hl, pre, blk, W, hx, off, hoff, hbk, LB1(blk, hlen, 148n, {==}), BND(d, L, 148n, {==}, hB))
      +e356 = HK2(d, hd, h2, xs, hl, pre, blk, W, hx, off, hoff, hbk, hlen, Ustar.ssum("        ", usum(List.take(&2, U32, blk, 148n), 0)), Nt.lt.sub(Nat.add(Nat.add(L, 156n), 356n), Nat.add(L, 512n), Lk.Bd(d), Arr.C4.Nat.add_assoc(L, 156n, 356n), hB))
      +eCK = FRD(d, hd, h2, xs, hl, pre, blk, W, hx, hbk, 148n, 8n, LB1(blk, hlen, 156n, {==}), (off + 148 : U32), Lk.uadd(d, h2, off, 148, L, 148n, hoff, {==}, BND(d, L, 148n, {==}, hB)), 8, {==}, BND2(d, L, 148n, 8n, {==}, hB))
      +eN = FRD(d, hd, h2, xs, hl, pre, blk, W, hx, hbk, 0n, 100n, LB1(blk, hlen, 100n, {==}), off, Equal.trans(Nat, U32.to_nat(off), L, Nat.add(L, 0n), hoff, Equal.sym(Nat, Nat.add(L, 0n), L, Arr.C4.Nat.add_zero(L))), 100, {==}, BND2(d, L, 0n, 100n, {==}, hB))
      +eP = BYTE(d, hd, xs, hl, pre, blk, W, hx, hbk, 345n, LB0(blk, hlen, 345n, {==}), (off + 345 : U32), Lk.uadd(d, h2, off, 345, L, 345n, hoff, {==}, BND(d, L, 345n, {==}, hB)), BND(d, L, 345n, {==}, hB))
      +ePre = FRD(d, hd, h2, xs, hl, pre, blk, W, hx, hbk, 345n, 155n, LB1(blk, hlen, 500n, {==}), (off + 345 : U32), Lk.uadd(d, h2, off, 345, L, 345n, hoff, {==}, BND(d, L, 345n, {==}, hB)), 155, {==}, BND2(d, L, 345n, 155n, {==}, hB))
      +ePF = PFX(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, blk, X1.bs(U.cstr(U.field(blk, 0n, 100n))), {==}, eP, ePre, LB0(blk, hlen, 345n, {==}))
      +eSZ = FRD(d, hd, h2, xs, hl, pre, blk, W, hx, hbk, 124n, 12n, LB1(blk, hlen, 136n, {==}), (off + 124 : U32), Lk.uadd(d, h2, off, 124, L, 124n, hoff, {==}, BND(d, L, 124n, {==}, hB)), 12, {==}, BND2(d, L, 124n, 12n, {==}, hB))
      +eK = Equal.trans(Array<U32> & U32, UW.byte_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), (off + 156 : U32)), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), U.at(blk, 156n)), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), kind), BYTE(d, hd, xs, hl, pre, blk, W, hx, hbk, 156n, LB0(blk, hlen, 156n, {==}), (off + 156 : U32), Lk.uadd(d, h2, off, 156, L, 156n, hoff, {==}, BND(d, L, 156n, {==}, hB)), BND(d, L, 156n, {==}, hB)), Equal.cong(U32, Array<U32> & U32, v => (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), v), U.at(blk, 156n), kind, hk))
      +ep = Equal.cong(List<&2, U32>, Ustar.Hdr, p => Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), X1.bs(p), zs(blk), kind, off, False{}}, U.path_of(blk), path, hp)
      +eOK = CKO1(blk, cd, cko, usum(List.drop(&2, U32, blk, 156n), Ustar.ssum("        ", usum(List.take(&2, U32, blk, 148n), 0))), hS, LB0(blk, hlen, 148n, {==}))
      +nz = CKO2(blk, cd, cko, usum(List.drop(&2, U32, blk, 156n), Ustar.ssum("        ", usum(List.take(&2, U32, blk, 148n), 0))), hS, LB0(blk, hlen, 148n, {==}))
      +hz2 = T4.HZ.f(d, Pk.packr(d, rs), 128n, True{}, Q, 37n, {==}, HWg(d, hd, h2, xs, hl, pre, BL.app(blk, W), hx, Q, hQ, BND(d, L, 148n, {==}, hB), U.at(blk, 148n), X1.ATB(blk, W, 148n, hbk, LB0(blk, hlen, 148n, {==})), nz))
      Equal.trans(Ustar.Hdr, Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n), Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), X1.bs(U.path_of(blk)), zs(blk), kind, off, False{}}, Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), X1.bs(path), zs(blk), kind, off, False{}}, HG(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n, X1.bs(U.field(blk, 0n, 100n)), X1.bs(U.cstr(U.field(blk, 0n, 100n))), X1.bs(U.path_of(blk)), zs(blk), kind, T4.HZm(d, Pk.packr(d, rs), 128n, True{}, Q), usum(List.take(&2, U32, blk, 148n), 0), usum(List.drop(&2, U32, blk, 156n), Ustar.ssum("        ", usum(List.take(&2, U32, blk, 148n), 0))), X1.bs(U.field(blk, 148n, 8n)), X1.bs(U.field(blk, 124n, 12n)), hge, hz1, hz2, e148, e356, eCK, eOK, eN, X1.CS0(U.field(blk, 0n, 100n)), ePF, eSZ, {==}, eK), ep)
