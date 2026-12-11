# read_head, part 1: a header block SPEC accepts, read by header_at in a
# window. proof/ux3's HDR and HDRP read a SPEC header in the packed archive
# toArr(packr(d, rev(xs))); here the same reads go through wb.bend's window
# lemmas over any array toArr(t) whose first |xs| bytes are xs (WB.WL), so
# every bound is within xs (1 + |xs|) and d only bounds U32 sums. HCw takes
# the pieces a Header and a HeaderP share and reads the size field as its
# field reads (ux3's zs); ZSO reads an octal size field as its value.
import Base
import ../SPEC.bend as U
import ../ustar.bend as Ustar
import ../../u64/u64.bend as U64
import ../../byte-words/lists.bend as BL
import ../../byte-words/words.bend as UW
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ./sl.bend as SL
import ./sz.bend as SZ
import ./tar5.bend as T5
import ./ux1.bend as X1
import ./ux3.bend as X3
import ./wb.bend as WB
import ./wh.bend as Wh

# L + k below X, for k below 512 and L + 512 below X
def BX(+X: Nat, +L: Nat, +k: Nat, +hk: {Nat.is_lt(k, 512n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(L, 512n), X) == True{} : Bool}) -> {Nat.is_lt(Nat.add(L, k), X) == True{} : Bool}:
  Arr.BP.lt.trans(Nat.add(L, k), Nat.add(L, 512n), X, Nt.lt.addl(L, k, 512n, hk), hB)

def BX2(+X: Nat, +L: Nat, +O: Nat, +K: Nat, +hk: {Nat.is_lt(Nat.add(O, K), 512n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(L, 512n), X) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.add(L, O), K), X) == True{} : Bool}:
  Nt.lt.sub(Nat.add(Nat.add(L, O), K), Nat.add(L, Nat.add(O, K)), X, Arr.C4.Nat.add_assoc(L, O, K), BX(X, L, Nat.add(O, K), hk, hB))

# the reader's first 148 bytes summed
def HK1w(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +t: Arr.D.BT, +ht: {WB.WL(t, Pk.lenn(xs), 0n) == xs : List<&2, U32>}, +hw: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +blk: List<&2, U32>, +W: List<&2, U32>, +hx: {xs == BL.app(pre, BL.app(blk, W)) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +hbk: {U.is_bytes(blk) == True{} : Bool}, +h148: {Nat.is_lt(148n, 1n+Pk.lenn(blk)) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(Pk.lenn(pre), 148n), 1n+Pk.lenn(xs)) == True{} : Bool}) -> {Ustar.hk_loop(148n, Ustar.Hk{Arr.AR.toArr(t), 0}, off) == Ustar.Hk{Arr.AR.toArr(t), X3.usum(List.take(&2, U32, blk, 148n), 0)} : Ustar.Hk}:
  +rs = Lk.rev_onto(xs, [])
  +L = Pk.lenn(pre)
  +Z = BL.app(blk, W)
  +rz = Lk.rev_onto(BL.app(pre, Z), [])
  +E = Equal.trans(U32, T5.sumP(148n, rs, L, 0), T5.sumP(148n, rz, L, 0), X3.usum(List.take(&2, U32, blk, 148n), 0), Equal.cong(List<&2, U32>, U32, l => T5.sumP(148n, Lk.rev_onto(l, []), L, 0), xs, BL.app(pre, Z), hx),
    Equal.trans(U32, T5.sumP(148n, rz, L, 0), T5.sumP(148n, rz, Nat.add(L, 0n), 0), X3.usum(List.take(&2, U32, blk, 148n), 0), Equal.cong(Nat, U32, k => T5.sumP(148n, rz, k, 0), L, Nat.add(L, 0n), Equal.sym(Nat, Nat.add(L, 0n), L, Arr.C4.Nat.add_zero(L))),
      Equal.trans(U32, T5.sumP(148n, rz, Nat.add(L, 0n), 0), T5.sumI(148n, Z, 0n, 0), X3.usum(List.take(&2, U32, blk, 148n), 0), T5.SPE(148n, pre, Z, 0n, 0), X3.SIT(blk, 148n, W, 0, h148, hbk))))
  Equal.trans(Ustar.Hk, Ustar.hk_loop(148n, Ustar.Hk{Arr.AR.toArr(t), 0}, off), Ustar.Hk{Arr.AR.toArr(t), T5.sumP(148n, rs, L, 0)}, Ustar.Hk{Arr.AR.toArr(t), X3.usum(List.take(&2, U32, blk, 148n), 0)}, WB.HKL(d, h2, xs, t, ht, hw, 148n, L, 0, off, hoff, hB), Equal.cong(U32, Ustar.Hk, v => Ustar.Hk{Arr.AR.toArr(t), v}, T5.sumP(148n, rs, L, 0), X3.usum(List.take(&2, U32, blk, 148n), 0), E))

# the reader's last 356 bytes summed
def HK2w(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +t: Arr.D.BT, +ht: {WB.WL(t, Pk.lenn(xs), 0n) == xs : List<&2, U32>}, +hw: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +blk: List<&2, U32>, +W: List<&2, U32>, +hx: {xs == BL.app(pre, BL.app(blk, W)) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +hbk: {U.is_bytes(blk) == True{} : Bool}, +hlen: {Pk.lenn(blk) == 512n : Nat}, +s1: U32, +hB: {Nat.is_lt(Nat.add(Nat.add(Pk.lenn(pre), 156n), 356n), 1n+Pk.lenn(xs)) == True{} : Bool}) -> {Ustar.hk_loop(356n, Ustar.Hk{Arr.AR.toArr(t), s1}, (off + 156 : U32)) == Ustar.Hk{Arr.AR.toArr(t), X3.usum(List.drop(&2, U32, blk, 156n), s1)} : Ustar.Hk}:
  +rs = Lk.rev_onto(xs, [])
  +L = Pk.lenn(pre)
  +Z = BL.app(blk, W)
  +rz = Lk.rev_onto(BL.app(pre, Z), [])
  +Dr = List.drop(&2, U32, blk, 156n)
  +h156 = Equal.trans(Bool, Nat.is_lt(156n, 1n+Pk.lenn(blk)), Nat.is_lt(156n, 513n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(156n, 1n+z), Pk.lenn(blk), 512n, hlen), {==})
  +eDl = X3.ADC(156n, Pk.lenn(Dr), 356n, Equal.trans(Nat, Nat.add(156n, Pk.lenn(Dr)), Pk.lenn(blk), 512n, X1.DRL(blk, 156n, h156), hlen))
  +hK = Equal.trans(Bool, Nat.is_lt(356n, 1n+Pk.lenn(Dr)), Nat.is_lt(356n, 357n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(356n, 1n+z), Pk.lenn(Dr), 356n, eDl), {==})
  +hDl = Equal.trans(Bool, Nat.is_lt(Pk.lenn(Dr), 357n), Nat.is_lt(356n, 357n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 357n), Pk.lenn(Dr), 356n, eDl), {==})
  +hbD = X3.ISB(List.take(&2, U32, blk, 156n), Dr, blk, X1.TKD(blk, 156n), hbk)
  +b156 = Nt.ltB(Nat.add(L, 156n), Nat.add(Nat.add(L, 156n), 356n), 1n+Pk.lenn(xs), Nt.le.addr(Nat.add(L, 156n), 356n), hB)
  +E = Equal.trans(U32, T5.sumP(356n, rs, Nat.add(L, 156n), s1), T5.sumP(356n, rz, Nat.add(L, 156n), s1), X3.usum(Dr, s1), Equal.cong(List<&2, U32>, U32, l => T5.sumP(356n, Lk.rev_onto(l, []), Nat.add(L, 156n), s1), xs, BL.app(pre, Z), hx),
    Equal.trans(U32, T5.sumP(356n, rz, Nat.add(L, 156n), s1), T5.sumI(356n, Z, 156n, s1), X3.usum(Dr, s1), T5.SPE(356n, pre, Z, 156n, s1),
      Equal.trans(U32, T5.sumI(356n, Z, 156n, s1), T5.sumI(356n, BL.app(Dr, W), 0n, s1), X3.usum(Dr, s1), X3.SDR(blk, 156n, 356n, W, s1, h156),
        Equal.trans(U32, T5.sumI(356n, BL.app(Dr, W), 0n, s1), X3.usum(List.take(&2, U32, Dr, 356n), s1), X3.usum(Dr, s1), X3.SIT(Dr, 356n, W, s1, hK, hbD), Equal.cong(List<&2, U32>, U32, l => X3.usum(l, s1), List.take(&2, U32, Dr, 356n), Dr, X3.TKW(Dr, 356n, hDl))))))
  Equal.trans(Ustar.Hk, Ustar.hk_loop(356n, Ustar.Hk{Arr.AR.toArr(t), s1}, (off + 156 : U32)), Ustar.Hk{Arr.AR.toArr(t), T5.sumP(356n, rs, Nat.add(L, 156n), s1)}, Ustar.Hk{Arr.AR.toArr(t), X3.usum(Dr, s1)}, WB.HKL(d, h2, xs, t, ht, hw, 356n, Nat.add(L, 156n), s1, (off + 156 : U32), Lk.uadd(d, h2, off, 156, L, 156n, hoff, {==}, WB.XB(d, xs, hw, Nat.add(L, 156n), b156)), hB), Equal.cong(U32, Ustar.Hk, v => Ustar.Hk{Arr.AR.toArr(t), v}, T5.sumP(356n, rs, Nat.add(L, 156n), s1), X3.usum(Dr, s1), E))

# a field of the block, read as a string
def FRDw(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +t: Arr.D.BT, +ht: {WB.WL(t, Pk.lenn(xs), 0n) == xs : List<&2, U32>}, +hw: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +blk: List<&2, U32>, +W: List<&2, U32>, +hx: {xs == BL.app(pre, BL.app(blk, W)) : List<&2, U32>}, +hbk: {U.is_bytes(blk) == True{} : Bool}, +O: Nat, +K: Nat, +hOK: {Nat.is_lt(Nat.add(O, K), 1n+Pk.lenn(blk)) == True{} : Bool}, +j: U32, +hj: {U32.to_nat(j) == Nat.add(Pk.lenn(pre), O) : Nat}, +k: U32, +hk: {U32.to_nat(k) == K : Nat}, +hB: {Nat.is_lt(Nat.add(Nat.add(Pk.lenn(pre), O), K), 1n+Pk.lenn(xs)) == True{} : Bool}) -> {Ustar.bytes_str(Arr.AR.toArr(t), j, k) == (Arr.AR.toArr(t), X1.bs(U.field(blk, O, K))) : Array<U32> & String}:
  +T = List.take(&2, U32, blk, O)
  +F = U.field(blk, O, K)
  +Dr = List.drop(&2, U32, blk, Nat.add(O, K))
  +S = X1.bs(F)
  +L = Pk.lenn(pre)
  +hO = Nt.ltB(O, Nat.add(O, K), 1n+Pk.lenn(blk), Nt.le.addr(O, K), hOK)
  +eT = X1.TKL(blk, O, hO)
  +eS = Equal.trans(Nat, String.length(S), Pk.lenn(F), K, X1.BSL(F), X1.FLL(blk, O, K, hOK))
  +eSp = X1.SPLF(blk, O, K)
  +hbF = X1.IB.l(F, Dr, X3.ISB(T, BL.app(F, Dr), blk, eSp, hbk))
  +ePL = Equal.trans(Nat, Pk.lenn(BL.app(pre, T)), Nat.add(L, Pk.lenn(T)), Nat.add(L, O), Lk.lenn.app(pre, T), Equal.cong(Nat, Nat, z => Nat.add(L, z), Pk.lenn(T), O, eT))
  +eB = Equal.trans(Nat, Nat.add(Pk.lenn(BL.app(pre, T)), String.length(S)), Nat.add(Nat.add(L, O), String.length(S)), Nat.add(Nat.add(L, O), K), Equal.cong(Nat, Nat, z => Nat.add(z, String.length(S)), Pk.lenn(BL.app(pre, T)), Nat.add(L, O), ePL), Equal.cong(Nat, Nat, z => Nat.add(Nat.add(L, O), z), String.length(S), K, eS))
  Wh.RDS(d, hd, h2, xs, t, ht, hw, BL.app(pre, T), S, BL.app(Dr, W), X3.XS(xs, pre, T, F, Dr, W, blk, eSp, hx), j, Equal.trans(Nat, U32.to_nat(j), Nat.add(L, O), Pk.lenn(BL.app(pre, T)), hj, Equal.sym(Nat, Pk.lenn(BL.app(pre, T)), Nat.add(L, O), ePL)), k, Equal.trans(Nat, U32.to_nat(k), K, String.length(S), hk, Equal.sym(Nat, String.length(S), K, eS)), X1.BSC(F, hbF), Nt.lt.sub(Nat.add(Pk.lenn(BL.app(pre, T)), String.length(S)), Nat.add(Nat.add(L, O), K), 1n+Pk.lenn(xs), eB, hB))

# a byte of the block
def BYTEw(+t: Arr.D.BT, +xs: List<&2, U32>, +ht: {WB.WL(t, Pk.lenn(xs), 0n) == xs : List<&2, U32>}, +pre: List<&2, U32>, +blk: List<&2, U32>, +W: List<&2, U32>, +hx: {xs == BL.app(pre, BL.app(blk, W)) : List<&2, U32>}, +hbk: {U.is_bytes(blk) == True{} : Bool}, +O: Nat, +hO: {Nat.is_lt(O, Pk.lenn(blk)) == True{} : Bool}, +j: U32, +hj: {U32.to_nat(j) == Nat.add(Pk.lenn(pre), O) : Nat}, +hB: {Nat.is_lt(Nat.add(Pk.lenn(pre), O), Pk.lenn(xs)) == True{} : Bool}) -> {UW.byte_at(Arr.AR.toArr(t), j) == (Arr.AR.toArr(t), U.at(blk, O)) : Array<U32> & U32}:
  +rs = Lk.rev_onto(xs, [])
  +P = Nat.add(Pk.lenn(pre), O)
  Equal.trans(Array<U32> & U32, UW.byte_at(Arr.AR.toArr(t), j), (Arr.AR.toArr(t), Pk.Sp(rs, P)), (Arr.AR.toArr(t), U.at(blk, O)), WB.RDU(t, xs, ht, j, P, hj, hB),
    Equal.cong(U32, Array<U32> & U32, v => (Arr.AR.toArr(t), v), Pk.Sp(rs, P), U.at(blk, O), Equal.trans(U32, Pk.Sp(rs, P), Lk.at(BL.app(blk, W), O), U.at(blk, O), T5.SPXh(xs, pre, BL.app(blk, W), hx, O), X1.ATB(blk, W, O, hbk, hO))))

# the word holding byte 148 (the checksum's first digit) is not zero
def HWw(+t: Arr.D.BT, +xs: List<&2, U32>, +ht: {WB.WL(t, Pk.lenn(xs), 0n) == xs : List<&2, U32>}, +pre: List<&2, U32>, +Z: List<&2, U32>, +hx: {xs == BL.app(pre, Z) : List<&2, U32>}, +Q: Nat, +hQ: {Nat.double(Nat.double(Q)) == Pk.lenn(pre) : Nat}, +hb: {Nat.is_lt(Nat.add(Pk.lenn(pre), 148n), Pk.lenn(xs)) == True{} : Bool}, +v: U32, +hv: {Lk.at(Z, 148n) == v : U32}, +hv0: {U32.is_eq(v, 0) == False{} : Bool}) -> {U32.is_eq(WB.WT(t, Nat.add(Q, 37n)), 0) == False{} : Bool}:
  +L = Pk.lenn(pre)
  +X = Nat.add(Q, 37n)
  +V = WB.WT(t, X)
  +pos = Equal.trans(Nat, Nat.double(Nat.double(X)), Nat.add(Nat.double(Nat.double(Q)), 148n), Nat.add(L, 148n), Nt.DDA(Q, 37n), Equal.cong(Nat, Nat, z => Nat.add(z, 148n), Nat.double(Nat.double(Q)), L, hQ))
  +hV = Equal.trans(U32, U32.and(U32.shrn(V, 0n), 255), WB.MB(t, Nat.double(Nat.double(X))), v, Equal.sym(U32, WB.MB(t, Nat.double(Nat.double(X))), U32.and(U32.shrn(V, U32.to_nat(U32.shln(Pk.c4(0n), 3n))), 255), WB.MBEQ(t, Nat.double(Nat.double(X)), X, 0n, Pk.q4.c0(X), Pk.r4.c0(X))),
    Equal.trans(U32, WB.MB(t, Nat.double(Nat.double(X))), WB.MB(t, Nat.add(L, 148n)), v, Equal.cong(Nat, U32, k => WB.MB(t, k), Nat.double(Nat.double(X)), Nat.add(L, 148n), pos),
      Equal.trans(U32, WB.MB(t, Nat.add(L, 148n)), Lk.at(Z, 148n), v, WB.BYT(t, xs, ht, pre, Z, hx, 148n, hb), hv)))
  X1.WNZg(V, v, hV, hv0)

# header_at on a block with a length of 512, a checksum SPEC accepts, a
# type flag and a path: the size as its field reads (ux3's zs)
def HCw(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +t: Arr.D.BT, +ht: {WB.WL(t, Pk.lenn(xs), 0n) == xs : List<&2, U32>}, +hw: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +blk: List<&2, U32>, +W: List<&2, U32>, +hx: {xs == BL.app(pre, BL.app(blk, W)) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +Q: Nat, +hQ: {Nat.double(Nat.double(Q)) == Pk.lenn(pre) : Nat}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hM: {Nat.is_lt(Nat.add(Pk.lenn(pre), 512n), 1n+Pk.lenn(xs)) == True{} : Bool}, +hbk: {U.is_bytes(blk) == True{} : Bool}, +kind: U32, +path: List<&2, U32>, +hl0: {List.length(&2, U32, blk) == 512n : Nat}, +cd: List<&2, U32>, +cko: U.Octal<U.field(blk, 148n, 8n), cd>, +hc: {U.oct32(cd) == U.checksum(blk) : U32}, +hk: {U.at(blk, 156n) == kind : U32}, +hp: {U.path_of(blk) == path : List<&2, U32>}, +Lb: Nat, +hLb: {512n == Lb : Nat}, +Dc: Nat, +h2c: {Nat.is_lt(2n+Dc, 32n) == True{} : Bool}, +hQc: {Nat.is_lt(Nat.add(1n+Nat.mul(Lb, 255n), 256n), Lk.Bd(Dc)) == True{} : Bool}) -> {Ustar.header_at(Arr.AR.toArr(t), off, n) == Ustar.Hdr{Arr.AR.toArr(t), X1.bs(path), X3.zs(blk), kind, off, False{}} : Ustar.Hdr}:
  +L = Pk.lenn(pre)
  +B : Nat = 1n+Pk.lenn(xs)
  +X = Pk.lenn(xs)
  +hlen = Equal.trans(Nat, Pk.lenn(blk), List.length(&2, U32, blk), 512n, Equal.sym(Nat, List.length(&2, U32, blk), Pk.lenn(blk), SL.LEN(blk)), hl0)
  +S1 = X3.usum(List.take(&2, U32, blk, 148n), 0)
  +S2 = X3.usum(List.drop(&2, U32, blk, 156n), Ustar.ssum("        ", S1))
  +eS = X3.CKS(blk, hbk, Lb, Equal.trans(Nat, Pk.lenn(blk), 512n, Lb, hlen, hLb), Dc, h2c, hQc)
  +hS = Equal.trans(U32, U.oct32(cd), U.checksum(blk), S2, hc, Equal.sym(U32, S2, U.checksum(blk), eS))
  +hge = T5.geb(d, h2, off, n, L, X, hoff, hn, hw, hM)
  +hz1 = WB.HZL(d, h2, t, 128n, True{}, (off >> 2n : U32), Q, T5.qoff(off, L, Q, hoff, hQ), T5.hzb(d, L, Q, hQ, WB.XB(d, xs, hw, Nat.add(L, 512n), hM)))
  +e148 = HK1w(d, h2, xs, t, ht, hw, pre, blk, W, hx, off, hoff, hbk, X3.LB1(blk, hlen, 148n, {==}), BX(B, L, 148n, {==}, hM))
  +e356 = HK2w(d, h2, xs, t, ht, hw, pre, blk, W, hx, off, hoff, hbk, hlen, Ustar.ssum("        ", S1), Nt.lt.sub(Nat.add(Nat.add(L, 156n), 356n), Nat.add(L, 512n), B, Arr.C4.Nat.add_assoc(L, 156n, 356n), hM))
  +eCK = FRDw(d, hd, h2, xs, t, ht, hw, pre, blk, W, hx, hbk, 148n, 8n, X3.LB1(blk, hlen, 156n, {==}), (off + 148 : U32), Lk.uadd(d, h2, off, 148, L, 148n, hoff, {==}, WB.XB(d, xs, hw, Nat.add(L, 148n), BX(B, L, 148n, {==}, hM))), 8, {==}, BX2(B, L, 148n, 8n, {==}, hM))
  +eN = FRDw(d, hd, h2, xs, t, ht, hw, pre, blk, W, hx, hbk, 0n, 100n, X3.LB1(blk, hlen, 100n, {==}), off, Equal.trans(Nat, U32.to_nat(off), L, Nat.add(L, 0n), hoff, Equal.sym(Nat, Nat.add(L, 0n), L, Arr.C4.Nat.add_zero(L))), 100, {==}, BX2(B, L, 0n, 100n, {==}, hM))
  +eP = BYTEw(t, xs, ht, pre, blk, W, hx, hbk, 345n, X3.LB0(blk, hlen, 345n, {==}), (off + 345 : U32), Lk.uadd(d, h2, off, 345, L, 345n, hoff, {==}, WB.XB(d, xs, hw, Nat.add(L, 345n), BX(B, L, 345n, {==}, hM))), Wh.in512(L, 345n, X, {==}, hM))
  +ePre = FRDw(d, hd, h2, xs, t, ht, hw, pre, blk, W, hx, hbk, 345n, 155n, X3.LB1(blk, hlen, 500n, {==}), (off + 345 : U32), Lk.uadd(d, h2, off, 345, L, 345n, hoff, {==}, WB.XB(d, xs, hw, Nat.add(L, 345n), BX(B, L, 345n, {==}, hM))), 155, {==}, BX2(B, L, 345n, 155n, {==}, hM))
  +ePF = X3.PFX(Arr.AR.toArr(t), off, blk, X1.bs(U.cstr(U.field(blk, 0n, 100n))), {==}, eP, ePre, X3.LB0(blk, hlen, 345n, {==}))
  +eSZ = FRDw(d, hd, h2, xs, t, ht, hw, pre, blk, W, hx, hbk, 124n, 12n, X3.LB1(blk, hlen, 136n, {==}), (off + 124 : U32), Lk.uadd(d, h2, off, 124, L, 124n, hoff, {==}, WB.XB(d, xs, hw, Nat.add(L, 124n), BX(B, L, 124n, {==}, hM))), 12, {==}, BX2(B, L, 124n, 12n, {==}, hM))
  +eK = Equal.trans(Array<U32> & U32, UW.byte_at(Arr.AR.toArr(t), (off + 156 : U32)), (Arr.AR.toArr(t), U.at(blk, 156n)), (Arr.AR.toArr(t), kind), BYTEw(t, xs, ht, pre, blk, W, hx, hbk, 156n, X3.LB0(blk, hlen, 156n, {==}), (off + 156 : U32), Lk.uadd(d, h2, off, 156, L, 156n, hoff, {==}, WB.XB(d, xs, hw, Nat.add(L, 156n), BX(B, L, 156n, {==}, hM))), Wh.in512(L, 156n, X, {==}, hM)), Equal.cong(U32, Array<U32> & U32, v => (Arr.AR.toArr(t), v), U.at(blk, 156n), kind, hk))
  +ep = Equal.cong(List<&2, U32>, Ustar.Hdr, p => Ustar.Hdr{Arr.AR.toArr(t), X1.bs(p), X3.zs(blk), kind, off, False{}}, U.path_of(blk), path, hp)
  +eOK = X3.CKO1(blk, cd, cko, S2, hS, X3.LB0(blk, hlen, 148n, {==}))
  +nz = X3.CKO2(blk, cd, cko, S2, hS, X3.LB0(blk, hlen, 148n, {==}))
  +hz2 = WB.HZ.f(t, 128n, True{}, Q, 37n, {==}, HWw(t, xs, ht, pre, BL.app(blk, W), hx, Q, hQ, Wh.in512(L, 148n, X, {==}, hM), U.at(blk, 148n), X1.ATB(blk, W, 148n, hbk, X3.LB0(blk, hlen, 148n, {==})), nz))
  Equal.trans(Ustar.Hdr, Ustar.header_at(Arr.AR.toArr(t), off, n), Ustar.Hdr{Arr.AR.toArr(t), X1.bs(U.path_of(blk)), X3.zs(blk), kind, off, False{}}, Ustar.Hdr{Arr.AR.toArr(t), X1.bs(path), X3.zs(blk), kind, off, False{}}, X3.HG(Arr.AR.toArr(t), off, n, X1.bs(U.field(blk, 0n, 100n)), X1.bs(U.cstr(U.field(blk, 0n, 100n))), X1.bs(U.path_of(blk)), X3.zs(blk), kind, WB.HZm(t, 128n, True{}, Q), S1, S2, X1.bs(U.field(blk, 148n, 8n)), X1.bs(U.field(blk, 124n, 12n)), hge, hz1, hz2, e148, e356, eCK, eOK, eN, X1.CS0(U.field(blk, 0n, 100n)), ePF, eSZ, {==}, eK), ep)

# an octal size field reads as its value
def ZSO(+blk: List<&2, U32>, +sd: List<&2, U32>, o: U.Octal<U.field(blk, 124n, 12n), sd>, +size: Nat, +hs: {U.octn(sd) == size : Nat}) -> {X3.zs(blk) == U64.from_nat(size) : U64.U64}:
  match o:
    case U.Octal{+ts, +hf, +hd, +ht}:
      match ts:
        case Nil{}:
          Arr.C1.Bool.clash.ft({X3.zs(blk) == U64.from_nat(size) : U64.U64}, ht)
        case Con{+tc, +u}:
          +Z = X1.bs(U.field(blk, 124n, 12n))
          +Fz = List.append(&2, U32, sd, Con{tc, u})
          +hd2 = Arr.BP.and.r(Bool.not(List.is_empty(&2, U32, sd)), U.odigits(sd), hd)
          +ht2 = Arr.BP.and.l(Bool.or(U32.is_eq(tc, 32), U32.is_eq(tc, 0)), U.terms(u), Arr.BP.and.r(Bool.not(List.is_empty(&2, U32, Con{tc, u})), U.terms(Con{tc, u}), ht))
          +eN = Equal.trans(Nat, Ustar.unoctn(Z, 0n, Ustar.head_digit(Z)), Ustar.unoctn(X1.bs(Fz), 0n, Ustar.head_digit(X1.bs(Fz))), size, Equal.cong(List<&2, U32>, Nat, l => Ustar.unoctn(X1.bs(l), 0n, Ustar.head_digit(X1.bs(l))), U.field(blk, 124n, 12n), Fz, hf),
            Equal.trans(Nat, Ustar.unoctn(X1.bs(Fz), 0n, Ustar.head_digit(X1.bs(Fz))), U.octn.go(sd, 0n), size, X3.UNN(sd, tc, u, 0n, hd2, X1.TRH(tc, X1.bs(u), ht2)), hs))
          Equal.trans(U64.U64, X3.zs(blk), U64.from_nat(Ustar.unoctn(Z, 0n, Ustar.head_digit(Z))), U64.from_nat(size), SZ.SN(Z, X3.SZH(blk, sd, tc, u, hf, hd)), Equal.cong(Nat, U64.U64, z => U64.from_nat(z), Ustar.unoctn(Z, 0n, Ustar.head_digit(Z)), size, eN))

# a Header: its path, its size field's value, its type flag
def HDRw(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +t: Arr.D.BT, +ht: {WB.WL(t, Pk.lenn(xs), 0n) == xs : List<&2, U32>}, +hw: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +blk: List<&2, U32>, +W: List<&2, U32>, +hx: {xs == BL.app(pre, BL.app(blk, W)) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +Q: Nat, +hQ: {Nat.double(Nat.double(Q)) == Pk.lenn(pre) : Nat}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hM: {Nat.is_lt(Nat.add(Pk.lenn(pre), 512n), 1n+Pk.lenn(xs)) == True{} : Bool}, +hbk: {U.is_bytes(blk) == True{} : Bool}, +kind: U32, +path: List<&2, U32>, +size: Nat, h: U.Header<blk, kind, path, size>, +Lb: Nat, +hLb: {512n == Lb : Nat}, +Dc: Nat, +h2c: {Nat.is_lt(2n+Dc, 32n) == True{} : Bool}, +hQc: {Nat.is_lt(Nat.add(1n+Nat.mul(Lb, 255n), 256n), Lk.Bd(Dc)) == True{} : Bool}) -> {Ustar.header_at(Arr.AR.toArr(t), off, n) == Ustar.Hdr{Arr.AR.toArr(t), X1.bs(path), U64.from_nat(size), kind, off, False{}} : Ustar.Hdr}:
  match h:
    case U.Header{+hl0, +hm, +hv, +sd, +szo, +hs, +cd, +cko, +hc, +hk, +hp}:
      Equal.trans(Ustar.Hdr, Ustar.header_at(Arr.AR.toArr(t), off, n), Ustar.Hdr{Arr.AR.toArr(t), X1.bs(path), X3.zs(blk), kind, off, False{}}, Ustar.Hdr{Arr.AR.toArr(t), X1.bs(path), U64.from_nat(size), kind, off, False{}},
        HCw(d, hd, h2, xs, t, ht, hw, pre, blk, W, hx, off, hoff, Q, hQ, n, hn, hM, hbk, kind, path, hl0, cd, cko, hc, hk, hp, Lb, hLb, Dc, h2c, hQc),
        Equal.cong(U64.U64, Ustar.Hdr, z => Ustar.Hdr{Arr.AR.toArr(t), X1.bs(path), z, kind, off, False{}}, X3.zs(blk), U64.from_nat(size), ZSO(blk, sd, szo, size, hs)))

# a HeaderP: its path and type flag (the size as its field reads)
def HDRPw(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +t: Arr.D.BT, +ht: {WB.WL(t, Pk.lenn(xs), 0n) == xs : List<&2, U32>}, +hw: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +blk: List<&2, U32>, +W: List<&2, U32>, +hx: {xs == BL.app(pre, BL.app(blk, W)) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +Q: Nat, +hQ: {Nat.double(Nat.double(Q)) == Pk.lenn(pre) : Nat}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hM: {Nat.is_lt(Nat.add(Pk.lenn(pre), 512n), 1n+Pk.lenn(xs)) == True{} : Bool}, +hbk: {U.is_bytes(blk) == True{} : Bool}, +kind: U32, +path: List<&2, U32>, h: U.HeaderP<blk, kind, path>, +Lb: Nat, +hLb: {512n == Lb : Nat}, +Dc: Nat, +h2c: {Nat.is_lt(2n+Dc, 32n) == True{} : Bool}, +hQc: {Nat.is_lt(Nat.add(1n+Nat.mul(Lb, 255n), 256n), Lk.Bd(Dc)) == True{} : Bool}) -> {Ustar.header_at(Arr.AR.toArr(t), off, n) == Ustar.Hdr{Arr.AR.toArr(t), X1.bs(path), X3.zs(blk), kind, off, False{}} : Ustar.Hdr}:
  match h:
    case U.HeaderP{+hl0, +hm, +hv, +cd, +cko, +hc, +hk, +hp}:
      HCw(d, hd, h2, xs, t, ht, hw, pre, blk, W, hx, off, hoff, Q, hQ, n, hn, hM, hbk, kind, path, hl0, cd, cko, hc, hk, hp, Lb, hLb, Dc, h2c, hQc)
