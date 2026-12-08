# Encoder dispatch, part 4 (PROOF-PLAN.md, "Encoder dispatch"): df_1's
# dynamic block with the lengths it sends (HLIT literal/length and HDIST
# distance lengths), as stream.bend's BD carries them.
import Base
import ./spec.bend as S
import ./stream.bend as St
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ./sink.bend as Sk
import ./ubits.bend as U
import ../../proof-kit/lists.bend as Lk
import ./writer.bend as Wr
import ./hcnt.bend as K
import ./hufflens.bend as HF
import ./header.bend as H
import ./hclen.bend as HC
import ./hfc.bend as FC
import ./encblock.bend as E
import ./encdisp.bend as ED
import ./encdisp2.bend as E2
import ./encdisp3.bend as E3
import ./btrunc.bend as BT
import ./bsent.bend as BS
import ../deflate.bend as D

# the lengths sent and the zeros after them
def LITs(+FL: Arr.D.BT) -> List<&2, Nat>:
  HF.mt(H.seg(9n, ED.LLt(FL), 0n, U32.to_nat(ED.HLv(FL))))

def LITz(+FL: Arr.D.BT) -> List<&2, Nat>:
  HF.mt(H.seg(9n, ED.LLt(FL), U32.to_nat(ED.HLv(FL)), Nat.sub(U32.to_nat(286), U32.to_nat(ED.HLv(FL)))))

def DSTs(+FD: Arr.D.BT) -> List<&2, Nat>:
  HF.mt(H.seg(9n, ED.DLt(FD), 0n, U32.to_nat(ED.HDv(FD))))

def DSTz(+FD: Arr.D.BT) -> List<&2, Nat>:
  HF.mt(H.seg(9n, ED.DLt(FD), U32.to_nat(ED.HDv(FD)), Nat.sub(U32.to_nat(30), U32.to_nat(ED.HDv(FD)))))

# LIT.split and LIT.z share these: each crosses one def (HLv, LITs, LITz,
# LLt) by unfolding once, so the lemmas using them convert rigidly
def LIT.hb() -> {Nat.is_lt(U32.to_nat(286), 1n+Arr.AR.P2(9n)) == True{} : Bool}:
  {==}

def LIT.hv(+FL: Arr.D.BT) -> {ED.HLv(FL) == D.pick(U32.is_lt(H.lxm(U32.to_nat(286), 9n, ED.LLt(FL), 0, 0), 257), 257, H.lxm(U32.to_nat(286), 9n, ED.LLt(FL), 0, 0)) : U32}:
  Equal.sym(U32, D.pick(U32.is_lt(H.lxm(U32.to_nat(286), 9n, ED.LLt(FL), 0, 0), 257), 257, H.lxm(U32.to_nat(286), 9n, ED.LLt(FL), 0, 0)), ED.HLv(FL), ED.HLv.eq(FL))

def LIT.J(+FL: Arr.D.BT) -> {H.J(9n, ED.LLt(FL), U32.to_nat(ED.HLv(FL)), U32.to_nat(286)) == True{} : Bool}:
  Equal.trans(Bool, H.J(9n, ED.LLt(FL), U32.to_nat(ED.HLv(FL)), U32.to_nat(286)), H.J(9n, ED.LLt(FL), U32.to_nat(D.pick(U32.is_lt(H.lxm(U32.to_nat(286), 9n, ED.LLt(FL), 0, 0), 257), 257, H.lxm(U32.to_nat(286), 9n, ED.LLt(FL), 0, 0))), U32.to_nat(286)), True{}, Equal.cong(U32, Bool, v => H.J(9n, ED.LLt(FL), U32.to_nat(v), U32.to_nat(286)), ED.HLv(FL), D.pick(U32.is_lt(H.lxm(U32.to_nat(286), 9n, ED.LLt(FL), 0, 0), 257), 257, H.lxm(U32.to_nat(286), 9n, ED.LLt(FL), 0, 0)), LIT.hv(FL)), H.USEDZ(9n, {==}, ED.LLt(FL), 286, 257, LIT.hb(), {==}))

def LIT.sd(+FL: Arr.D.BT) -> {LITs(FL) == HF.mt(H.seg(9n, ED.LLt(FL), 0n, U32.to_nat(ED.HLv(FL)))) : List<&2, Nat>}:
  {==}

def LIT.zd(+FL: Arr.D.BT) -> {LITz(FL) == HF.mt(H.seg(9n, ED.LLt(FL), U32.to_nat(ED.HLv(FL)), Nat.sub(U32.to_nat(286), U32.to_nat(ED.HLv(FL))))) : List<&2, Nat>}:
  {==}

def LIT.lt(+FL: Arr.D.BT) -> {ED.LLt(FL) == HF.OUT(ED.GL(FL), 286, 15) : Arr.D.BT}:
  Equal.sym(Arr.D.BT, HF.OUT(ED.GL(FL), 286, 15), ED.LLt(FL), ED.LLt.eq(FL))

def LIT.split(+FL: Arr.D.BT) -> {HF.mt(HF.VALS(ED.GL(FL), 286, 15)) == BT.lapp(LITs(FL), LITz(FL)) : List<&2, Nat>}:
  +ev = Equal.trans(List<&2, U32>, HF.atl(U32.to_nat(286), 9n, ED.LLt(FL), 0n), HF.atl(U32.to_nat(286), 9n, HF.OUT(ED.GL(FL), 286, 15), 0n), HF.VALS(ED.GL(FL), 286, 15), Equal.cong(Arr.D.BT, List<&2, U32>, t => HF.atl(U32.to_nat(286), 9n, t, 0n), ED.LLt(FL), HF.OUT(ED.GL(FL), 286, 15), LIT.lt(FL)), HF.HL.vals(ED.GL(FL), 286, 15, LIT.hb()))
  +e1 = Equal.cong(List<&2, U32>, List<&2, Nat>, z => HF.mt(z), HF.VALS(ED.GL(FL), 286, 15), HF.atl(U32.to_nat(286), 9n, ED.LLt(FL), 0n), Equal.sym(List<&2, U32>, HF.atl(U32.to_nat(286), 9n, ED.LLt(FL), 0n), HF.VALS(ED.GL(FL), 286, 15), ev))
  +e2 = BS.SPL(9n, ED.LLt(FL), U32.to_nat(ED.HLv(FL)), U32.to_nat(286), LIT.J(FL))
  +e3 = Equal.trans(List<&2, Nat>, BT.lapp(HF.mt(H.seg(9n, ED.LLt(FL), 0n, U32.to_nat(ED.HLv(FL)))), HF.mt(H.seg(9n, ED.LLt(FL), U32.to_nat(ED.HLv(FL)), Nat.sub(U32.to_nat(286), U32.to_nat(ED.HLv(FL)))))), BT.lapp(LITs(FL), HF.mt(H.seg(9n, ED.LLt(FL), U32.to_nat(ED.HLv(FL)), Nat.sub(U32.to_nat(286), U32.to_nat(ED.HLv(FL)))))), BT.lapp(LITs(FL), LITz(FL)), Equal.cong(List<&2, Nat>, List<&2, Nat>, q => BT.lapp(q, HF.mt(H.seg(9n, ED.LLt(FL), U32.to_nat(ED.HLv(FL)), Nat.sub(U32.to_nat(286), U32.to_nat(ED.HLv(FL)))))), HF.mt(H.seg(9n, ED.LLt(FL), 0n, U32.to_nat(ED.HLv(FL)))), LITs(FL), Equal.sym(List<&2, Nat>, LITs(FL), HF.mt(H.seg(9n, ED.LLt(FL), 0n, U32.to_nat(ED.HLv(FL)))), LIT.sd(FL))), Equal.cong(List<&2, Nat>, List<&2, Nat>, q => BT.lapp(LITs(FL), q), HF.mt(H.seg(9n, ED.LLt(FL), U32.to_nat(ED.HLv(FL)), Nat.sub(U32.to_nat(286), U32.to_nat(ED.HLv(FL))))), LITz(FL), Equal.sym(List<&2, Nat>, LITz(FL), HF.mt(H.seg(9n, ED.LLt(FL), U32.to_nat(ED.HLv(FL)), Nat.sub(U32.to_nat(286), U32.to_nat(ED.HLv(FL))))), LIT.zd(FL))))
  Equal.trans(List<&2, Nat>, HF.mt(HF.VALS(ED.GL(FL), 286, 15)), HF.mt(HF.atl(U32.to_nat(286), 9n, ED.LLt(FL), 0n)), BT.lapp(LITs(FL), LITz(FL)), e1, Equal.trans(List<&2, Nat>, HF.mt(HF.atl(U32.to_nat(286), 9n, ED.LLt(FL), 0n)), BT.lapp(HF.mt(H.seg(9n, ED.LLt(FL), 0n, U32.to_nat(ED.HLv(FL)))), HF.mt(H.seg(9n, ED.LLt(FL), U32.to_nat(ED.HLv(FL)), Nat.sub(U32.to_nat(286), U32.to_nat(ED.HLv(FL)))))), BT.lapp(LITs(FL), LITz(FL)), e2, e3))

def LIT.z(+FL: Arr.D.BT) -> {BT.zl(LITz(FL)) == True{} : Bool}:
  Equal.trans(Bool, BT.zl(LITz(FL)), BT.zl(HF.mt(H.seg(9n, ED.LLt(FL), U32.to_nat(ED.HLv(FL)), Nat.sub(U32.to_nat(286), U32.to_nat(ED.HLv(FL)))))), True{}, Equal.cong(List<&2, Nat>, Bool, q => BT.zl(q), LITz(FL), HF.mt(H.seg(9n, ED.LLt(FL), U32.to_nat(ED.HLv(FL)), Nat.sub(U32.to_nat(286), U32.to_nat(ED.HLv(FL))))), LIT.zd(FL)), BS.SPL.z(9n, ED.LLt(FL), U32.to_nat(ED.HLv(FL)), U32.to_nat(286), LIT.J(FL)))

def DST.hv(+FD: Arr.D.BT) -> {ED.HDv(FD) == D.pick(U32.is_lt(H.lxm(U32.to_nat(30), 9n, ED.DLt(FD), 0, 0), 1), 1, H.lxm(U32.to_nat(30), 9n, ED.DLt(FD), 0, 0)) : U32}:
  Equal.sym(U32, D.pick(U32.is_lt(H.lxm(U32.to_nat(30), 9n, ED.DLt(FD), 0, 0), 1), 1, H.lxm(U32.to_nat(30), 9n, ED.DLt(FD), 0, 0)), ED.HDv(FD), ED.HDv.eq(FD))

def DST.J(+FD: Arr.D.BT) -> {H.J(9n, ED.DLt(FD), U32.to_nat(ED.HDv(FD)), U32.to_nat(30)) == True{} : Bool}:
  Equal.trans(Bool, H.J(9n, ED.DLt(FD), U32.to_nat(ED.HDv(FD)), U32.to_nat(30)), H.J(9n, ED.DLt(FD), U32.to_nat(D.pick(U32.is_lt(H.lxm(U32.to_nat(30), 9n, ED.DLt(FD), 0, 0), 1), 1, H.lxm(U32.to_nat(30), 9n, ED.DLt(FD), 0, 0))), U32.to_nat(30)), True{}, Equal.cong(U32, Bool, v => H.J(9n, ED.DLt(FD), U32.to_nat(v), U32.to_nat(30)), ED.HDv(FD), D.pick(U32.is_lt(H.lxm(U32.to_nat(30), 9n, ED.DLt(FD), 0, 0), 1), 1, H.lxm(U32.to_nat(30), 9n, ED.DLt(FD), 0, 0)), DST.hv(FD)), H.USEDZ(9n, {==}, ED.DLt(FD), 30, 1, {==}, {==}))

def DST.vals(+FD: Arr.D.BT) -> {HF.atl(U32.to_nat(30), 9n, ED.DLt(FD), 0n) == HF.VALS(ED.GD(FD), 30, 15) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, HF.atl(U32.to_nat(30), 9n, ED.DLt(FD), 0n), HF.atl(U32.to_nat(30), 9n, HF.OUT(ED.GD(FD), 30, 15), 0n), HF.VALS(ED.GD(FD), 30, 15), Equal.cong(Arr.D.BT, List<&2, U32>, t => HF.atl(U32.to_nat(30), 9n, t, 0n), ED.DLt(FD), HF.OUT(ED.GD(FD), 30, 15), Equal.sym(Arr.D.BT, HF.OUT(ED.GD(FD), 30, 15), ED.DLt(FD), ED.DLt.eq(FD))), HF.HL.vals(ED.GD(FD), 30, 15, {==}))

def DST.split(+FD: Arr.D.BT) -> {HF.mt(HF.VALS(ED.GD(FD), 30, 15)) == BT.lapp(DSTs(FD), DSTz(FD)) : List<&2, Nat>}:
  Equal.trans(List<&2, Nat>, HF.mt(HF.VALS(ED.GD(FD), 30, 15)), HF.mt(HF.atl(U32.to_nat(30), 9n, ED.DLt(FD), 0n)), BT.lapp(DSTs(FD), DSTz(FD)), Equal.cong(List<&2, U32>, List<&2, Nat>, z => HF.mt(z), HF.VALS(ED.GD(FD), 30, 15), HF.atl(U32.to_nat(30), 9n, ED.DLt(FD), 0n), Equal.sym(List<&2, U32>, HF.atl(U32.to_nat(30), 9n, ED.DLt(FD), 0n), HF.VALS(ED.GD(FD), 30, 15), DST.vals(FD))), BS.SPL(9n, ED.DLt(FD), U32.to_nat(ED.HDv(FD)), U32.to_nat(30), DST.J(FD)))

def DST.z(+FD: Arr.D.BT) -> {BT.zl(DSTz(FD)) == True{} : Bool}:
  BS.SPL.z(9n, ED.DLt(FD), U32.to_nat(ED.HDv(FD)), U32.to_nat(30), DST.J(FD))

# a dynamic block on lists A = a ++ z, B = b ++ y (z, y zeros) has the bits
# of the block on a, b
def encb.g(+fin: Bool, +o: Nat, +nl: Nat, +nd: Nat, +nc: Nat, +cl: List<&2, Nat>, +rle: List<&2, St.Rt>, +A: List<&2, Nat>, +a: List<&2, Nat>, +z: List<&2, Nat>, +eA: {A == BT.lapp(a, z) : List<&2, Nat>}, +hz: {BT.zl(z) == True{} : Bool}, +B: List<&2, Nat>, +b: List<&2, Nat>, +y: List<&2, Nat>, +eB: {B == BT.lapp(b, y) : List<&2, Nat>}, +hy: {BT.zl(y) == True{} : Bool}, +heob: {E.live(A, 256) == True{} : Bool}, +ts: List<&2, St.Tk>, +ht: {E.tkoks(A, B, ts) == True{} : Bool}) -> {St.encb(fin, o, St.BD{nl, nd, nc, cl, rle, A, B, ts}) == St.encb(fin, o, St.BD{nl, nd, nc, cl, rle, a, b, ts}) : List<&2, Bool>}:
  +e1 = Equal.trans(List<&2, Bool>, St.encb(fin, o, St.BD{nl, nd, nc, cl, rle, A, B, ts}), St.encb(fin, o, St.BD{nl, nd, nc, cl, rle, BT.lapp(a, z), B, ts}), St.encb(fin, o, St.BD{nl, nd, nc, cl, rle, BT.lapp(a, z), BT.lapp(b, y), ts}), Equal.cong(List<&2, Nat>, List<&2, Bool>, q => St.encb(fin, o, St.BD{nl, nd, nc, cl, rle, q, B, ts}), A, BT.lapp(a, z), eA), Equal.cong(List<&2, Nat>, List<&2, Bool>, q => St.encb(fin, o, St.BD{nl, nd, nc, cl, rle, BT.lapp(a, z), q, ts}), B, BT.lapp(b, y), eB))
  +he = Equal.trans(Bool, E.live(BT.lapp(a, z), 256), E.live(A, 256), True{}, Equal.cong(List<&2, Nat>, Bool, q => E.live(q, 256), BT.lapp(a, z), A, Equal.sym(List<&2, Nat>, A, BT.lapp(a, z), eA)), heob)
  +h1 = Equal.trans(Bool, E.tkoks(BT.lapp(a, z), B, ts), E.tkoks(A, B, ts), True{}, Equal.cong(List<&2, Nat>, Bool, q => E.tkoks(q, B, ts), BT.lapp(a, z), A, Equal.sym(List<&2, Nat>, A, BT.lapp(a, z), eA)), ht)
  +h2 = Equal.trans(Bool, E.tkoks(BT.lapp(a, z), BT.lapp(b, y), ts), E.tkoks(BT.lapp(a, z), B, ts), True{}, Equal.cong(List<&2, Nat>, Bool, q => E.tkoks(BT.lapp(a, z), q, ts), BT.lapp(b, y), B, Equal.sym(List<&2, Nat>, B, BT.lapp(b, y), eB)), h1)
  Equal.trans(List<&2, Bool>, St.encb(fin, o, St.BD{nl, nd, nc, cl, rle, A, B, ts}), St.encb(fin, o, St.BD{nl, nd, nc, cl, rle, BT.lapp(a, z), BT.lapp(b, y), ts}), St.encb(fin, o, St.BD{nl, nd, nc, cl, rle, a, b, ts}), e1, BT.encb.app(fin, o, nl, nd, nc, cl, rle, a, z, hz, b, y, hy, he, ts, h2))

# df_1's dynamic block as sent
def BDS(+FL: Arr.D.BT, +FD: Arr.D.BT, +ts: List<&2, St.Tk>) -> St.Blk:
  St.BD{U32.to_nat(ED.HLv(FL)), U32.to_nat(ED.HDv(FD)), U32.to_nat(E2.HCF(FL, FD)), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7)), E.rts(D.trev(E2.CTK(FL, FD), [])), LITs(FL), DSTs(FD), ts}

# its bits: encb of the block with the lengths sent
def DYNV.s(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +FL: Arr.D.BT, +hFL: {Arr.AR.perf(9n, FL) == True{} : Bool}, +FD: Arr.D.BT, +hFD: {Arr.AR.perf(5n, FD) == True{} : Bool}, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +cd: Nat, +hd0: {Nat.is_lt(cd, 32n) == True{} : Bool}, +hd16: {Nat.is_lt(16n, cd) == True{} : Bool}, +ts: List<&2, St.Tk>, +hws: {E2.tkws(ts) == True{} : Bool}, +hcs: {E2.tkcs(ED.GL(FL), ED.GD(FD), ts) == True{} : Bool}, +h256: {U32.is_ne(HF.gT(ED.GL(FL), 256), 0) == True{} : Bool}, +hnT: {Nat.is_lt(FC.lent(E2.CTK(FL, FD)), Arr.AR.P2(9n)) == True{} : Bool}, +final: Bool, +j1: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(E.psl(E.hps(final, ED.HLv(FL), ED.HDv(FD), E2.HCF(FL, FD))), Nat.add(E.psl(E.pk3(HC.pseg(U32.to_nat(E2.HCF(FL, FD)), 9n, E2.LCF(FL, FD), 0))), Nat.add(E.rsl(D.trev(E2.CTK(FL, FD), [])), Nat.add(E.tsl(ts), 4n+j1)))), Nat.add(16n, Sk.hn(Wr.aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}, +o: Nat) -> {Wr.aw.view(E.adyn(d0, a, final, ED.HLv(FL), ED.HDv(FD), E2.HCF(FL, FD), E2.LCF(FL, FD), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7)), E2.CTK(FL, FD), ED.LLt(FL), HF.mt(HF.VALS(ED.GL(FL), 286, 15)), ED.DLt(FD), HF.mt(HF.VALS(ED.GD(FD), 30, 15)), ts)) == S.app(Wr.aw.view(a), St.encb(final, o, St.BD{U32.to_nat(ED.HLv(FL)), U32.to_nat(ED.HDv(FD)), U32.to_nat(E2.HCF(FL, FD)), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7)), E.rts(D.trev(E2.CTK(FL, FD), [])), LITs(FL), DSTs(FD), ts})) : List<&2, Bool>}:
  +es = encb.g(final, o, U32.to_nat(ED.HLv(FL)), U32.to_nat(ED.HDv(FD)), U32.to_nat(E2.HCF(FL, FD)), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7)), E.rts(D.trev(E2.CTK(FL, FD), [])), HF.mt(HF.VALS(ED.GL(FL), 286, 15)), LITs(FL), LITz(FL), LIT.split(FL), LIT.z(FL), HF.mt(HF.VALS(ED.GD(FD), 30, 15)), DSTs(FD), DSTz(FD), DST.split(FD), DST.z(FD), E2.a.heob(FL, FD, h256), ts, E2.a.hts(FL, FD, ts, hws, hcs))
  Equal.trans(List<&2, Bool>, Wr.aw.view(E.adyn(d0, a, final, ED.HLv(FL), ED.HDv(FD), E2.HCF(FL, FD), E2.LCF(FL, FD), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7)), E2.CTK(FL, FD), ED.LLt(FL), HF.mt(HF.VALS(ED.GL(FL), 286, 15)), ED.DLt(FD), HF.mt(HF.VALS(ED.GD(FD), 30, 15)), ts)), S.app(Wr.aw.view(a), St.encb(final, o, St.BD{U32.to_nat(ED.HLv(FL)), U32.to_nat(ED.HDv(FD)), U32.to_nat(E2.HCF(FL, FD)), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7)), E.rts(D.trev(E2.CTK(FL, FD), [])), HF.mt(HF.VALS(ED.GL(FL), 286, 15)), HF.mt(HF.VALS(ED.GD(FD), 30, 15)), ts})), S.app(Wr.aw.view(a), St.encb(final, o, St.BD{U32.to_nat(ED.HLv(FL)), U32.to_nat(ED.HDv(FD)), U32.to_nat(E2.HCF(FL, FD)), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7)), E.rts(D.trev(E2.CTK(FL, FD), [])), LITs(FL), DSTs(FD), ts})), E3.DYNV(d0, a, dm, hw, hdm30, FL, hFL, FD, hFD, P, hP, cd, hd0, hd16, ts, hws, hcs, h256, hnT, final, j1, hs, o), Equal.cong(List<&2, Bool>, List<&2, Bool>, q => S.app(Wr.aw.view(a), q), St.encb(final, o, St.BD{U32.to_nat(ED.HLv(FL)), U32.to_nat(ED.HDv(FD)), U32.to_nat(E2.HCF(FL, FD)), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7)), E.rts(D.trev(E2.CTK(FL, FD), [])), HF.mt(HF.VALS(ED.GL(FL), 286, 15)), HF.mt(HF.VALS(ED.GD(FD), 30, 15)), ts}), St.encb(final, o, St.BD{U32.to_nat(ED.HLv(FL)), U32.to_nat(ED.HDv(FD)), U32.to_nat(E2.HCF(FL, FD)), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7)), E.rts(D.trev(E2.CTK(FL, FD), [])), LITs(FL), DSTs(FD), ts}), es))

# df_1 writes the old view, then enc of the blocks fdf picks (lengths sent)
# the view lemma generically in the states and the block, so that DF1.view.s's
# instance of it is syntactically its goal (no unfolding of adyn or encb)
def DFV.g(+a: Wr.AW, +aso: Wr.AW, +ady: Wr.AW, +fso: List<&2, St.Fb>, +o: Nat, +fin: Bool, +b: St.Blk, +hsv: {Wr.aw.view(aso) == S.app(Wr.aw.view(a), St.enc(fso, o)) : List<&2, Bool>}, +hdy: {Wr.aw.view(ady) == S.app(Wr.aw.view(a), St.encb(fin, o, b)) : List<&2, Bool>}, r: Bool, c: Bool) -> {Wr.aw.view(E3.adf(r, c, aso, ady)) == S.app(Wr.aw.view(a), St.enc(E3.fdf(r, c, fso, [St.Fb{fin, b}]), o)) : List<&2, Bool>}:
  match r c:
    case True{} c:
      hsv
    case False{} True{}:
      hsv
    case False{} False{}:
      Equal.trans(List<&2, Bool>, Wr.aw.view(ady), S.app(Wr.aw.view(a), St.encb(fin, o, b)), S.app(Wr.aw.view(a), S.app(St.encb(fin, o, b), [])), hdy, Equal.cong(List<&2, Bool>, List<&2, Bool>, z => S.app(Wr.aw.view(a), z), St.encb(fin, o, b), S.app(St.encb(fin, o, b), []), Equal.sym(List<&2, Bool>, S.app(St.encb(fin, o, b), []), St.encb(fin, o, b), U.app.nil(St.encb(fin, o, b)))))

def DF1.view.s(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +FL: Arr.D.BT, +hFL: {Arr.AR.perf(9n, FL) == True{} : Bool}, +FD: Arr.D.BT, +hFD: {Arr.AR.perf(5n, FD) == True{} : Bool}, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +cd: Nat, +hd0: {Nat.is_lt(cd, 32n) == True{} : Bool}, +hd16: {Nat.is_lt(16n, cd) == True{} : Bool}, +ts: List<&2, St.Tk>, +hws: {E2.tkws(ts) == True{} : Bool}, +hcs: {E2.tkcs(ED.GL(FL), ED.GD(FD), ts) == True{} : Bool}, +h256: {U32.is_ne(HF.gT(ED.GL(FL), 256), 0) == True{} : Bool}, +hnT: {Nat.is_lt(FC.lent(E2.CTK(FL, FD)), Arr.AR.P2(9n)) == True{} : Bool}, +final: Bool, +j1: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(E.psl(E.hps(final, ED.HLv(FL), ED.HDv(FD), E2.HCF(FL, FD))), Nat.add(E.psl(E.pk3(HC.pseg(U32.to_nat(E2.HCF(FL, FD)), 9n, E2.LCF(FL, FD), 0))), Nat.add(E.rsl(D.trev(E2.CTK(FL, FD), [])), Nat.add(E.tsl(ts), 4n+j1)))), Nat.add(16n, Sk.hn(Wr.aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}, +aso: Wr.AW, +fso: List<&2, St.Fb>, +o: Nat, +hsv: {Wr.aw.view(aso) == S.app(Wr.aw.view(a), St.enc(fso, o)) : List<&2, Bool>}, r: Bool, c: Bool) -> {Wr.aw.view(E3.adf(r, c, aso, E.adyn(d0, a, final, ED.HLv(FL), ED.HDv(FD), E2.HCF(FL, FD), E2.LCF(FL, FD), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7)), E2.CTK(FL, FD), ED.LLt(FL), HF.mt(HF.VALS(ED.GL(FL), 286, 15)), ED.DLt(FD), HF.mt(HF.VALS(ED.GD(FD), 30, 15)), ts))) == S.app(Wr.aw.view(a), St.enc(E3.fdf(r, c, fso, [St.Fb{final, St.BD{U32.to_nat(ED.HLv(FL)), U32.to_nat(ED.HDv(FD)), U32.to_nat(E2.HCF(FL, FD)), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7)), E.rts(D.trev(E2.CTK(FL, FD), [])), LITs(FL), DSTs(FD), ts}}]), o)) : List<&2, Bool>}:
  DFV.g(a, aso, E.adyn(d0, a, final, ED.HLv(FL), ED.HDv(FD), E2.HCF(FL, FD), E2.LCF(FL, FD), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7)), E2.CTK(FL, FD), ED.LLt(FL), HF.mt(HF.VALS(ED.GL(FL), 286, 15)), ED.DLt(FD), HF.mt(HF.VALS(ED.GD(FD), 30, 15)), ts), fso, o, final, St.BD{U32.to_nat(ED.HLv(FL)), U32.to_nat(ED.HDv(FD)), U32.to_nat(E2.HCF(FL, FD)), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7)), E.rts(D.trev(E2.CTK(FL, FD), [])), LITs(FL), DSTs(FD), ts}, hsv, DYNV.s(d0, a, dm, hw, hdm30, FL, hFL, FD, hFD, P, hP, cd, hd0, hd16, ts, hws, hcs, h256, hnT, final, j1, hs, o), r, c)

# and their bytes are the tokens'
def DF1.sem.s(+FL: Arr.D.BT, +FD: Arr.D.BT, +final: Bool, +ts: List<&2, St.Tk>, +fso: List<&2, St.Fb>, +h: List<&2, U32>, +hss: {St.sem(fso, h) == St.tsem(ts, h) : List<&2, U32>}, r: Bool, c: Bool) -> {St.sem(E3.fdf(r, c, fso, [St.Fb{final, St.BD{U32.to_nat(ED.HLv(FL)), U32.to_nat(ED.HDv(FD)), U32.to_nat(E2.HCF(FL, FD)), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7)), E.rts(D.trev(E2.CTK(FL, FD), [])), LITs(FL), DSTs(FD), ts}}]), h) == St.tsem(ts, h) : List<&2, U32>}:
  match r c:
    case True{} c:
      hss
    case False{} True{}:
      hss
    case False{} False{}:
      {==}
