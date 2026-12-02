# Encoder dispatch, part 2: df_start .. df_1 (PROOF-PLAN.md, "Encoder
# dispatch"). Part 1 (encdisp.bend, as ED) has the table bridges.
import Base
import ./spec.bend as S
import ./stream.bend as St
import ./array.bend as Arr
import ./packed.bend as Pk
import ./sink.bend as Sk
import ./ubits.bend as U
import ./link.bend as Lk
import ./writer.bend as Wr
import ./hcnt.bend as K
import ./hufflens.bend as HF
import ./header.bend as H
import ./hclen.bend as HC
import ./hfc.bend as FC
import ./encblock.bend as E
import ./encdisp.bend as ED
import ../deflate.bend as D

def W1(+FL: Arr.D.BT) -> List<&2, U32>:
  H.spf(U32.to_nat(ED.HLv(FL)), 9n, ED.LLt(FL), [], 0n)

def ALLt(+FL: Arr.D.BT, +FD: Arr.D.BT) -> Arr.D.BT:
  H.Tr(9n, H.spf(U32.to_nat(ED.HDv(FD)), 9n, ED.DLt(FD), W1(FL), 0n))

# re_loop on df_4's lengths: its tokens (newest first) and counts
def REX(+FL: Arr.D.BT, +FD: Arr.D.BT) -> D.Re:
  D.re_loop(U32.to_nat(ED.TOT(FL, FD)), D.Re{Arr.AR.toArr(ALLt(FL, FD)), [], Array.new(U32, 5n, 0), 0, True{}}, ED.TOT(FL, FD))

def CTK(+FL: Arr.D.BT, +FD: Arr.D.BT) -> List<&2, D.Tok>:
  H.retoks(REX(FL, FD))

def FEW(+T: List<&2, D.Tok>) -> Bool:
  U32.is_lt(FC.nzm(19n, FC.FT(T), 0, 0), 2)

# the code-length code's lengths tree and HCLEN
def LC(+T: List<&2, D.Tok>) -> Arr.D.BT:
  HF.OUT(FC.TLT(FC.FT(T), FEW(T)), 19, 7)

# a mirrored stretch of lengths <= 15 is below 16 as spf collects it
def spf.allm(n: Nat, +t: Arr.D.BT, +l: List<&2, Nat>, +k: Nat, +ws: List<&2, U32>, +hm: {K.mirr(9n, t, l, k) == True{} : Bool}, +hl: {S.all_le15(l) == True{} : Bool}, +hn: {Nat.is_lt(n, 1n+S.lenl(l)) == True{} : Bool}, +hw: {H.alll(ws) == True{} : Bool}) -> {H.alll(H.spf(n, 9n, t, ws, k)) == True{} : Bool}:
  match n l:
    case 0n l:
      hw
    case 1n+(+p) Nil{}:
      Arr.C1.Bool.clash.ft({H.alll(H.spf(1n+p, 9n, t, ws, k)) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(p, 0n), True{}, Equal.sym(Bool, Nat.is_lt(p, 0n), False{}, Arr.V.Lt.no0(p)), hn))
    case 1n+(+p) Con{+h, +r}:
      +x = Arr.AR.A.at(9n, t, k)
      +ea = K.mirr.hd(9n, t, h, r, k, hm)
      +h16 = Equal.trans(Bool, U32.is_lt(x, 16), Nat.is_lt(U32.to_nat(x), U32.to_nat(16)), True{}, ED.ult(x, 16), Equal.trans(Bool, Nat.is_lt(U32.to_nat(x), 16n), Nat.is_lt(h, 16n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 16n), U32.to_nat(x), h, ea), K.le.lt(h, 15n, Arr.BP.and.l(Nat.is_le(h, 15n), S.all_le15(r), hl))))
      spf.allm(p, t, r, 1n+k, Con{x, ws}, K.mirr.tl(9n, t, h, r, k, hm), Arr.BP.and.r(Nat.is_le(h, 15n), S.all_le15(r), hl), hn, Arr.BP.and.mk(U32.is_lt(x, 16), H.alll(ws), h16, hw))

def le15.of(+l: List<&2, Nat>, +P: Nat, +hv: {S.hvalid(l, P) == True{} : Bool}) -> {S.all_le15(l) == True{} : Bool}:
  Arr.BP.and.l(S.all_le15(l), Nat.is_le(S.kraft_go(l), P), hv)

# HLIT / HDIST within the 286 / 30 lengths
def hl.len(+FL: Arr.D.BT) -> {Nat.is_lt(U32.to_nat(ED.HLv(FL)), 1n+S.lenl(HF.mt(HF.VALS(ED.GL(FL), 286, 15)))) == True{} : Bool}:
  %Equal.sym(Nat, S.lenl(HF.mt(HF.VALS(ED.GL(FL), 286, 15))), U32.to_nat(286), HF.HL.len(ED.GL(FL), 286, 15)) : {Nat.is_lt(U32.to_nat(ED.HLv(FL)), 1n+_) == True{} : Bool}
  ED.HL.hi(FL)

def hd.len(+FD: Arr.D.BT) -> {Nat.is_lt(U32.to_nat(ED.HDv(FD)), 1n+S.lenl(HF.mt(HF.VALS(ED.GD(FD), 30, 15)))) == True{} : Bool}:
  %Equal.sym(Nat, S.lenl(HF.mt(HF.VALS(ED.GD(FD), 30, 15))), U32.to_nat(30), HF.HL.len(ED.GD(FD), 30, 15)) : {Nat.is_lt(U32.to_nat(ED.HDv(FD)), 1n+_) == True{} : Bool}
  ED.HD.hi(FD)

def ALLt.allt(+FL: Arr.D.BT, +FD: Arr.D.BT, +P: Nat, +hP: {S.p2(15n) == P : Nat}) -> {H.allt(ALLt(FL, FD)) == True{} : Bool}:
  +l1 = HF.mt(HF.VALS(ED.GL(FL), 286, 15))
  +l2 = HF.mt(HF.VALS(ED.GD(FD), 30, 15))
  +w1 = spf.allm(U32.to_nat(ED.HLv(FL)), ED.LLt(FL), l1, 0n, [], ED.HL.mirr(ED.GL(FL), 286, 15, {==}), le15.of(l1, P, HF.HL.valid(ED.GL(FL), 286, 15, P, hP, {==}, {==}, 9n, {==}, {==})), hl.len(FL), {==})
  +w2 = spf.allm(U32.to_nat(ED.HDv(FD)), ED.DLt(FD), l2, 0n, W1(FL), ED.HL.mirr(ED.GD(FD), 30, 15, {==}), le15.of(l2, P, HF.HL.valid(ED.GD(FD), 30, 15, P, hP, {==}, {==}, 5n, {==}, {==})), hd.len(FD), w1)
  H.Tr.allt(9n, H.spf(U32.to_nat(ED.HDv(FD)), 9n, ED.DLt(FD), W1(FL), 0n), w2)

def tot.q9(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {Nat.is_lt(U32.to_nat(ED.TOT(FL, FD)), 1n+Arr.AR.P2(9n)) == True{} : Bool}:
  %Equal.sym(Nat, U32.to_nat(ED.TOT(FL, FD)), ED.SN(FL, FD), ED.TOT.n(FL, FD)) : {Nat.is_lt(_, 1n+Arr.AR.P2(9n)) == True{} : Bool}
  ED.SN.q9(FL, FD)

def tot.p9(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {Nat.is_lt(U32.to_nat(ED.TOT(FL, FD)), Arr.AR.P2(9n)) == True{} : Bool}:
  %Equal.sym(Nat, U32.to_nat(ED.TOT(FL, FD)), ED.SN(FL, FD), ED.TOT.n(FL, FD)) : {Nat.is_lt(_, Arr.AR.P2(9n)) == True{} : Bool}
  ED.SN.p9(FL, FD)

# the code's first re_loop state is re_of's
def re0(+t: Arr.D.BT, +total: U32, +h: {U32.is_lt(0, total) == True{} : Bool}) -> {D.Re{Arr.AR.toArr(t), [], Array.new(U32, 5n, 0), 0, True{}} == D.re_of(Arr.AR.toArr(t), FC.rr([]), 0, total) : D.Re}:
  %Pk.Zt.new(5n) : {D.Re{Arr.AR.toArr(t), [], Array.new(U32, 5n, 0), 0, True{}} == D.Re{Arr.AR.toArr(t), [], _, 0, U32.is_lt(0, total)} : D.Re}
  %h : {D.Re{Arr.AR.toArr(t), [], Array.new(U32, 5n, 0), 0, _} == D.Re{Arr.AR.toArr(t), [], Array.new(U32, 5n, 0), 0, U32.is_lt(0, total)} : D.Re}
  {==}

# re_loop's counts are its tokens' frequencies
def REXC(+FL: Arr.D.BT, +FD: Arr.D.BT, +P: Nat, +hP: {S.p2(15n) == P : Nat}) -> {FC.refc(REX(FL, FD)) == Arr.AR.toArr(FC.FT(CTK(FL, FD))) : Array<U32>}:
  +n = U32.to_nat(ED.TOT(FL, FD))
  +e0 = re0(ALLt(FL, FD), ED.TOT(FL, FD), ED.TOT.pos(FL, FD))
  %Equal.sym(D.Re, D.Re{Arr.AR.toArr(ALLt(FL, FD)), [], Array.new(U32, 5n, 0), 0, True{}}, D.re_of(Arr.AR.toArr(ALLt(FL, FD)), FC.rr([]), 0, ED.TOT(FL, FD)), e0) : {FC.refc(D.re_loop(n, _, ED.TOT(FL, FD))) == Arr.AR.toArr(FC.FT(H.retoks(D.re_loop(n, _, ED.TOT(FL, FD))))) : Array<U32>}
  FC.REG(n, 9n, {==}, ALLt(FL, FD), H.Tr.perf(9n, H.spf(U32.to_nat(ED.HDv(FD)), 9n, ED.DLt(FD), W1(FL), 0n)), ALLt.allt(FL, FD, P, hP), True{}, [], 0, ED.TOT(FL, FD), tot.q9(FL, FD), ED.TOT.pos(FL, FD))

# the run-length tokens in stream order are well formed
def CTK.wf(+FL: Arr.D.BT, +FD: Arr.D.BT, +P: Nat, +hP: {S.p2(15n) == P : Nat}) -> {H.allwf(D.trev(CTK(FL, FD), [])) == True{} : Bool}:
  H.WENC(9n, {==}, ALLt(FL, FD), H.Tr.perf(9n, H.spf(U32.to_nat(ED.HDv(FD)), 9n, ED.DLt(FD), W1(FL), 0n)), Array.new(U32, 5n, 0), ED.TOT(FL, FD), tot.p9(FL, FD), ED.TOT.pos(FL, FD), ALLt.allt(FL, FD, P, hP))

def DF5(-tk: Array<U32>, +nt: U32, -ll: Array<U32>, -dl: Array<U32>, X: D.Re, +hl: U32, +hd: U32, -bw: D.Bw, -w: Array<U32>, +start: U32, +cov: U32, +final: Bool) -> {D.df_5(tk, nt, ll, dl, X, hl, hd, bw, w, start, cov, final) == D.df_6(tk, nt, ll, dl, H.retoks(X), D.used_ord(D.huff_lens(D.two_live(FC.refc(X), 19), 19, 7), 4), hl, hd, bw, w, start, cov, final) : Array<U32> & D.Bw}:
  match X:
    case D.Re{a, toks, fc, i, more}:
      {==}

def CLT(+T: List<&2, D.Tok>) -> {D.used_ord(D.huff_lens(D.two_live(Arr.AR.toArr(FC.FT(T)), 19), 19, 7), 4) == (Arr.AR.toArr(LC(T)), HC.hcl(9n, LC(T))) : Array<U32> & U32}:
  +G = FC.TLT(FC.FT(T), FEW(T))
  Equal.trans(Array<U32> & U32, D.used_ord(D.huff_lens(D.two_live(Arr.AR.toArr(FC.FT(T)), 19), 19, 7), 4), D.used_ord(D.huff_lens(Arr.AR.toArr(G), 19, 7), 4), (Arr.AR.toArr(LC(T)), HC.hcl(9n, LC(T))),
    Equal.cong(Array<U32>, Array<U32> & U32, a => D.used_ord(D.huff_lens(a, 19, 7), 4), D.two_live(Arr.AR.toArr(FC.FT(T)), 19), Arr.AR.toArr(G), FC.TWO(FC.FT(T), FC.FT.perf(T))),
    Equal.trans(Array<U32> & U32, D.used_ord(D.huff_lens(Arr.AR.toArr(G), 19, 7), 4), D.used_ord(Arr.AR.toArr(LC(T)), 4), (Arr.AR.toArr(LC(T)), HC.hcl(9n, LC(T))),
      Equal.cong(Array<U32>, Array<U32> & U32, a => D.used_ord(a, 4), D.huff_lens(Arr.AR.toArr(G), 19, 7), Arr.AR.toArr(LC(T)), HF.HL(G, 19, 7, {==})),
      HC.USEDO(9n, {==}, LC(T), HF.HL.perf(G, 19, 7), {==})))

def LCF(+FL: Arr.D.BT, +FD: Arr.D.BT) -> Arr.D.BT:
  LC(CTK(FL, FD))

def HCF(+FL: Arr.D.BT, +FD: Arr.D.BT) -> U32:
  HC.hcl(9n, LCF(FL, FD))

# df_start on counts FL, FD (not raw) is df_pick on the tables it builds
def DFS(+Tt: Arr.D.BT, +nt: U32, +FL: Arr.D.BT, +hFL: {Arr.AR.perf(9n, FL) == True{} : Bool}, +FD: Arr.D.BT, +hFD: {Arr.AR.perf(5n, FD) == True{} : Bool}, +P: Nat, +hP: {S.p2(15n) == P : Nat}, -bw: D.Bw, -w: Array<U32>, +start: U32, +cov: U32, +final: Bool) -> {D.df_start(Arr.AR.toArr(Tt), nt, Arr.AR.toArr(FL), Arr.AR.toArr(FD), bw, w, start, cov, final, False{}) == D.df_pick(Arr.AR.toArr(Tt), nt, Arr.AR.toArr(ED.LLt(FL)), Arr.AR.toArr(ED.DLt(FD)), CTK(FL, FD), Arr.AR.toArr(LCF(FL, FD)), ED.HLv(FL), ED.HDv(FD), HCF(FL, FD), bw, w, start, cov, final, ED.stc(Tt, nt, ED.LLt(FL), ED.DLt(FD), CTK(FL, FD), LCF(FL, FD), HCF(FL, FD), cov)) : Array<U32> & D.Bw}:
  +hl9 = ED.lt.ll(U32.to_nat(ED.HLv(FL)), U32.to_nat(286), 1n+Arr.AR.P2(9n), ED.HL.hi(FL), {==})
  +hd9 = ED.lt.ll(U32.to_nat(ED.HDv(FD)), U32.to_nat(30), 1n+Arr.AR.P2(9n), ED.HD.hi(FD), {==})
  +hk = Equal.sym(Nat, Pk.lenn(W1(FL)), U32.to_nat(ED.HLv(FL)), Equal.trans(Nat, Pk.lenn(W1(FL)), Nat.add(U32.to_nat(ED.HLv(FL)), 0n), U32.to_nat(ED.HLv(FL)), H.lenn.spf(U32.to_nat(ED.HLv(FL)), 9n, ED.LLt(FL), [], 0n), Arr.C4.Nat.add_zero(U32.to_nat(ED.HLv(FL)))))
  +hb2 = Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(W1(FL)), U32.to_nat(ED.HDv(FD))), 1n+Arr.AR.P2(9n)), Nat.is_lt(Nat.add(U32.to_nat(ED.HLv(FL)), U32.to_nat(ED.HDv(FD))), 1n+Arr.AR.P2(9n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, U32.to_nat(ED.HDv(FD))), 1n+Arr.AR.P2(9n)), Pk.lenn(W1(FL)), U32.to_nat(ED.HLv(FL)), Equal.sym(Nat, U32.to_nat(ED.HLv(FL)), Pk.lenn(W1(FL)), hk)), ED.SN.q9(FL, FD))
  Equal.trans(Array<U32> & D.Bw, D.df_start(Arr.AR.toArr(Tt), nt, Arr.AR.toArr(FL), Arr.AR.toArr(FD), bw, w, start, cov, final, False{}), D.df_2(Arr.AR.toArr(Tt), nt, D.used(D.huff_lens(D.two_live(D.bump(Arr.AR.toArr(FL), 256), 286), 286, 15), 286, 257), D.used(D.huff_lens(D.two_live(Arr.AR.toArr(FD), 30), 30, 15), 30, 1), bw, w, start, cov, final), D.df_pick(Arr.AR.toArr(Tt), nt, Arr.AR.toArr(ED.LLt(FL)), Arr.AR.toArr(ED.DLt(FD)), CTK(FL, FD), Arr.AR.toArr(LCF(FL, FD)), ED.HLv(FL), ED.HDv(FD), HCF(FL, FD), bw, w, start, cov, final, ED.stc(Tt, nt, ED.LLt(FL), ED.DLt(FD), CTK(FL, FD), LCF(FL, FD), HCF(FL, FD), cov)), {==},
    Equal.trans(Array<U32> & D.Bw, D.df_2(Arr.AR.toArr(Tt), nt, D.used(D.huff_lens(D.two_live(D.bump(Arr.AR.toArr(FL), 256), 286), 286, 15), 286, 257), D.used(D.huff_lens(D.two_live(Arr.AR.toArr(FD), 30), 30, 15), 30, 1), bw, w, start, cov, final), D.df_2(Arr.AR.toArr(Tt), nt, (Arr.AR.toArr(ED.LLt(FL)), ED.HLv(FL)), D.used(D.huff_lens(D.two_live(Arr.AR.toArr(FD), 30), 30, 15), 30, 1), bw, w, start, cov, final), D.df_pick(Arr.AR.toArr(Tt), nt, Arr.AR.toArr(ED.LLt(FL)), Arr.AR.toArr(ED.DLt(FD)), CTK(FL, FD), Arr.AR.toArr(LCF(FL, FD)), ED.HLv(FL), ED.HDv(FD), HCF(FL, FD), bw, w, start, cov, final, ED.stc(Tt, nt, ED.LLt(FL), ED.DLt(FD), CTK(FL, FD), LCF(FL, FD), HCF(FL, FD), cov)), Equal.cong(Array<U32> & U32, Array<U32> & D.Bw, r => D.df_2(Arr.AR.toArr(Tt), nt, r, D.used(D.huff_lens(D.two_live(Arr.AR.toArr(FD), 30), 30, 15), 30, 1), bw, w, start, cov, final), D.used(D.huff_lens(D.two_live(D.bump(Arr.AR.toArr(FL), 256), 286), 286, 15), 286, 257), (Arr.AR.toArr(ED.LLt(FL)), ED.HLv(FL)), ED.LIT(FL, hFL)),
    Equal.trans(Array<U32> & D.Bw, D.df_2(Arr.AR.toArr(Tt), nt, (Arr.AR.toArr(ED.LLt(FL)), ED.HLv(FL)), D.used(D.huff_lens(D.two_live(Arr.AR.toArr(FD), 30), 30, 15), 30, 1), bw, w, start, cov, final), D.df_3(Arr.AR.toArr(Tt), nt, D.ap_loop(U32.to_nat(ED.HLv(FL)), D.Sp{Arr.AR.toArr(ED.LLt(FL)), Array.new(U32, 9n, 0)}, 0, 0), Arr.AR.toArr(ED.DLt(FD)), ED.HLv(FL), ED.HDv(FD), bw, w, start, cov, final), D.df_pick(Arr.AR.toArr(Tt), nt, Arr.AR.toArr(ED.LLt(FL)), Arr.AR.toArr(ED.DLt(FD)), CTK(FL, FD), Arr.AR.toArr(LCF(FL, FD)), ED.HLv(FL), ED.HDv(FD), HCF(FL, FD), bw, w, start, cov, final, ED.stc(Tt, nt, ED.LLt(FL), ED.DLt(FD), CTK(FL, FD), LCF(FL, FD), HCF(FL, FD), cov)), Equal.cong(Array<U32> & U32, Array<U32> & D.Bw, r => D.df_2(Arr.AR.toArr(Tt), nt, (Arr.AR.toArr(ED.LLt(FL)), ED.HLv(FL)), r, bw, w, start, cov, final), D.used(D.huff_lens(D.two_live(Arr.AR.toArr(FD), 30), 30, 15), 30, 1), (Arr.AR.toArr(ED.DLt(FD)), ED.HDv(FD)), ED.DST(FD, hFD)),
    Equal.trans(Array<U32> & D.Bw, D.df_3(Arr.AR.toArr(Tt), nt, D.ap_loop(U32.to_nat(ED.HLv(FL)), D.Sp{Arr.AR.toArr(ED.LLt(FL)), Array.new(U32, 9n, 0)}, 0, 0), Arr.AR.toArr(ED.DLt(FD)), ED.HLv(FL), ED.HDv(FD), bw, w, start, cov, final), D.df_4(Arr.AR.toArr(Tt), nt, Arr.AR.toArr(ED.LLt(FL)), D.ap_loop(U32.to_nat(ED.HDv(FD)), D.Sp{Arr.AR.toArr(ED.DLt(FD)), Arr.AR.toArr(H.Tr(9n, W1(FL)))}, 0, ED.HLv(FL)), ED.HLv(FL), ED.HDv(FD), bw, w, start, cov, final), D.df_pick(Arr.AR.toArr(Tt), nt, Arr.AR.toArr(ED.LLt(FL)), Arr.AR.toArr(ED.DLt(FD)), CTK(FL, FD), Arr.AR.toArr(LCF(FL, FD)), ED.HLv(FL), ED.HDv(FD), HCF(FL, FD), bw, w, start, cov, final, ED.stc(Tt, nt, ED.LLt(FL), ED.DLt(FD), CTK(FL, FD), LCF(FL, FD), HCF(FL, FD), cov)), Equal.cong(D.Sp, Array<U32> & D.Bw, q => D.df_3(Arr.AR.toArr(Tt), nt, q, Arr.AR.toArr(ED.DLt(FD)), ED.HLv(FL), ED.HDv(FD), bw, w, start, cov, final), D.ap_loop(U32.to_nat(ED.HLv(FL)), D.Sp{Arr.AR.toArr(ED.LLt(FL)), Array.new(U32, 9n, 0)}, 0, 0), D.Sp{Arr.AR.toArr(ED.LLt(FL)), Arr.AR.toArr(H.Tr(9n, W1(FL)))}, H.ALL1(9n, {==}, ED.LLt(FL), HF.HL.perf(ED.GL(FL), 286, 15), ED.HLv(FL), hl9, hl9)),
    Equal.trans(Array<U32> & D.Bw, D.df_4(Arr.AR.toArr(Tt), nt, Arr.AR.toArr(ED.LLt(FL)), D.ap_loop(U32.to_nat(ED.HDv(FD)), D.Sp{Arr.AR.toArr(ED.DLt(FD)), Arr.AR.toArr(H.Tr(9n, W1(FL)))}, 0, ED.HLv(FL)), ED.HLv(FL), ED.HDv(FD), bw, w, start, cov, final), D.df_5(Arr.AR.toArr(Tt), nt, Arr.AR.toArr(ED.LLt(FL)), Arr.AR.toArr(ED.DLt(FD)), REX(FL, FD), ED.HLv(FL), ED.HDv(FD), bw, w, start, cov, final), D.df_pick(Arr.AR.toArr(Tt), nt, Arr.AR.toArr(ED.LLt(FL)), Arr.AR.toArr(ED.DLt(FD)), CTK(FL, FD), Arr.AR.toArr(LCF(FL, FD)), ED.HLv(FL), ED.HDv(FD), HCF(FL, FD), bw, w, start, cov, final, ED.stc(Tt, nt, ED.LLt(FL), ED.DLt(FD), CTK(FL, FD), LCF(FL, FD), HCF(FL, FD), cov)), Equal.cong(D.Sp, Array<U32> & D.Bw, q => D.df_4(Arr.AR.toArr(Tt), nt, Arr.AR.toArr(ED.LLt(FL)), q, ED.HLv(FL), ED.HDv(FD), bw, w, start, cov, final), D.ap_loop(U32.to_nat(ED.HDv(FD)), D.Sp{Arr.AR.toArr(ED.DLt(FD)), Arr.AR.toArr(H.Tr(9n, W1(FL)))}, 0, ED.HLv(FL)), D.Sp{Arr.AR.toArr(ED.DLt(FD)), Arr.AR.toArr(ALLt(FL, FD))}, H.ALL2(9n, {==}, ED.DLt(FD), HF.HL.perf(ED.GD(FD), 30, 15), W1(FL), ED.HLv(FL), ED.HDv(FD), hk, hd9, hb2)),
    Equal.trans(Array<U32> & D.Bw, D.df_5(Arr.AR.toArr(Tt), nt, Arr.AR.toArr(ED.LLt(FL)), Arr.AR.toArr(ED.DLt(FD)), REX(FL, FD), ED.HLv(FL), ED.HDv(FD), bw, w, start, cov, final), D.df_6(Arr.AR.toArr(Tt), nt, Arr.AR.toArr(ED.LLt(FL)), Arr.AR.toArr(ED.DLt(FD)), CTK(FL, FD), D.used_ord(D.huff_lens(D.two_live(FC.refc(REX(FL, FD)), 19), 19, 7), 4), ED.HLv(FL), ED.HDv(FD), bw, w, start, cov, final), D.df_pick(Arr.AR.toArr(Tt), nt, Arr.AR.toArr(ED.LLt(FL)), Arr.AR.toArr(ED.DLt(FD)), CTK(FL, FD), Arr.AR.toArr(LCF(FL, FD)), ED.HLv(FL), ED.HDv(FD), HCF(FL, FD), bw, w, start, cov, final, ED.stc(Tt, nt, ED.LLt(FL), ED.DLt(FD), CTK(FL, FD), LCF(FL, FD), HCF(FL, FD), cov)), DF5(Arr.AR.toArr(Tt), nt, Arr.AR.toArr(ED.LLt(FL)), Arr.AR.toArr(ED.DLt(FD)), REX(FL, FD), ED.HLv(FL), ED.HDv(FD), bw, w, start, cov, final),
    Equal.trans(Array<U32> & D.Bw, D.df_6(Arr.AR.toArr(Tt), nt, Arr.AR.toArr(ED.LLt(FL)), Arr.AR.toArr(ED.DLt(FD)), CTK(FL, FD), D.used_ord(D.huff_lens(D.two_live(FC.refc(REX(FL, FD)), 19), 19, 7), 4), ED.HLv(FL), ED.HDv(FD), bw, w, start, cov, final), D.df_6(Arr.AR.toArr(Tt), nt, Arr.AR.toArr(ED.LLt(FL)), Arr.AR.toArr(ED.DLt(FD)), CTK(FL, FD), D.used_ord(D.huff_lens(D.two_live(Arr.AR.toArr(FC.FT(CTK(FL, FD))), 19), 19, 7), 4), ED.HLv(FL), ED.HDv(FD), bw, w, start, cov, final), D.df_pick(Arr.AR.toArr(Tt), nt, Arr.AR.toArr(ED.LLt(FL)), Arr.AR.toArr(ED.DLt(FD)), CTK(FL, FD), Arr.AR.toArr(LCF(FL, FD)), ED.HLv(FL), ED.HDv(FD), HCF(FL, FD), bw, w, start, cov, final, ED.stc(Tt, nt, ED.LLt(FL), ED.DLt(FD), CTK(FL, FD), LCF(FL, FD), HCF(FL, FD), cov)), Equal.cong(Array<U32>, Array<U32> & D.Bw, a => D.df_6(Arr.AR.toArr(Tt), nt, Arr.AR.toArr(ED.LLt(FL)), Arr.AR.toArr(ED.DLt(FD)), CTK(FL, FD), D.used_ord(D.huff_lens(D.two_live(a, 19), 19, 7), 4), ED.HLv(FL), ED.HDv(FD), bw, w, start, cov, final), FC.refc(REX(FL, FD)), Arr.AR.toArr(FC.FT(CTK(FL, FD))), REXC(FL, FD, P, hP)),
    Equal.trans(Array<U32> & D.Bw, D.df_6(Arr.AR.toArr(Tt), nt, Arr.AR.toArr(ED.LLt(FL)), Arr.AR.toArr(ED.DLt(FD)), CTK(FL, FD), D.used_ord(D.huff_lens(D.two_live(Arr.AR.toArr(FC.FT(CTK(FL, FD))), 19), 19, 7), 4), ED.HLv(FL), ED.HDv(FD), bw, w, start, cov, final), D.df_6(Arr.AR.toArr(Tt), nt, Arr.AR.toArr(ED.LLt(FL)), Arr.AR.toArr(ED.DLt(FD)), CTK(FL, FD), (Arr.AR.toArr(LCF(FL, FD)), HCF(FL, FD)), ED.HLv(FL), ED.HDv(FD), bw, w, start, cov, final), D.df_pick(Arr.AR.toArr(Tt), nt, Arr.AR.toArr(ED.LLt(FL)), Arr.AR.toArr(ED.DLt(FD)), CTK(FL, FD), Arr.AR.toArr(LCF(FL, FD)), ED.HLv(FL), ED.HDv(FD), HCF(FL, FD), bw, w, start, cov, final, ED.stc(Tt, nt, ED.LLt(FL), ED.DLt(FD), CTK(FL, FD), LCF(FL, FD), HCF(FL, FD), cov)), Equal.cong(Array<U32> & U32, Array<U32> & D.Bw, r => D.df_6(Arr.AR.toArr(Tt), nt, Arr.AR.toArr(ED.LLt(FL)), Arr.AR.toArr(ED.DLt(FD)), CTK(FL, FD), r, ED.HLv(FL), ED.HDv(FD), bw, w, start, cov, final), D.used_ord(D.huff_lens(D.two_live(Arr.AR.toArr(FC.FT(CTK(FL, FD))), 19), 19, 7), 4), (Arr.AR.toArr(LCF(FL, FD)), HCF(FL, FD)), CLT(CTK(FL, FD))),
    ED.DF6(Tt, nt, ED.LLt(FL), ED.DLt(FD), CTK(FL, FD), LCF(FL, FD), ED.HLv(FL), ED.HDv(FD), HCF(FL, FD), bw, w, start, cov, final)))))))))


# Tokens under the tables
# -----------------------

# a token as the LZ77 layer makes it: a byte, or codes below 29 / 30 with
# extra bits that fit
def tkw(+t: St.Tk) -> Bool:
  match t:
    case St.TL{+b}:
      U32.is_lt(b, 256)
    case St.TC{+lc, +lx, +dc, +dx}:
      Bool.and(U32.is_lt(lc, 29), Bool.and(U32.is_lt(dc, 30), Bool.and(U32.is_lt(lx, U32.shln(1, U32.to_nat(D.len_extra(lc)))), U32.is_lt(dx, U32.shln(1, U32.to_nat(D.dist_extra(dc)))))))

# its symbols have nonzero counts in the literal/length counts G and the
# distance counts Gd (as huff_lens reads them)
def tkc(+G: Arr.D.BT, +Gd: Arr.D.BT, +t: St.Tk) -> Bool:
  match t:
    case St.TL{+b}:
      U32.is_ne(HF.gT(G, b), 0)
    case St.TC{+lc, +lx, +dc, +dx}:
      Bool.and(U32.is_ne(HF.gT(G, (257 + lc : U32)), 0), U32.is_ne(HF.gT(Gd, dc), 0))

def tkws(+ts: List<&2, St.Tk>) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{+t, +r}:
      Bool.and(tkw(t), tkws(r))

def tkcs(+G: Arr.D.BT, +Gd: Arr.D.BT, +ts: List<&2, St.Tk>) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{+t, +r}:
      Bool.and(tkc(G, Gd, t), tkcs(G, Gd, r))

def ltn(+a: U32, +b: U32, +h: {U32.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), U32.is_lt(a, b), True{}, Equal.sym(Bool, U32.is_lt(a, b), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), ED.ult(a, b)), h)

def TKOK(+G: Arr.D.BT, +Gd: Arr.D.BT, +t: St.Tk, +hw: {tkw(t) == True{} : Bool}, +hc: {tkc(G, Gd, t) == True{} : Bool}) -> {E.tkok(HF.mt(HF.VALS(G, 286, 15)), HF.mt(HF.VALS(Gd, 30, 15)), t) == True{} : Bool}:
  match t:
    case St.TL{+b}:
      +hb = ED.lt.ll(U32.to_nat(b), 255n, U32.to_nat(286), ltn(b, 256, hw), {==})
      Arr.BP.and.mk(U32.is_lt(b, 256), E.live(HF.mt(HF.VALS(G, 286, 15)), b), hw, ED.HL.live(G, 286, 15, {==}, b, hb, hc))
    case St.TC{+lc, +lx, +dc, +dx}:
      +w1 = Arr.BP.and.l(U32.is_lt(lc, 29), Bool.and(U32.is_lt(dc, 30), Bool.and(U32.is_lt(lx, U32.shln(1, U32.to_nat(D.len_extra(lc)))), U32.is_lt(dx, U32.shln(1, U32.to_nat(D.dist_extra(dc)))))), hw)
      +w2 = Arr.BP.and.r(U32.is_lt(lc, 29), Bool.and(U32.is_lt(dc, 30), Bool.and(U32.is_lt(lx, U32.shln(1, U32.to_nat(D.len_extra(lc)))), U32.is_lt(dx, U32.shln(1, U32.to_nat(D.dist_extra(dc)))))), hw)
      +w3 = Arr.BP.and.l(U32.is_lt(dc, 30), Bool.and(U32.is_lt(lx, U32.shln(1, U32.to_nat(D.len_extra(lc)))), U32.is_lt(dx, U32.shln(1, U32.to_nat(D.dist_extra(dc))))), w2)
      +w4 = Arr.BP.and.r(U32.is_lt(dc, 30), Bool.and(U32.is_lt(lx, U32.shln(1, U32.to_nat(D.len_extra(lc)))), U32.is_lt(dx, U32.shln(1, U32.to_nat(D.dist_extra(dc))))), w2)
      +c1 = Arr.BP.and.l(U32.is_ne(HF.gT(G, (257 + lc : U32)), 0), U32.is_ne(HF.gT(Gd, dc), 0), hc)
      +c2 = Arr.BP.and.r(U32.is_ne(HF.gT(G, (257 + lc : U32)), 0), U32.is_ne(HF.gT(Gd, dc), 0), hc)
      +hl = Equal.trans(Bool, Nat.is_lt(U32.to_nat((257 + lc : U32)), U32.to_nat(286)), Nat.is_lt(Nat.add(257n, U32.to_nat(lc)), 286n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 286n), U32.to_nat((257 + lc : U32)), Nat.add(257n, U32.to_nat(lc)), E.lc.c5(lc, w1)), ltn(lc, 29, w1))
      +l1 = ED.HL.live(G, 286, 15, {==}, (257 + lc : U32), hl, c1)
      +l2 = ED.HL.live(Gd, 30, 15, {==}, dc, ltn(dc, 30, w3), c2)
      +x1 = Arr.BP.and.l(U32.is_lt(lx, U32.shln(1, U32.to_nat(D.len_extra(lc)))), U32.is_lt(dx, U32.shln(1, U32.to_nat(D.dist_extra(dc)))), w4)
      +x2 = Arr.BP.and.r(U32.is_lt(lx, U32.shln(1, U32.to_nat(D.len_extra(lc)))), U32.is_lt(dx, U32.shln(1, U32.to_nat(D.dist_extra(dc)))), w4)
      +lit = HF.mt(HF.VALS(G, 286, 15))
      +dst = HF.mt(HF.VALS(Gd, 30, 15))
      Arr.BP.and.mk(U32.is_lt(lc, 29), Bool.and(U32.is_lt(dc, 30), Bool.and(U32.is_lt(lx, U32.shln(1, U32.to_nat(D.len_extra(lc)))), Bool.and(U32.is_lt(dx, U32.shln(1, U32.to_nat(D.dist_extra(dc)))), Bool.and(E.live(lit, (257 + lc : U32)), E.live(dst, dc))))), w1,
        Arr.BP.and.mk(U32.is_lt(dc, 30), Bool.and(U32.is_lt(lx, U32.shln(1, U32.to_nat(D.len_extra(lc)))), Bool.and(U32.is_lt(dx, U32.shln(1, U32.to_nat(D.dist_extra(dc)))), Bool.and(E.live(lit, (257 + lc : U32)), E.live(dst, dc)))), w3,
          Arr.BP.and.mk(U32.is_lt(lx, U32.shln(1, U32.to_nat(D.len_extra(lc)))), Bool.and(U32.is_lt(dx, U32.shln(1, U32.to_nat(D.dist_extra(dc)))), Bool.and(E.live(lit, (257 + lc : U32)), E.live(dst, dc))), x1,
            Arr.BP.and.mk(U32.is_lt(dx, U32.shln(1, U32.to_nat(D.dist_extra(dc)))), Bool.and(E.live(lit, (257 + lc : U32)), E.live(dst, dc)), x2,
              Arr.BP.and.mk(E.live(lit, (257 + lc : U32)), E.live(dst, dc), l1, l2)))))

def TKOKS(+G: Arr.D.BT, +Gd: Arr.D.BT, +ts: List<&2, St.Tk>, +hw: {tkws(ts) == True{} : Bool}, +hc: {tkcs(G, Gd, ts) == True{} : Bool}) -> {E.tkoks(HF.mt(HF.VALS(G, 286, 15)), HF.mt(HF.VALS(Gd, 30, 15)), ts) == True{} : Bool}:
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +r}:
      Arr.BP.and.mk(E.tkok(HF.mt(HF.VALS(G, 286, 15)), HF.mt(HF.VALS(Gd, 30, 15)), t), E.tkoks(HF.mt(HF.VALS(G, 286, 15)), HF.mt(HF.VALS(Gd, 30, 15)), r), TKOK(G, Gd, t, Arr.BP.and.l(tkw(t), tkws(r), hw), Arr.BP.and.l(tkc(G, Gd, t), tkcs(G, Gd, r), hc)), TKOKS(G, Gd, r, Arr.BP.and.r(tkw(t), tkws(r), hw), Arr.BP.and.r(tkc(G, Gd, t), tkcs(G, Gd, r), hc)))

def a.hl1(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {Nat.is_lt(U32.to_nat(ED.HLv(FL)), 257n) == False{} : Bool}:
  ED.HL.lo(FL)

def a.hl2(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {Nat.is_lt(U32.to_nat(ED.HLv(FL)), 289n) == True{} : Bool}:
  ED.lt.ll(U32.to_nat(ED.HLv(FL)), U32.to_nat(286), 289n, ED.HL.hi(FL), {==})

def a.hd1(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {Nat.is_lt(U32.to_nat(ED.HDv(FD)), 1n) == False{} : Bool}:
  ED.HD.lo(FD)

def a.hd2(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {Nat.is_lt(U32.to_nat(ED.HDv(FD)), 33n) == True{} : Bool}:
  ED.lt.ll(U32.to_nat(ED.HDv(FD)), U32.to_nat(30), 33n, ED.HD.hi(FD), {==})

def a.hc1(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {Nat.is_lt(U32.to_nat(HCF(FL, FD)), 4n) == False{} : Bool}:
  +R = HC.lmu(HC.pseg(19n, 9n, LCF(FL, FD), 0), 0, 0)
  ED.pick.lo(U32.is_lt(R, 4), 4, R, {==})

def a.hc2(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {Nat.is_lt(U32.to_nat(HCF(FL, FD)), 20n) == True{} : Bool}:
  Arr.BP.and.l(Nat.is_lt(U32.to_nat(HCF(FL, FD)), 1n+19n), H.allz(HC.dropn(U32.to_nat(HCF(FL, FD)), HC.pseg(19n, 9n, LCF(FL, FD), 0))), HC.HCLZ(9n, LCF(FL, FD), Arr.AR.P2(9n), Sk.p2.up(9n, 32n, {==}), {==}))

def a.htc(+FL: Arr.D.BT, +FD: Arr.D.BT, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +cd: Nat, +hd16: {Nat.is_lt(16n, cd) == True{} : Bool}) -> {E.tbok(LCF(FL, FD), HF.mt(HF.VALS(FC.TLT(FC.FT(CTK(FL, FD)), FEW(CTK(FL, FD))), 19, 7)), P, cd) == True{} : Bool}:
  +hcd = ED.lt.ll(9n, 16n, cd, {==}, hd16)
  ED.TB.cl(FC.TLT(FC.FT(CTK(FL, FD)), FEW(CTK(FL, FD))), P, hP, cd, hcd)

def a.hl19(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {S.lenl(HF.mt(HF.VALS(FC.TLT(FC.FT(CTK(FL, FD)), FEW(CTK(FL, FD))), 19, 7))) == 19n : Nat}:
  HF.HL.len(FC.TLT(FC.FT(CTK(FL, FD)), FEW(CTK(FL, FD))), 19, 7)

def a.h7(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {E.le7(HF.mt(HF.VALS(FC.TLT(FC.FT(CTK(FL, FD)), FEW(CTK(FL, FD))), 19, 7))) == True{} : Bool}:
  ED.HL.le7(FC.TLT(FC.FT(CTK(FL, FD)), FEW(CTK(FL, FD))))

def a.hr(+FL: Arr.D.BT, +FD: Arr.D.BT, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hnT: {Nat.is_lt(FC.lent(CTK(FL, FD)), Arr.AR.P2(9n)) == True{} : Bool}) -> {E.rtoks(HF.mt(HF.VALS(FC.TLT(FC.FT(CTK(FL, FD)), FEW(CTK(FL, FD))), 19, 7)), D.trev(CTK(FL, FD), [])) == True{} : Bool}:
  ED.RT.ok(CTK(FL, FD), CTK.wf(FL, FD, P, hP), Arr.AR.P2(9n), Sk.p2.up(9n, 32n, {==}), hnT, FEW(CTK(FL, FD)))

def a.htl(+FL: Arr.D.BT, +FD: Arr.D.BT, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +cd: Nat, +hd16: {Nat.is_lt(16n, cd) == True{} : Bool}) -> {E.tbok(ED.LLt(FL), HF.mt(HF.VALS(ED.GL(FL), 286, 15)), P, cd) == True{} : Bool}:
  +hcd = ED.lt.ll(9n, 16n, cd, {==}, hd16)
  ED.TB.lit(ED.GL(FL), P, hP, cd, hcd)

def a.hl286(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {S.lenl(HF.mt(HF.VALS(ED.GL(FL), 286, 15))) == 286n : Nat}:
  HF.HL.len(ED.GL(FL), 286, 15)

def a.heob(+FL: Arr.D.BT, +FD: Arr.D.BT, +h256: {U32.is_ne(HF.gT(ED.GL(FL), 256), 0) == True{} : Bool}) -> {E.live(HF.mt(HF.VALS(ED.GL(FL), 286, 15)), 256) == True{} : Bool}:
  ED.HL.live(ED.GL(FL), 286, 15, {==}, 256, {==}, h256)

def a.htd(+FL: Arr.D.BT, +FD: Arr.D.BT, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +cd: Nat, +hd16: {Nat.is_lt(16n, cd) == True{} : Bool}) -> {E.tbok(ED.DLt(FD), HF.mt(HF.VALS(ED.GD(FD), 30, 15)), P, cd) == True{} : Bool}:
  +hcd = ED.lt.ll(9n, 16n, cd, {==}, hd16)
  ED.TB.dst(ED.GD(FD), P, hP, cd, hcd)

def a.hl30(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {S.lenl(HF.mt(HF.VALS(ED.GD(FD), 30, 15))) == 30n : Nat}:
  HF.HL.len(ED.GD(FD), 30, 15)

def a.hts(+FL: Arr.D.BT, +FD: Arr.D.BT, +ts: List<&2, St.Tk>, +hws: {tkws(ts) == True{} : Bool}, +hcs: {tkcs(ED.GL(FL), ED.GD(FD), ts) == True{} : Bool}) -> {E.tkoks(HF.mt(HF.VALS(ED.GL(FL), 286, 15)), HF.mt(HF.VALS(ED.GD(FD), 30, 15)), ts) == True{} : Bool}:
  TKOKS(ED.GL(FL), ED.GD(FD), ts, hws, hcs)
