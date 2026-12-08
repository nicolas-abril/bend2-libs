# Encoder dispatch, part 2: df_start .. df_1 (PROOF-PLAN.md, "Encoder
# dispatch"). Part 1 (encdisp.bend, as ED) has the table bridges.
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
import ../deflate.bend as D

def W1(+FL: Arr.D.BT) -> List<&2, U32>:
  H.spf(U32.to_nat(ED.HLv(FL)), 9n, ED.LLt(FL), [], 0n)

# ALLt, CTK, LCF, HCF are guarded like encdisp's tables (see ED.gd): a
# conversion never evaluates them on the counts; each unfolds once, by .eq
def AT.k(u: Unit, +HL: U32, +LT: Arr.D.BT, +HD: U32, +DT: Arr.D.BT) -> Arr.D.BT:
  match u:
    case Unit{}:
      H.Tr(9n, H.spf(U32.to_nat(HD), 9n, DT, H.spf(U32.to_nat(HL), 9n, LT, [], 0n), 0n))

def AT.g(u: Unit, +HL: U32, +LT: Arr.D.BT, +HD: U32, +DT: Arr.D.BT) -> {H.Tr(9n, H.spf(U32.to_nat(HD), 9n, DT, H.spf(U32.to_nat(HL), 9n, LT, [], 0n), 0n)) == AT.k(u, HL, LT, HD, DT) : Arr.D.BT}:
  match u:
    case Unit{}:
      {==}

def ALLt(+FL: Arr.D.BT, +FD: Arr.D.BT) -> Arr.D.BT:
  AT.k(ED.gd(FL), ED.HLv(FL), ED.LLt(FL), ED.HDv(FD), ED.DLt(FD))

def ALLt.g(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {H.Tr(9n, H.spf(U32.to_nat(ED.HDv(FD)), 9n, ED.DLt(FD), H.spf(U32.to_nat(ED.HLv(FL)), 9n, ED.LLt(FL), [], 0n), 0n)) == AT.k(ED.gd(FL), ED.HLv(FL), ED.LLt(FL), ED.HDv(FD), ED.DLt(FD)) : Arr.D.BT}:
  AT.g(ED.gd(FL), ED.HLv(FL), ED.LLt(FL), ED.HDv(FD), ED.DLt(FD))

def ALLt.kx(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {AT.k(ED.gd(FL), ED.HLv(FL), ED.LLt(FL), ED.HDv(FD), ED.DLt(FD)) == ALLt(FL, FD) : Arr.D.BT}:
  {==}

def ALLt.eq(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {H.Tr(9n, H.spf(U32.to_nat(ED.HDv(FD)), 9n, ED.DLt(FD), H.spf(U32.to_nat(ED.HLv(FL)), 9n, ED.LLt(FL), [], 0n), 0n)) == ALLt(FL, FD) : Arr.D.BT}:
  Equal.trans(Arr.D.BT, H.Tr(9n, H.spf(U32.to_nat(ED.HDv(FD)), 9n, ED.DLt(FD), H.spf(U32.to_nat(ED.HLv(FL)), 9n, ED.LLt(FL), [], 0n), 0n)), AT.k(ED.gd(FL), ED.HLv(FL), ED.LLt(FL), ED.HDv(FD), ED.DLt(FD)), ALLt(FL, FD), ALLt.g(FL, FD), ALLt.kx(FL, FD))

# re_loop on df_4's lengths: its tokens (newest first) and counts
def REX(+FL: Arr.D.BT, +FD: Arr.D.BT) -> D.Re:
  D.re_loop(U32.to_nat(ED.TOT(FL, FD)), D.Re{Arr.AR.toArr(ALLt(FL, FD)), [], Array.new(U32, 5n, 0), 0, True{}}, ED.TOT(FL, FD))

def CT.k(u: Unit, +N: U32, +A: Arr.D.BT) -> List<&2, D.Tok>:
  match u:
    case Unit{}:
      H.retoks(D.re_loop(U32.to_nat(N), D.Re{Arr.AR.toArr(A), [], Array.new(U32, 5n, 0), 0, True{}}, N))

def CT.g(u: Unit, +N: U32, +A: Arr.D.BT) -> {H.retoks(D.re_loop(U32.to_nat(N), D.Re{Arr.AR.toArr(A), [], Array.new(U32, 5n, 0), 0, True{}}, N)) == CT.k(u, N, A) : List<&2, D.Tok>}:
  match u:
    case Unit{}:
      {==}

def CTK(+FL: Arr.D.BT, +FD: Arr.D.BT) -> List<&2, D.Tok>:
  CT.k(ED.gd(FL), ED.TOT(FL, FD), ALLt(FL, FD))

def CTK.g(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {H.retoks(D.re_loop(U32.to_nat(ED.TOT(FL, FD)), D.Re{Arr.AR.toArr(ALLt(FL, FD)), [], Array.new(U32, 5n, 0), 0, True{}}, ED.TOT(FL, FD))) == CT.k(ED.gd(FL), ED.TOT(FL, FD), ALLt(FL, FD)) : List<&2, D.Tok>}:
  CT.g(ED.gd(FL), ED.TOT(FL, FD), ALLt(FL, FD))

def CTK.kx(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {CT.k(ED.gd(FL), ED.TOT(FL, FD), ALLt(FL, FD)) == CTK(FL, FD) : List<&2, D.Tok>}:
  {==}

def CTK.eq(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {H.retoks(D.re_loop(U32.to_nat(ED.TOT(FL, FD)), D.Re{Arr.AR.toArr(ALLt(FL, FD)), [], Array.new(U32, 5n, 0), 0, True{}}, ED.TOT(FL, FD))) == CTK(FL, FD) : List<&2, D.Tok>}:
  Equal.trans(List<&2, D.Tok>, H.retoks(D.re_loop(U32.to_nat(ED.TOT(FL, FD)), D.Re{Arr.AR.toArr(ALLt(FL, FD)), [], Array.new(U32, 5n, 0), 0, True{}}, ED.TOT(FL, FD))), CT.k(ED.gd(FL), ED.TOT(FL, FD), ALLt(FL, FD)), CTK(FL, FD), CTK.g(FL, FD), CTK.kx(FL, FD))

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

# Each def below that must be unfolded at the counts FL, FD is unfolded once,
# in its own lemma (allt.u, ctk.u, lcf.u, hcf.u: tens of seconds each, as
# the checker evaluates the tables); every other step matches rigidly.
def allt.u(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {H.Tr(9n, H.spf(U32.to_nat(ED.HDv(FD)), 9n, ED.DLt(FD), H.spf(U32.to_nat(ED.HLv(FL)), 9n, ED.LLt(FL), [], 0n), 0n)) == ALLt(FL, FD) : Arr.D.BT}:
  ALLt.eq(FL, FD)

def ALLt.allt(+FL: Arr.D.BT, +FD: Arr.D.BT, +P: Nat, +hP: {S.p2(15n) == P : Nat}) -> {H.allt(ALLt(FL, FD)) == True{} : Bool}:
  +l1 = HF.mt(HF.VALS(ED.GL(FL), 286, 15))
  +l2 = HF.mt(HF.VALS(ED.GD(FD), 30, 15))
  +m1 = Equal.trans(Bool, K.mirr(9n, ED.LLt(FL), l1, 0n), K.mirr(9n, HF.OUT(ED.GL(FL), 286, 15), l1, 0n), True{}, Equal.cong(Arr.D.BT, Bool, z => K.mirr(9n, z, l1, 0n), ED.LLt(FL), HF.OUT(ED.GL(FL), 286, 15), Equal.sym(Arr.D.BT, HF.OUT(ED.GL(FL), 286, 15), ED.LLt(FL), ED.LLt.eq(FL))), ED.HL.mirr(ED.GL(FL), 286, 15, {==}))
  +m2 = Equal.trans(Bool, K.mirr(9n, ED.DLt(FD), l2, 0n), K.mirr(9n, HF.OUT(ED.GD(FD), 30, 15), l2, 0n), True{}, Equal.cong(Arr.D.BT, Bool, z => K.mirr(9n, z, l2, 0n), ED.DLt(FD), HF.OUT(ED.GD(FD), 30, 15), Equal.sym(Arr.D.BT, HF.OUT(ED.GD(FD), 30, 15), ED.DLt(FD), ED.DLt.eq(FD))), ED.HL.mirr(ED.GD(FD), 30, 15, {==}))
  +w1 = spf.allm(U32.to_nat(ED.HLv(FL)), ED.LLt(FL), l1, 0n, [], m1, le15.of(l1, P, HF.HL.valid(ED.GL(FL), 286, 15, P, hP, {==}, {==}, 9n, {==}, {==})), hl.len(FL), {==})
  +w2 = spf.allm(U32.to_nat(ED.HDv(FD)), ED.DLt(FD), l2, 0n, H.spf(U32.to_nat(ED.HLv(FL)), 9n, ED.LLt(FL), [], 0n), m2, le15.of(l2, P, HF.HL.valid(ED.GD(FD), 30, 15, P, hP, {==}, {==}, 5n, {==}, {==})), hd.len(FD), w1)
  Equal.trans(Bool, H.allt(ALLt(FL, FD)), H.allt(H.Tr(9n, H.spf(U32.to_nat(ED.HDv(FD)), 9n, ED.DLt(FD), H.spf(U32.to_nat(ED.HLv(FL)), 9n, ED.LLt(FL), [], 0n), 0n))), True{}, Equal.cong(Arr.D.BT, Bool, z => H.allt(z), ALLt(FL, FD), H.Tr(9n, H.spf(U32.to_nat(ED.HDv(FD)), 9n, ED.DLt(FD), H.spf(U32.to_nat(ED.HLv(FL)), 9n, ED.LLt(FL), [], 0n), 0n)), Equal.sym(Arr.D.BT, H.Tr(9n, H.spf(U32.to_nat(ED.HDv(FD)), 9n, ED.DLt(FD), H.spf(U32.to_nat(ED.HLv(FL)), 9n, ED.LLt(FL), [], 0n), 0n)), ALLt(FL, FD), allt.u(FL, FD))), H.Tr.allt(9n, H.spf(U32.to_nat(ED.HDv(FD)), 9n, ED.DLt(FD), H.spf(U32.to_nat(ED.HLv(FL)), 9n, ED.LLt(FL), [], 0n), 0n), w2))

def ALLt.perf(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {Arr.AR.perf(9n, ALLt(FL, FD)) == True{} : Bool}:
  Equal.trans(Bool, Arr.AR.perf(9n, ALLt(FL, FD)), Arr.AR.perf(9n, H.Tr(9n, H.spf(U32.to_nat(ED.HDv(FD)), 9n, ED.DLt(FD), H.spf(U32.to_nat(ED.HLv(FL)), 9n, ED.LLt(FL), [], 0n), 0n))), True{}, Equal.cong(Arr.D.BT, Bool, z => Arr.AR.perf(9n, z), ALLt(FL, FD), H.Tr(9n, H.spf(U32.to_nat(ED.HDv(FD)), 9n, ED.DLt(FD), H.spf(U32.to_nat(ED.HLv(FL)), 9n, ED.LLt(FL), [], 0n), 0n)), Equal.sym(Arr.D.BT, H.Tr(9n, H.spf(U32.to_nat(ED.HDv(FD)), 9n, ED.DLt(FD), H.spf(U32.to_nat(ED.HLv(FL)), 9n, ED.LLt(FL), [], 0n), 0n)), ALLt(FL, FD), allt.u(FL, FD))), H.Tr.perf(9n, H.spf(U32.to_nat(ED.HDv(FD)), 9n, ED.DLt(FD), H.spf(U32.to_nat(ED.HLv(FL)), 9n, ED.LLt(FL), [], 0n), 0n)))

# CTK unfolded once: the tokens of re_loop on ALLt
def ctk.u(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {H.retoks(D.re_loop(U32.to_nat(ED.TOT(FL, FD)), D.Re{Arr.AR.toArr(ALLt(FL, FD)), [], Array.new(U32, 5n, 0), 0, True{}}, ED.TOT(FL, FD))) == CTK(FL, FD) : List<&2, D.Tok>}:
  CTK.eq(FL, FD)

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

# re_loop's counts are its tokens' frequencies, generically: Y is the
# re_loop REG speaks of, X the same with re0's first state, C its tokens
def rexc.g(-X: D.Re, -Y: D.Re, +e: {X == Y : D.Re}, +C: List<&2, D.Tok>, +ec: {H.retoks(X) == C : List<&2, D.Tok>}, q: FC.Q(Y)) -> {FC.refc(X) == Arr.AR.toArr(FC.FT(C)) : Array<U32>}:
  Equal.trans(Array<U32>, FC.refc(X), FC.refc(Y), Arr.AR.toArr(FC.FT(C)), Equal.cong(D.Re, Array<U32>, z => FC.refc(z), X, Y, e),
    Equal.trans(Array<U32>, FC.refc(Y), Arr.AR.toArr(FC.FT(H.retoks(Y))), Arr.AR.toArr(FC.FT(C)), q,
      Equal.cong(List<&2, D.Tok>, Array<U32>, z => Arr.AR.toArr(FC.FT(z)), H.retoks(Y), C, Equal.trans(List<&2, D.Tok>, H.retoks(Y), H.retoks(X), C, Equal.cong(D.Re, List<&2, D.Tok>, z => H.retoks(z), Y, X, Equal.sym(D.Re, X, Y, e)), ec))))

def REXC(+FL: Arr.D.BT, +FD: Arr.D.BT, +P: Nat, +hP: {S.p2(15n) == P : Nat}) -> {FC.refc(D.re_loop(U32.to_nat(ED.TOT(FL, FD)), D.Re{Arr.AR.toArr(ALLt(FL, FD)), [], Array.new(U32, 5n, 0), 0, True{}}, ED.TOT(FL, FD))) == Arr.AR.toArr(FC.FT(CTK(FL, FD))) : Array<U32>}:
  +e0 = re0(ALLt(FL, FD), ED.TOT(FL, FD), ED.TOT.pos(FL, FD))
  +e = Equal.cong(D.Re, D.Re, z => D.re_loop(U32.to_nat(ED.TOT(FL, FD)), z, ED.TOT(FL, FD)), D.Re{Arr.AR.toArr(ALLt(FL, FD)), [], Array.new(U32, 5n, 0), 0, True{}}, D.re_of(Arr.AR.toArr(ALLt(FL, FD)), FC.rr([]), 0, ED.TOT(FL, FD)), e0)
  rexc.g(D.re_loop(U32.to_nat(ED.TOT(FL, FD)), D.Re{Arr.AR.toArr(ALLt(FL, FD)), [], Array.new(U32, 5n, 0), 0, True{}}, ED.TOT(FL, FD)), D.re_loop(U32.to_nat(ED.TOT(FL, FD)), D.re_of(Arr.AR.toArr(ALLt(FL, FD)), FC.rr([]), 0, ED.TOT(FL, FD)), ED.TOT(FL, FD)), e, CTK(FL, FD), ctk.u(FL, FD),
    FC.REG(U32.to_nat(ED.TOT(FL, FD)), 9n, {==}, ALLt(FL, FD), ALLt.perf(FL, FD), ALLt.allt(FL, FD, P, hP), True{}, [], 0, ED.TOT(FL, FD), tot.q9(FL, FD), ED.TOT.pos(FL, FD)))

# the run-length tokens in stream order are well formed
def CTK.wf(+FL: Arr.D.BT, +FD: Arr.D.BT, +P: Nat, +hP: {S.p2(15n) == P : Nat}) -> {H.allwf(D.trev(CTK(FL, FD), [])) == True{} : Bool}:
  Equal.trans(Bool, H.allwf(D.trev(CTK(FL, FD), [])), H.allwf(D.trev(H.retoks(D.re_loop(U32.to_nat(ED.TOT(FL, FD)), D.Re{Arr.AR.toArr(ALLt(FL, FD)), [], Array.new(U32, 5n, 0), 0, True{}}, ED.TOT(FL, FD))), [])), True{}, Equal.cong(List<&2, D.Tok>, Bool, z => H.allwf(D.trev(z, [])), CTK(FL, FD), H.retoks(D.re_loop(U32.to_nat(ED.TOT(FL, FD)), D.Re{Arr.AR.toArr(ALLt(FL, FD)), [], Array.new(U32, 5n, 0), 0, True{}}, ED.TOT(FL, FD))), Equal.sym(List<&2, D.Tok>, H.retoks(D.re_loop(U32.to_nat(ED.TOT(FL, FD)), D.Re{Arr.AR.toArr(ALLt(FL, FD)), [], Array.new(U32, 5n, 0), 0, True{}}, ED.TOT(FL, FD))), CTK(FL, FD), ctk.u(FL, FD))),
    H.WENC(9n, {==}, ALLt(FL, FD), ALLt.perf(FL, FD), Array.new(U32, 5n, 0), ED.TOT(FL, FD), tot.p9(FL, FD), ED.TOT.pos(FL, FD), ALLt.allt(FL, FD, P, hP)))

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

def LCv.k(u: Unit, +T: List<&2, D.Tok>) -> Arr.D.BT:
  match u:
    case Unit{}:
      LC(T)

def LCv.g(u: Unit, +T: List<&2, D.Tok>) -> {LC(T) == LCv.k(u, T) : Arr.D.BT}:
  match u:
    case Unit{}:
      {==}

def LCF(+FL: Arr.D.BT, +FD: Arr.D.BT) -> Arr.D.BT:
  LCv.k(ED.gd(FL), CTK(FL, FD))

def LCF.g(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {LC(CTK(FL, FD)) == LCv.k(ED.gd(FL), CTK(FL, FD)) : Arr.D.BT}:
  LCv.g(ED.gd(FL), CTK(FL, FD))

def LCF.kx(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {LCv.k(ED.gd(FL), CTK(FL, FD)) == LCF(FL, FD) : Arr.D.BT}:
  {==}

def LCF.eq(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {LC(CTK(FL, FD)) == LCF(FL, FD) : Arr.D.BT}:
  Equal.trans(Arr.D.BT, LC(CTK(FL, FD)), LCv.k(ED.gd(FL), CTK(FL, FD)), LCF(FL, FD), LCF.g(FL, FD), LCF.kx(FL, FD))

def HCv.k(u: Unit, +t: Arr.D.BT) -> U32:
  match u:
    case Unit{}:
      HC.hcl(9n, t)

def HCv.g(u: Unit, +t: Arr.D.BT) -> {HC.hcl(9n, t) == HCv.k(u, t) : U32}:
  match u:
    case Unit{}:
      {==}

def HCF(+FL: Arr.D.BT, +FD: Arr.D.BT) -> U32:
  HCv.k(ED.gd(FL), LCF(FL, FD))

def HCF.g(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {HC.hcl(9n, LCF(FL, FD)) == HCv.k(ED.gd(FL), LCF(FL, FD)) : U32}:
  HCv.g(ED.gd(FL), LCF(FL, FD))

def HCF.kx(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {HCv.k(ED.gd(FL), LCF(FL, FD)) == HCF(FL, FD) : U32}:
  {==}

def HCF.eq(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {HC.hcl(9n, LCF(FL, FD)) == HCF(FL, FD) : U32}:
  Equal.trans(U32, HC.hcl(9n, LCF(FL, FD)), HCv.k(ED.gd(FL), LCF(FL, FD)), HCF(FL, FD), HCF.g(FL, FD), HCF.kx(FL, FD))

def lcf.u(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {LC(CTK(FL, FD)) == LCF(FL, FD) : Arr.D.BT}:
  LCF.eq(FL, FD)

def hcf.u(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {HC.hcl(9n, LCF(FL, FD)) == HCF(FL, FD) : U32}:
  HCF.eq(FL, FD)

# LC unfolded on a variable token list (cheap)
def lc.g(+T: List<&2, D.Tok>) -> {HF.OUT(FC.TLT(FC.FT(T), FEW(T)), 19, 7) == LC(T) : Arr.D.BT}:
  {==}

# df_start .. df_pick with every table, length and state a variable: each
# step unfolds a dispatch def on variables (cheap), the facts come in as
# equations
def DFS.g(-tk: Array<U32>, +nt: U32, -fl: Array<U32>, -fd: Array<U32>, -ll: Array<U32>, -dl: Array<U32>, +hl: U32, +hd: U32, -W: Array<U32>, -A: Array<U32>, X: D.Re, +C: List<&2, D.Tok>, -cl: Array<U32>, +hc: U32, -bw: D.Bw, -w: Array<U32>, +start: U32, +cov: U32, +final: Bool, +s: Bool,
  +e1: {D.used(D.huff_lens(D.two_live(D.bump(fl, 256), 286), 286, 15), 286, 257) == (ll, hl) : Array<U32> & U32},
  +e2: {D.used(D.huff_lens(D.two_live(fd, 30), 30, 15), 30, 1) == (dl, hd) : Array<U32> & U32},
  +e3: {D.ap_loop(U32.to_nat(hl), D.Sp{ll, Array.new(U32, 9n, 0)}, 0, 0) == D.Sp{ll, W} : D.Sp},
  +e4: {D.ap_loop(U32.to_nat(hd), D.Sp{dl, W}, 0, hl) == D.Sp{dl, A} : D.Sp},
  +e5: {D.re_loop(U32.to_nat((hl + hd : U32)), D.Re{A, [], Array.new(U32, 5n, 0), 0, True{}}, (hl + hd : U32)) == X : D.Re},
  +e6: {H.retoks(X) == C : List<&2, D.Tok>},
  +e7: {D.used_ord(D.huff_lens(D.two_live(FC.refc(X), 19), 19, 7), 4) == (cl, hc) : Array<U32> & U32},
  +e8: {D.df_6(tk, nt, ll, dl, C, (cl, hc), hl, hd, bw, w, start, cov, final) == D.df_pick(tk, nt, ll, dl, C, cl, hl, hd, hc, bw, w, start, cov, final, s) : Array<U32> & D.Bw}) -> {D.df_start(tk, nt, fl, fd, bw, w, start, cov, final, False{}) == D.df_pick(tk, nt, ll, dl, C, cl, hl, hd, hc, bw, w, start, cov, final, s) : Array<U32> & D.Bw}:
  Equal.trans(Array<U32> & D.Bw, D.df_start(tk, nt, fl, fd, bw, w, start, cov, final, False{}), D.df_2(tk, nt, D.used(D.huff_lens(D.two_live(D.bump(fl, 256), 286), 286, 15), 286, 257), D.used(D.huff_lens(D.two_live(fd, 30), 30, 15), 30, 1), bw, w, start, cov, final), D.df_pick(tk, nt, ll, dl, C, cl, hl, hd, hc, bw, w, start, cov, final, s),
    {==},
    Equal.trans(Array<U32> & D.Bw, D.df_2(tk, nt, D.used(D.huff_lens(D.two_live(D.bump(fl, 256), 286), 286, 15), 286, 257), D.used(D.huff_lens(D.two_live(fd, 30), 30, 15), 30, 1), bw, w, start, cov, final), D.df_2(tk, nt, (ll, hl), D.used(D.huff_lens(D.two_live(fd, 30), 30, 15), 30, 1), bw, w, start, cov, final), D.df_pick(tk, nt, ll, dl, C, cl, hl, hd, hc, bw, w, start, cov, final, s),
    Equal.cong(Array<U32> & U32, Array<U32> & D.Bw, r => D.df_2(tk, nt, r, D.used(D.huff_lens(D.two_live(fd, 30), 30, 15), 30, 1), bw, w, start, cov, final), D.used(D.huff_lens(D.two_live(D.bump(fl, 256), 286), 286, 15), 286, 257), (ll, hl), e1),
    Equal.trans(Array<U32> & D.Bw, D.df_2(tk, nt, (ll, hl), D.used(D.huff_lens(D.two_live(fd, 30), 30, 15), 30, 1), bw, w, start, cov, final), D.df_2(tk, nt, (ll, hl), (dl, hd), bw, w, start, cov, final), D.df_pick(tk, nt, ll, dl, C, cl, hl, hd, hc, bw, w, start, cov, final, s),
    Equal.cong(Array<U32> & U32, Array<U32> & D.Bw, r => D.df_2(tk, nt, (ll, hl), r, bw, w, start, cov, final), D.used(D.huff_lens(D.two_live(fd, 30), 30, 15), 30, 1), (dl, hd), e2),
    Equal.trans(Array<U32> & D.Bw, D.df_2(tk, nt, (ll, hl), (dl, hd), bw, w, start, cov, final), D.df_3(tk, nt, D.ap_loop(U32.to_nat(hl), D.Sp{ll, Array.new(U32, 9n, 0)}, 0, 0), dl, hl, hd, bw, w, start, cov, final), D.df_pick(tk, nt, ll, dl, C, cl, hl, hd, hc, bw, w, start, cov, final, s),
    {==},
    Equal.trans(Array<U32> & D.Bw, D.df_3(tk, nt, D.ap_loop(U32.to_nat(hl), D.Sp{ll, Array.new(U32, 9n, 0)}, 0, 0), dl, hl, hd, bw, w, start, cov, final), D.df_3(tk, nt, D.Sp{ll, W}, dl, hl, hd, bw, w, start, cov, final), D.df_pick(tk, nt, ll, dl, C, cl, hl, hd, hc, bw, w, start, cov, final, s),
    Equal.cong(D.Sp, Array<U32> & D.Bw, q => D.df_3(tk, nt, q, dl, hl, hd, bw, w, start, cov, final), D.ap_loop(U32.to_nat(hl), D.Sp{ll, Array.new(U32, 9n, 0)}, 0, 0), D.Sp{ll, W}, e3),
    Equal.trans(Array<U32> & D.Bw, D.df_3(tk, nt, D.Sp{ll, W}, dl, hl, hd, bw, w, start, cov, final), D.df_4(tk, nt, ll, D.ap_loop(U32.to_nat(hd), D.Sp{dl, W}, 0, hl), hl, hd, bw, w, start, cov, final), D.df_pick(tk, nt, ll, dl, C, cl, hl, hd, hc, bw, w, start, cov, final, s),
    {==},
    Equal.trans(Array<U32> & D.Bw, D.df_4(tk, nt, ll, D.ap_loop(U32.to_nat(hd), D.Sp{dl, W}, 0, hl), hl, hd, bw, w, start, cov, final), D.df_4(tk, nt, ll, D.Sp{dl, A}, hl, hd, bw, w, start, cov, final), D.df_pick(tk, nt, ll, dl, C, cl, hl, hd, hc, bw, w, start, cov, final, s),
    Equal.cong(D.Sp, Array<U32> & D.Bw, q => D.df_4(tk, nt, ll, q, hl, hd, bw, w, start, cov, final), D.ap_loop(U32.to_nat(hd), D.Sp{dl, W}, 0, hl), D.Sp{dl, A}, e4),
    Equal.trans(Array<U32> & D.Bw, D.df_4(tk, nt, ll, D.Sp{dl, A}, hl, hd, bw, w, start, cov, final), D.df_5(tk, nt, ll, dl, D.re_loop(U32.to_nat((hl + hd : U32)), D.Re{A, [], Array.new(U32, 5n, 0), 0, True{}}, (hl + hd : U32)), hl, hd, bw, w, start, cov, final), D.df_pick(tk, nt, ll, dl, C, cl, hl, hd, hc, bw, w, start, cov, final, s),
    {==},
    Equal.trans(Array<U32> & D.Bw, D.df_5(tk, nt, ll, dl, D.re_loop(U32.to_nat((hl + hd : U32)), D.Re{A, [], Array.new(U32, 5n, 0), 0, True{}}, (hl + hd : U32)), hl, hd, bw, w, start, cov, final), D.df_5(tk, nt, ll, dl, X, hl, hd, bw, w, start, cov, final), D.df_pick(tk, nt, ll, dl, C, cl, hl, hd, hc, bw, w, start, cov, final, s),
    Equal.cong(D.Re, Array<U32> & D.Bw, q => D.df_5(tk, nt, ll, dl, q, hl, hd, bw, w, start, cov, final), D.re_loop(U32.to_nat((hl + hd : U32)), D.Re{A, [], Array.new(U32, 5n, 0), 0, True{}}, (hl + hd : U32)), X, e5),
    Equal.trans(Array<U32> & D.Bw, D.df_5(tk, nt, ll, dl, X, hl, hd, bw, w, start, cov, final), D.df_6(tk, nt, ll, dl, H.retoks(X), D.used_ord(D.huff_lens(D.two_live(FC.refc(X), 19), 19, 7), 4), hl, hd, bw, w, start, cov, final), D.df_pick(tk, nt, ll, dl, C, cl, hl, hd, hc, bw, w, start, cov, final, s),
    DF5(tk, nt, ll, dl, X, hl, hd, bw, w, start, cov, final),
    Equal.trans(Array<U32> & D.Bw, D.df_6(tk, nt, ll, dl, H.retoks(X), D.used_ord(D.huff_lens(D.two_live(FC.refc(X), 19), 19, 7), 4), hl, hd, bw, w, start, cov, final), D.df_6(tk, nt, ll, dl, C, D.used_ord(D.huff_lens(D.two_live(FC.refc(X), 19), 19, 7), 4), hl, hd, bw, w, start, cov, final), D.df_pick(tk, nt, ll, dl, C, cl, hl, hd, hc, bw, w, start, cov, final, s),
    Equal.cong(List<&2, D.Tok>, Array<U32> & D.Bw, q => D.df_6(tk, nt, ll, dl, q, D.used_ord(D.huff_lens(D.two_live(FC.refc(X), 19), 19, 7), 4), hl, hd, bw, w, start, cov, final), H.retoks(X), C, e6),
    Equal.trans(Array<U32> & D.Bw, D.df_6(tk, nt, ll, dl, C, D.used_ord(D.huff_lens(D.two_live(FC.refc(X), 19), 19, 7), 4), hl, hd, bw, w, start, cov, final), D.df_6(tk, nt, ll, dl, C, (cl, hc), hl, hd, bw, w, start, cov, final), D.df_pick(tk, nt, ll, dl, C, cl, hl, hd, hc, bw, w, start, cov, final, s),
    Equal.cong(Array<U32> & U32, Array<U32> & D.Bw, r => D.df_6(tk, nt, ll, dl, C, r, hl, hd, bw, w, start, cov, final), D.used_ord(D.huff_lens(D.two_live(FC.refc(X), 19), 19, 7), 4), (cl, hc), e7),
    e8))))))))))))

# the re_loop df_4 starts, at the counts: TOT and ALLt folded
def e5.g(+a: U32, +b: U32, +eab: {a == b : U32}, +T1: Arr.D.BT, +T2: Arr.D.BT, +eT: {T1 == T2 : Arr.D.BT}) -> {D.re_loop(U32.to_nat(a), D.Re{Arr.AR.toArr(T1), [], Array.new(U32, 5n, 0), 0, True{}}, a) == D.re_loop(U32.to_nat(b), D.Re{Arr.AR.toArr(T2), [], Array.new(U32, 5n, 0), 0, True{}}, b) : D.Re}:
  Equal.trans(D.Re, D.re_loop(U32.to_nat(a), D.Re{Arr.AR.toArr(T1), [], Array.new(U32, 5n, 0), 0, True{}}, a), D.re_loop(U32.to_nat(b), D.Re{Arr.AR.toArr(T1), [], Array.new(U32, 5n, 0), 0, True{}}, b), D.re_loop(U32.to_nat(b), D.Re{Arr.AR.toArr(T2), [], Array.new(U32, 5n, 0), 0, True{}}, b),
    Equal.cong(U32, D.Re, z => D.re_loop(U32.to_nat(z), D.Re{Arr.AR.toArr(T1), [], Array.new(U32, 5n, 0), 0, True{}}, z), a, b, eab),
    Equal.cong(Arr.D.BT, D.Re, z => D.re_loop(U32.to_nat(b), D.Re{Arr.AR.toArr(z), [], Array.new(U32, 5n, 0), 0, True{}}, b), T1, T2, eT))

# the code-length code's table and HCLEN, generically
def e7.g(-X: D.Re, +C: List<&2, D.Tok>, +L: Arr.D.BT, +Hc: U32, +er: {FC.refc(X) == Arr.AR.toArr(FC.FT(C)) : Array<U32>}, +el: {LC(C) == L : Arr.D.BT}, +eh: {HC.hcl(9n, L) == Hc : U32}) -> {D.used_ord(D.huff_lens(D.two_live(FC.refc(X), 19), 19, 7), 4) == (Arr.AR.toArr(L), Hc) : Array<U32> & U32}:
  Equal.trans(Array<U32> & U32, D.used_ord(D.huff_lens(D.two_live(FC.refc(X), 19), 19, 7), 4), D.used_ord(D.huff_lens(D.two_live(Arr.AR.toArr(FC.FT(C)), 19), 19, 7), 4), (Arr.AR.toArr(L), Hc),
    Equal.cong(Array<U32>, Array<U32> & U32, a => D.used_ord(D.huff_lens(D.two_live(a, 19), 19, 7), 4), FC.refc(X), Arr.AR.toArr(FC.FT(C)), er),
    Equal.trans(Array<U32> & U32, D.used_ord(D.huff_lens(D.two_live(Arr.AR.toArr(FC.FT(C)), 19), 19, 7), 4), (Arr.AR.toArr(LC(C)), HC.hcl(9n, LC(C))), (Arr.AR.toArr(L), Hc), CLT(C),
      Equal.trans(Array<U32> & U32, (Arr.AR.toArr(LC(C)), HC.hcl(9n, LC(C))), (Arr.AR.toArr(L), HC.hcl(9n, L)), (Arr.AR.toArr(L), Hc),
        Equal.cong(Arr.D.BT, Array<U32> & U32, z => (Arr.AR.toArr(z), HC.hcl(9n, z)), LC(C), L, el),
        Equal.cong(U32, Array<U32> & U32, z => (Arr.AR.toArr(L), z), HC.hcl(9n, L), Hc, eh))))

def az(+x: Nat) -> {Nat.add(x, Pk.lenn([])) == x : Nat}:
  Arr.C4.Nat.add_zero(x)

# df_start on counts FL, FD (not raw) is df_pick on the tables it builds
def DFS(+Tt: Arr.D.BT, +nt: U32, +FL: Arr.D.BT, +hFL: {Arr.AR.perf(9n, FL) == True{} : Bool}, +FD: Arr.D.BT, +hFD: {Arr.AR.perf(5n, FD) == True{} : Bool}, +P: Nat, +hP: {S.p2(15n) == P : Nat}, -bw: D.Bw, -w: Array<U32>, +start: U32, +cov: U32, +final: Bool) -> {D.df_start(Arr.AR.toArr(Tt), nt, Arr.AR.toArr(FL), Arr.AR.toArr(FD), bw, w, start, cov, final, False{}) == D.df_pick(Arr.AR.toArr(Tt), nt, Arr.AR.toArr(ED.LLt(FL)), Arr.AR.toArr(ED.DLt(FD)), CTK(FL, FD), Arr.AR.toArr(LCF(FL, FD)), ED.HLv(FL), ED.HDv(FD), HCF(FL, FD), bw, w, start, cov, final, ED.stc(Tt, nt, ED.LLt(FL), ED.DLt(FD), CTK(FL, FD), LCF(FL, FD), HCF(FL, FD), cov)) : Array<U32> & D.Bw}:
  +hl9 = ED.lt.ll(U32.to_nat(ED.HLv(FL)), U32.to_nat(286), 1n+Arr.AR.P2(9n), ED.HL.hi(FL), {==})
  +hd9 = ED.lt.ll(U32.to_nat(ED.HDv(FD)), U32.to_nat(30), 1n+Arr.AR.P2(9n), ED.HD.hi(FD), {==})
  +hk = Equal.sym(Nat, Pk.lenn(H.spf(U32.to_nat(ED.HLv(FL)), 9n, ED.LLt(FL), [], 0n)), U32.to_nat(ED.HLv(FL)), Equal.trans(Nat, Pk.lenn(H.spf(U32.to_nat(ED.HLv(FL)), 9n, ED.LLt(FL), [], 0n)), Nat.add(U32.to_nat(ED.HLv(FL)), Pk.lenn([])), U32.to_nat(ED.HLv(FL)), H.lenn.spf(U32.to_nat(ED.HLv(FL)), 9n, ED.LLt(FL), [], 0n), az(U32.to_nat(ED.HLv(FL)))))
  +hb2 = Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(H.spf(U32.to_nat(ED.HLv(FL)), 9n, ED.LLt(FL), [], 0n)), U32.to_nat(ED.HDv(FD))), 1n+Arr.AR.P2(9n)), Nat.is_lt(ED.SN(FL, FD), 1n+Arr.AR.P2(9n)), True{},
    Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(H.spf(U32.to_nat(ED.HLv(FL)), 9n, ED.LLt(FL), [], 0n)), U32.to_nat(ED.HDv(FD))), 1n+Arr.AR.P2(9n)), Nat.is_lt(Nat.add(U32.to_nat(ED.HLv(FL)), U32.to_nat(ED.HDv(FD))), 1n+Arr.AR.P2(9n)), Nat.is_lt(ED.SN(FL, FD), 1n+Arr.AR.P2(9n)),
      Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, U32.to_nat(ED.HDv(FD))), 1n+Arr.AR.P2(9n)), Pk.lenn(H.spf(U32.to_nat(ED.HLv(FL)), 9n, ED.LLt(FL), [], 0n)), U32.to_nat(ED.HLv(FL)), Equal.sym(Nat, U32.to_nat(ED.HLv(FL)), Pk.lenn(H.spf(U32.to_nat(ED.HLv(FL)), 9n, ED.LLt(FL), [], 0n)), hk)),
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Arr.AR.P2(9n)), Nat.add(U32.to_nat(ED.HLv(FL)), U32.to_nat(ED.HDv(FD))), ED.SN(FL, FD), ED.SN.eq(FL, FD))),
    ED.SN.q9(FL, FD))
  +e5 = e5.g((ED.HLv(FL) + ED.HDv(FD) : U32), ED.TOT(FL, FD), ED.TOT.eq(FL, FD), H.Tr(9n, H.spf(U32.to_nat(ED.HDv(FD)), 9n, ED.DLt(FD), H.spf(U32.to_nat(ED.HLv(FL)), 9n, ED.LLt(FL), [], 0n), 0n)), ALLt(FL, FD), allt.u(FL, FD))
  +e7 = e7.g(D.re_loop(U32.to_nat(ED.TOT(FL, FD)), D.Re{Arr.AR.toArr(ALLt(FL, FD)), [], Array.new(U32, 5n, 0), 0, True{}}, ED.TOT(FL, FD)), CTK(FL, FD), LCF(FL, FD), HCF(FL, FD), REXC(FL, FD, P, hP), lcf.u(FL, FD), hcf.u(FL, FD))
  DFS.g(Arr.AR.toArr(Tt), nt, Arr.AR.toArr(FL), Arr.AR.toArr(FD), Arr.AR.toArr(ED.LLt(FL)), Arr.AR.toArr(ED.DLt(FD)), ED.HLv(FL), ED.HDv(FD), Arr.AR.toArr(H.Tr(9n, H.spf(U32.to_nat(ED.HLv(FL)), 9n, ED.LLt(FL), [], 0n))), Arr.AR.toArr(H.Tr(9n, H.spf(U32.to_nat(ED.HDv(FD)), 9n, ED.DLt(FD), H.spf(U32.to_nat(ED.HLv(FL)), 9n, ED.LLt(FL), [], 0n), 0n))), D.re_loop(U32.to_nat(ED.TOT(FL, FD)), D.Re{Arr.AR.toArr(ALLt(FL, FD)), [], Array.new(U32, 5n, 0), 0, True{}}, ED.TOT(FL, FD)), CTK(FL, FD), Arr.AR.toArr(LCF(FL, FD)), HCF(FL, FD), bw, w, start, cov, final, ED.stc(Tt, nt, ED.LLt(FL), ED.DLt(FD), CTK(FL, FD), LCF(FL, FD), HCF(FL, FD), cov),
    ED.LIT(FL, hFL), ED.DST(FD, hFD),
    H.ALL1(9n, {==}, ED.LLt(FL), ED.LLt.perf(FL), ED.HLv(FL), hl9, hl9),
    H.ALL2(9n, {==}, ED.DLt(FD), ED.DLt.perf(FD), H.spf(U32.to_nat(ED.HLv(FL)), 9n, ED.LLt(FL), [], 0n), ED.HLv(FL), ED.HDv(FD), hk, hd9, hb2),
    e5, ctk.u(FL, FD), e7,
    ED.DF6(Tt, nt, ED.LLt(FL), ED.DLt(FD), CTK(FL, FD), LCF(FL, FD), ED.HLv(FL), ED.HDv(FD), HCF(FL, FD), bw, w, start, cov, final))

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

# a live fact about a table's lengths, read under a name for them
def lvr(+G: Arr.D.BT, +n: U32, +lit: List<&2, Nat>, +eL: {HF.mt(HF.VALS(G, n, 15)) == lit : List<&2, Nat>}, +s: U32, +h: {E.live(HF.mt(HF.VALS(G, n, 15)), s) == True{} : Bool}) -> {E.live(lit, s) == True{} : Bool}:
  Equal.trans(Bool, E.live(lit, s), E.live(HF.mt(HF.VALS(G, n, 15)), s), True{}, Equal.cong(List<&2, Nat>, Bool, z => E.live(z, s), lit, HF.mt(HF.VALS(G, n, 15)), Equal.sym(List<&2, Nat>, HF.mt(HF.VALS(G, n, 15)), lit, eL)), h)

def TKOK.v(+G: Arr.D.BT, +Gd: Arr.D.BT, +lit: List<&2, Nat>, +dst: List<&2, Nat>, +eL: {HF.mt(HF.VALS(G, 286, 15)) == lit : List<&2, Nat>}, +eD: {HF.mt(HF.VALS(Gd, 30, 15)) == dst : List<&2, Nat>}, +t: St.Tk, +hw: {tkw(t) == True{} : Bool}, +hc: {tkc(G, Gd, t) == True{} : Bool}) -> {E.tkok(lit, dst, t) == True{} : Bool}:
  match t:
    case St.TL{+b}:
      +hb = ED.lt.ll(U32.to_nat(b), 255n, U32.to_nat(286), ltn(b, 256, hw), {==})
      Arr.BP.and.mk(U32.is_lt(b, 256), E.live(lit, b), hw, lvr(G, 286, lit, eL, b, ED.HL.live(G, 286, 15, {==}, b, hb, hc)))
    case St.TC{+lc, +lx, +dc, +dx}:
      +w1 = Arr.BP.and.l(U32.is_lt(lc, 29), Bool.and(U32.is_lt(dc, 30), Bool.and(U32.is_lt(lx, U32.shln(1, U32.to_nat(D.len_extra(lc)))), U32.is_lt(dx, U32.shln(1, U32.to_nat(D.dist_extra(dc)))))), hw)
      +w2 = Arr.BP.and.r(U32.is_lt(lc, 29), Bool.and(U32.is_lt(dc, 30), Bool.and(U32.is_lt(lx, U32.shln(1, U32.to_nat(D.len_extra(lc)))), U32.is_lt(dx, U32.shln(1, U32.to_nat(D.dist_extra(dc)))))), hw)
      +w3 = Arr.BP.and.l(U32.is_lt(dc, 30), Bool.and(U32.is_lt(lx, U32.shln(1, U32.to_nat(D.len_extra(lc)))), U32.is_lt(dx, U32.shln(1, U32.to_nat(D.dist_extra(dc))))), w2)
      +w4 = Arr.BP.and.r(U32.is_lt(dc, 30), Bool.and(U32.is_lt(lx, U32.shln(1, U32.to_nat(D.len_extra(lc)))), U32.is_lt(dx, U32.shln(1, U32.to_nat(D.dist_extra(dc))))), w2)
      +c1 = Arr.BP.and.l(U32.is_ne(HF.gT(G, (257 + lc : U32)), 0), U32.is_ne(HF.gT(Gd, dc), 0), hc)
      +c2 = Arr.BP.and.r(U32.is_ne(HF.gT(G, (257 + lc : U32)), 0), U32.is_ne(HF.gT(Gd, dc), 0), hc)
      +hl = Equal.trans(Bool, Nat.is_lt(U32.to_nat((257 + lc : U32)), U32.to_nat(286)), Nat.is_lt(Nat.add(257n, U32.to_nat(lc)), 286n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 286n), U32.to_nat((257 + lc : U32)), Nat.add(257n, U32.to_nat(lc)), E.lc.c5(lc, w1)), ltn(lc, 29, w1))
      +l1 = lvr(G, 286, lit, eL, (257 + lc : U32), ED.HL.live(G, 286, 15, {==}, (257 + lc : U32), hl, c1))
      +l2 = lvr(Gd, 30, dst, eD, dc, ED.HL.live(Gd, 30, 15, {==}, dc, ltn(dc, 30, w3), c2))
      +x1 = Arr.BP.and.l(U32.is_lt(lx, U32.shln(1, U32.to_nat(D.len_extra(lc)))), U32.is_lt(dx, U32.shln(1, U32.to_nat(D.dist_extra(dc)))), w4)
      +x2 = Arr.BP.and.r(U32.is_lt(lx, U32.shln(1, U32.to_nat(D.len_extra(lc)))), U32.is_lt(dx, U32.shln(1, U32.to_nat(D.dist_extra(dc)))), w4)
      Arr.BP.and.mk(U32.is_lt(lc, 29), Bool.and(U32.is_lt(dc, 30), Bool.and(U32.is_lt(lx, U32.shln(1, U32.to_nat(D.len_extra(lc)))), Bool.and(U32.is_lt(dx, U32.shln(1, U32.to_nat(D.dist_extra(dc)))), Bool.and(E.live(lit, (257 + lc : U32)), E.live(dst, dc))))), w1,
        Arr.BP.and.mk(U32.is_lt(dc, 30), Bool.and(U32.is_lt(lx, U32.shln(1, U32.to_nat(D.len_extra(lc)))), Bool.and(U32.is_lt(dx, U32.shln(1, U32.to_nat(D.dist_extra(dc)))), Bool.and(E.live(lit, (257 + lc : U32)), E.live(dst, dc)))), w3,
          Arr.BP.and.mk(U32.is_lt(lx, U32.shln(1, U32.to_nat(D.len_extra(lc)))), Bool.and(U32.is_lt(dx, U32.shln(1, U32.to_nat(D.dist_extra(dc)))), Bool.and(E.live(lit, (257 + lc : U32)), E.live(dst, dc))), x1,
            Arr.BP.and.mk(U32.is_lt(dx, U32.shln(1, U32.to_nat(D.dist_extra(dc)))), Bool.and(E.live(lit, (257 + lc : U32)), E.live(dst, dc)), x2,
              Arr.BP.and.mk(E.live(lit, (257 + lc : U32)), E.live(dst, dc), l1, l2)))))

def TKOKS.v(+G: Arr.D.BT, +Gd: Arr.D.BT, +lit: List<&2, Nat>, +dst: List<&2, Nat>, +eL: {HF.mt(HF.VALS(G, 286, 15)) == lit : List<&2, Nat>}, +eD: {HF.mt(HF.VALS(Gd, 30, 15)) == dst : List<&2, Nat>}, +ts: List<&2, St.Tk>, +hw: {tkws(ts) == True{} : Bool}, +hc: {tkcs(G, Gd, ts) == True{} : Bool}) -> {E.tkoks(lit, dst, ts) == True{} : Bool}:
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +r}:
      Arr.BP.and.mk(E.tkok(lit, dst, t), E.tkoks(lit, dst, r), TKOK.v(G, Gd, lit, dst, eL, eD, t, Arr.BP.and.l(tkw(t), tkws(r), hw), Arr.BP.and.l(tkc(G, Gd, t), tkcs(G, Gd, r), hc)), TKOKS.v(G, Gd, lit, dst, eL, eD, r, Arr.BP.and.r(tkw(t), tkws(r), hw), Arr.BP.and.r(tkc(G, Gd, t), tkcs(G, Gd, r), hc)))

# the tokens' check under the tables' lengths, proven on names for them
def TKOK(+G: Arr.D.BT, +Gd: Arr.D.BT, +t: St.Tk, +hw: {tkw(t) == True{} : Bool}, +hc: {tkc(G, Gd, t) == True{} : Bool}) -> {E.tkok(HF.mt(HF.VALS(G, 286, 15)), HF.mt(HF.VALS(Gd, 30, 15)), t) == True{} : Bool}:
  TKOK.v(G, Gd, HF.mt(HF.VALS(G, 286, 15)), HF.mt(HF.VALS(Gd, 30, 15)), {==}, {==}, t, hw, hc)

def TKOKS(+G: Arr.D.BT, +Gd: Arr.D.BT, +ts: List<&2, St.Tk>, +hw: {tkws(ts) == True{} : Bool}, +hc: {tkcs(G, Gd, ts) == True{} : Bool}) -> {E.tkoks(HF.mt(HF.VALS(G, 286, 15)), HF.mt(HF.VALS(Gd, 30, 15)), ts) == True{} : Bool}:
  TKOKS.v(G, Gd, HF.mt(HF.VALS(G, 286, 15)), HF.mt(HF.VALS(Gd, 30, 15)), {==}, {==}, ts, hw, hc)

def lt257(+x: Nat, +b: Bool, +h: {Nat.is_lt(x, U32.to_nat(257)) == b : Bool}) -> {Nat.is_lt(x, 257n) == b : Bool}:
  h

# HCLEN's bounds, for a table t and a name H of hcl(9n, t)
def hc1.g(+t: Arr.D.BT, +Hc: U32, +e: {HC.hcl(9n, t) == Hc : U32}) -> {Nat.is_lt(U32.to_nat(Hc), 4n) == False{} : Bool}:
  +R = HC.lmu(HC.pseg(19n, 9n, t, 0), 0, 0)
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(Hc), 4n), Nat.is_lt(U32.to_nat(HC.hcl(9n, t)), 4n), False{},
    Equal.cong(U32, Bool, z => Nat.is_lt(U32.to_nat(z), 4n), Hc, HC.hcl(9n, t), Equal.sym(U32, HC.hcl(9n, t), Hc, e)),
    ED.pick.lo(U32.is_lt(R, 4), 4, R, {==}))

def hc2.g(+t: Arr.D.BT, +Hc: U32, +e: {HC.hcl(9n, t) == Hc : U32}) -> {Nat.is_lt(U32.to_nat(Hc), 20n) == True{} : Bool}:
  +ps = HC.pseg(19n, 9n, t, 0)
  +j = HC.HCLZ(9n, t, Arr.AR.P2(9n), Sk.p2.up(9n, 32n, {==}), {==})
  +jj = Equal.trans(Bool, HC.JJ(ps, U32.to_nat(Hc), 19n), HC.JJ(ps, U32.to_nat(HC.hcl(9n, t)), 19n), True{},
    Equal.cong(U32, Bool, z => HC.JJ(ps, U32.to_nat(z), 19n), Hc, HC.hcl(9n, t), Equal.sym(U32, HC.hcl(9n, t), Hc, e)), j)
  Arr.BP.and.l(Nat.is_lt(U32.to_nat(Hc), 1n+19n), H.allz(HC.dropn(U32.to_nat(Hc), ps)), jj)

def a.hl1(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {Nat.is_lt(U32.to_nat(ED.HLv(FL)), 257n) == False{} : Bool}:
  lt257(U32.to_nat(ED.HLv(FL)), False{}, ED.HL.lo(FL))

def a.hl2(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {Nat.is_lt(U32.to_nat(ED.HLv(FL)), 289n) == True{} : Bool}:
  ED.lt.ll(U32.to_nat(ED.HLv(FL)), U32.to_nat(286), 289n, ED.HL.hi(FL), {==})

def a.hd1(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {Nat.is_lt(U32.to_nat(ED.HDv(FD)), 1n) == False{} : Bool}:
  ED.HD.lo(FD)

def a.hd2(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {Nat.is_lt(U32.to_nat(ED.HDv(FD)), 33n) == True{} : Bool}:
  ED.lt.ll(U32.to_nat(ED.HDv(FD)), U32.to_nat(30), 33n, ED.HD.hi(FD), {==})

def a.hc1(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {Nat.is_lt(U32.to_nat(HCF(FL, FD)), 4n) == False{} : Bool}:
  hc1.g(LCF(FL, FD), HCF(FL, FD), hcf.u(FL, FD))

def a.hc2(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {Nat.is_lt(U32.to_nat(HCF(FL, FD)), 20n) == True{} : Bool}:
  hc2.g(LCF(FL, FD), HCF(FL, FD), hcf.u(FL, FD))

def a.htc(+FL: Arr.D.BT, +FD: Arr.D.BT, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +cd: Nat, +hd16: {Nat.is_lt(16n, cd) == True{} : Bool}) -> {E.tbok(LCF(FL, FD), HF.mt(HF.VALS(FC.TLT(FC.FT(CTK(FL, FD)), FEW(CTK(FL, FD))), 19, 7)), P, cd) == True{} : Bool}:
  +hcd = ED.lt.ll(9n, 16n, cd, {==}, hd16)
  +eo = Equal.trans(Arr.D.BT, HF.OUT(FC.TLT(FC.FT(CTK(FL, FD)), FEW(CTK(FL, FD))), 19, 7), LC(CTK(FL, FD)), LCF(FL, FD), lc.g(CTK(FL, FD)), lcf.u(FL, FD))
  Equal.trans(Bool, E.tbok(LCF(FL, FD), HF.mt(HF.VALS(FC.TLT(FC.FT(CTK(FL, FD)), FEW(CTK(FL, FD))), 19, 7)), P, cd), E.tbok(HF.OUT(FC.TLT(FC.FT(CTK(FL, FD)), FEW(CTK(FL, FD))), 19, 7), HF.mt(HF.VALS(FC.TLT(FC.FT(CTK(FL, FD)), FEW(CTK(FL, FD))), 19, 7)), P, cd), True{},
    Equal.cong(Arr.D.BT, Bool, z => E.tbok(z, HF.mt(HF.VALS(FC.TLT(FC.FT(CTK(FL, FD)), FEW(CTK(FL, FD))), 19, 7)), P, cd), LCF(FL, FD), HF.OUT(FC.TLT(FC.FT(CTK(FL, FD)), FEW(CTK(FL, FD))), 19, 7), Equal.sym(Arr.D.BT, HF.OUT(FC.TLT(FC.FT(CTK(FL, FD)), FEW(CTK(FL, FD))), 19, 7), LCF(FL, FD), eo)),
    ED.TB.cl(FC.TLT(FC.FT(CTK(FL, FD)), FEW(CTK(FL, FD))), P, hP, cd, hcd))

def a.hl19(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {S.lenl(HF.mt(HF.VALS(FC.TLT(FC.FT(CTK(FL, FD)), FEW(CTK(FL, FD))), 19, 7))) == 19n : Nat}:
  HF.HL.len(FC.TLT(FC.FT(CTK(FL, FD)), FEW(CTK(FL, FD))), 19, 7)

def a.h7(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {E.le7(HF.mt(HF.VALS(FC.TLT(FC.FT(CTK(FL, FD)), FEW(CTK(FL, FD))), 19, 7))) == True{} : Bool}:
  ED.HL.le7(FC.TLT(FC.FT(CTK(FL, FD)), FEW(CTK(FL, FD))))

def a.hr(+FL: Arr.D.BT, +FD: Arr.D.BT, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hnT: {Nat.is_lt(FC.lent(CTK(FL, FD)), Arr.AR.P2(9n)) == True{} : Bool}) -> {E.rtoks(HF.mt(HF.VALS(FC.TLT(FC.FT(CTK(FL, FD)), FEW(CTK(FL, FD))), 19, 7)), D.trev(CTK(FL, FD), [])) == True{} : Bool}:
  ED.RT.ok(CTK(FL, FD), CTK.wf(FL, FD, P, hP), Arr.AR.P2(9n), Sk.p2.up(9n, 32n, {==}), hnT, FEW(CTK(FL, FD)))

def a.htl(+FL: Arr.D.BT, +FD: Arr.D.BT, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +cd: Nat, +hd16: {Nat.is_lt(16n, cd) == True{} : Bool}) -> {E.tbok(ED.LLt(FL), HF.mt(HF.VALS(ED.GL(FL), 286, 15)), P, cd) == True{} : Bool}:
  +hcd = ED.lt.ll(9n, 16n, cd, {==}, hd16)
  Equal.trans(Bool, E.tbok(ED.LLt(FL), HF.mt(HF.VALS(ED.GL(FL), 286, 15)), P, cd), E.tbok(HF.OUT(ED.GL(FL), 286, 15), HF.mt(HF.VALS(ED.GL(FL), 286, 15)), P, cd), True{},
    Equal.cong(Arr.D.BT, Bool, z => E.tbok(z, HF.mt(HF.VALS(ED.GL(FL), 286, 15)), P, cd), ED.LLt(FL), HF.OUT(ED.GL(FL), 286, 15), Equal.sym(Arr.D.BT, HF.OUT(ED.GL(FL), 286, 15), ED.LLt(FL), ED.LLt.eq(FL))),
    ED.TB.lit(ED.GL(FL), P, hP, cd, hcd))

def a.hl286(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {S.lenl(HF.mt(HF.VALS(ED.GL(FL), 286, 15))) == 286n : Nat}:
  HF.HL.len(ED.GL(FL), 286, 15)

def a.heob(+FL: Arr.D.BT, +FD: Arr.D.BT, +h256: {U32.is_ne(HF.gT(ED.GL(FL), 256), 0) == True{} : Bool}) -> {E.live(HF.mt(HF.VALS(ED.GL(FL), 286, 15)), 256) == True{} : Bool}:
  ED.HL.live(ED.GL(FL), 286, 15, {==}, 256, {==}, h256)

def a.htd(+FL: Arr.D.BT, +FD: Arr.D.BT, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +cd: Nat, +hd16: {Nat.is_lt(16n, cd) == True{} : Bool}) -> {E.tbok(ED.DLt(FD), HF.mt(HF.VALS(ED.GD(FD), 30, 15)), P, cd) == True{} : Bool}:
  +hcd = ED.lt.ll(9n, 16n, cd, {==}, hd16)
  Equal.trans(Bool, E.tbok(ED.DLt(FD), HF.mt(HF.VALS(ED.GD(FD), 30, 15)), P, cd), E.tbok(HF.OUT(ED.GD(FD), 30, 15), HF.mt(HF.VALS(ED.GD(FD), 30, 15)), P, cd), True{},
    Equal.cong(Arr.D.BT, Bool, z => E.tbok(z, HF.mt(HF.VALS(ED.GD(FD), 30, 15)), P, cd), ED.DLt(FD), HF.OUT(ED.GD(FD), 30, 15), Equal.sym(Arr.D.BT, HF.OUT(ED.GD(FD), 30, 15), ED.DLt(FD), ED.DLt.eq(FD))),
    ED.TB.dst(ED.GD(FD), P, hP, cd, hcd))

def a.hl30(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {S.lenl(HF.mt(HF.VALS(ED.GD(FD), 30, 15))) == 30n : Nat}:
  HF.HL.len(ED.GD(FD), 30, 15)

def a.hts(+FL: Arr.D.BT, +FD: Arr.D.BT, +ts: List<&2, St.Tk>, +hws: {tkws(ts) == True{} : Bool}, +hcs: {tkcs(ED.GL(FL), ED.GD(FD), ts) == True{} : Bool}) -> {E.tkoks(HF.mt(HF.VALS(ED.GL(FL), 286, 15)), HF.mt(HF.VALS(ED.GD(FD), 30, 15)), ts) == True{} : Bool}:
  TKOKS(ED.GL(FL), ED.GD(FD), ts, hws, hcs)
