# Soundness S2 (xsd 7): huf_decode's table step (huf_fast_at) on any
# buffer, the plain tables (kind KP: the code-length code). Either the
# buffer's 15 bits begin with a live symbol's code and huf_fast_at gives
# the symbol (hdcd's HDH), or no code begins them: the fast entry is the
# miss 0 (sv2), the walk misses (sv1) and huf_fast_at gives 287.
import Base
import ./spec.bend as S
import ../../proof-kit/array.bend as Arr
import ./hcnt.bend as K
import ./henc.bend as E
import ./hdec.bend as W
import ./hft.bend as Ft
import ./htab.bend as T
import ./hdcd.bend as Hc
import ../deflate.bend as D
import ./sv1.bend as V1
import ./sv2.bend as V2
import ./sv3.bend as V3

# what huf_fast_at gave: a live symbol s after its code, or 287
type KD<-l: List<&2, Nat>, -dl: Nat, -Lt: Arr.D.BT, -a: Array<U32>, -pos: U32, -n: U32, -buf: U32, -cnt: U32, -HH: D.Huf, -x: D.Hd> is Data:
  KSym{s: Nat, K: Nat, rest: List<&2, Bool>, hs: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, hL: {S.nth(l, s) == 1n+K : Nat}, hK: {Nat.is_lt(K, 15n) == True{} : Bool}, hb: {S.bitsn(15n, buf) == S.app(S.hbits(l, s), rest) : List<&2, Bool>}, he: {x == D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - Arr.AR.A.at(dl, Lt, s) : U32)}, HH, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))} : D.Hd}}
  KMiss{he: {V3.hsym(x) == 287 : U32}}

# no code begins the buffer: huf_fast_at gives 287
def KMS(+dl: Nat, +hd: {Nat.is_lt(dl, 32n) == True{} : Bool}, +Lt: Arr.D.BT, +hp: {Arr.AR.perf(dl, Lt) == True{} : Bool}, +l: List<&2, Nat>, +hm: {K.mirr(dl, Lt, l, 0n) == True{} : Bool}, +hdl: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)) == True{} : Bool}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +nU: U32, +hnU: {U32.to_nat(nU) == S.lenl(l) : Nat}, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +buf: U32, +hh: {V1.wh(W.wlp(15n, K.Cz(l), buf, W.Wm{0, U32.shln(0, 1n), 0, 0, 0, False{}})) == False{} : Bool}, +hg: {V1.gp(l, U32.to_nat(buf), 15n) == True{} : Bool}, -a: Array<U32>, +pos: U32, +n: U32, +cnt: U32) -> KD<l, dl, Lt, a, pos, n, buf, cnt, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, D.KP{})}, D.huf_fast_at(D.Br{a, pos, n, buf, cnt}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, D.KP{})})>:
  +e1 = Equal.cong(Array<U32>, D.Hd, x => D.huf_fast_at(D.Br{a, pos, n, buf, cnt}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), x}), D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, D.KP{}), Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt)), Ft.FT.eq(D.KP{}, dl, hd, Lt, hp, l, hm, hdl, nU, hnU))
  +g = Arr.AR.get.ok(9n, Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt)), Ft.FTt(D.KP{}, l, dl, Lt), {==}, Hc.flF.perf(S.lenl(l), 0n, l, dl, Lt, E.NXT(l), Ft.Ct(9n, 0), 0, Ft.Ct.perf(9n, 0)), {==}, U32.and(buf, 511), Hc.IDX.lt(buf))
  +fm = V2.FMISS(D.KP{}, l, P, hP, hv, dl, Lt, U32.to_nat(buf), hg, U32.to_nat(U32.and(buf, 511)), Hc.IDX.lt(buf), Hc.IDX.lsb(buf), h9)
  +g2 = Equal.trans(Array<U32> & U32, Array.get(U32, Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt)), U32.and(buf, 511)), (Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt)), Arr.AR.A.at(9n, Ft.FTt(D.KP{}, l, dl, Lt), U32.to_nat(U32.and(buf, 511)))), (Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt)), 0), g, Equal.cong(U32, Array<U32> & U32, u => (Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt)), u), Arr.AR.A.at(9n, Ft.FTt(D.KP{}, l, dl, Lt), U32.to_nat(U32.and(buf, 511))), 0, fm))
  +e2 = Equal.cong(Array<U32> & U32, D.Hd, x => D.huf_fast_pick(x, D.Br{a, pos, n, buf, cnt}, Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l))), Array.get(U32, Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt)), U32.and(buf, 511)), (Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt)), 0), g2)
  +e3 = Equal.cong(D.Hl, D.Hd, h => D.hd_at(h, Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt)), a, pos, n, cnt), D.hl_loop(15n, D.Hl{Arr.AR.toArr(K.Cz(l)), buf, 0, 0, 0, 0, 0, False{}}), W.realw(K.Cz(l), buf, W.wlp(15n, K.Cz(l), buf, W.Wm{0, U32.shln(0, 1n), 0, 0, 0, False{}})), V1.WLT(l, buf))
  +e4 = V3.HDM(K.Cz(l), buf, W.wlp(15n, K.Cz(l), buf, W.Wm{0, U32.shln(0, 1n), 0, 0, 0, False{}}), hh, Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt)), a, pos, n, cnt)
  +ex = Equal.trans(D.Hd, D.huf_fast_at(D.Br{a, pos, n, buf, cnt}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, D.KP{})}), D.huf_fast_at(D.Br{a, pos, n, buf, cnt}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt))}), D.Hd{D.Br{a, pos, n, U32.shrn(buf, U32.to_nat(V3.wlU(W.wlp(15n, K.Cz(l), buf, W.Wm{0, U32.shln(0, 1n), 0, 0, 0, False{}})))), (cnt - V3.wlU(W.wlp(15n, K.Cz(l), buf, W.Wm{0, U32.shln(0, 1n), 0, 0, 0, False{}})) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt))}, 287}, e1, Equal.trans(D.Hd, D.huf_fast_at(D.Br{a, pos, n, buf, cnt}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt))}), D.huf_fast_pick((Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt)), 0), D.Br{a, pos, n, buf, cnt}, Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l))), D.Hd{D.Br{a, pos, n, U32.shrn(buf, U32.to_nat(V3.wlU(W.wlp(15n, K.Cz(l), buf, W.Wm{0, U32.shln(0, 1n), 0, 0, 0, False{}})))), (cnt - V3.wlU(W.wlp(15n, K.Cz(l), buf, W.Wm{0, U32.shln(0, 1n), 0, 0, 0, False{}})) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt))}, 287}, e2, Equal.trans(D.Hd, D.huf_fast_pick((Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt)), 0), D.Br{a, pos, n, buf, cnt}, Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l))), D.hd_at(W.realw(K.Cz(l), buf, W.wlp(15n, K.Cz(l), buf, W.Wm{0, U32.shln(0, 1n), 0, 0, 0, False{}})), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt)), a, pos, n, cnt), D.Hd{D.Br{a, pos, n, U32.shrn(buf, U32.to_nat(V3.wlU(W.wlp(15n, K.Cz(l), buf, W.Wm{0, U32.shln(0, 1n), 0, 0, 0, False{}})))), (cnt - V3.wlU(W.wlp(15n, K.Cz(l), buf, W.Wm{0, U32.shln(0, 1n), 0, 0, 0, False{}})) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt))}, 287}, e3, e4)))
  KMiss{Equal.cong(D.Hd, U32, h => V3.hsym(h), D.huf_fast_at(D.Br{a, pos, n, buf, cnt}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, D.KP{})}), D.Hd{D.Br{a, pos, n, U32.shrn(buf, U32.to_nat(V3.wlU(W.wlp(15n, K.Cz(l), buf, W.Wm{0, U32.shln(0, 1n), 0, 0, 0, False{}})))), (cnt - V3.wlU(W.wlp(15n, K.Cz(l), buf, W.Wm{0, U32.shln(0, 1n), 0, 0, 0, False{}})) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(Ft.FTt(D.KP{}, l, dl, Lt))}, 287}, ex)}

def KDM(+dl: Nat, +hd: {Nat.is_lt(dl, 32n) == True{} : Bool}, +Lt: Arr.D.BT, +hp: {Arr.AR.perf(dl, Lt) == True{} : Bool}, +l: List<&2, Nat>, +hm: {K.mirr(dl, Lt, l, 0n) == True{} : Bool}, +hdl: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)) == True{} : Bool}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +nU: U32, +hnU: {U32.to_nat(nU) == S.lenl(l) : Nat}, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +buf: U32, -a: Array<U32>, +pos: U32, +n: U32, +cnt: U32, +dc: V1.DC<l, buf>) -> KD<l, dl, Lt, a, pos, n, buf, cnt, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, D.KP{})}, D.huf_fast_at(D.Br{a, pos, n, buf, cnt}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, D.KP{})})>:
  match dc:
    case V1.DSym{+s, +K, +rest, +hs, +hL, +hK, +hc, +hb}:
      KSym{s, K, rest, hs, hL, hK, hb, Hc.HDH(dl, hd, Lt, hp, l, hm, hdl, h9, nU, hnU, P, hP, hv, s, hs, K, hL, buf, rest, hb, a, pos, n, cnt)}
    case V1.DNone{+hh, +hg}:
      KMS(dl, hd, Lt, hp, l, hm, hdl, h9, nU, hnU, P, hP, hv, buf, hh, hg, a, pos, n, cnt)

# Exported: huf_fast_at on the plain table of a valid code, on any buffer
def KDH(+dl: Nat, +hd: {Nat.is_lt(dl, 32n) == True{} : Bool}, +Lt: Arr.D.BT, +hp: {Arr.AR.perf(dl, Lt) == True{} : Bool}, +l: List<&2, Nat>, +hm: {K.mirr(dl, Lt, l, 0n) == True{} : Bool}, +hdl: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)) == True{} : Bool}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +nU: U32, +hnU: {U32.to_nat(nU) == S.lenl(l) : Nat}, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +buf: U32, -a: Array<U32>, +pos: U32, +n: U32, +cnt: U32) -> KD<l, dl, Lt, a, pos, n, buf, cnt, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, D.KP{})}, D.huf_fast_at(D.Br{a, pos, n, buf, cnt}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, D.KP{})})>:
  KDM(dl, hd, Lt, hp, l, hm, hdl, h9, nU, hnU, P, hP, hv, buf, a, pos, n, cnt, V1.DCW(10n, {==}, l, P, hP, hv, T.n10(l, h9), buf))
