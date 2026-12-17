# Soundness S2 (xsd 7): huf_rdec's table step (hr_at) on any buffer, the
# rich tables of the block loop. Either the buffer's 15 bits begin with a
# live symbol's code and hr_at gives its payload (hrich's RHDH), or no code
# begins them: the fast entry is the miss (sv2), the walk misses (sv1) and
# hr_at gives rich(dist, 287), no length's or distance's payload.
import Base
import ./spec.bend as S
import ../../proof-kit/array.bend as Arr
import ./hmath.bend as H
import ./hbits.bend as B
import ./hcnt.bend as K
import ./henc.bend as E
import ./hdec.bend as W
import ./hft.bend as Ft
import ./htab.bend as T
import ./hrich.bend as Hr
import ../deflate.bend as D
import ./sv1.bend as V1
import ./sv2.bend as V2

# the walk's length
def wlU(+w: W.Wm) -> U32:
  match w:
    case W.Wm{+len, +code, +first, +index, +at, +hit}:
      len

# a decoded symbol's payload
def hsym(x: D.Hd) -> U32:
  match x:
    case D.Hd{br, h, sym}:
      sym

# what hr_at gave: a live symbol s's payload after its code, or the miss
type RD<-l: List<&2, Nat>, -dl: Nat, -Lt: Arr.D.BT, -a: Array<U32>, -pos: U32, -n: U32, -buf: U32, -cnt: U32, -HH: D.Huf, -dist: Bool, -x: D.Hd> is Data:
  RSym{s: Nat, K: Nat, rest: List<&2, Bool>, hs: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, hL: {S.nth(l, s) == 1n+K : Nat}, hK: {Nat.is_lt(K, 15n) == True{} : Bool}, hb: {S.bitsn(15n, buf) == S.app(S.hbits(l, s), rest) : List<&2, Bool>}, he: {x == D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - Arr.AR.A.at(dl, Lt, s) : U32)}, HH, D.rich(dist, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))))} : D.Hd}}
  RMiss{he: {hsym(x) == D.rich(dist, 287) : U32}}

# a walk that ended without a hit gives symbol 287
def HDM(+C: Arr.D.BT, +buf: U32, +w: W.Wm, +hh: {V1.wh(w) == False{} : Bool}, -sy: Array<U32>, -F: Array<U32>, -a: Array<U32>, +pos: U32, +n: U32, +cnt: U32) -> {D.hd_at(W.realw(C, buf, w), sy, F, a, pos, n, cnt) == D.Hd{D.Br{a, pos, n, U32.shrn(buf, U32.to_nat(wlU(w))), (cnt - wlU(w) : U32)}, D.Huf{Arr.AR.toArr(C), sy, F}, 287} : D.Hd}:
  match w:
    case W.Wm{+len, +code, +first, +index, +at, +hit}:
      match hit:
        case True{}:
          Arr.C1.Bool.clash.tf({D.hd_at(W.realw(C, buf, W.Wm{len, code, first, index, at, True{}}), sy, F, a, pos, n, cnt) == D.Hd{D.Br{a, pos, n, U32.shrn(buf, U32.to_nat(len)), (cnt - len : U32)}, D.Huf{Arr.AR.toArr(C), sy, F}, 287} : D.Hd}, hh)
        case False{}:
          {==}

# no code begins the buffer: hr_at gives the miss
def RMS(+dl: Nat, +hd: {Nat.is_lt(dl, 32n) == True{} : Bool}, +Lt: Arr.D.BT, +hp: {Arr.AR.perf(dl, Lt) == True{} : Bool}, +l: List<&2, Nat>, +hm: {K.mirr(dl, Lt, l, 0n) == True{} : Bool}, +hdl: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)) == True{} : Bool}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +nU: U32, +hnU: {U32.to_nat(nU) == S.lenl(l) : Nat}, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +buf: U32, +hh: {V1.wh(W.wlp(15n, K.Cz(l), buf, W.Wm{0, U32.shln(0, 1n), 0, 0, 0, False{}})) == False{} : Bool}, +hg: {V1.gp(l, U32.to_nat(buf), 15n) == True{} : Bool}, -a: Array<U32>, +pos: U32, +n: U32, +cnt: U32, +dist: Bool) -> RD<l, dl, Lt, a, pos, n, buf, cnt, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, D.tk_of(dist, nU))}, dist, D.hr_at(D.Br{a, pos, n, buf, cnt}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, D.tk_of(dist, nU))}, dist)>:
  +e1 = Equal.cong(Array<U32>, D.Hd, x => D.hr_at(D.Br{a, pos, n, buf, cnt}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), x}, dist), D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, D.tk_of(dist, nU)), Arr.AR.toArr(Ft.FTt(D.tk_of(dist, nU), l, dl, Lt)), Ft.FT.eq(D.tk_of(dist, nU), dl, hd, Lt, hp, l, hm, hdl, nU, hnU))
  +pf = Hr.fl.perf(D.tk_of(dist, nU), S.lenl(l), 0n, l, dl, Lt, E.NXT(l), Ft.Ct(Ft.Rt(D.tk_of(dist, nU)), D.tk_miss(D.tk_of(dist, nU))), 0, Ft.Ct.perf(Ft.Rt(D.tk_of(dist, nU)), D.tk_miss(D.tk_of(dist, nU))))
  +ej = Equal.cong(U32, U32, u => U32.and(buf, U32.sub(u, 1)), Arr.AR.A.pow(Ft.Rt(D.tk_of(dist, nU))), U32.shln(1, Ft.Rt(D.tk_of(dist, nU))), Equal.sym(U32, U32.shln(1, Ft.Rt(D.tk_of(dist, nU))), Arr.AR.A.pow(Ft.Rt(D.tk_of(dist, nU))), Ft.pw(Ft.Rt(D.tk_of(dist, nU)))))
  +g = Hr.GETW(Ft.Rt(D.tk_of(dist, nU)), Ft.FTt(D.tk_of(dist, nU), l, dl, Lt), pf, Ft.rt32(D.tk_of(dist, nU)), buf, Hr.IX(Ft.Rt(D.tk_of(dist, nU)), buf), ej, Hr.IX.lt(Ft.Rt(D.tk_of(dist, nU)), Hr.rt17(D.tk_of(dist, nU)), buf))
  +fm = V2.FMISS(D.tk_of(dist, nU), l, P, hP, hv, dl, Lt, U32.to_nat(buf), hg, U32.to_nat(Hr.IX(Ft.Rt(D.tk_of(dist, nU)), buf)), Hr.IX.lt(Ft.Rt(D.tk_of(dist, nU)), Hr.rt17(D.tk_of(dist, nU)), buf), Hr.IX.lsb(Ft.Rt(D.tk_of(dist, nU)), Hr.rt17(D.tk_of(dist, nU)), buf), h9)
  +g2 = Equal.trans(Array<U32> & U32, Array.get(U32, Arr.AR.toArr(Ft.FTt(D.tk_of(dist, nU), l, dl, Lt)), buf), (Arr.AR.toArr(Ft.FTt(D.tk_of(dist, nU), l, dl, Lt)), Arr.AR.A.at(Ft.Rt(D.tk_of(dist, nU)), Ft.FTt(D.tk_of(dist, nU), l, dl, Lt), U32.to_nat(Hr.IX(Ft.Rt(D.tk_of(dist, nU)), buf)))), (Arr.AR.toArr(Ft.FTt(D.tk_of(dist, nU), l, dl, Lt)), D.tk_miss(D.tk_of(dist, nU))), g, Equal.cong(U32, Array<U32> & U32, u => (Arr.AR.toArr(Ft.FTt(D.tk_of(dist, nU), l, dl, Lt)), u), Arr.AR.A.at(Ft.Rt(D.tk_of(dist, nU)), Ft.FTt(D.tk_of(dist, nU), l, dl, Lt), U32.to_nat(Hr.IX(Ft.Rt(D.tk_of(dist, nU)), buf))), D.tk_miss(D.tk_of(dist, nU)), fm))
  +e2 = Equal.cong(Array<U32> & U32, D.Hd, x => D.hr_pick(x, D.Br{a, pos, n, buf, cnt}, Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), dist), Array.get(U32, Arr.AR.toArr(Ft.FTt(D.tk_of(dist, nU), l, dl, Lt)), buf), (Arr.AR.toArr(Ft.FTt(D.tk_of(dist, nU), l, dl, Lt)), D.tk_miss(D.tk_of(dist, nU))), g2)
  +e3 = Equal.cong(U32, D.Hd, u => D.hr_run(Arr.AR.toArr(Ft.FTt(D.tk_of(dist, nU), l, dl, Lt)), D.Br{a, pos, n, buf, cnt}, Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), dist, u, U32.is_eq(U32.shrn(u, 31n), 0)), D.tk_miss(D.tk_of(dist, nU)), 2147483648, Hr.TKM(dist, nU))
  +e4 = Equal.cong(D.Hl, D.Hd, h => D.hr_walk(D.hd_at(h, Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(Ft.FTt(D.tk_of(dist, nU), l, dl, Lt)), a, pos, n, cnt), dist), D.hl_loop(15n, D.Hl{Arr.AR.toArr(K.Cz(l)), buf, 0, 0, 0, 0, 0, False{}}), W.realw(K.Cz(l), buf, W.wlp(15n, K.Cz(l), buf, W.Wm{0, U32.shln(0, 1n), 0, 0, 0, False{}})), V1.WLT(l, buf))
  +e5 = Equal.cong(D.Hd, D.Hd, h => D.hr_walk(h, dist), D.hd_at(W.realw(K.Cz(l), buf, W.wlp(15n, K.Cz(l), buf, W.Wm{0, U32.shln(0, 1n), 0, 0, 0, False{}})), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(Ft.FTt(D.tk_of(dist, nU), l, dl, Lt)), a, pos, n, cnt), D.Hd{D.Br{a, pos, n, U32.shrn(buf, U32.to_nat(wlU(W.wlp(15n, K.Cz(l), buf, W.Wm{0, U32.shln(0, 1n), 0, 0, 0, False{}})))), (cnt - wlU(W.wlp(15n, K.Cz(l), buf, W.Wm{0, U32.shln(0, 1n), 0, 0, 0, False{}})) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(Ft.FTt(D.tk_of(dist, nU), l, dl, Lt))}, 287}, HDM(K.Cz(l), buf, W.wlp(15n, K.Cz(l), buf, W.Wm{0, U32.shln(0, 1n), 0, 0, 0, False{}}), hh, Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(Ft.FTt(D.tk_of(dist, nU), l, dl, Lt)), a, pos, n, cnt))
  +ex = Equal.trans(D.Hd, D.hr_at(D.Br{a, pos, n, buf, cnt}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, D.tk_of(dist, nU))}, dist), D.hr_at(D.Br{a, pos, n, buf, cnt}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(Ft.FTt(D.tk_of(dist, nU), l, dl, Lt))}, dist), D.Hd{D.Br{a, pos, n, U32.shrn(buf, U32.to_nat(wlU(W.wlp(15n, K.Cz(l), buf, W.Wm{0, U32.shln(0, 1n), 0, 0, 0, False{}})))), (cnt - wlU(W.wlp(15n, K.Cz(l), buf, W.Wm{0, U32.shln(0, 1n), 0, 0, 0, False{}})) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(Ft.FTt(D.tk_of(dist, nU), l, dl, Lt))}, D.rich(dist, 287)}, e1, Equal.trans(D.Hd, D.hr_at(D.Br{a, pos, n, buf, cnt}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(Ft.FTt(D.tk_of(dist, nU), l, dl, Lt))}, dist), D.hr_pick((Arr.AR.toArr(Ft.FTt(D.tk_of(dist, nU), l, dl, Lt)), D.tk_miss(D.tk_of(dist, nU))), D.Br{a, pos, n, buf, cnt}, Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), dist), D.Hd{D.Br{a, pos, n, U32.shrn(buf, U32.to_nat(wlU(W.wlp(15n, K.Cz(l), buf, W.Wm{0, U32.shln(0, 1n), 0, 0, 0, False{}})))), (cnt - wlU(W.wlp(15n, K.Cz(l), buf, W.Wm{0, U32.shln(0, 1n), 0, 0, 0, False{}})) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(Ft.FTt(D.tk_of(dist, nU), l, dl, Lt))}, D.rich(dist, 287)}, e2, Equal.trans(D.Hd, D.hr_pick((Arr.AR.toArr(Ft.FTt(D.tk_of(dist, nU), l, dl, Lt)), D.tk_miss(D.tk_of(dist, nU))), D.Br{a, pos, n, buf, cnt}, Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), dist), D.hr_walk(D.huf_walk(D.Br{a, pos, n, buf, cnt}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(Ft.FTt(D.tk_of(dist, nU), l, dl, Lt))}), dist), D.Hd{D.Br{a, pos, n, U32.shrn(buf, U32.to_nat(wlU(W.wlp(15n, K.Cz(l), buf, W.Wm{0, U32.shln(0, 1n), 0, 0, 0, False{}})))), (cnt - wlU(W.wlp(15n, K.Cz(l), buf, W.Wm{0, U32.shln(0, 1n), 0, 0, 0, False{}})) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(Ft.FTt(D.tk_of(dist, nU), l, dl, Lt))}, D.rich(dist, 287)}, e3, Equal.trans(D.Hd, D.hr_walk(D.huf_walk(D.Br{a, pos, n, buf, cnt}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(Ft.FTt(D.tk_of(dist, nU), l, dl, Lt))}), dist), D.hr_walk(D.hd_at(W.realw(K.Cz(l), buf, W.wlp(15n, K.Cz(l), buf, W.Wm{0, U32.shln(0, 1n), 0, 0, 0, False{}})), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(Ft.FTt(D.tk_of(dist, nU), l, dl, Lt)), a, pos, n, cnt), dist), D.Hd{D.Br{a, pos, n, U32.shrn(buf, U32.to_nat(wlU(W.wlp(15n, K.Cz(l), buf, W.Wm{0, U32.shln(0, 1n), 0, 0, 0, False{}})))), (cnt - wlU(W.wlp(15n, K.Cz(l), buf, W.Wm{0, U32.shln(0, 1n), 0, 0, 0, False{}})) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(Ft.FTt(D.tk_of(dist, nU), l, dl, Lt))}, D.rich(dist, 287)}, e4, e5))))
  RMiss{Equal.cong(D.Hd, U32, h => hsym(h), D.hr_at(D.Br{a, pos, n, buf, cnt}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, D.tk_of(dist, nU))}, dist), D.Hd{D.Br{a, pos, n, U32.shrn(buf, U32.to_nat(wlU(W.wlp(15n, K.Cz(l), buf, W.Wm{0, U32.shln(0, 1n), 0, 0, 0, False{}})))), (cnt - wlU(W.wlp(15n, K.Cz(l), buf, W.Wm{0, U32.shln(0, 1n), 0, 0, 0, False{}})) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(Ft.FTt(D.tk_of(dist, nU), l, dl, Lt))}, D.rich(dist, 287)}, ex)}

def RDM(+dl: Nat, +hd: {Nat.is_lt(dl, 32n) == True{} : Bool}, +Lt: Arr.D.BT, +hp: {Arr.AR.perf(dl, Lt) == True{} : Bool}, +l: List<&2, Nat>, +hm: {K.mirr(dl, Lt, l, 0n) == True{} : Bool}, +hdl: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)) == True{} : Bool}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +nU: U32, +hnU: {U32.to_nat(nU) == S.lenl(l) : Nat}, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +buf: U32, -a: Array<U32>, +pos: U32, +n: U32, +cnt: U32, +dist: Bool, +dc: V1.DC<l, buf>) -> RD<l, dl, Lt, a, pos, n, buf, cnt, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, D.tk_of(dist, nU))}, dist, D.hr_at(D.Br{a, pos, n, buf, cnt}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, D.tk_of(dist, nU))}, dist)>:
  match dc:
    case V1.DSym{+s, +K, +rest, +hs, +hL, +hK, +hc, +hb}:
      RSym{s, K, rest, hs, hL, hK, hb, Hr.RHDH(dl, hd, Lt, hp, l, hm, hdl, h9, nU, hnU, P, hP, hv, s, hs, K, hL, buf, rest, hb, a, pos, n, cnt, dist)}
    case V1.DNone{+hh, +hg}:
      RMS(dl, hd, Lt, hp, l, hm, hdl, h9, nU, hnU, P, hP, hv, buf, hh, hg, a, pos, n, cnt, dist)

# Exported: hr_at on the rich table of a valid code, on any buffer
def RDH(+dl: Nat, +hd: {Nat.is_lt(dl, 32n) == True{} : Bool}, +Lt: Arr.D.BT, +hp: {Arr.AR.perf(dl, Lt) == True{} : Bool}, +l: List<&2, Nat>, +hm: {K.mirr(dl, Lt, l, 0n) == True{} : Bool}, +hdl: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)) == True{} : Bool}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +nU: U32, +hnU: {U32.to_nat(nU) == S.lenl(l) : Nat}, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +buf: U32, -a: Array<U32>, +pos: U32, +n: U32, +cnt: U32, +dist: Bool) -> RD<l, dl, Lt, a, pos, n, buf, cnt, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, D.tk_of(dist, nU))}, dist, D.hr_at(D.Br{a, pos, n, buf, cnt}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, D.tk_of(dist, nU))}, dist)>:
  RDM(dl, hd, Lt, hp, l, hm, hdl, h9, nU, hnU, P, hP, hv, buf, a, pos, n, cnt, dist, V1.DCW(10n, {==}, l, P, hP, hv, T.n10(l, h9), buf))
