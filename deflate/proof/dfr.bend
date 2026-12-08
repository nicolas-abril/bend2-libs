# DFH from DF1, part 2: the run-length header facts df_1 and OKD need for
# the code lengths df_4 sends: there are fewer than 512 run-length tokens
# (each emits at least one length, and they emit HLIT + HDIST <= 316), and
# they decode to the literal/length and distance lengths sent (hld). See
# PROOF-PLAN.md (DFH).
import Base
import ./spec.bend as S
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ./sink.bend as Sk
import ./tables.bend as Tb
import ./lz77.bend as L
import ./header.bend as H
import ./hufflens.bend as HF
import ./hfc.bend as FC
import ./encdisp.bend as ED
import ./encdisp2.bend as E2
import ./chunks2.bend as C2
import ./encblock.bend as E
import ./encdisp4.bend as E4
import ./hdyn.bend as Hy
import ./bsent.bend as BS
import ./l0loop.bend as L0l
import ../deflate.bend as D
import ../../proof-kit/nat.bend as Nt

# Lengths
# -------

def lenn.napp(xs: List<&2, U32>, +ys: List<&2, U32>) -> {Pk.lenn(H.napp(xs, ys)) == Nat.add(Pk.lenn(xs), Pk.lenn(ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(H.napp(r, ys)), Nat.add(Pk.lenn(r), Pk.lenn(ys)), lenn.napp(r, ys))

def lenn.rep(n: Nat, +v: U32) -> {Pk.lenn(H.rep(n, v)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+m):
      Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(H.rep(m, v)), m, lenn.rep(m, v))

def lenn.seg(+d: Nat, +t: Arr.D.BT, n: Nat, +k: Nat) -> {Pk.lenn(H.seg(d, t, k, n)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+m):
      Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(H.seg(d, t, 1n+k, m)), m, lenn.seg(d, t, m, 1n+k))

def lent.trev(l: List<&2, D.Tok>, +acc: List<&2, D.Tok>) -> {FC.lent(D.trev(l, acc)) == Nat.add(FC.lent(l), FC.lent(acc)) : Nat}:
  match l:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.trans(Nat, FC.lent(D.trev(t, Con{h, acc})), Nat.add(FC.lent(t), 1n+FC.lent(acc)), 1n+Nat.add(FC.lent(t), FC.lent(acc)),
        lent.trev(t, Con{h, acc}), Arr.C4.Nat.add_succ(FC.lent(t), FC.lent(acc)))

def lent.trev0(+l: List<&2, D.Tok>) -> {FC.lent(D.trev(l, [])) == Nat.add(FC.lent(l), 0n) : Nat}:
  lent.trev(l, [])

# Each token emits a length
# -------------------------

def POSL(K: Nat, +X: Nat, +h: {Nat.is_lt(0n, K) == True{} : Bool}) -> {Nat.is_lt(0n, Nat.add(K, X)) == True{} : Bool}:
  match K:
    case 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, Nat.add(0n, X)) == True{} : Bool}, h)
    case 1n+(+p):
      {==}

# k + e for a small e is positive
def PADD(+k: U32, +e: U32, +hk: {Nat.is_lt(0n, U32.to_nat(k)) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(U32.to_nat(k), U32.to_nat(e)), Arr.AR.P2(9n)) == True{} : Bool}) -> {Nat.is_lt(0n, U32.to_nat((k + e : U32))) == True{} : Bool}:
  +s = Arr.BP.U.add(k, e, L.lt.trans(Nat.add(U32.to_nat(k), U32.to_nat(e)), Arr.AR.P2(9n), Arr.C4.Nat.up(32n, 1n), hb, Sk.p2.up(9n, 32n, {==})))
  Equal.trans(Bool, Nat.is_lt(0n, U32.to_nat((k + e : U32))), Nat.is_lt(0n, Nat.add(U32.to_nat(k), U32.to_nat(e))), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(0n, z), U32.to_nat((k + e : U32)), Nat.add(U32.to_nat(k), U32.to_nat(e)), s), POSL(U32.to_nat(k), U32.to_nat(e), hk))

def ultn(+a: U32, +b: U32, +h: {U32.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), U32.is_lt(a, b), True{}, Tb.u.lt(a, b), h)

# T < 1 + L and 0 < n give T < n + L
def LA(n: Nat, +L: Nat, +T: Nat, +hn: {Nat.is_lt(0n, n) == True{} : Bool}, +h: {Nat.is_lt(T, 1n+L) == True{} : Bool}) -> {Nat.is_lt(T, Nat.add(n, L)) == True{} : Bool}:
  match n:
    case 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(T, Nat.add(0n, L)) == True{} : Bool}, hn)
    case 1n+(+m):
      Nt.le.trans(T, L, Nat.add(m, L), h, Nt.le.addl(m, L))

# a repeat of N (positive) then R
def RB(+N: Nat, +v: U32, +R: List<&2, U32>, +T: Nat, +hn: {Nat.is_lt(0n, N) == True{} : Bool}, +h: {Nat.is_lt(T, 1n+Pk.lenn(R)) == True{} : Bool}) -> {Nat.is_lt(1n+T, 1n+Pk.lenn(H.napp(H.rep(N, v), R))) == True{} : Bool}:
  +e = Equal.trans(Nat, Pk.lenn(H.napp(H.rep(N, v), R)), Nat.add(Pk.lenn(H.rep(N, v)), Pk.lenn(R)), Nat.add(N, Pk.lenn(R)), lenn.napp(H.rep(N, v), R),
    Equal.cong(Nat, Nat, z => Nat.add(z, Pk.lenn(R)), Pk.lenn(H.rep(N, v)), N, lenn.rep(N, v)))
  Equal.trans(Bool, Nat.is_lt(1n+T, 1n+Pk.lenn(H.napp(H.rep(N, v), R))), Nat.is_lt(1n+T, 1n+Nat.add(N, Pk.lenn(R))), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(1n+T, 1n+z), Pk.lenn(H.napp(H.rep(N, v), R)), Nat.add(N, Pk.lenn(R)), e), LA(N, Pk.lenn(R), T, hn, h))

# one token, by its symbol's class
def RLB(c1: Bool, c2: Bool, c3: Bool, +s: U32, +e: U32, +eb: U32, +t: List<&2, D.Tok>, +p: U32,
    +hw: {Bool.pick(Bool, c1, Bool.and(U32.is_eq(e, 0), U32.is_eq(eb, 0)), Bool.pick(Bool, c2, Bool.and(U32.is_eq(eb, 2), U32.is_lt(e, 4)), Bool.pick(Bool, c3, Bool.and(U32.is_eq(eb, 3), U32.is_lt(e, 8)), Bool.and(U32.is_eq(s, 18), Bool.and(U32.is_eq(eb, 7), U32.is_lt(e, 128)))))) == True{} : Bool},
    +i1: {Nat.is_lt(FC.lent(t), 1n+Pk.lenn(H.rld(t, s))) == True{} : Bool}, +i2: {Nat.is_lt(FC.lent(t), 1n+Pk.lenn(H.rld(t, p))) == True{} : Bool}, +i3: {Nat.is_lt(FC.lent(t), 1n+Pk.lenn(H.rld(t, 0))) == True{} : Bool})
    -> {Nat.is_lt(1n+FC.lent(t), 1n+Pk.lenn(Bool.pick(List<&2, U32>, c1, Con{s, H.rld(t, s)}, Bool.pick(List<&2, U32>, c2, H.napp(H.rep(U32.to_nat((3 + e : U32)), p), H.rld(t, p)), Bool.pick(List<&2, U32>, c3, H.napp(H.rep(U32.to_nat((3 + e : U32)), 0), H.rld(t, 0)), H.napp(H.rep(U32.to_nat((11 + e : U32)), 0), H.rld(t, 0))))))) == True{} : Bool}:
  match c1 c2 c3:
    case True{} c2 c3:
      i1
    case False{} True{} c3:
      +he = ultn(e, 4, Arr.BP.and.r(U32.is_eq(eb, 2), U32.is_lt(e, 4), hw))
      +hb = L.lt.trans(3n+U32.to_nat(e), 7n, Arr.AR.P2(9n), he, {==})
      RB(U32.to_nat((3 + e : U32)), p, H.rld(t, p), FC.lent(t), PADD(3, e, {==}, hb), i2)
    case False{} False{} True{}:
      +he = ultn(e, 8, Arr.BP.and.r(U32.is_eq(eb, 3), U32.is_lt(e, 8), hw))
      +hb = L.lt.trans(3n+U32.to_nat(e), 11n, Arr.AR.P2(9n), he, {==})
      RB(U32.to_nat((3 + e : U32)), 0, H.rld(t, 0), FC.lent(t), PADD(3, e, {==}, hb), i3)
    case False{} False{} False{}:
      +h2 = Arr.BP.and.r(U32.is_eq(s, 18), Bool.and(U32.is_eq(eb, 7), U32.is_lt(e, 128)), hw)
      +he = ultn(e, 128, Arr.BP.and.r(U32.is_eq(eb, 7), U32.is_lt(e, 128), h2))
      +hb = L.lt.trans(11n+U32.to_nat(e), 139n, Arr.AR.P2(9n), he, {==})
      RB(U32.to_nat((11 + e : U32)), 0, H.rld(t, 0), FC.lent(t), PADD(11, e, {==}, hb), i3)

# well-formed run-length tokens emit at least as many lengths as there are tokens
def RLEN(T: List<&2, D.Tok>, +p: U32, +hw: {H.allwf(T) == True{} : Bool}) -> {Nat.is_lt(FC.lent(T), 1n+Pk.lenn(H.rld(T, p))) == True{} : Bool}:
  match T:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      match h:
        case D.Tok{+s, +e, +eb, +ds, +dx, +db}:
          +h1 = Arr.BP.and.l(H.wf1(D.Tok{s, e, eb, ds, dx, db}), H.allwf(t), hw)
          +ht = Arr.BP.and.r(H.wf1(D.Tok{s, e, eb, ds, dx, db}), H.allwf(t), hw)
          RLB(U32.is_lt(s, 16), U32.is_eq(s, 16), U32.is_eq(s, 17), s, e, eb, t, p, h1, RLEN(t, s, ht), RLEN(t, p, ht), RLEN(t, 0, ht))

# The run-length tokens decode to the whole code length table (ENC on
# df_4's lengths), stated once: the conversions that unfold ALLt and CTK
# cost seconds each, so every user goes through ENCK.
# ALLt and SN unfolded, once each
def ALLtE(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {E2.ALLt(FL, FD) == H.Tr(9n, H.spf(U32.to_nat(ED.HDv(FD)), 9n, ED.DLt(FD), H.spf(U32.to_nat(ED.HLv(FL)), 9n, ED.LLt(FL), [], 0n), 0n)) : Arr.D.BT}:
  Equal.sym(Arr.D.BT, H.Tr(9n, H.spf(U32.to_nat(ED.HDv(FD)), 9n, ED.DLt(FD), H.spf(U32.to_nat(ED.HLv(FL)), 9n, ED.LLt(FL), [], 0n), 0n)), E2.ALLt(FL, FD), E2.allt.u(FL, FD))

def SNE(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {ED.SN(FL, FD) == Nat.add(U32.to_nat(ED.HLv(FL)), U32.to_nat(ED.HDv(FD))) : Nat}:
  Equal.sym(Nat, Nat.add(U32.to_nat(ED.HLv(FL)), U32.to_nat(ED.HDv(FD))), ED.SN(FL, FD), ED.SN.eq(FL, FD))

def PERF9(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {Arr.AR.perf(9n, E2.ALLt(FL, FD)) == True{} : Bool}:
  Equal.trans(Bool, Arr.AR.perf(9n, E2.ALLt(FL, FD)), Arr.AR.perf(9n, H.Tr(9n, H.spf(U32.to_nat(ED.HDv(FD)), 9n, ED.DLt(FD), H.spf(U32.to_nat(ED.HLv(FL)), 9n, ED.LLt(FL), [], 0n), 0n))), True{},
    Equal.cong(Arr.D.BT, Bool, z => Arr.AR.perf(9n, z), E2.ALLt(FL, FD), H.Tr(9n, H.spf(U32.to_nat(ED.HDv(FD)), 9n, ED.DLt(FD), H.spf(U32.to_nat(ED.HLv(FL)), 9n, ED.LLt(FL), [], 0n), 0n)), ALLtE(FL, FD)),
    H.Tr.perf(9n, H.spf(U32.to_nat(ED.HDv(FD)), 9n, ED.DLt(FD), H.spf(U32.to_nat(ED.HLv(FL)), 9n, ED.LLt(FL), [], 0n), 0n)))

# the whole table's first SN lengths are the literal then the distance lengths
def SEGN(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {H.seg(9n, E2.ALLt(FL, FD), 0n, ED.SN(FL, FD)) == H.napp(H.seg(9n, ED.LLt(FL), 0n, U32.to_nat(ED.HLv(FL))), H.seg(9n, ED.DLt(FD), 0n, U32.to_nat(ED.HDv(FD)))) : List<&2, U32>}:
  +hb = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(ED.HLv(FL)), U32.to_nat(ED.HDv(FD))), 1n+Arr.AR.P2(9n)), Nat.is_lt(ED.SN(FL, FD), 1n+Arr.AR.P2(9n)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Arr.AR.P2(9n)), Nat.add(U32.to_nat(ED.HLv(FL)), U32.to_nat(ED.HDv(FD))), ED.SN(FL, FD), Equal.sym(Nat, ED.SN(FL, FD), Nat.add(U32.to_nat(ED.HLv(FL)), U32.to_nat(ED.HDv(FD))), SNE(FL, FD))), ED.SN.q9(FL, FD))
  Equal.trans(List<&2, U32>, H.seg(9n, E2.ALLt(FL, FD), 0n, ED.SN(FL, FD)), H.seg(9n, H.Tr(9n, H.spf(U32.to_nat(ED.HDv(FD)), 9n, ED.DLt(FD), H.spf(U32.to_nat(ED.HLv(FL)), 9n, ED.LLt(FL), [], 0n), 0n)), 0n, ED.SN(FL, FD)), H.napp(H.seg(9n, ED.LLt(FL), 0n, U32.to_nat(ED.HLv(FL))), H.seg(9n, ED.DLt(FD), 0n, U32.to_nat(ED.HDv(FD)))),
    Equal.cong(Arr.D.BT, List<&2, U32>, z => H.seg(9n, z, 0n, ED.SN(FL, FD)), E2.ALLt(FL, FD), H.Tr(9n, H.spf(U32.to_nat(ED.HDv(FD)), 9n, ED.DLt(FD), H.spf(U32.to_nat(ED.HLv(FL)), 9n, ED.LLt(FL), [], 0n), 0n)), ALLtE(FL, FD)),
    Equal.trans(List<&2, U32>, H.seg(9n, H.Tr(9n, H.spf(U32.to_nat(ED.HDv(FD)), 9n, ED.DLt(FD), H.spf(U32.to_nat(ED.HLv(FL)), 9n, ED.LLt(FL), [], 0n), 0n)), 0n, ED.SN(FL, FD)), H.seg(9n, H.Tr(9n, H.spf(U32.to_nat(ED.HDv(FD)), 9n, ED.DLt(FD), H.spf(U32.to_nat(ED.HLv(FL)), 9n, ED.LLt(FL), [], 0n), 0n)), 0n, Nat.add(U32.to_nat(ED.HLv(FL)), U32.to_nat(ED.HDv(FD)))), H.napp(H.seg(9n, ED.LLt(FL), 0n, U32.to_nat(ED.HLv(FL))), H.seg(9n, ED.DLt(FD), 0n, U32.to_nat(ED.HDv(FD)))),
      Equal.cong(Nat, List<&2, U32>, z => H.seg(9n, H.Tr(9n, H.spf(U32.to_nat(ED.HDv(FD)), 9n, ED.DLt(FD), H.spf(U32.to_nat(ED.HLv(FL)), 9n, ED.LLt(FL), [], 0n), 0n)), 0n, z), ED.SN(FL, FD), Nat.add(U32.to_nat(ED.HLv(FL)), U32.to_nat(ED.HDv(FD))), SNE(FL, FD)),
      H.ALLSEG(9n, ED.LLt(FL), 9n, ED.DLt(FD), U32.to_nat(ED.HLv(FL)), U32.to_nat(ED.HDv(FD)), hb)))

def ENCR(+FL: Arr.D.BT, +FD: Arr.D.BT, +P: Nat, +hP: {S.p2(15n) == P : Nat}) -> {H.rld(D.trev(H.retoks(D.re_loop(U32.to_nat(ED.TOT(FL, FD)), D.Re{Arr.AR.toArr(E2.ALLt(FL, FD)), [], Array.new(U32, 5n, 0), 0, True{}}, ED.TOT(FL, FD))), []), 0) == H.seg(9n, E2.ALLt(FL, FD), 0n, U32.to_nat(ED.TOT(FL, FD))) : List<&2, U32>}:
  H.ENC(9n, {==}, E2.ALLt(FL, FD), PERF9(FL, FD), Array.new(U32, 5n, 0), ED.TOT(FL, FD), E2.tot.p9(FL, FD), ED.TOT.pos(FL, FD), H.seg.alll(U32.to_nat(ED.TOT(FL, FD)), 9n, E2.ALLt(FL, FD), 0n, E2.ALLt.allt(FL, FD, P, hP)))

def CTKE(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {E2.CTK(FL, FD) == H.retoks(D.re_loop(U32.to_nat(ED.TOT(FL, FD)), D.Re{Arr.AR.toArr(E2.ALLt(FL, FD)), [], Array.new(U32, 5n, 0), 0, True{}}, ED.TOT(FL, FD))) : List<&2, D.Tok>}:
  Equal.sym(List<&2, D.Tok>, H.retoks(D.re_loop(U32.to_nat(ED.TOT(FL, FD)), D.Re{Arr.AR.toArr(E2.ALLt(FL, FD)), [], Array.new(U32, 5n, 0), 0, True{}}, ED.TOT(FL, FD))), E2.CTK(FL, FD), E2.ctk.u(FL, FD))

def ENCK(+FL: Arr.D.BT, +FD: Arr.D.BT, +P: Nat, +hP: {S.p2(15n) == P : Nat}) -> {H.rld(D.trev(E2.CTK(FL, FD), []), 0) == H.seg(9n, E2.ALLt(FL, FD), 0n, U32.to_nat(ED.TOT(FL, FD))) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, H.rld(D.trev(E2.CTK(FL, FD), []), 0), H.rld(D.trev(H.retoks(D.re_loop(U32.to_nat(ED.TOT(FL, FD)), D.Re{Arr.AR.toArr(E2.ALLt(FL, FD)), [], Array.new(U32, 5n, 0), 0, True{}}, ED.TOT(FL, FD))), []), 0), H.seg(9n, E2.ALLt(FL, FD), 0n, U32.to_nat(ED.TOT(FL, FD))),
    Equal.cong(List<&2, D.Tok>, List<&2, U32>, x => H.rld(D.trev(x, []), 0), E2.CTK(FL, FD), H.retoks(D.re_loop(U32.to_nat(ED.TOT(FL, FD)), D.Re{Arr.AR.toArr(E2.ALLt(FL, FD)), [], Array.new(U32, 5n, 0), 0, True{}}, ED.TOT(FL, FD))), CTKE(FL, FD)), ENCR(FL, FD, P, hP))

# Exported: fewer than 512 run-length tokens (DF1's hnT)
def HNT9(+FL: Arr.D.BT, +FD: Arr.D.BT, +P: Nat, +hP: {S.p2(15n) == P : Nat}) -> {Nat.is_lt(FC.lent(E2.CTK(FL, FD)), Arr.AR.P2(9n)) == True{} : Bool}:
  +C = E2.CTK(FL, FD)
  +T = D.trev(E2.CTK(FL, FD), [])
  +N = U32.to_nat(ED.TOT(FL, FD))
  +eT = Equal.trans(Nat, FC.lent(T), Nat.add(FC.lent(C), 0n), FC.lent(C), lent.trev0(C), Arr.C4.Nat.add_zero(FC.lent(C)))
  +hr = RLEN(T, 0, E2.CTK.wf(FL, FD, P, hP))
  +eR = ENCK(FL, FD, P, hP)
  +eN = Equal.trans(Nat, Pk.lenn(H.rld(T, 0)), Pk.lenn(H.seg(9n, E2.ALLt(FL, FD), 0n, N)), N, Equal.cong(List<&2, U32>, Nat, z => Pk.lenn(z), H.rld(T, 0), H.seg(9n, E2.ALLt(FL, FD), 0n, N), eR), lenn.seg(9n, E2.ALLt(FL, FD), N, 0n))
  +h1 = Equal.trans(Bool, Nat.is_lt(FC.lent(C), 1n+N), Nat.is_lt(FC.lent(T), 1n+N), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+N), FC.lent(C), FC.lent(T), Equal.sym(Nat, FC.lent(T), FC.lent(C), eT)),
    Equal.trans(Bool, Nat.is_lt(FC.lent(T), 1n+N), Nat.is_lt(FC.lent(T), 1n+Pk.lenn(H.rld(T, 0))), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(FC.lent(T), 1n+z), N, Pk.lenn(H.rld(T, 0)), Equal.sym(Nat, Pk.lenn(H.rld(T, 0)), N, eN)), hr))
  C2.lelt(FC.lent(C), N, Arr.AR.P2(9n), h1, E2.tot.p9(FL, FD))

# The lengths the tokens decode to
# --------------------------------

def LUMT(xs: List<&2, U32>) -> {Hy.LU(HF.mt(xs)) == xs : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      Equal.trans(List<&2, U32>, Con{U32.from_nat(U32.to_nat(x)), Hy.LU(HF.mt(r))}, Con{x, Hy.LU(HF.mt(r))}, Con{x, r},
        Equal.cong(U32, List<&2, U32>, z => Con{z, Hy.LU(HF.mt(r))}, U32.from_nat(U32.to_nat(x)), x, L0l.fn.tn(x)),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{x, z}, Hy.LU(HF.mt(r)), r, LUMT(r)))

def eq.refl(x: Nat) -> {Nat.is_eq(x, x) == True{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+(+p):
      eq.refl(p)

def UEQR(+x: U32) -> {U32.is_eq(x, x) == True{} : Bool}:
  Equal.trans(Bool, U32.is_eq(x, x), Nat.is_eq(U32.to_nat(x), U32.to_nat(x)), True{}, Equal.sym(Bool, Nat.is_eq(U32.to_nat(x), U32.to_nat(x)), U32.is_eq(x, x), Tb.u.eq(x, x)), eq.refl(U32.to_nat(x)))

def LUR(xs: List<&2, U32>) -> {Hy.lueq(xs, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      Arr.BP.and.mk(U32.is_eq(x, x), Hy.lueq(r, r), UEQR(x), LUR(r))

def LUEQ(+A: List<&2, U32>, +B: List<&2, U32>, +X: List<&2, U32>, +eA: {A == X : List<&2, U32>}, +eB: {B == X : List<&2, U32>}) -> {Hy.lueq(A, B) == True{} : Bool}:
  Equal.trans(Bool, Hy.lueq(A, B), Hy.lueq(X, B), True{}, Equal.cong(List<&2, U32>, Bool, z => Hy.lueq(z, B), A, X, eA),
    Equal.trans(Bool, Hy.lueq(X, B), Hy.lueq(X, X), True{}, Equal.cong(List<&2, U32>, Bool, z => Hy.lueq(X, z), B, X, eB), LUR(X)))

# the run-length tokens decode to the sent lengths, as U32s
def RLD(+FL: Arr.D.BT, +FD: Arr.D.BT, +P: Nat, +hP: {S.p2(15n) == P : Nat}) -> {H.rld(Hy.rtks(E.rts(D.trev(E2.CTK(FL, FD), []))), 0) == H.napp(H.seg(9n, ED.LLt(FL), 0n, U32.to_nat(ED.HLv(FL))), H.seg(9n, ED.DLt(FD), 0n, U32.to_nat(ED.HDv(FD)))) : List<&2, U32>}:
  +T = D.trev(E2.CTK(FL, FD), [])
  +N = U32.to_nat(ED.TOT(FL, FD))
  +HL = U32.to_nat(ED.HLv(FL))
  +HD = U32.to_nat(ED.HDv(FD))
  +eR = ENCK(FL, FD, P, hP)
  Equal.trans(List<&2, U32>, H.rld(Hy.rtks(E.rts(T)), 0), H.rld(T, 0), H.napp(H.seg(9n, ED.LLt(FL), 0n, HL), H.seg(9n, ED.DLt(FD), 0n, HD)), BS.rld.rt(T, 0),
    Equal.trans(List<&2, U32>, H.rld(T, 0), H.seg(9n, E2.ALLt(FL, FD), 0n, N), H.napp(H.seg(9n, ED.LLt(FL), 0n, HL), H.seg(9n, ED.DLt(FD), 0n, HD)), eR,
      Equal.trans(List<&2, U32>, H.seg(9n, E2.ALLt(FL, FD), 0n, N), H.seg(9n, E2.ALLt(FL, FD), 0n, ED.SN(FL, FD)), H.napp(H.seg(9n, ED.LLt(FL), 0n, HL), H.seg(9n, ED.DLt(FD), 0n, HD)),
        Equal.cong(Nat, List<&2, U32>, z => H.seg(9n, E2.ALLt(FL, FD), 0n, z), N, ED.SN(FL, FD), ED.TOT.n(FL, FD)),
        SEGN(FL, FD))))

# the sent lengths as U32s: generically, then LITs / DSTs unfolded once each
def LUSG(+A: List<&2, U32>, +B: List<&2, U32>) -> {H.napp(Hy.LU(HF.mt(A)), Hy.LU(HF.mt(B))) == H.napp(A, B) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, H.napp(Hy.LU(HF.mt(A)), Hy.LU(HF.mt(B))), H.napp(A, Hy.LU(HF.mt(B))), H.napp(A, B),
    Equal.cong(List<&2, U32>, List<&2, U32>, z => H.napp(z, Hy.LU(HF.mt(B))), Hy.LU(HF.mt(A)), A, LUMT(A)),
    Equal.cong(List<&2, U32>, List<&2, U32>, z => H.napp(A, z), Hy.LU(HF.mt(B)), B, LUMT(B)))

def LITsE(+FL: Arr.D.BT) -> {E4.LITs(FL) == HF.mt(H.seg(9n, ED.LLt(FL), 0n, U32.to_nat(ED.HLv(FL)))) : List<&2, Nat>}:
  E4.LIT.sd(FL)

def DSTsE(+FD: Arr.D.BT) -> {E4.DSTs(FD) == HF.mt(H.seg(9n, ED.DLt(FD), 0n, U32.to_nat(ED.HDv(FD)))) : List<&2, Nat>}:
  {==}

def LUS(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {H.napp(Hy.LU(E4.LITs(FL)), Hy.LU(E4.DSTs(FD))) == H.napp(H.seg(9n, ED.LLt(FL), 0n, U32.to_nat(ED.HLv(FL))), H.seg(9n, ED.DLt(FD), 0n, U32.to_nat(ED.HDv(FD)))) : List<&2, U32>}:
  +A = H.seg(9n, ED.LLt(FL), 0n, U32.to_nat(ED.HLv(FL)))
  +B = H.seg(9n, ED.DLt(FD), 0n, U32.to_nat(ED.HDv(FD)))
  Equal.trans(List<&2, U32>, H.napp(Hy.LU(E4.LITs(FL)), Hy.LU(E4.DSTs(FD))), H.napp(Hy.LU(HF.mt(A)), Hy.LU(E4.DSTs(FD))), H.napp(A, B),
    Equal.cong(List<&2, Nat>, List<&2, U32>, z => H.napp(Hy.LU(z), Hy.LU(E4.DSTs(FD))), E4.LITs(FL), HF.mt(A), LITsE(FL)),
    Equal.trans(List<&2, U32>, H.napp(Hy.LU(HF.mt(A)), Hy.LU(E4.DSTs(FD))), H.napp(Hy.LU(HF.mt(A)), Hy.LU(HF.mt(B))), H.napp(A, B),
      Equal.cong(List<&2, Nat>, List<&2, U32>, z => H.napp(Hy.LU(HF.mt(A)), Hy.LU(z)), E4.DSTs(FD), HF.mt(B), DSTsE(FD)),
      LUSG(A, B)))

# Exported: OKD's hld
def HLD(+FL: Arr.D.BT, +FD: Arr.D.BT, +P: Nat, +hP: {S.p2(15n) == P : Nat}) -> {Hy.lueq(H.rld(Hy.rtks(E.rts(D.trev(E2.CTK(FL, FD), []))), 0), H.napp(Hy.LU(E4.LITs(FL)), Hy.LU(E4.DSTs(FD)))) == True{} : Bool}:
  LUEQ(H.rld(Hy.rtks(E.rts(D.trev(E2.CTK(FL, FD), []))), 0), H.napp(Hy.LU(E4.LITs(FL)), Hy.LU(E4.DSTs(FD))), H.napp(H.seg(9n, ED.LLt(FL), 0n, U32.to_nat(ED.HLv(FL))), H.seg(9n, ED.DLt(FD), 0n, U32.to_nat(ED.HDv(FD)))), RLD(FL, FD, P, hP), LUS(FL, FD))
