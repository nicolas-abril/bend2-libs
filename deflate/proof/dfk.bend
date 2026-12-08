# DFH from DF1, part 1: the token facts df_1 needs, from the LZ77 layer's
# model store (lzs.bend's TS): every token of a valid block is well formed
# (tkws), its symbols are counted (tkcs, h256: the symbol counts are the
# frequencies by definition), the token words hold the tokens (tkm), the
# count is the list's length. See PROOF-PLAN.md (DFH).
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ./lz77.bend as L
import ./lzc.bend as C
import ./lzp.bend as P
import ./lzs.bend as S
import ./tables.bend as Tb
import ./stream.bend as St
import ./hufflens.bend as HF
import ./henc.bend as HE
import ./encblock.bend as E
import ./encdisp.bend as ED
import ./encdisp2.bend as E2
import ./chunks2.bend as C2
import ../deflate.bend as D
import ../../proof-kit/nat.bend as Nt

# Counts
# ------

# the number of tokens
def kn(ks: List<&2, P.TkM>) -> Nat:
  match ks:
    case Nil{}:
      0n
    case Con{k, r}:
      1n+kn(r)

def b2n(c: Bool) -> Nat:
  match c:
    case True{}:
      1n
    case False{}:
      0n

# how many tokens have literal/length symbol X
def cnt(ks: List<&2, P.TkM>, +X: Nat) -> Nat:
  match ks:
    case Nil{}:
      0n
    case Con{+k, +r}:
      Nat.add(b2n(Nat.is_eq(X, U32.to_nat(S.ksym(k)))), cnt(r, X))

# a token's distance count at X
def dcn(k: P.TkM, +X: Nat) -> Nat:
  match k:
    case P.TML{b}:
      0n
    case P.TMC{l, +dd}:
      b2n(Nat.is_eq(X, U32.to_nat(Tb.dc(dd))))

# how many copies have distance code X
def cntd(ks: List<&2, P.TkM>, +X: Nat) -> Nat:
  match ks:
    case Nil{}:
      0n
    case Con{+k, +r}:
      Nat.add(dcn(k, X), cntd(r, X))

def b2n.le(c: Bool) -> {Nat.is_lt(b2n(c), 2n) == True{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

# V <= W gives b + V <= 1 + W
def addb(c: Bool, +V: Nat, +W: Nat, h: {Nat.is_lt(V, 1n+W) == True{} : Bool}) -> {Nat.is_lt(Nat.add(b2n(c), V), 2n+W) == True{} : Bool}:
  match c:
    case True{}:
      h
    case False{}:
      Arr.V.Lt.succ(V, 1n+W, h)

def addd(k: P.TkM, +X: Nat, +V: Nat, +W: Nat, h: {Nat.is_lt(V, 1n+W) == True{} : Bool}) -> {Nat.is_lt(Nat.add(dcn(k, X), V), 2n+W) == True{} : Bool}:
  match k:
    case P.TML{b}:
      Arr.V.Lt.succ(V, 1n+W, h)
    case P.TMC{l, +dd}:
      addb(Nat.is_eq(X, U32.to_nat(Tb.dc(dd))), V, W, h)

def CLE(ks: List<&2, P.TkM>, +X: Nat) -> {Nat.is_lt(cnt(ks, X), 1n+kn(ks)) == True{} : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +r}:
      addb(Nat.is_eq(X, U32.to_nat(S.ksym(k))), cnt(r, X), kn(r), CLE(r, X))

def CLD(ks: List<&2, P.TkM>, +X: Nat) -> {Nat.is_lt(cntd(ks, X), 1n+kn(ks)) == True{} : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +r}:
      addd(k, X, cntd(r, X), kn(r), CLD(r, X))

# 0 < V gives 0 < b + V
def POS(b: Nat, +V: Nat, h: {Nat.is_lt(0n, V) == True{} : Bool}) -> {Nat.is_lt(0n, Nat.add(b, V)) == True{} : Bool}:
  match b:
    case 0n:
      h
    case 1n+(+p):
      {==}

def eq.refl(x: Nat) -> {Nat.is_eq(x, x) == True{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+(+p):
      eq.refl(p)

# One bump
# --------

# entry X after entry Y went up by one (no wrap below Bd(dB))
def FLS(c: Bool, +d: Nat, +F: Arr.D.BT, +hF: {Arr.AR.perf(d, F) == True{} : Bool}, +X: Nat, +Y: Nat, +hX: {Nat.is_lt(X, Arr.AR.P2(d)) == True{} : Bool}, +hY: {Nat.is_lt(Y, Arr.AR.P2(d)) == True{} : Bool}, +ec: {Nat.is_eq(X, Y) == c : Bool},
    +V: Nat, +eV: {U32.to_nat(Arr.AR.A.at(d, F, X)) == V : Nat}, +dB: Nat, +h2: {Nat.is_lt(2n+dB, 32n) == True{} : Bool}, +hb: {Nat.is_lt(1n+V, Lk.Bd(dB)) == True{} : Bool})
    -> {U32.to_nat(Arr.AR.A.at(d, Arr.AR.A.put(d, F, Y, (Arr.AR.A.at(d, F, Y) + 1 : U32)), X)) == Nat.add(b2n(c), V) : Nat}:
  match c:
    case True{}:
      +eXY = Tb.eqn(X, Y, ec)
      +v = (Arr.AR.A.at(d, F, Y) + 1 : U32)
      +eV2 = Equal.trans(Nat, U32.to_nat(Arr.AR.A.at(d, F, Y)), U32.to_nat(Arr.AR.A.at(d, F, X)), V, Equal.cong(Nat, Nat, z => U32.to_nat(Arr.AR.A.at(d, F, z)), Y, X, Equal.sym(Nat, X, Y, eXY)), eV)
      Equal.trans(Nat, U32.to_nat(Arr.AR.A.at(d, Arr.AR.A.put(d, F, Y, v), X)), U32.to_nat(Arr.AR.A.at(d, Arr.AR.A.put(d, F, Y, v), Y)), 1n+V,
        Equal.cong(Nat, Nat, z => U32.to_nat(Arr.AR.A.at(d, Arr.AR.A.put(d, F, Y, v), z)), X, Y, eXY),
        Equal.trans(Nat, U32.to_nat(Arr.AR.A.at(d, Arr.AR.A.put(d, F, Y, v), Y)), U32.to_nat(v), 1n+V,
          Equal.cong(U32, Nat, z => U32.to_nat(z), Arr.AR.A.at(d, Arr.AR.A.put(d, F, Y, v), Y), v, Arr.AR.at.put.same(d, F, Y, v, hF)),
          Lk.succ.ok(dB, h2, Arr.AR.A.at(d, F, Y), V, eV2, hb)))
    case False{}:
      +v = (Arr.AR.A.at(d, F, Y) + 1 : U32)
      Equal.trans(Nat, U32.to_nat(Arr.AR.A.at(d, Arr.AR.A.put(d, F, Y, v), X)), U32.to_nat(Arr.AR.A.at(d, F, X)), V,
        Equal.cong(U32, Nat, z => U32.to_nat(z), Arr.AR.A.at(d, Arr.AR.A.put(d, F, Y, v), X), Arr.AR.A.at(d, F, X), Arr.AR.at.put.other(d, F, Y, X, v, hF, hY, hX, ec)),
        eV)

# Symbols in range
# ----------------

def ltP8(+x: Nat, h: {Nat.is_lt(x, Arr.AR.P2(8n)) == True{} : Bool}) -> {Nat.is_lt(x, Arr.AR.P2(9n)) == True{} : Bool}:
  L.lt.trans(x, Arr.AR.P2(8n), Arr.AR.P2(9n), h, {==})

# a valid literal is a byte
def LB(+b: U32, +d: Nat, +t: Arr.D.BT, +I: Nat, +hk: {U32.is_eq(b, Pk.M.byte(d, t, I)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(b), Arr.AR.P2(8n)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(b), Arr.AR.P2(8n)), Nat.is_lt(U32.to_nat(Pk.M.byte(d, t, I)), Arr.AR.P2(8n)), True{},
    Equal.cong(U32, Bool, z => Nat.is_lt(U32.to_nat(z), Arr.AR.P2(8n)), b, Pk.M.byte(d, t, I), L.ueq(b, Pk.M.byte(d, t, I), hk)),
    S.BY8(d, t, I))

# a valid token's parts
def kv3(+l: U32, +dd: U32, +d: Nat, +t: Arr.D.BT, +I: Nat, +hk: {S.kt(d, t, I, P.TMC{l, dd}) == True{} : Bool}) -> {Nat.is_lt(2n, U32.to_nat(l)) == True{} : Bool}:
  Arr.BP.and.l(Nat.is_lt(2n, U32.to_nat(l)), C.valid(d, t, I, 258n, l, dd), hk)

def kvv(+l: U32, +dd: U32, +d: Nat, +t: Arr.D.BT, +I: Nat, +hk: {S.kt(d, t, I, P.TMC{l, dd}) == True{} : Bool}) -> {C.valid(d, t, I, 258n, l, dd) == True{} : Bool}:
  Arr.BP.and.r(Nat.is_lt(2n, U32.to_nat(l)), C.valid(d, t, I, 258n, l, dd), hk)

def kv0(+l: U32, +dd: U32, +d: Nat, +t: Arr.D.BT, +I: Nat, +hk: {S.kt(d, t, I, P.TMC{l, dd}) == True{} : Bool}) -> {Nat.is_lt(0n, U32.to_nat(dd)) == True{} : Bool}:
  +A0 = Nat.is_lt(0n, U32.to_nat(dd))
  +A1 = U32.is_le(dd, 32768)
  +A2 = Nat.is_lt(U32.to_nat(dd), 1n+I)
  +A3 = Nat.is_lt(U32.to_nat(l), 1n+258n)
  +A4 = L.eqrun(U32.to_nat(l), d, t, I, Nat.sub(I, U32.to_nat(dd)))
  Arr.BP.and.l(A0, Bool.and(A1, Bool.and(A2, Bool.and(A3, A4))), kvv(l, dd, d, t, I, hk))

def kv1(+l: U32, +dd: U32, +d: Nat, +t: Arr.D.BT, +I: Nat, +hk: {S.kt(d, t, I, P.TMC{l, dd}) == True{} : Bool}) -> {U32.is_le(dd, 32768) == True{} : Bool}:
  +A0 = Nat.is_lt(0n, U32.to_nat(dd))
  +A1 = U32.is_le(dd, 32768)
  +A2 = Nat.is_lt(U32.to_nat(dd), 1n+I)
  +A3 = Nat.is_lt(U32.to_nat(l), 1n+258n)
  +A4 = L.eqrun(U32.to_nat(l), d, t, I, Nat.sub(I, U32.to_nat(dd)))
  Arr.BP.and.l(A1, Bool.and(A2, Bool.and(A3, A4)), Arr.BP.and.r(A0, Bool.and(A1, Bool.and(A2, Bool.and(A3, A4))), kvv(l, dd, d, t, I, hk)))

def kv8(+l: U32, +dd: U32, +d: Nat, +t: Arr.D.BT, +I: Nat, +hk: {S.kt(d, t, I, P.TMC{l, dd}) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(l), 259n) == True{} : Bool}:
  +A0 = Nat.is_lt(0n, U32.to_nat(dd))
  +A1 = U32.is_le(dd, 32768)
  +A2 = Nat.is_lt(U32.to_nat(dd), 1n+I)
  +A3 = Nat.is_lt(U32.to_nat(l), 1n+258n)
  +A4 = L.eqrun(U32.to_nat(l), d, t, I, Nat.sub(I, U32.to_nat(dd)))
  +v1 = Arr.BP.and.r(A0, Bool.and(A1, Bool.and(A2, Bool.and(A3, A4))), kvv(l, dd, d, t, I, hk))
  +v2 = Arr.BP.and.r(A1, Bool.and(A2, Bool.and(A3, A4)), v1)
  Arr.BP.and.l(A3, A4, Arr.BP.and.r(A2, Bool.and(A3, A4), v2))

# the literal/length symbol of a valid token is below 512
def KSY(k: P.TkM, +d: Nat, +t: Arr.D.BT, +I: Nat, +hk: {S.kt(d, t, I, k) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(S.ksym(k)), Arr.AR.P2(9n)) == True{} : Bool}:
  match k:
    case P.TML{+b}:
      ltP8(U32.to_nat(b), LB(b, d, t, I, hk))
    case P.TMC{+l, +dd}:
      S.LSYM(l, kv3(l, dd, d, t, I, hk), kv8(l, dd, d, t, I, hk))

# a valid copy's distance code is below 32
def KDC(+l: U32, +dd: U32, +d: Nat, +t: Arr.D.BT, +I: Nat, +hD: {Tb.chk(Tb.KD{}, U32.to_nat(32768), 1) == True{} : Bool}, +hk: {S.kt(d, t, I, P.TMC{l, dd}) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(Tb.dc(dd)), Arr.AR.P2(5n)) == True{} : Bool}:
  S.LDC(dd, hD, kv0(l, dd, d, t, I, hk), kv1(l, dd, d, t, I, hk))

# The count trees
# ---------------

# the literal/length counts are the counts (while they fit)
def FLC(ks: List<&2, P.TkM>, +X: Nat, +hX: {Nat.is_lt(X, Arr.AR.P2(9n)) == True{} : Bool}, +d: Nat, +t: Arr.D.BT, +B: Nat, +hv: {S.kv(d, t, B, ks) == True{} : Bool}, +dB: Nat, +h2: {Nat.is_lt(2n+dB, 32n) == True{} : Bool}, +hK: {Nat.is_lt(kn(ks), Lk.Bd(dB)) == True{} : Bool})
    -> {U32.to_nat(Arr.AR.A.at(9n, S.flt(ks), X)) == cnt(ks, X) : Nat}:
  match ks:
    case Nil{}:
      Equal.cong(U32, Nat, z => U32.to_nat(z), Arr.AR.A.at(9n, Pk.Zt(9n), X), 0, Pk.Zt.at(9n, X))
    case Con{+k, +r}:
      +I = S.kend(B, r)
      +hr = Arr.BP.and.l(S.kv(d, t, B, r), S.kt(d, t, I, k), hv)
      +hk = Arr.BP.and.r(S.kv(d, t, B, r), S.kt(d, t, I, k), hv)
      +Y = U32.to_nat(S.ksym(k))
      +hKr = Tb.lt.pred(kn(r), Lk.Bd(dB), hK)
      +ih = FLC(r, X, hX, d, t, B, hr, dB, h2, hKr)
      +hb = Nt.lelt(1n+cnt(r, X), 1n+kn(r), Lk.Bd(dB), CLE(r, X), hK)
      FLS(Nat.is_eq(X, Y), 9n, S.flt(r), S.FLP(r), X, Y, hX, KSY(k, d, t, I, hk), {==}, cnt(r, X), ih, dB, h2, hb)

# the distance counts likewise
def FDS(k: P.TkM, +F: Arr.D.BT, +hF: {Arr.AR.perf(5n, F) == True{} : Bool}, +X: Nat, +hX: {Nat.is_lt(X, Arr.AR.P2(5n)) == True{} : Bool}, +d: Nat, +t: Arr.D.BT, +I: Nat, +hD: {Tb.chk(Tb.KD{}, U32.to_nat(32768), 1) == True{} : Bool}, +hk: {S.kt(d, t, I, k) == True{} : Bool},
    +V: Nat, +eV: {U32.to_nat(Arr.AR.A.at(5n, F, X)) == V : Nat}, +dB: Nat, +h2: {Nat.is_lt(2n+dB, 32n) == True{} : Bool}, +hb: {Nat.is_lt(1n+V, Lk.Bd(dB)) == True{} : Bool})
    -> {U32.to_nat(Arr.AR.A.at(5n, S.fdd(k, F), X)) == Nat.add(dcn(k, X), V) : Nat}:
  match k:
    case P.TML{+b}:
      eV
    case P.TMC{+l, +dd}:
      +Y = U32.to_nat(Tb.dc(dd))
      FLS(Nat.is_eq(X, Y), 5n, F, hF, X, Y, hX, KDC(l, dd, d, t, I, hD, hk), {==}, V, eV, dB, h2, hb)

def FDC(ks: List<&2, P.TkM>, +X: Nat, +hX: {Nat.is_lt(X, Arr.AR.P2(5n)) == True{} : Bool}, +d: Nat, +t: Arr.D.BT, +B: Nat, +hD: {Tb.chk(Tb.KD{}, U32.to_nat(32768), 1) == True{} : Bool}, +hv: {S.kv(d, t, B, ks) == True{} : Bool}, +dB: Nat, +h2: {Nat.is_lt(2n+dB, 32n) == True{} : Bool}, +hK: {Nat.is_lt(kn(ks), Lk.Bd(dB)) == True{} : Bool})
    -> {U32.to_nat(Arr.AR.A.at(5n, S.fdt(ks), X)) == cntd(ks, X) : Nat}:
  match ks:
    case Nil{}:
      Equal.cong(U32, Nat, z => U32.to_nat(z), Arr.AR.A.at(5n, Pk.Zt(5n), X), 0, Pk.Zt.at(5n, X))
    case Con{+k, +r}:
      +I = S.kend(B, r)
      +hr = Arr.BP.and.l(S.kv(d, t, B, r), S.kt(d, t, I, k), hv)
      +hk = Arr.BP.and.r(S.kv(d, t, B, r), S.kt(d, t, I, k), hv)
      +hKr = Tb.lt.pred(kn(r), Lk.Bd(dB), hK)
      +ih = FDC(r, X, hX, d, t, B, hD, hr, dB, h2, hKr)
      +hb = Nt.lelt(1n+cntd(r, X), 1n+kn(r), Lk.Bd(dB), CLD(r, X), hK)
      FDS(k, S.fdt(r), S.FDP(r), X, hX, d, t, I, hD, hk, cntd(r, X), ih, dB, h2, hb)

# Through two_live and the end-of-block bump
# -----------------------------------------

# two_live's bumps keep a positive entry positive
def TLP(few: Bool, +d: Nat, +F: Arr.D.BT, +hF: {Arr.AR.perf(d, F) == True{} : Bool}, +X: Nat, +hX: {Nat.is_lt(X, Arr.AR.P2(d)) == True{} : Bool}, +h0: {Nat.is_lt(U32.to_nat(0), Arr.AR.P2(d)) == True{} : Bool}, +h1: {Nat.is_lt(U32.to_nat(1), Arr.AR.P2(d)) == True{} : Bool},
    +W: Nat, +eW: {U32.to_nat(Arr.AR.A.at(d, F, X)) == W : Nat}, +dB: Nat, +h2: {Nat.is_lt(2n+dB, 32n) == True{} : Bool}, +hb: {Nat.is_lt(2n+W, Lk.Bd(dB)) == True{} : Bool}, +hp: {Nat.is_lt(0n, W) == True{} : Bool})
    -> {Nat.is_lt(0n, U32.to_nat(Arr.AR.A.at(d, ED.TLd(d, F, few), X))) == True{} : Bool}:
  match few:
    case False{}:
      Equal.trans(Bool, Nat.is_lt(0n, U32.to_nat(Arr.AR.A.at(d, F, X))), Nat.is_lt(0n, W), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(0n, z), U32.to_nat(Arr.AR.A.at(d, F, X)), W, eW), hp)
    case True{}:
      +Y0 = U32.to_nat(0)
      +Y1 = U32.to_nat(1)
      +F0 = Arr.AR.A.put(d, F, Y0, (Arr.AR.A.at(d, F, Y0) + 1 : U32))
      +hF0 = Arr.AR.perf.put(d, F, Y0, (Arr.AR.A.at(d, F, Y0) + 1 : U32), hF)
      +c0 = Nat.is_eq(X, Y0)
      +c1 = Nat.is_eq(X, Y1)
      +W1 = Nat.add(b2n(c0), W)
      +e0 = FLS(c0, d, F, hF, X, Y0, hX, h0, {==}, W, eW, dB, h2, Tb.lt.pred(1n+W, Lk.Bd(dB), hb))
      +hb1 = Nt.lelt(1n+W1, 2n+W, Lk.Bd(dB), addb(c0, W, W, Nt.le.refl(W)), hb)
      +e1 = FLS(c1, d, F0, hF0, X, Y1, hX, h1, {==}, W1, e0, dB, h2, hb1)
      Equal.trans(Bool, Nat.is_lt(0n, U32.to_nat(Arr.AR.A.at(d, Arr.AR.A.put(d, F0, Y1, (Arr.AR.A.at(d, F0, Y1) + 1 : U32)), X))), Nat.is_lt(0n, Nat.add(b2n(c1), W1)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(0n, z), U32.to_nat(Arr.AR.A.at(d, Arr.AR.A.put(d, F0, Y1, (Arr.AR.A.at(d, F0, Y1) + 1 : U32)), X)), Nat.add(b2n(c1), W1), e1),
        POS(b2n(c1), W1, POS(b2n(c0), W, hp)))

def GL.perf(+ks: List<&2, P.TkM>) -> {Arr.AR.perf(9n, ED.GL(S.flt(ks))) == True{} : Bool}:
  +F = S.flt(ks)
  +F1 = ED.bmpd(9n, F, 256)
  ED.tld.perf(9n, F1, Arr.AR.perf.put(9n, F, U32.to_nat(256), (Arr.AR.A.at(9n, F, U32.to_nat(256)) + 1 : U32), S.FLP(ks)), U32.is_lt(ED.nzg(U32.to_nat(286), F1, 0, 0), 2))

def GD.perf(+ks: List<&2, P.TkM>) -> {Arr.AR.perf(5n, ED.GD(S.fdt(ks))) == True{} : Bool}:
  ED.tld.perf(5n, S.fdt(ks), S.FDP(ks), U32.is_lt(ED.nzg(U32.to_nat(30), S.fdt(ks), 0, 0), 2))

# entry X of GL is positive when the bumped counts are
def GLP(+ks: List<&2, P.TkM>, +X: Nat, +hX: {Nat.is_lt(X, Arr.AR.P2(9n)) == True{} : Bool}, +d: Nat, +t: Arr.D.BT, +B: Nat, +hv: {S.kv(d, t, B, ks) == True{} : Bool}, +dB: Nat, +h2: {Nat.is_lt(2n+dB, 32n) == True{} : Bool}, +hK: {Nat.is_lt(3n+kn(ks), Lk.Bd(dB)) == True{} : Bool},
    +hp: {Nat.is_lt(0n, Nat.add(b2n(Nat.is_eq(X, U32.to_nat(256))), cnt(ks, X))) == True{} : Bool})
    -> {Nat.is_lt(0n, U32.to_nat(Arr.AR.A.at(9n, ED.GL(S.flt(ks)), X))) == True{} : Bool}:
  +F = S.flt(ks)
  +Y = U32.to_nat(256)
  +F1 = ED.bmpd(9n, F, 256)
  +c = Nat.is_eq(X, Y)
  +V = cnt(ks, X)
  +W = Nat.add(b2n(c), V)
  +hK2 = Tb.lt.pred(2n+kn(ks), Lk.Bd(dB), hK)
  +hK1 = Tb.lt.pred(1n+kn(ks), Lk.Bd(dB), hK2)
  +hK0 = Tb.lt.pred(kn(ks), Lk.Bd(dB), hK1)
  +e1 = FLS(c, 9n, F, S.FLP(ks), X, Y, hX, {==}, {==}, V, FLC(ks, X, hX, d, t, B, hv, dB, h2, hK0), dB, h2, Nt.lelt(1n+V, 1n+kn(ks), Lk.Bd(dB), CLE(ks, X), hK1))
  +hb = Nt.lelt(2n+W, 3n+kn(ks), Lk.Bd(dB), addb(c, V, kn(ks), CLE(ks, X)), hK)
  TLP(U32.is_lt(ED.nzg(U32.to_nat(286), F1, 0, 0), 2), 9n, F1, Arr.AR.perf.put(9n, F, Y, (Arr.AR.A.at(9n, F, Y) + 1 : U32), S.FLP(ks)), X, hX, {==}, {==}, W, e1, dB, h2, hb, hp)

# entry X of GD is positive when the count is
def GDP(+ks: List<&2, P.TkM>, +X: Nat, +hX: {Nat.is_lt(X, Arr.AR.P2(5n)) == True{} : Bool}, +d: Nat, +t: Arr.D.BT, +B: Nat, +hD: {Tb.chk(Tb.KD{}, U32.to_nat(32768), 1) == True{} : Bool}, +hv: {S.kv(d, t, B, ks) == True{} : Bool}, +dB: Nat, +h2: {Nat.is_lt(2n+dB, 32n) == True{} : Bool}, +hK: {Nat.is_lt(3n+kn(ks), Lk.Bd(dB)) == True{} : Bool},
    +hp: {Nat.is_lt(0n, cntd(ks, X)) == True{} : Bool})
    -> {Nat.is_lt(0n, U32.to_nat(Arr.AR.A.at(5n, ED.GD(S.fdt(ks)), X))) == True{} : Bool}:
  +hK2 = Tb.lt.pred(2n+kn(ks), Lk.Bd(dB), hK)
  +hK1 = Tb.lt.pred(1n+kn(ks), Lk.Bd(dB), hK2)
  +hK0 = Tb.lt.pred(kn(ks), Lk.Bd(dB), hK1)
  +hb = Nt.lelt(2n+cntd(ks, X), 2n+kn(ks), Lk.Bd(dB), CLD(ks, X), hK2)
  TLP(U32.is_lt(ED.nzg(U32.to_nat(30), S.fdt(ks), 0, 0), 2), 5n, S.fdt(ks), S.FDP(ks), X, hX, {==}, {==}, cntd(ks, X), FDC(ks, X, hX, d, t, B, hD, hv, dB, h2, hK0), dB, h2, hb, hp)

# a positive U32 is not 0
def NE(+x: U32, V: Nat, +eV: {U32.to_nat(x) == V : Nat}, +hp: {Nat.is_lt(0n, V) == True{} : Bool}) -> {U32.is_ne(x, 0) == True{} : Bool}:
  match V:
    case 0n:
      Arr.C1.Bool.clash.ft({U32.is_ne(x, 0) == True{} : Bool}, hp)
    case 1n+(+m):
      Equal.trans(Bool, U32.is_ne(x, 0), Bool.not(Cmp.is_eq(Nat.cmp(1n+m, 0n))), True{}, HE.une(x, 1n+m, eV), {==})

# gT reads a positive entry
def GTP(+d: Nat, +G: Arr.D.BT, +hG: {Arr.AR.perf(d, G) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +s: U32, +hs: {Nat.is_lt(U32.to_nat(s), Arr.AR.P2(d)) == True{} : Bool}, +hp: {Nat.is_lt(0n, U32.to_nat(Arr.AR.A.at(d, G, U32.to_nat(s)))) == True{} : Bool})
    -> {U32.is_ne(HF.gT(G, s), 0) == True{} : Bool}:
  Equal.trans(Bool, U32.is_ne(HF.gT(G, s), 0), U32.is_ne(Arr.AR.A.at(d, G, U32.to_nat(s)), 0), True{},
    Equal.cong(U32, Bool, z => U32.is_ne(z, 0), HF.gT(G, s), Arr.AR.A.at(d, G, U32.to_nat(s)), HF.gT.perf(d, G, hG, hd, s, hs)),
    NE(Arr.AR.A.at(d, G, U32.to_nat(s)), U32.to_nat(Arr.AR.A.at(d, G, U32.to_nat(s))), {==}, hp))

# Exported: the end-of-block symbol is counted
def H256(+ks: List<&2, P.TkM>, +d: Nat, +t: Arr.D.BT, +B: Nat, +hv: {S.kv(d, t, B, ks) == True{} : Bool}, +dB: Nat, +h2: {Nat.is_lt(2n+dB, 32n) == True{} : Bool}, +hK: {Nat.is_lt(3n+kn(ks), Lk.Bd(dB)) == True{} : Bool})
    -> {U32.is_ne(HF.gT(ED.GL(S.flt(ks)), 256), 0) == True{} : Bool}:
  GTP(9n, ED.GL(S.flt(ks)), GL.perf(ks), {==}, 256, {==}, GLP(ks, U32.to_nat(256), {==}, d, t, B, hv, dB, h2, hK, {==}))

# The symbols of every token are counted
# -------------------------------------

# k's symbols have positive counts in ks0
def kpos(+ks0: List<&2, P.TkM>, k: P.TkM) -> Bool:
  match k:
    case P.TML{+b}:
      Nat.is_lt(0n, cnt(ks0, U32.to_nat(b)))
    case P.TMC{+l, +dd}:
      Bool.and(Nat.is_lt(0n, cnt(ks0, U32.to_nat((257 + Tb.lc(l) : U32)))), Nat.is_lt(0n, cntd(ks0, U32.to_nat(Tb.dc(dd)))))

def cpo(+ks0: List<&2, P.TkM>, ks: List<&2, P.TkM>) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{+k, +r}:
      Bool.and(kpos(ks0, k), cpo(ks0, r))

def KPU(+k0: P.TkM, +ks0: List<&2, P.TkM>, k: P.TkM, +h: {kpos(ks0, k) == True{} : Bool}) -> {kpos(Con{k0, ks0}, k) == True{} : Bool}:
  match k:
    case P.TML{+b}:
      POS(b2n(Nat.is_eq(U32.to_nat(b), U32.to_nat(S.ksym(k0)))), cnt(ks0, U32.to_nat(b)), h)
    case P.TMC{+l, +dd}:
      +X = U32.to_nat((257 + Tb.lc(l) : U32))
      +Z = U32.to_nat(Tb.dc(dd))
      +ha = Arr.BP.and.l(Nat.is_lt(0n, cnt(ks0, X)), Nat.is_lt(0n, cntd(ks0, Z)), h)
      +hb = Arr.BP.and.r(Nat.is_lt(0n, cnt(ks0, X)), Nat.is_lt(0n, cntd(ks0, Z)), h)
      Arr.BP.and.mk(Nat.is_lt(0n, Nat.add(b2n(Nat.is_eq(X, U32.to_nat(S.ksym(k0)))), cnt(ks0, X))), Nat.is_lt(0n, Nat.add(dcn(k0, Z), cntd(ks0, Z))),
        POS(b2n(Nat.is_eq(X, U32.to_nat(S.ksym(k0)))), cnt(ks0, X), ha), POS(dcn(k0, Z), cntd(ks0, Z), hb))

def CPU(+k0: P.TkM, +ks0: List<&2, P.TkM>, ks: List<&2, P.TkM>, +h: {cpo(ks0, ks) == True{} : Bool}) -> {cpo(Con{k0, ks0}, ks) == True{} : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +r}:
      +h1 = Arr.BP.and.l(kpos(ks0, k), cpo(ks0, r), h)
      +h2 = Arr.BP.and.r(kpos(ks0, k), cpo(ks0, r), h)
      Arr.BP.and.mk(kpos(Con{k0, ks0}, k), cpo(Con{k0, ks0}, r), KPU(k0, ks0, k, h1), CPU(k0, ks0, r, h2))

def b1(+x: Nat, +V: Nat, +e: {Nat.is_eq(x, x) == True{} : Bool}) -> {Nat.is_lt(0n, Nat.add(b2n(Nat.is_eq(x, x)), V)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(0n, Nat.add(b2n(Nat.is_eq(x, x)), V)), Nat.is_lt(0n, Nat.add(b2n(True{}), V)), True{},
    Equal.cong(Bool, Bool, c => Nat.is_lt(0n, Nat.add(b2n(c), V)), Nat.is_eq(x, x), True{}, e), {==})

def KPS(k: P.TkM, +r: List<&2, P.TkM>) -> {kpos(Con{k, r}, k) == True{} : Bool}:
  match k:
    case P.TML{+b}:
      b1(U32.to_nat(b), cnt(r, U32.to_nat(b)), eq.refl(U32.to_nat(b)))
    case P.TMC{+l, +dd}:
      +X = U32.to_nat((257 + Tb.lc(l) : U32))
      +Z = U32.to_nat(Tb.dc(dd))
      Arr.BP.and.mk(Nat.is_lt(0n, Nat.add(b2n(Nat.is_eq(X, X)), cnt(r, X))), Nat.is_lt(0n, Nat.add(b2n(Nat.is_eq(Z, Z)), cntd(r, Z))),
        b1(X, cnt(r, X), eq.refl(X)), b1(Z, cntd(r, Z), eq.refl(Z)))

def CPS(ks: List<&2, P.TkM>) -> {cpo(ks, ks) == True{} : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +r}:
      Arr.BP.and.mk(kpos(Con{k, r}, k), cpo(Con{k, r}, r), KPS(k, r), CPU(k, r, r, CPS(r)))

# one token's symbols are counted in GL / GD of ks0
def TKC(k: P.TkM, +ks0: List<&2, P.TkM>, +d: Nat, +t: Arr.D.BT, +B: Nat, +I: Nat, +hD: {Tb.chk(Tb.KD{}, U32.to_nat(32768), 1) == True{} : Bool}, +hv: {S.kv(d, t, B, ks0) == True{} : Bool}, +hk: {S.kt(d, t, I, k) == True{} : Bool}, +hc: {kpos(ks0, k) == True{} : Bool},
    +dB: Nat, +h2: {Nat.is_lt(2n+dB, 32n) == True{} : Bool}, +hK: {Nat.is_lt(3n+kn(ks0), Lk.Bd(dB)) == True{} : Bool})
    -> {E2.tkc(ED.GL(S.flt(ks0)), ED.GD(S.fdt(ks0)), S.tok(k)) == True{} : Bool}:
  match k:
    case P.TML{+b}:
      +X = U32.to_nat(b)
      +hX = KSY(P.TML{b}, d, t, I, hk)
      GTP(9n, ED.GL(S.flt(ks0)), GL.perf(ks0), {==}, b, hX, GLP(ks0, X, hX, d, t, B, hv, dB, h2, hK, POS(b2n(Nat.is_eq(X, U32.to_nat(256))), cnt(ks0, X), hc)))
    case P.TMC{+l, +dd}:
      +s = (257 + Tb.lc(l) : U32)
      +X = U32.to_nat(s)
      +Z = U32.to_nat(Tb.dc(dd))
      +hX = KSY(P.TMC{l, dd}, d, t, I, hk)
      +hZ = KDC(l, dd, d, t, I, hD, hk)
      +ha = Arr.BP.and.l(Nat.is_lt(0n, cnt(ks0, X)), Nat.is_lt(0n, cntd(ks0, Z)), hc)
      +hb = Arr.BP.and.r(Nat.is_lt(0n, cnt(ks0, X)), Nat.is_lt(0n, cntd(ks0, Z)), hc)
      Arr.BP.and.mk(U32.is_ne(HF.gT(ED.GL(S.flt(ks0)), s), 0), U32.is_ne(HF.gT(ED.GD(S.fdt(ks0)), Tb.dc(dd)), 0),
        GTP(9n, ED.GL(S.flt(ks0)), GL.perf(ks0), {==}, s, hX, GLP(ks0, X, hX, d, t, B, hv, dB, h2, hK, POS(b2n(Nat.is_eq(X, U32.to_nat(256))), cnt(ks0, X), ha))),
        GTP(5n, ED.GD(S.fdt(ks0)), GD.perf(ks0), {==}, Tb.dc(dd), hZ, GDP(ks0, Z, hZ, d, t, B, hD, hv, dB, h2, hK, hb)))

def TKCS(ks: List<&2, P.TkM>, +acc: List<&2, St.Tk>, +ks0: List<&2, P.TkM>, +d: Nat, +t: Arr.D.BT, +B: Nat, +hD: {Tb.chk(Tb.KD{}, U32.to_nat(32768), 1) == True{} : Bool}, +hv0: {S.kv(d, t, B, ks0) == True{} : Bool}, +hv: {S.kv(d, t, B, ks) == True{} : Bool}, +hc: {cpo(ks0, ks) == True{} : Bool},
    +ha: {E2.tkcs(ED.GL(S.flt(ks0)), ED.GD(S.fdt(ks0)), acc) == True{} : Bool}, +dB: Nat, +h2: {Nat.is_lt(2n+dB, 32n) == True{} : Bool}, +hK: {Nat.is_lt(3n+kn(ks0), Lk.Bd(dB)) == True{} : Bool})
    -> {E2.tkcs(ED.GL(S.flt(ks0)), ED.GD(S.fdt(ks0)), S.tsl(ks, acc)) == True{} : Bool}:
  match ks:
    case Nil{}:
      ha
    case Con{+k, +r}:
      +G = ED.GL(S.flt(ks0))
      +Gd = ED.GD(S.fdt(ks0))
      +I = S.kend(B, r)
      +hr = Arr.BP.and.l(S.kv(d, t, B, r), S.kt(d, t, I, k), hv)
      +hk = Arr.BP.and.r(S.kv(d, t, B, r), S.kt(d, t, I, k), hv)
      +hc1 = Arr.BP.and.l(kpos(ks0, k), cpo(ks0, r), hc)
      +hc2 = Arr.BP.and.r(kpos(ks0, k), cpo(ks0, r), hc)
      TKCS(r, Con{S.tok(k), acc}, ks0, d, t, B, hD, hv0, hr, hc2, Arr.BP.and.mk(E2.tkc(G, Gd, S.tok(k)), E2.tkcs(G, Gd, acc), TKC(k, ks0, d, t, B, I, hD, hv0, hk, hc1, dB, h2, hK), ha), dB, h2, hK)

# Exported: every token's symbols are counted (DF1's hcs)
def HCS(+ks: List<&2, P.TkM>, +d: Nat, +t: Arr.D.BT, +B: Nat, +hD: {Tb.chk(Tb.KD{}, U32.to_nat(32768), 1) == True{} : Bool}, +hv: {S.kv(d, t, B, ks) == True{} : Bool}, +dB: Nat, +h2: {Nat.is_lt(2n+dB, 32n) == True{} : Bool}, +hK: {Nat.is_lt(3n+kn(ks), Lk.Bd(dB)) == True{} : Bool})
    -> {E2.tkcs(ED.GL(S.flt(ks)), ED.GD(S.fdt(ks)), S.tsl(ks, [])) == True{} : Bool}:
  TKCS(ks, [], ks, d, t, B, hD, hv, hv, CPS(ks), {==}, dB, h2, hK)

# Well-formed tokens
# ------------------

def ult.of(+c: U32, +K: U32, +h: {Nat.is_lt(U32.to_nat(c), U32.to_nat(K)) == True{} : Bool}) -> {U32.is_lt(c, K) == True{} : Bool}:
  Equal.trans(Bool, U32.is_lt(c, K), Nat.is_lt(U32.to_nat(c), U32.to_nat(K)), True{}, Equal.sym(Bool, Nat.is_lt(U32.to_nat(c), U32.to_nat(K)), U32.is_lt(c, K), Tb.u.lt(c, K)), h)

def TKW(k: P.TkM, +d: Nat, +t: Arr.D.BT, +I: Nat, +hD: {Tb.chk(Tb.KD{}, U32.to_nat(32768), 1) == True{} : Bool}, +hk: {S.kt(d, t, I, k) == True{} : Bool}) -> {E2.tkw(S.tok(k)) == True{} : Bool}:
  match k:
    case P.TML{+b}:
      ult.of(b, 256, LB(b, d, t, I, hk))
    case P.TMC{+l, +dd}:
      +hl1 = S.ule.of(3, l, kv3(l, dd, d, t, I, hk))
      +hl2 = S.ule.of(l, 258, kv8(l, dd, d, t, I, hk))
      +hd1 = S.ule.of(1, dd, kv0(l, dd, d, t, I, hk))
      +hd2 = kv1(l, dd, d, t, I, hk)
      +lc = Tb.lc(l)
      +dc = Tb.dc(dd)
      +a1 = ult.of(lc, 29, S.ule.nat(lc, 28, Tb.len.c.le(l, hl1, hl2)))
      +a2 = ult.of(dc, 30, S.ule.nat(dc, 29, Tb.dist.c.le(dd, hD, hd1, hd2)))
      +a3 = Tb.len.ex.lt(l, hl1, hl2)
      +a4 = Tb.dist.ex.lt(dd, hD, hd1, hd2)
      +A3 = U32.is_lt(Tb.lex(l), U32.shln(1, U32.to_nat(D.len_extra(lc))))
      +A4 = U32.is_lt(Tb.dex(dd), U32.shln(1, U32.to_nat(D.dist_extra(dc))))
      Arr.BP.and.mk(U32.is_lt(lc, 29), Bool.and(U32.is_lt(dc, 30), Bool.and(A3, A4)), a1,
        Arr.BP.and.mk(U32.is_lt(dc, 30), Bool.and(A3, A4), a2, Arr.BP.and.mk(A3, A4, a3, a4)))

def TKWS(ks: List<&2, P.TkM>, +acc: List<&2, St.Tk>, +d: Nat, +t: Arr.D.BT, +B: Nat, +hD: {Tb.chk(Tb.KD{}, U32.to_nat(32768), 1) == True{} : Bool}, +hv: {S.kv(d, t, B, ks) == True{} : Bool}, +ha: {E2.tkws(acc) == True{} : Bool})
    -> {E2.tkws(S.tsl(ks, acc)) == True{} : Bool}:
  match ks:
    case Nil{}:
      ha
    case Con{+k, +r}:
      +I = S.kend(B, r)
      +hr = Arr.BP.and.l(S.kv(d, t, B, r), S.kt(d, t, I, k), hv)
      +hk = Arr.BP.and.r(S.kv(d, t, B, r), S.kt(d, t, I, k), hv)
      TKWS(r, Con{S.tok(k), acc}, d, t, B, hD, hr, Arr.BP.and.mk(E2.tkw(S.tok(k)), E2.tkws(acc), TKW(k, d, t, I, hD, hk), ha))

# Exported: the block's tokens are well formed (DF1's hws)
def HWS(+ks: List<&2, P.TkM>, +d: Nat, +t: Arr.D.BT, +B: Nat, +hD: {Tb.chk(Tb.KD{}, U32.to_nat(32768), 1) == True{} : Bool}, +hv: {S.kv(d, t, B, ks) == True{} : Bool}) -> {E2.tkws(S.tsl(ks, [])) == True{} : Bool}:
  TKWS(ks, [], d, t, B, hD, hv, {==})

# Lengths
# -------

def tapp(xs: List<&2, St.Tk>, +ys: List<&2, St.Tk>) -> List<&2, St.Tk>:
  match xs:
    case Nil{}:
      ys
    case Con{+x, +r}:
      Con{x, tapp(r, ys)}

def tapp1(xs: List<&2, St.Tk>, +y: St.Tk, +acc: List<&2, St.Tk>) -> {tapp(tapp(xs, [y]), acc) == tapp(xs, Con{y, acc}) : List<&2, St.Tk>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      Equal.cong(List<&2, St.Tk>, List<&2, St.Tk>, z => Con{x, z}, tapp(tapp(r, [y]), acc), tapp(r, Con{y, acc}), tapp1(r, y, acc))

def tsl.acc(ks: List<&2, P.TkM>, +acc: List<&2, St.Tk>) -> {S.tsl(ks, acc) == tapp(S.tsl(ks, []), acc) : List<&2, St.Tk>}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +r}:
      +X = S.tsl(r, [])
      Equal.trans(List<&2, St.Tk>, S.tsl(r, Con{S.tok(k), acc}), tapp(X, Con{S.tok(k), acc}), tapp(S.tsl(r, [S.tok(k)]), acc),
        tsl.acc(r, Con{S.tok(k), acc}),
        Equal.trans(List<&2, St.Tk>, tapp(X, Con{S.tok(k), acc}), tapp(tapp(X, [S.tok(k)]), acc), tapp(S.tsl(r, [S.tok(k)]), acc),
          Equal.sym(List<&2, St.Tk>, tapp(tapp(X, [S.tok(k)]), acc), tapp(X, Con{S.tok(k), acc}), tapp1(X, S.tok(k), acc)),
          Equal.cong(List<&2, St.Tk>, List<&2, St.Tk>, z => tapp(z, acc), tapp(X, [S.tok(k)]), S.tsl(r, [S.tok(k)]), Equal.sym(List<&2, St.Tk>, S.tsl(r, [S.tok(k)]), tapp(X, [S.tok(k)]), tsl.acc(r, [S.tok(k)])))))

def LTS(ks: List<&2, P.TkM>, +acc: List<&2, St.Tk>) -> {E.lent(S.tsl(ks, acc)) == Nat.add(kn(ks), E.lent(acc)) : Nat}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +r}:
      Equal.trans(Nat, E.lent(S.tsl(r, Con{S.tok(k), acc})), Nat.add(kn(r), 1n+E.lent(acc)), 1n+Nat.add(kn(r), E.lent(acc)),
        LTS(r, Con{S.tok(k), acc}), Arr.C4.Nat.add_succ(kn(r), E.lent(acc)))

# the stream's token count is the store's
def LT0(+ks: List<&2, P.TkM>) -> {E.lent(S.tsl(ks, [])) == kn(ks) : Nat}:
  Equal.trans(Nat, E.lent(S.tsl(ks, [])), Nat.add(kn(ks), 0n), kn(ks), LTS(ks, []), Arr.C4.Nat.add_zero(kn(ks)))

# x <= 4x, and x < 4x for x > 0
def lq(x: Nat) -> {Nat.is_lt(x, 1n+Nat.double(Nat.double(x))) == True{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+(+p):
      Arr.V.Lt.succ(p, 3n+Nat.double(Nat.double(p)), Arr.V.Lt.succ(p, 2n+Nat.double(Nat.double(p)), Arr.V.Lt.succ(p, 1n+Nat.double(Nat.double(p)), lq(p))))

def lq2(x: Nat, h: {Nat.is_lt(0n, x) == True{} : Bool}) -> {Nat.is_lt(x, Nat.double(Nat.double(x))) == True{} : Bool}:
  match x:
    case 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, 0n) == True{} : Bool}, h)
    case 1n+(+p):
      Arr.V.Lt.succ(p, 2n+Nat.double(Nat.double(p)), Arr.V.Lt.succ(p, 1n+Nat.double(Nat.double(p)), lq(p)))

# the U32 count is the count (no wrap below 2^E)
def MNT(ks: List<&2, P.TkM>, +Ex: Nat, +hE: {Nat.is_lt(2n+Ex, 32n) == True{} : Bool}, +hk: {Nat.is_lt(kn(ks), 1n+Arr.AR.P2(Ex)) == True{} : Bool}) -> {U32.to_nat(S.mnt(ks)) == kn(ks) : Nat}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +r}:
      +hr = Tb.lt.pred(kn(r), 1n+Arr.AR.P2(Ex), hk)
      +hb = Nt.lelt(1n+kn(r), Arr.AR.P2(Ex), Lk.Bd(Ex), hk, lq2(Arr.AR.P2(Ex), Arr.AR.p2.pos(Ex)))
      Lk.succ.ok(Ex, hE, S.mnt(r), kn(r), MNT(r, Ex, hE, hr), hb)

# Exported: DF1's hnt
def HNT(+ks: List<&2, P.TkM>, +Ex: Nat, +hE: {Nat.is_lt(2n+Ex, 32n) == True{} : Bool}, +hk: {Nat.is_lt(kn(ks), 1n+Arr.AR.P2(Ex)) == True{} : Bool}) -> {U32.to_nat(S.mnt(ks)) == E.lent(S.tsl(ks, [])) : Nat}:
  Equal.trans(Nat, U32.to_nat(S.mnt(ks)), kn(ks), E.lent(S.tsl(ks, [])), MNT(ks, Ex, hE, hk), Equal.sym(Nat, E.lent(S.tsl(ks, [])), kn(ks), LT0(ks)))

# Exported: DF1's hb
def HB(+ks: List<&2, P.TkM>, +Ex: Nat, +hk: {Nat.is_lt(kn(ks), 1n+Arr.AR.P2(Ex)) == True{} : Bool}) -> {Nat.is_lt(E.lent(S.tsl(ks, [])), 1n+Arr.AR.P2(Ex)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(E.lent(S.tsl(ks, [])), 1n+Arr.AR.P2(Ex)), Nat.is_lt(kn(ks), 1n+Arr.AR.P2(Ex)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Arr.AR.P2(Ex)), E.lent(S.tsl(ks, [])), kn(ks), LT0(ks)), hk)

# The token words
# ---------------

def tkm.app(xs: List<&2, St.Tk>, +ys: List<&2, St.Tk>, +dk: Nat, +T: Arr.D.BT, +J: Nat, +hx: {E.tkm(dk, T, xs, J) == True{} : Bool}, +hy: {E.tkm(dk, T, ys, Nat.add(J, E.lent(xs))) == True{} : Bool})
    -> {E.tkm(dk, T, tapp(xs, ys), J) == True{} : Bool}:
  match xs:
    case Nil{}:
      Equal.trans(Bool, E.tkm(dk, T, ys, J), E.tkm(dk, T, ys, Nat.add(J, 0n)), True{}, Equal.cong(Nat, Bool, z => E.tkm(dk, T, ys, z), J, Nat.add(J, 0n), Equal.sym(Nat, Nat.add(J, 0n), J, Arr.C4.Nat.add_zero(J))), hy)
    case Con{+x, +r}:
      +L = E.lent(r)
      +A0 = U32.is_eq(Arr.AR.A.at(dk, T, Nat.double(J)), E.tw0(x))
      +A1 = U32.is_eq(Arr.AR.A.at(dk, T, 1n+Nat.double(J)), E.tw1(x))
      +R = E.tkm(dk, T, r, 1n+J)
      +a0 = Arr.BP.and.l(A0, Bool.and(A1, R), hx)
      +a12 = Arr.BP.and.r(A0, Bool.and(A1, R), hx)
      +a1 = Arr.BP.and.l(A1, R, a12)
      +aR = Arr.BP.and.r(A1, R, a12)
      +hy2 = Equal.trans(Bool, E.tkm(dk, T, ys, 1n+Nat.add(J, L)), E.tkm(dk, T, ys, Nat.add(J, 1n+L)), True{}, Equal.cong(Nat, Bool, z => E.tkm(dk, T, ys, z), 1n+Nat.add(J, L), Nat.add(J, 1n+L), Equal.sym(Nat, Nat.add(J, 1n+L), 1n+Nat.add(J, L), Arr.C4.Nat.add_succ(J, L))), hy)
      Arr.BP.and.mk(A0, Bool.and(A1, E.tkm(dk, T, tapp(r, ys), 1n+J)), a0, Arr.BP.and.mk(A1, E.tkm(dk, T, tapp(r, ys), 1n+J), a1, tkm.app(r, ys, dk, T, 1n+J, aR, hy2)))

def DLE(J: Nat, +L: Nat) -> {Nat.is_lt(Nat.double(J), 1n+Nat.double(Nat.add(J, L))) == True{} : Bool}:
  match J:
    case 0n:
      {==}
    case 1n+(+p):
      DLE(p, L)

# a < b <= X
def GT1(+a: Nat, +b: Nat, +X: Nat, +h1: {Nat.is_lt(a, b) == True{} : Bool}, +h2: {Nat.is_lt(X, b) == False{} : Bool}) -> {Nat.is_lt(a, X) == True{} : Bool}:
  Nt.lelt(1n+a, b, 1n+X, h1, Nt.nlt.le(b, X, h2))

def ltff(x: Nat) -> {Nat.is_lt(x, x) == False{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+(+p):
      ltff(p)

def dbl.lt(K: Nat, Pn: Nat, h: {Nat.is_lt(K, Pn) == True{} : Bool}) -> {Nat.is_lt(1n+Nat.double(K), Nat.double(Pn)) == True{} : Bool}:
  match K Pn:
    case 0n 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(1n, 0n) == True{} : Bool}, h)
    case 0n 1n+(+q):
      {==}
    case 1n+(+k) 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(1n+Nat.double(1n+k), 0n) == True{} : Bool}, h)
    case 1n+(+k) 1n+(+q):
      dbl.lt(k, q, h)

def UEQR(+x: U32) -> {U32.is_eq(x, x) == True{} : Bool}:
  Equal.trans(Bool, U32.is_eq(x, x), Nat.is_eq(U32.to_nat(x), U32.to_nat(x)), True{}, Equal.sym(Bool, Nat.is_eq(U32.to_nat(x), U32.to_nat(x)), U32.is_eq(x, x), Tb.u.eq(x, x)), eq.refl(U32.to_nat(x)))

# a put at X >= 2 (J + len) leaves the tokens from J
def TKMP(ts: List<&2, St.Tk>, +dk: Nat, +T: Arr.D.BT, +hT: {Arr.AR.perf(dk, T) == True{} : Bool}, +J: Nat, +X: Nat, +v: U32, +hX: {Nat.is_lt(X, Arr.AR.P2(dk)) == True{} : Bool},
    +hlo: {Nat.is_lt(X, Nat.double(Nat.add(J, E.lent(ts)))) == False{} : Bool}, +h: {E.tkm(dk, T, ts, J) == True{} : Bool})
    -> {E.tkm(dk, Arr.AR.A.put(dk, T, X, v), ts, J) == True{} : Bool}:
  match ts:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      +L = E.lent(r)
      +dA = Nat.double(Nat.add(J, L))
      +T2 = Arr.AR.A.put(dk, T, X, v)
      +hlo2 = Equal.trans(Bool, Nat.is_lt(X, Nat.double(1n+Nat.add(J, L))), Nat.is_lt(X, Nat.double(Nat.add(J, 1n+L))), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(X, Nat.double(z)), 1n+Nat.add(J, L), Nat.add(J, 1n+L), Equal.sym(Nat, Nat.add(J, 1n+L), 1n+Nat.add(J, L), Arr.C4.Nat.add_succ(J, L))), hlo)
      +h1 = GT1(1n+Nat.double(J), 2n+dA, X, DLE(J, L), hlo2)
      +h0 = L.lt.trans(Nat.double(J), 1n+Nat.double(J), X, Nt.le.refl(Nat.double(J)), h1)
      +b0 = L.lt.trans(Nat.double(J), X, Arr.AR.P2(dk), h0, hX)
      +b1 = L.lt.trans(1n+Nat.double(J), X, Arr.AR.P2(dk), h1, hX)
      +o0 = Arr.AR.at.put.other(dk, T, X, Nat.double(J), v, hT, hX, b0, Lk.lt.ne(Nat.double(J), X, h0))
      +o1 = Arr.AR.at.put.other(dk, T, X, 1n+Nat.double(J), v, hT, hX, b1, Lk.lt.ne(1n+Nat.double(J), X, h1))
      +A0 = U32.is_eq(Arr.AR.A.at(dk, T, Nat.double(J)), E.tw0(x))
      +A1 = U32.is_eq(Arr.AR.A.at(dk, T, 1n+Nat.double(J)), E.tw1(x))
      +R = E.tkm(dk, T, r, 1n+J)
      +a0 = Arr.BP.and.l(A0, Bool.and(A1, R), h)
      +a12 = Arr.BP.and.r(A0, Bool.and(A1, R), h)
      +a1 = Arr.BP.and.l(A1, R, a12)
      +aR = Arr.BP.and.r(A1, R, a12)
      +p0 = Equal.trans(Bool, U32.is_eq(Arr.AR.A.at(dk, T2, Nat.double(J)), E.tw0(x)), A0, True{}, Equal.cong(U32, Bool, z => U32.is_eq(z, E.tw0(x)), Arr.AR.A.at(dk, T2, Nat.double(J)), Arr.AR.A.at(dk, T, Nat.double(J)), o0), a0)
      +p1 = Equal.trans(Bool, U32.is_eq(Arr.AR.A.at(dk, T2, 1n+Nat.double(J)), E.tw1(x)), A1, True{}, Equal.cong(U32, Bool, z => U32.is_eq(z, E.tw1(x)), Arr.AR.A.at(dk, T2, 1n+Nat.double(J)), Arr.AR.A.at(dk, T, 1n+Nat.double(J)), o1), a1)
      Arr.BP.and.mk(U32.is_eq(Arr.AR.A.at(dk, T2, Nat.double(J)), E.tw0(x)), Bool.and(U32.is_eq(Arr.AR.A.at(dk, T2, 1n+Nat.double(J)), E.tw1(x)), E.tkm(dk, T2, r, 1n+J)), p0,
        Arr.BP.and.mk(U32.is_eq(Arr.AR.A.at(dk, T2, 1n+Nat.double(J)), E.tw1(x)), E.tkm(dk, T2, r, 1n+J), p1, TKMP(r, dk, T, hT, 1n+J, X, v, hX, hlo2, aR)))

def kw0t(k: P.TkM) -> {S.kw0(k) == E.tw0(S.tok(k)) : U32}:
  match k:
    case P.TML{+b}:
      {==}
    case P.TMC{+l, +dd}:
      {==}

def kw1t(k: P.TkM) -> {S.kw1(k) == E.tw1(S.tok(k)) : U32}:
  match k:
    case P.TML{+b}:
      {==}
    case P.TMC{+l, +dd}:
      {==}

# Exported: the token words hold the block's tokens (DF1's hm)
def TKM(ks: List<&2, P.TkM>, +Ex: Nat, +hE31: {Nat.is_lt(Ex, 31n) == True{} : Bool}, +hE2: {Nat.is_lt(2n+Ex, 32n) == True{} : Bool}, +hk: {Nat.is_lt(kn(ks), 1n+Arr.AR.P2(Ex)) == True{} : Bool})
    -> {E.tkm(1n+Ex, S.tkt(1n+Ex, ks), S.tsl(ks, []), 0n) == True{} : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +r}:
      +m = kn(r)
      +M = S.mnt(r)
      +T0 = S.tkt(1n+Ex, r)
      +hr = Arr.V.Lt.succ(m, Arr.AR.P2(Ex), hk)
      +eM = MNT(r, Ex, hE2, hr)
      +X1 = U32.to_nat((M << 1n : U32))
      +X2 = U32.to_nat(((M << 1n) + 1 : U32))
      +e1 = E.ix0(M, m, eM, Ex, hk, hE31)
      +e2 = E.ix1(M, m, eM, Ex, hk, hE31)
      +T1 = Arr.AR.A.put(1n+Ex, T0, X1, S.kw0(k))
      +T2 = Arr.AR.A.put(1n+Ex, T1, X2, S.kw1(k))
      +hP = dbl.lt(m, Arr.AR.P2(Ex), hk)
      +hX1 = Equal.trans(Bool, Nat.is_lt(X1, Arr.AR.P2(1n+Ex)), Nat.is_lt(Nat.double(m), Arr.AR.P2(1n+Ex)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(1n+Ex)), X1, Nat.double(m), e1), L.lt.trans(Nat.double(m), 1n+Nat.double(m), Arr.AR.P2(1n+Ex), Nt.le.refl(Nat.double(m)), hP))
      +hX2 = Equal.trans(Bool, Nat.is_lt(X2, Arr.AR.P2(1n+Ex)), Nat.is_lt(1n+Nat.double(m), Arr.AR.P2(1n+Ex)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(1n+Ex)), X2, 1n+Nat.double(m), e2), hP)
      +L0 = E.lent(S.tsl(r, []))
      +eL = LT0(r)
      +lo1 = Equal.trans(Bool, Nat.is_lt(X1, Nat.double(L0)), Nat.is_lt(Nat.double(m), Nat.double(L0)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.double(L0)), X1, Nat.double(m), e1),
        Equal.trans(Bool, Nat.is_lt(Nat.double(m), Nat.double(L0)), Nat.is_lt(Nat.double(m), Nat.double(m)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.double(m), Nat.double(z)), L0, m, eL), ltff(Nat.double(m))))
      +lo2 = Equal.trans(Bool, Nat.is_lt(X2, Nat.double(L0)), Nat.is_lt(1n+Nat.double(m), Nat.double(L0)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.double(L0)), X2, 1n+Nat.double(m), e2),
        Equal.trans(Bool, Nat.is_lt(1n+Nat.double(m), Nat.double(L0)), Nat.is_lt(1n+Nat.double(m), Nat.double(m)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(1n+Nat.double(m), Nat.double(z)), L0, m, eL), Arr.V.Lt.asym(Nat.double(m), 1n+Nat.double(m), Nt.le.refl(Nat.double(m)))))
      +hT0 = S.TKP(1n+Ex, r)
      +hT1 = Arr.AR.perf.put(1n+Ex, T0, X1, S.kw0(k), hT0)
      +ih = TKM(r, Ex, hE31, hE2, hr)
      +hx = TKMP(S.tsl(r, []), 1n+Ex, T1, hT1, 0n, X2, S.kw1(k), hX2, lo2, TKMP(S.tsl(r, []), 1n+Ex, T0, hT0, 0n, X1, S.kw0(k), hX1, lo1, ih))
      +ne12 = Equal.trans(Bool, Nat.is_eq(X1, X2), Nat.is_eq(Nat.double(m), X2), False{}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, X2), X1, Nat.double(m), e1),
        Equal.trans(Bool, Nat.is_eq(Nat.double(m), X2), Nat.is_eq(Nat.double(m), 1n+Nat.double(m)), False{}, Equal.cong(Nat, Bool, z => Nat.is_eq(Nat.double(m), z), X2, 1n+Nat.double(m), e2), Lk.lt.ne(Nat.double(m), 1n+Nat.double(m), Nt.le.refl(Nat.double(m)))))
      +iL1 = Equal.trans(Nat, Nat.double(L0), Nat.double(m), X1, Equal.cong(Nat, Nat, z => Nat.double(z), L0, m, eL), Equal.sym(Nat, X1, Nat.double(m), e1))
      +iL2 = Equal.trans(Nat, 1n+Nat.double(L0), 1n+Nat.double(m), X2, Equal.cong(Nat, Nat, z => 1n+Nat.double(z), L0, m, eL), Equal.sym(Nat, X2, 1n+Nat.double(m), e2))
      +q0 = Equal.trans(U32, Arr.AR.A.at(1n+Ex, T2, Nat.double(L0)), Arr.AR.A.at(1n+Ex, T2, X1), E.tw0(S.tok(k)), Equal.cong(Nat, U32, z => Arr.AR.A.at(1n+Ex, T2, z), Nat.double(L0), X1, iL1),
        Equal.trans(U32, Arr.AR.A.at(1n+Ex, T2, X1), Arr.AR.A.at(1n+Ex, T1, X1), E.tw0(S.tok(k)), Arr.AR.at.put.other(1n+Ex, T1, X2, X1, S.kw1(k), hT1, hX2, hX1, ne12),
          Equal.trans(U32, Arr.AR.A.at(1n+Ex, T1, X1), S.kw0(k), E.tw0(S.tok(k)), Arr.AR.at.put.same(1n+Ex, T0, X1, S.kw0(k), hT0), kw0t(k))))
      +q1 = Equal.trans(U32, Arr.AR.A.at(1n+Ex, T2, 1n+Nat.double(L0)), Arr.AR.A.at(1n+Ex, T2, X2), E.tw1(S.tok(k)), Equal.cong(Nat, U32, z => Arr.AR.A.at(1n+Ex, T2, z), 1n+Nat.double(L0), X2, iL2),
        Equal.trans(U32, Arr.AR.A.at(1n+Ex, T2, X2), S.kw1(k), E.tw1(S.tok(k)), Arr.AR.at.put.same(1n+Ex, T1, X2, S.kw1(k), hT1), kw1t(k)))
      +p0 = Equal.trans(Bool, U32.is_eq(Arr.AR.A.at(1n+Ex, T2, Nat.double(L0)), E.tw0(S.tok(k))), U32.is_eq(E.tw0(S.tok(k)), E.tw0(S.tok(k))), True{}, Equal.cong(U32, Bool, z => U32.is_eq(z, E.tw0(S.tok(k))), Arr.AR.A.at(1n+Ex, T2, Nat.double(L0)), E.tw0(S.tok(k)), q0), UEQR(E.tw0(S.tok(k))))
      +p1 = Equal.trans(Bool, U32.is_eq(Arr.AR.A.at(1n+Ex, T2, 1n+Nat.double(L0)), E.tw1(S.tok(k))), U32.is_eq(E.tw1(S.tok(k)), E.tw1(S.tok(k))), True{}, Equal.cong(U32, Bool, z => U32.is_eq(z, E.tw1(S.tok(k))), Arr.AR.A.at(1n+Ex, T2, 1n+Nat.double(L0)), E.tw1(S.tok(k)), q1), UEQR(E.tw1(S.tok(k))))
      +hy = Arr.BP.and.mk(U32.is_eq(Arr.AR.A.at(1n+Ex, T2, Nat.double(L0)), E.tw0(S.tok(k))), Bool.and(U32.is_eq(Arr.AR.A.at(1n+Ex, T2, 1n+Nat.double(L0)), E.tw1(S.tok(k))), True{}), p0,
        Arr.BP.and.mk(U32.is_eq(Arr.AR.A.at(1n+Ex, T2, 1n+Nat.double(L0)), E.tw1(S.tok(k))), True{}, p1, {==}))
      Equal.trans(Bool, E.tkm(1n+Ex, T2, S.tsl(r, [S.tok(k)]), 0n), E.tkm(1n+Ex, T2, tapp(S.tsl(r, []), [S.tok(k)]), 0n), True{},
        Equal.cong(List<&2, St.Tk>, Bool, z => E.tkm(1n+Ex, T2, z, 0n), S.tsl(r, [S.tok(k)]), tapp(S.tsl(r, []), [S.tok(k)]), tsl.acc(r, [S.tok(k)])),
        tkm.app(S.tsl(r, []), [S.tok(k)], 1n+Ex, T2, 0n, hx, hy))
