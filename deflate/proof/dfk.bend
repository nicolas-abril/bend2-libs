# DFH from DF1, part 1: the token facts df_1 needs, from the LZ77 layer's
# model store (lzs.bend's TS): every token of a valid block is well formed
# (tkws), its symbols are counted (tkcs, h256: the symbol counts are the
# frequencies by definition), the token words hold the tokens (tkm), the
# count is the list's length. See PROOF-PLAN.md (DFH).
import Base
import ./array.bend as Arr
import ./packed.bend as Pk
import ./link.bend as Lk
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
      +hb = C2.lelt(1n+cnt(r, X), 1n+kn(r), Lk.Bd(dB), CLE(r, X), hK)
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
      +hb = C2.lelt(1n+cntd(r, X), 1n+kn(r), Lk.Bd(dB), CLD(r, X), hK)
      FDS(k, S.fdt(r), S.FDP(r), X, hX, d, t, I, hD, hk, cntd(r, X), ih, dB, h2, hb)
