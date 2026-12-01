# L6, the token store: the code's Ts as a Data mirror. The tokens of the
# block (most recent first) determine the token words, the count, the
# symbol counts and the bytes covered; ob (the split check's totals) and
# mk are kept as they are. See PROOF-PLAN.md (LZ77 layer).
import Base
import ./array.bend as Arr
import ./packed.bend as Pk
import ./lz77.bend as L
import ./lzc.bend as C
import ./lzp.bend as P
import ./lzg.bend as G
import ./tables.bend as Tb
import ../deflate.bend as D

# Model
# -----

type TS is Data:
  TS{ks: List<&2, P.TkM>, ob: Arr.D.BT, mk: U32}

# the token count
def mnt(ks: List<&2, P.TkM>) -> U32:
  match ks:
    case Nil{}:
      0
    case Con{k, r}:
      (mnt(r) + 1 : U32)

# the bytes covered
def mcov(ks: List<&2, P.TkM>) -> U32:
  match ks:
    case Nil{}:
      0
    case Con{k, r}:
      match k:
        case P.TML{b}:
          (mcov(r) + 1 : U32)
        case P.TMC{l, dd}:
          (mcov(r) + l : U32)

# a token's two words (ts_lit, ts_len)
def kw0(k: P.TkM) -> U32:
  match k:
    case P.TML{b}:
      b
    case P.TMC{+l, +dd}:
      D.tk_w0((257 + Tb.lc(l) : U32), Tb.lex(l), D.extra_of(False{}, Tb.lc(l)), Tb.dc(dd), D.extra_of(True{}, Tb.dc(dd)))

def kw1(k: P.TkM) -> U32:
  match k:
    case P.TML{b}:
      0
    case P.TMC{l, +dd}:
      Tb.dex(dd)

# its literal/length symbol
def ksym(k: P.TkM) -> U32:
  match k:
    case P.TML{b}:
      b
    case P.TMC{+l, dd}:
      (257 + Tb.lc(l) : U32)

# the token words: token m at words 2m, 2m + 1
def tkt(+Dk: Nat, ks: List<&2, P.TkM>) -> Arr.D.BT:
  match ks:
    case Nil{}:
      Pk.Zt(Dk)
    case Con{+k, +r}:
      Arr.AR.A.put(Dk, Arr.AR.A.put(Dk, tkt(Dk, r), U32.to_nat((mnt(r) << 1n : U32)), kw0(k)), U32.to_nat(((mnt(r) << 1n) + 1 : U32)), kw1(k))

# entry i plus one
def bmp(+d: Nat, +F: Arr.D.BT, +i: U32) -> Arr.D.BT:
  Arr.AR.A.put(d, F, U32.to_nat(i), (Arr.AR.A.at(d, F, U32.to_nat(i)) + 1 : U32))

# literal/length counts (depth 9) and distance counts (depth 5)
def flt(ks: List<&2, P.TkM>) -> Arr.D.BT:
  match ks:
    case Nil{}:
      Pk.Zt(9n)
    case Con{+k, +r}:
      bmp(9n, flt(r), ksym(k))

def fdd(k: P.TkM, +F: Arr.D.BT) -> Arr.D.BT:
  match k:
    case P.TML{b}:
      F
    case P.TMC{l, +dd}:
      bmp(5n, F, Tb.dc(dd))

def fdt(ks: List<&2, P.TkM>) -> Arr.D.BT:
  match ks:
    case Nil{}:
      Pk.Zt(5n)
    case Con{+k, +r}:
      fdd(k, fdt(r))

# the code's Ts (token words at depth Dk)
def tsr(+Dk: Nat, s: TS) -> D.Ts:
  match s:
    case TS{+ks, +ob, +mk}:
      D.Ts{Arr.AR.toArr(tkt(Dk, ks)), mnt(ks), Arr.AR.toArr(flt(ks)), Arr.AR.toArr(fdt(ks)), mcov(ks), Arr.AR.toArr(ob), mk}

# Perfect trees
# -------------

def TKP(+Dk: Nat, ks: List<&2, P.TkM>) -> {Arr.AR.perf(Dk, tkt(Dk, ks)) == True{} : Bool}:
  match ks:
    case Nil{}:
      Pk.Zt.perf(Dk)
    case Con{+k, +r}:
      +T1 = Arr.AR.A.put(Dk, tkt(Dk, r), U32.to_nat((mnt(r) << 1n : U32)), kw0(k))
      Arr.AR.perf.put(Dk, T1, U32.to_nat(((mnt(r) << 1n) + 1 : U32)), kw1(k), Arr.AR.perf.put(Dk, tkt(Dk, r), U32.to_nat((mnt(r) << 1n : U32)), kw0(k), TKP(Dk, r)))

def FLP(ks: List<&2, P.TkM>) -> {Arr.AR.perf(9n, flt(ks)) == True{} : Bool}:
  match ks:
    case Nil{}:
      Pk.Zt.perf(9n)
    case Con{+k, +r}:
      Arr.AR.perf.put(9n, flt(r), U32.to_nat(ksym(k)), (Arr.AR.A.at(9n, flt(r), U32.to_nat(ksym(k))) + 1 : U32), FLP(r))

def FDD(k: P.TkM, +F: Arr.D.BT, +h: {Arr.AR.perf(5n, F) == True{} : Bool}) -> {Arr.AR.perf(5n, fdd(k, F)) == True{} : Bool}:
  match k:
    case P.TML{b}:
      h
    case P.TMC{l, +dd}:
      Arr.AR.perf.put(5n, F, U32.to_nat(Tb.dc(dd)), (Arr.AR.A.at(5n, F, U32.to_nat(Tb.dc(dd))) + 1 : U32), h)

def FDP(ks: List<&2, P.TkM>) -> {Arr.AR.perf(5n, fdt(ks)) == True{} : Bool}:
  match ks:
    case Nil{}:
      Pk.Zt.perf(5n)
    case Con{+k, +r}:
      FDD(k, fdt(r), FDP(r))

# Array refinements
# -----------------

def BUMP(+d: Nat, +F: Arr.D.BT, +h: {Arr.AR.perf(d, F) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +i: U32, +hi: {Nat.is_lt(U32.to_nat(i), Arr.AR.P2(d)) == True{} : Bool}) -> {D.bump(Arr.AR.toArr(F), i) == Arr.AR.toArr(bmp(d, F, i)) : Array<U32>}:
  +V = Arr.AR.A.at(d, F, U32.to_nat(i))
  Equal.trans(Array<U32>, D.bump_put(Array.get(U32, Arr.AR.toArr(F), i), i), D.bump_put((Arr.AR.toArr(F), V), i), Arr.AR.toArr(bmp(d, F, i)),
    Equal.cong(Array<U32> & U32, Array<U32>, r => D.bump_put(r, i), Array.get(U32, Arr.AR.toArr(F), i), (Arr.AR.toArr(F), V), Arr.AR.get.ok(d, Arr.AR.toArr(F), F, {==}, h, hd, i, hi)),
    Arr.AR.set.ok(d, Arr.AR.toArr(F), F, {==}, h, hd, i, (V + 1 : U32), hi))

def PUT(+Dk: Nat, +T: Arr.D.BT, +h: {Arr.AR.perf(Dk, T) == True{} : Bool}, +hd: {Nat.is_lt(Dk, 32n) == True{} : Bool}, +nt: U32, +w0: U32, +w1: U32,
    +h0: {Nat.is_lt(U32.to_nat((nt << 1n : U32)), Arr.AR.P2(Dk)) == True{} : Bool},
    +h1: {Nat.is_lt(U32.to_nat(((nt << 1n) + 1 : U32)), Arr.AR.P2(Dk)) == True{} : Bool})
    -> {D.ts_put(Arr.AR.toArr(T), nt, w0, w1) == Arr.AR.toArr(Arr.AR.A.put(Dk, Arr.AR.A.put(Dk, T, U32.to_nat((nt << 1n : U32)), w0), U32.to_nat(((nt << 1n) + 1 : U32)), w1)) : Array<U32>}:
  +T1 = Arr.AR.A.put(Dk, T, U32.to_nat((nt << 1n : U32)), w0)
  Equal.trans(Array<U32>, Array.set(U32, Array.set(U32, Arr.AR.toArr(T), (nt << 1n : U32), w0), ((nt << 1n) + 1 : U32), w1), Array.set(U32, Arr.AR.toArr(T1), ((nt << 1n) + 1 : U32), w1), Arr.AR.toArr(Arr.AR.A.put(Dk, T1, U32.to_nat(((nt << 1n) + 1 : U32)), w1)),
    Equal.cong(Array<U32>, Array<U32>, x => Array.set(U32, x, ((nt << 1n) + 1 : U32), w1), Array.set(U32, Arr.AR.toArr(T), (nt << 1n : U32), w0), Arr.AR.toArr(T1), Arr.AR.set.ok(Dk, Arr.AR.toArr(T), T, {==}, h, hd, (nt << 1n : U32), w0, h0)),
    Arr.AR.set.ok(Dk, Arr.AR.toArr(T1), T1, {==}, Arr.AR.perf.put(Dk, T, U32.to_nat((nt << 1n : U32)), w0, h), hd, ((nt << 1n) + 1 : U32), w1, h1))

# The store's operations
# ----------------------

# a literal
def LIT(+Dk: Nat, +hDk: {Nat.is_lt(Dk, 32n) == True{} : Bool}, +ks: List<&2, P.TkM>, +ob: Arr.D.BT, +mk: U32, +b: U32,
    +hb: {Nat.is_lt(U32.to_nat(b), Arr.AR.P2(9n)) == True{} : Bool},
    +h0: {Nat.is_lt(U32.to_nat((mnt(ks) << 1n : U32)), Arr.AR.P2(Dk)) == True{} : Bool},
    +h1: {Nat.is_lt(U32.to_nat(((mnt(ks) << 1n) + 1 : U32)), Arr.AR.P2(Dk)) == True{} : Bool})
    -> {D.ts_lit(tsr(Dk, TS{ks, ob, mk}), b) == (tsr(Dk, TS{Con{P.TML{b}, ks}, ob, mk}), U32.is_eq(((mnt(ks) + 1) .&. mk : U32), 0)) : D.Ts & Bool}:
  +NT = mnt(ks)
  +T = tkt(Dk, ks)
  +F = flt(ks)
  +CV = (mcov(ks) + 1 : U32)
  +fl = U32.is_eq(((NT + 1) .&. mk : U32), 0)
  +TT = Arr.AR.A.put(Dk, Arr.AR.A.put(Dk, T, U32.to_nat((NT << 1n : U32)), b), U32.to_nat(((NT << 1n) + 1 : U32)), 0)
  Equal.trans(D.Ts & Bool, (D.Ts{D.ts_put(Arr.AR.toArr(T), NT, b, 0), (NT + 1 : U32), D.bump(Arr.AR.toArr(F), b), Arr.AR.toArr(fdt(ks)), CV, Arr.AR.toArr(ob), mk}, fl), (D.Ts{Arr.AR.toArr(TT), (NT + 1 : U32), D.bump(Arr.AR.toArr(F), b), Arr.AR.toArr(fdt(ks)), CV, Arr.AR.toArr(ob), mk}, fl), (D.Ts{Arr.AR.toArr(TT), (NT + 1 : U32), Arr.AR.toArr(bmp(9n, F, b)), Arr.AR.toArr(fdt(ks)), CV, Arr.AR.toArr(ob), mk}, fl),
    Equal.cong(Array<U32>, D.Ts & Bool, x => (D.Ts{x, (NT + 1 : U32), D.bump(Arr.AR.toArr(F), b), Arr.AR.toArr(fdt(ks)), CV, Arr.AR.toArr(ob), mk}, fl), D.ts_put(Arr.AR.toArr(T), NT, b, 0), Arr.AR.toArr(TT), PUT(Dk, T, TKP(Dk, ks), hDk, NT, b, 0, h0, h1)),
    Equal.cong(Array<U32>, D.Ts & Bool, x => (D.Ts{Arr.AR.toArr(TT), (NT + 1 : U32), x, Arr.AR.toArr(fdt(ks)), CV, Arr.AR.toArr(ob), mk}, fl), D.bump(Arr.AR.toArr(F), b), Arr.AR.toArr(bmp(9n, F, b)), BUMP(9n, F, FLP(ks), {==}, b, hb)))

# a copy
def LEN(+Dk: Nat, +hDk: {Nat.is_lt(Dk, 32n) == True{} : Bool}, +ks: List<&2, P.TkM>, +ob: Arr.D.BT, +mk: U32, +l: U32, +dd: U32,
    +hs: {Nat.is_lt(U32.to_nat((257 + Tb.lc(l) : U32)), Arr.AR.P2(9n)) == True{} : Bool},
    +hc: {Nat.is_lt(U32.to_nat(Tb.dc(dd)), Arr.AR.P2(5n)) == True{} : Bool},
    +h0: {Nat.is_lt(U32.to_nat((mnt(ks) << 1n : U32)), Arr.AR.P2(Dk)) == True{} : Bool},
    +h1: {Nat.is_lt(U32.to_nat(((mnt(ks) << 1n) + 1 : U32)), Arr.AR.P2(Dk)) == True{} : Bool})
    -> {D.ts_len(tsr(Dk, TS{ks, ob, mk}), l, dd) == (tsr(Dk, TS{Con{P.TMC{l, dd}, ks}, ob, mk}), U32.is_eq(((mnt(ks) + 1) .&. mk : U32), 0)) : D.Ts & Bool}:
  +NT = mnt(ks)
  +T = tkt(Dk, ks)
  +F = flt(ks)
  +G = fdt(ks)
  +S = (257 + Tb.lc(l) : U32)
  +X = Tb.dc(dd)
  +W0 = kw0(P.TMC{l, dd})
  +W1 = Tb.dex(dd)
  +CV = (mcov(ks) + l : U32)
  +fl = U32.is_eq(((NT + 1) .&. mk : U32), 0)
  +TT = Arr.AR.A.put(Dk, Arr.AR.A.put(Dk, T, U32.to_nat((NT << 1n : U32)), W0), U32.to_nat(((NT << 1n) + 1 : U32)), W1)
  Equal.trans(D.Ts & Bool, (D.Ts{D.ts_put(Arr.AR.toArr(T), NT, W0, W1), (NT + 1 : U32), D.bump(Arr.AR.toArr(F), S), D.bump(Arr.AR.toArr(G), X), CV, Arr.AR.toArr(ob), mk}, fl), (D.Ts{Arr.AR.toArr(TT), (NT + 1 : U32), D.bump(Arr.AR.toArr(F), S), D.bump(Arr.AR.toArr(G), X), CV, Arr.AR.toArr(ob), mk}, fl), (D.Ts{Arr.AR.toArr(TT), (NT + 1 : U32), Arr.AR.toArr(bmp(9n, F, S)), Arr.AR.toArr(bmp(5n, G, X)), CV, Arr.AR.toArr(ob), mk}, fl),
    Equal.cong(Array<U32>, D.Ts & Bool, x => (D.Ts{x, (NT + 1 : U32), D.bump(Arr.AR.toArr(F), S), D.bump(Arr.AR.toArr(G), X), CV, Arr.AR.toArr(ob), mk}, fl), D.ts_put(Arr.AR.toArr(T), NT, W0, W1), Arr.AR.toArr(TT), PUT(Dk, T, TKP(Dk, ks), hDk, NT, W0, W1, h0, h1)),
    Equal.trans(D.Ts & Bool, (D.Ts{Arr.AR.toArr(TT), (NT + 1 : U32), D.bump(Arr.AR.toArr(F), S), D.bump(Arr.AR.toArr(G), X), CV, Arr.AR.toArr(ob), mk}, fl), (D.Ts{Arr.AR.toArr(TT), (NT + 1 : U32), Arr.AR.toArr(bmp(9n, F, S)), D.bump(Arr.AR.toArr(G), X), CV, Arr.AR.toArr(ob), mk}, fl), (D.Ts{Arr.AR.toArr(TT), (NT + 1 : U32), Arr.AR.toArr(bmp(9n, F, S)), Arr.AR.toArr(bmp(5n, G, X)), CV, Arr.AR.toArr(ob), mk}, fl),
      Equal.cong(Array<U32>, D.Ts & Bool, x => (D.Ts{Arr.AR.toArr(TT), (NT + 1 : U32), x, D.bump(Arr.AR.toArr(G), X), CV, Arr.AR.toArr(ob), mk}, fl), D.bump(Arr.AR.toArr(F), S), Arr.AR.toArr(bmp(9n, F, S)), BUMP(9n, F, FLP(ks), {==}, S, hs)),
      Equal.cong(Array<U32>, D.Ts & Bool, x => (D.Ts{Arr.AR.toArr(TT), (NT + 1 : U32), Arr.AR.toArr(bmp(9n, F, S)), x, CV, Arr.AR.toArr(ob), mk}, fl), D.bump(Arr.AR.toArr(G), X), Arr.AR.toArr(bmp(5n, G, X)), BUMP(5n, G, FDP(ks), {==}, X, hc))))

# the count
def NT(+Dk: Nat, +ks: List<&2, P.TkM>, +ob: Arr.D.BT, +mk: U32) -> {D.ts_nt(tsr(Dk, TS{ks, ob, mk})) == (tsr(Dk, TS{ks, ob, mk}), mnt(ks)) : D.Ts & U32}:
  {==}

# whether the block may end after a lazy step
def DUE(+Dk: Nat, +ks: List<&2, P.TkM>, +ob: Arr.D.BT, +hob: {Arr.AR.perf(4n, ob) == True{} : Bool}, +mk: U32)
    -> {D.ts_due(tsr(Dk, TS{ks, ob, mk})) == (tsr(Dk, TS{ks, ob, mk}), Bool.or(U32.is_ge(mnt(ks), 32760), U32.is_ge((mnt(ks) - Arr.AR.A.at(4n, ob, U32.to_nat(10)) : U32), 512))) : D.Ts & Bool}:
  Equal.cong(Array<U32> & U32, D.Ts & Bool, r => D.ts_due_sn(r, Arr.AR.toArr(tkt(Dk, ks)), mnt(ks), Arr.AR.toArr(flt(ks)), Arr.AR.toArr(fdt(ks)), mcov(ks), mk), Array.get(U32, Arr.AR.toArr(ob), 10), (Arr.AR.toArr(ob), Arr.AR.A.at(4n, ob, U32.to_nat(10))),
    Arr.AR.get.ok(4n, Arr.AR.toArr(ob), ob, {==}, hob, {==}, 10, {==}))

# a fresh store
def NEW(+Dk: Nat, +mk: U32, +eDk: {U32.to_nat(D.pick(U32.is_eq(mk, 16383), 15, 16)) == Dk : Nat}) -> {D.ts_new(mk) == tsr(Dk, TS{[], Pk.Zt(4n), mk}) : D.Ts}:
  +X = U32.to_nat(D.pick(U32.is_eq(mk, 16383), 15, 16))
  +e0 = Equal.trans(Array<U32>, Array.new(U32, X, 0), Array.new(U32, Dk, 0), Arr.AR.toArr(Pk.Zt(Dk)), Equal.cong(Nat, Array<U32>, z => Array.new(U32, z, 0), X, Dk, eDk), Pk.Zt.new(Dk))
  Equal.trans(D.Ts, D.Ts{Array.new(U32, X, 0), 0, Array.new(U32, 9n, 0), Array.new(U32, 5n, 0), 0, Array.new(U32, 4n, 0), mk}, D.Ts{Arr.AR.toArr(Pk.Zt(Dk)), 0, Array.new(U32, 9n, 0), Array.new(U32, 5n, 0), 0, Array.new(U32, 4n, 0), mk}, tsr(Dk, TS{[], Pk.Zt(4n), mk}),
    Equal.cong(Array<U32>, D.Ts, x => D.Ts{x, 0, Array.new(U32, 9n, 0), Array.new(U32, 5n, 0), 0, Array.new(U32, 4n, 0), mk}, Array.new(U32, X, 0), Arr.AR.toArr(Pk.Zt(Dk)), e0),
    Equal.trans(D.Ts, D.Ts{Arr.AR.toArr(Pk.Zt(Dk)), 0, Array.new(U32, 9n, 0), Array.new(U32, 5n, 0), 0, Array.new(U32, 4n, 0), mk}, D.Ts{Arr.AR.toArr(Pk.Zt(Dk)), 0, Arr.AR.toArr(Pk.Zt(9n)), Array.new(U32, 5n, 0), 0, Array.new(U32, 4n, 0), mk}, tsr(Dk, TS{[], Pk.Zt(4n), mk}),
      Equal.cong(Array<U32>, D.Ts, x => D.Ts{Arr.AR.toArr(Pk.Zt(Dk)), 0, x, Array.new(U32, 5n, 0), 0, Array.new(U32, 4n, 0), mk}, Array.new(U32, 9n, 0), Arr.AR.toArr(Pk.Zt(9n)), Pk.Zt.new(9n)),
      Equal.trans(D.Ts, D.Ts{Arr.AR.toArr(Pk.Zt(Dk)), 0, Arr.AR.toArr(Pk.Zt(9n)), Array.new(U32, 5n, 0), 0, Array.new(U32, 4n, 0), mk}, D.Ts{Arr.AR.toArr(Pk.Zt(Dk)), 0, Arr.AR.toArr(Pk.Zt(9n)), Arr.AR.toArr(Pk.Zt(5n)), 0, Array.new(U32, 4n, 0), mk}, tsr(Dk, TS{[], Pk.Zt(4n), mk}),
        Equal.cong(Array<U32>, D.Ts, x => D.Ts{Arr.AR.toArr(Pk.Zt(Dk)), 0, Arr.AR.toArr(Pk.Zt(9n)), x, 0, Array.new(U32, 4n, 0), mk}, Array.new(U32, 5n, 0), Arr.AR.toArr(Pk.Zt(5n)), Pk.Zt.new(5n)),
        Equal.cong(Array<U32>, D.Ts, x => D.Ts{Arr.AR.toArr(Pk.Zt(Dk)), 0, Arr.AR.toArr(Pk.Zt(9n)), Arr.AR.toArr(Pk.Zt(5n)), 0, x, mk}, Array.new(U32, 4n, 0), Arr.AR.toArr(Pk.Zt(4n)), Pk.Zt.new(4n)))))

# Bounds of a copy's symbols
# --------------------------

def cle(x: Nat, y: Nat, h: {Nat.is_lt(x, 1n+y) == True{} : Bool}) -> {Cmp.is_le(Nat.cmp(x, y)) == True{} : Bool}:
  match x y:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      {==}
    case 1n+p 0n:
      L.lt0.no({Cmp.is_le(Nat.cmp(1n+p, 0n)) == True{} : Bool}, p, h)
    case 1n+p 1n+q:
      cle(p, q, h)

def ule.of(+a: U32, +b: U32, +h: {Nat.is_lt(U32.to_nat(a), 1n+U32.to_nat(b)) == True{} : Bool}) -> {U32.is_le(a, b) == True{} : Bool}:
  Equal.trans(Bool, U32.is_le(a, b), Cmp.is_le(Nat.cmp(U32.to_nat(a), U32.to_nat(b))), True{},
    Equal.cong(Cmp, Bool, c => Cmp.is_le(c), U32.cmp(a, b), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), Equal.sym(Cmp, Nat.cmp(U32.to_nat(a), U32.to_nat(b)), U32.cmp(a, b), Arr.BP.U.cmp(a, b))),
    cle(U32.to_nat(a), U32.to_nat(b), h))

# a length 3..258 has a literal/length symbol below 512
def LSYM(+l: U32, +h3: {Nat.is_lt(2n, U32.to_nat(l)) == True{} : Bool}, +h8: {Nat.is_lt(U32.to_nat(l), 259n) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat((257 + Tb.lc(l) : U32)), Arr.AR.P2(9n)) == True{} : Bool}:
  +S = (257 + Tb.lc(l) : U32)
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(S), U32.to_nat(512)), U32.is_lt(S, 512), True{}, L.u.lt(S, 512), Tb.len.sym.lt(l, ule.of(3, l, h3), ule.of(l, 258, h8)))

# a distance 1..32768 has a distance code below 32
def LDC(+dd: U32, +hD: {Tb.chk(Tb.KD{}, U32.to_nat(32768), 1) == True{} : Bool}, +h0: {Nat.is_lt(0n, U32.to_nat(dd)) == True{} : Bool}, +h1: {U32.is_le(dd, 32768) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(Tb.dc(dd)), Arr.AR.P2(5n)) == True{} : Bool}:
  +X = Tb.dc(dd)
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(X), U32.to_nat(32)), U32.is_lt(X, 32), True{}, L.u.lt(X, 32), Tb.dist.c.lt(dd, hD, ule.of(1, dd, h0), h1))

# maxlen is at most 258
def ml258(c: Bool, +i: U32, +n: U32, +ec: {U32.is_lt((n - i : U32), 258) == c : Bool}) -> {Nat.is_lt(U32.to_nat(D.pick(c, (n - i : U32), 258)), 259n) == True{} : Bool}:
  match c:
    case True{}:
      L.lt.succ(U32.to_nat((n - i : U32)), U32.to_nat(258), Equal.trans(Bool, Nat.is_lt(U32.to_nat((n - i : U32)), U32.to_nat(258)), U32.is_lt((n - i : U32), 258), True{}, L.u.lt((n - i : U32), 258), ec))
    case False{}:
      {==}

def ML258(+i: U32, +n: U32) -> {Nat.is_lt(U32.to_nat(G.mml(i, n)), 259n) == True{} : Bool}:
  ml258(U32.is_lt((n - i : U32), 258), i, n, {==})
