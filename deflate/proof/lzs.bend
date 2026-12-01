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
import ./lzt.bend as T
import ./tables.bend as Tb
import ./link.bend as Lk
import ../deflate.bend as D
import gralha-byte-words@0.1.0.0/words.bend as Words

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

# Sums over a counts array (sum_loop)
# -----------------------------------

def msum(n: Nat, +d: Nat, +F: Arr.D.BT, +acc: U32, +k: U32, +cut: U32, +all: Bool) -> U32:
  match n:
    case 0n:
      acc
    case 1n+p:
      +v = Arr.AR.A.at(d, F, U32.to_nat(k))
      msum(p, d, F, (acc + D.pick(all, v, D.b2u(U32.is_gt(v, cut))) : U32), (k + 1 : U32), cut, all)

# entries k .. k + n - 1 inside the array
def sb(n: Nat, +d: Nat, +k: U32) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+p:
      Bool.and(Nat.is_lt(U32.to_nat(k), Arr.AR.P2(d)), sb(p, d, (k + 1 : U32)))

def SUM(n: Nat, +d: Nat, +F: Arr.D.BT, +h: {Arr.AR.perf(d, F) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +acc: U32, +k: U32, +cut: U32, +all: Bool, +hb: {sb(n, d, k) == True{} : Bool})
    -> {D.sum_loop(n, (Arr.AR.toArr(F), acc), k, cut, all) == (Arr.AR.toArr(F), msum(n, d, F, acc, k, cut, all)) : Array<U32> & U32}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +v = Arr.AR.A.at(d, F, U32.to_nat(k))
      +acc2 = (acc + D.pick(all, v, D.b2u(U32.is_gt(v, cut))) : U32)
      +hk = Arr.BP.and.l(Nat.is_lt(U32.to_nat(k), Arr.AR.P2(d)), sb(p, d, (k + 1 : U32)), hb)
      +hr = Arr.BP.and.r(Nat.is_lt(U32.to_nat(k), Arr.AR.P2(d)), sb(p, d, (k + 1 : U32)), hb)
      Equal.trans(Array<U32> & U32, D.sum_loop(p, D.sum_at(Array.get(U32, Arr.AR.toArr(F), k), cut, acc, all), (k + 1 : U32), cut, all), D.sum_loop(p, (Arr.AR.toArr(F), acc2), (k + 1 : U32), cut, all), (Arr.AR.toArr(F), msum(p, d, F, acc2, (k + 1 : U32), cut, all)),
        Equal.cong(Array<U32> & U32, Array<U32> & U32, r => D.sum_loop(p, D.sum_at(r, cut, acc, all), (k + 1 : U32), cut, all), Array.get(U32, Arr.AR.toArr(F), k), (Arr.AR.toArr(F), v), Arr.AR.get.ok(d, Arr.AR.toArr(F), F, {==}, h, hd, k, hk)),
        SUM(p, d, F, h, hd, acc2, (k + 1 : U32), cut, all, hr))

def sb9() -> {sb(256n, 9n, 0) == True{} : Bool}:
  {==}

def sb8() -> {sb(256n, 8n, 0) == True{} : Bool}:
  {==}

# The minimum match length (ts_ml, ml_scan)
# -----------------------------------------

# ts_ml: from the block's literal counts
def TML(+Dk: Nat, +ks: List<&2, P.TkM>, +ob: Arr.D.BT, +mk: U32, +depth: U32)
    -> {D.ts_ml(tsr(Dk, TS{ks, ob, mk}), depth) == (tsr(Dk, TS{ks, ob, mk}), D.min_len_of(msum(256n, 9n, flt(ks), 0, 0, (msum(256n, 9n, flt(ks), 0, 0, 0, True{}) >> 10n : U32), False{}), depth)) : D.Ts & U32}:
  +F = flt(ks)
  +X = msum(256n, 9n, F, 0, 0, 0, True{})
  +Y = msum(256n, 9n, F, 0, 0, (X >> 10n : U32), False{})
  Equal.trans(D.Ts & U32, D.ts_ml_t(D.sum_loop(256n, (Arr.AR.toArr(F), 0), 0, 0, True{}), Arr.AR.toArr(tkt(Dk, ks)), mnt(ks), Arr.AR.toArr(fdt(ks)), mcov(ks), Arr.AR.toArr(ob), mk, depth), D.ts_ml_t((Arr.AR.toArr(F), X), Arr.AR.toArr(tkt(Dk, ks)), mnt(ks), Arr.AR.toArr(fdt(ks)), mcov(ks), Arr.AR.toArr(ob), mk, depth), (tsr(Dk, TS{ks, ob, mk}), D.min_len_of(Y, depth)),
    Equal.cong(Array<U32> & U32, D.Ts & U32, r => D.ts_ml_t(r, Arr.AR.toArr(tkt(Dk, ks)), mnt(ks), Arr.AR.toArr(fdt(ks)), mcov(ks), Arr.AR.toArr(ob), mk, depth), D.sum_loop(256n, (Arr.AR.toArr(F), 0), 0, 0, True{}), (Arr.AR.toArr(F), X), SUM(256n, 9n, F, FLP(ks), {==}, 0, 0, 0, True{}, sb9())),
    Equal.cong(Array<U32> & U32, D.Ts & U32, r => D.ts_ml_n(r, Arr.AR.toArr(tkt(Dk, ks)), mnt(ks), Arr.AR.toArr(fdt(ks)), mcov(ks), Arr.AR.toArr(ob), mk, depth), D.sum_loop(256n, (Arr.AR.toArr(F), 0), 0, (X >> 10n : U32), False{}), (Arr.AR.toArr(F), Y), SUM(256n, 9n, F, FLP(ks), {==}, 0, 0, (X >> 10n : U32), False{}, sb9())))

# a byte is below 2^8
def BY8(+d: Nat, +t: Arr.D.BT, +k: Nat) -> {Nat.is_lt(U32.to_nat(Pk.M.byte(d, t, k)), Arr.AR.P2(8n)) == True{} : Bool}:
  C.ule(U32.shrn(Arr.AR.A.at(d, t, Pk.q4(k)), U32.to_nat(U32.shln(Pk.c4(Pk.r4(k)), 3n))), 255)

# us_loop: the byte values seen
def muse(n: Nat, +d: Nat, +t: Arr.D.BT, +U: Arr.D.BT, +j: U32) -> Arr.D.BT:
  match n:
    case 0n:
      U
    case 1n+p:
      muse(p, d, t, Arr.AR.A.put(8n, U, U32.to_nat(Pk.M.byte(d, t, U32.to_nat(j))), 1), (j + 1 : U32))

# its reads in bounds
def ub(n: Nat, +d: Nat, +j: U32) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+p:
      Bool.and(Nat.is_lt(U32.to_nat(U32.shrn(j, 2n)), Arr.AR.P2(d)), ub(p, d, (j + 1 : U32)))

def USL(n: Nat, +d: Nat, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +U: Arr.D.BT, +hU: {Arr.AR.perf(8n, U) == True{} : Bool}, +j: U32, +hb: {ub(n, d, j) == True{} : Bool})
    -> {D.us_loop(n, D.Us{Arr.AR.toArr(t), Arr.AR.toArr(U)}, j) == D.Us{Arr.AR.toArr(t), Arr.AR.toArr(muse(n, d, t, U, j))} : D.Us}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +B = Pk.M.byte(d, t, U32.to_nat(j))
      +U1 = Arr.AR.A.put(8n, U, U32.to_nat(B), 1)
      +hj = Arr.BP.and.l(Nat.is_lt(U32.to_nat(U32.shrn(j, 2n)), Arr.AR.P2(d)), ub(p, d, (j + 1 : U32)), hb)
      +hr = Arr.BP.and.r(Nat.is_lt(U32.to_nat(U32.shrn(j, 2n)), Arr.AR.P2(d)), ub(p, d, (j + 1 : U32)), hb)
      Equal.trans(D.Us, D.us_loop(p, D.us_put(Words.byte_at(Arr.AR.toArr(t), j), Arr.AR.toArr(U)), (j + 1 : U32)), D.us_loop(p, D.Us{Arr.AR.toArr(t), Array.set(U32, Arr.AR.toArr(U), B, 1)}, (j + 1 : U32)), D.Us{Arr.AR.toArr(t), Arr.AR.toArr(muse(p, d, t, U1, (j + 1 : U32)))},
        Equal.cong(Array<U32> & U32, D.Us, r => D.us_loop(p, D.us_put(r, Arr.AR.toArr(U)), (j + 1 : U32)), Words.byte_at(Arr.AR.toArr(t), j), (Arr.AR.toArr(t), B), Lk.byte_at.ok(d, Arr.AR.toArr(t), t, {==}, h, hd, j, hj)),
        Equal.trans(D.Us, D.us_loop(p, D.Us{Arr.AR.toArr(t), Array.set(U32, Arr.AR.toArr(U), B, 1)}, (j + 1 : U32)), D.us_loop(p, D.Us{Arr.AR.toArr(t), Arr.AR.toArr(U1)}, (j + 1 : U32)), D.Us{Arr.AR.toArr(t), Arr.AR.toArr(muse(p, d, t, U1, (j + 1 : U32)))},
          Equal.cong(Array<U32>, D.Us, x => D.us_loop(p, D.Us{Arr.AR.toArr(t), x}, (j + 1 : U32)), Array.set(U32, Arr.AR.toArr(U), B, 1), Arr.AR.toArr(U1), Arr.AR.set.ok(8n, Arr.AR.toArr(U), U, {==}, hU, {==}, B, 1, BY8(d, t, U32.to_nat(j)))),
          USL(p, d, t, h, hd, U1, Arr.AR.perf.put(8n, U, U32.to_nat(B), 1, hU), (j + 1 : U32), hr)))

def MUP(n: Nat, +d: Nat, +t: Arr.D.BT, +U: Arr.D.BT, +hU: {Arr.AR.perf(8n, U) == True{} : Bool}, +j: U32) -> {Arr.AR.perf(8n, muse(n, d, t, U, j)) == True{} : Bool}:
  match n:
    case 0n:
      hU
    case 1n+(+p):
      MUP(p, d, t, Arr.AR.A.put(8n, U, U32.to_nat(Pk.M.byte(d, t, U32.to_nat(j))), 1), Arr.AR.perf.put(8n, U, U32.to_nat(Pk.M.byte(d, t, U32.to_nat(j))), 1, hU), (j + 1 : U32))

def mK(+i: U32, +n: U32) -> Nat:
  U32.to_nat(D.pick(U32.is_lt((n - i : U32), 4096), (n - i : U32), 4096))

# ml_scan's value
def mscan(+d: Nat, +t: Arr.D.BT, +i: U32, +n: U32, +depth: U32, big: Bool) -> U32:
  match big:
    case False{}:
      3
    case True{}:
      D.min_len_of(msum(256n, 8n, muse(mK(i, n), d, t, Pk.Zt(8n), i), 0, 0, 0, True{}), depth)

def bscan(+d: Nat, +i: U32, +n: U32, big: Bool) -> Bool:
  match big:
    case False{}:
      True{}
    case True{}:
      ub(mK(i, n), d, i)

def MSG(big: Bool, +d: Nat, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +i: U32, +n: U32, +depth: U32, +hb: {bscan(d, i, n, big) == True{} : Bool})
    -> {D.ml_go(Arr.AR.toArr(t), i, n, depth, big) == (Arr.AR.toArr(t), mscan(d, t, i, n, depth, big)) : Array<U32> & U32}:
  match big:
    case False{}:
      {==}
    case True{}:
      +K = mK(i, n)
      +U = muse(K, d, t, Pk.Zt(8n), i)
      +e1 = Equal.trans(D.Us, D.us_loop(K, D.Us{Arr.AR.toArr(t), Array.new(U32, 8n, 0)}, i), D.us_loop(K, D.Us{Arr.AR.toArr(t), Arr.AR.toArr(Pk.Zt(8n))}, i), D.Us{Arr.AR.toArr(t), Arr.AR.toArr(U)},
        Equal.cong(Array<U32>, D.Us, x => D.us_loop(K, D.Us{Arr.AR.toArr(t), x}, i), Array.new(U32, 8n, 0), Arr.AR.toArr(Pk.Zt(8n)), Pk.Zt.new(8n)),
        USL(K, d, t, h, hd, Pk.Zt(8n), Pk.Zt.perf(8n), i, hb))
      Equal.trans(Array<U32> & U32, D.us_ml(D.us_loop(K, D.Us{Arr.AR.toArr(t), Array.new(U32, 8n, 0)}, i), depth), D.us_ml(D.Us{Arr.AR.toArr(t), Arr.AR.toArr(U)}, depth), (Arr.AR.toArr(t), mscan(d, t, i, n, depth, True{})),
        Equal.cong(D.Us, Array<U32> & U32, s => D.us_ml(s, depth), D.us_loop(K, D.Us{Arr.AR.toArr(t), Array.new(U32, 8n, 0)}, i), D.Us{Arr.AR.toArr(t), Arr.AR.toArr(U)}, e1),
        Equal.cong(Array<U32> & U32, Array<U32> & U32, r => (Arr.AR.toArr(t), D.ml_used(r, depth)), D.sum_loop(256n, (Arr.AR.toArr(U), 0), 0, 0, True{}), (Arr.AR.toArr(U), msum(256n, 8n, U, 0, 0, 0, True{})), SUM(256n, 8n, U, MUP(K, d, t, Pk.Zt(8n), Pk.Zt.perf(8n), i), {==}, 0, 0, 0, True{}, sb8())))

def MSC(+d: Nat, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +i: U32, +n: U32, +depth: U32, +hb: {bscan(d, i, n, U32.is_ge((n - i : U32), 512)) == True{} : Bool})
    -> {D.ml_scan(Arr.AR.toArr(t), i, n, depth) == (Arr.AR.toArr(t), mscan(d, t, i, n, depth, U32.is_ge((n - i : U32), 512))) : Array<U32> & U32}:
  MSG(U32.is_ge((n - i : U32), 512), d, t, h, hd, i, n, depth, hb)

# ub from bounds: positions j .. j + fuel - 1 below X, 1 + q4(X) < 2^d
def UB(fuel: Nat, +d: Nat, +j: U32, +J: Nat, +X: Nat, +Db: Nat,
    +eJ: {U32.to_nat(j) == J : Nat}, +hJ: {Nat.is_lt(Nat.add(J, fuel), 1n+X) == True{} : Bool},
    +hDb: {Nat.is_lt(Db, 32n) == True{} : Bool}, +hX: {Nat.is_lt(X, Arr.AR.P2(Db)) == True{} : Bool}, +hZ: {Nat.is_lt(1n+Pk.q4(X), Arr.AR.P2(d)) == True{} : Bool}) -> {ub(fuel, d, j) == True{} : Bool}:
  match fuel:
    case 0n:
      {==}
    case 1n+(+p):
      +hs = T.le.step(J, p, X, hJ)
      +h1J = L.le.lt(1n+J, 1n+Nat.add(J, p), 1n+X, L.le.add(J, p), hs)
      +eJ1 = L.inc.ok(Db, hDb, j, J, eJ, L.le.lt(1n+J, X, Arr.AR.P2(Db), h1J, hX))
      +hjx = Equal.trans(Bool, Nat.is_lt(U32.to_nat(j), 1n+X), Nat.is_lt(J, 1n+X), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+X), U32.to_nat(j), J, eJ), L.lt.trans(J, 1n+J, 1n+X, L.lt.self(J), h1J))
      +w = L.le.lt(Pk.q4(U32.to_nat(j)), Pk.q4(X), Arr.AR.P2(d), L.q4.mono(U32.to_nat(j), X, hjx), L.lt.pred(Pk.q4(X), Arr.AR.P2(d), hZ))
      +w2 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32.shrn(j, 2n)), Arr.AR.P2(d)), Nat.is_lt(Pk.q4(U32.to_nat(j)), Arr.AR.P2(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(d)), U32.to_nat(U32.shrn(j, 2n)), Pk.q4(U32.to_nat(j)), Pk.idx.q(j)), w)
      Arr.BP.and.mk(Nat.is_lt(U32.to_nat(U32.shrn(j, 2n)), Arr.AR.P2(d)), ub(p, d, (j + 1 : U32)), w2,
        UB(p, d, (j + 1 : U32), 1n+J, X, Db, eJ1, hs, hDb, hX, hZ))

# min_len_of is 3..9
def rg(+x: U32) -> Bool:
  Bool.and(Nat.is_lt(2n, U32.to_nat(x)), Nat.is_lt(U32.to_nat(x), 10n))

def pkr(c: Bool, +a: U32, +b: U32, +ha: {rg(a) == True{} : Bool}, +hb: {rg(b) == True{} : Bool}) -> {rg(D.pick(c, a, b)) == True{} : Bool}:
  match c:
    case True{}:
      ha
    case False{}:
      hb

def MLR(+used: U32, +depth: U32) -> {rg(D.min_len_of(used, depth)) == True{} : Bool}:
  +m5 = D.pick(U32.is_lt(used, 45), 5, 4)
  +m4 = D.pick(U32.is_lt(used, 16), 6, m5)
  +m3 = D.pick(U32.is_lt(used, 10), 7, m4)
  +m2 = D.pick(U32.is_lt(used, 8), 8, m3)
  +m1 = D.pick(U32.is_lt(used, 6), 9, m2)
  +m = D.pick(U32.is_ge(used, 80), 3, m1)
  +c2 = D.pick(U32.is_lt(depth, 16), 7, 9)
  +c1 = D.pick(U32.is_lt(depth, 10), 5, c2)
  +cap = D.pick(U32.is_lt(depth, 5), 4, c1)
  +rm = pkr(U32.is_ge(used, 80), 3, m1, {==}, pkr(U32.is_lt(used, 6), 9, m2, {==}, pkr(U32.is_lt(used, 8), 8, m3, {==}, pkr(U32.is_lt(used, 10), 7, m4, {==}, pkr(U32.is_lt(used, 16), 6, m5, {==}, pkr(U32.is_lt(used, 45), 5, 4, {==}, {==}))))))
  +rc = pkr(U32.is_lt(depth, 5), 4, c1, {==}, pkr(U32.is_lt(depth, 10), 5, c2, {==}, pkr(U32.is_lt(depth, 16), 7, 9, {==}, {==})))
  pkr(U32.is_lt(m, cap), m, cap, rm, rc)
