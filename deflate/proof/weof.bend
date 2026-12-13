# Step 5 of PROOF-PLAN.md's "Streaming": at the input's end a slice never
# stops short of input (PIn). There the window's view is the whole input's
# view, the model's bits then the tail T of 128 bits or more, so the reader
# is at most 4 bytes past the input's end (EPH), or, in a stored block with
# bytes left, before it (EPS); avail's budget is then 64 bytes more than
# the bytes left (TB), enough for a header (LE64), a symbol (KI64) and a
# stored byte (SA64). NEH, NEU, NES: each of the three PIn stops (header,
# Huffman block, stored block) happens only before the input's end. They
# need the window's size N + 64 below 2^32 (hN64).
import Base
import ./spec.bend as S
import ./stream.bend as St
import ./reader.bend as Rd
import ./hblock.bend as Hb
import ./hb1.bend as Hb1
import ./decoder.bend as Dc
import ./wmodel.bend as Wm
import ./wput.bend as Wp
import ./wrun.bend as Wr
import ./whuf.bend as Wh
import ../deflate.bend as D
import ../window.bend as W
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/divmod.bend as DM

# Nat facts
# ---------

# a - P at least k + 1 puts a at P + k + 1 or past it
def SGK(+k: Nat, a: Nat, P: Nat, +h: {Nat.is_lt(Nat.sub(a, P), 1n+k) == False{} : Bool}) -> {Nat.is_lt(a, Nat.add(P, 1n+k)) == False{} : Bool}:
  match a P:
    case 0n 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(0n, Nat.add(0n, 1n+k)) == False{} : Bool}, h)
    case 0n 1n+(+q):
      Arr.C1.Bool.clash.tf({Nat.is_lt(0n, Nat.add(1n+q, 1n+k)) == False{} : Bool}, h)
    case 1n+(+b) 0n:
      h
    case 1n+(+b) 1n+(+q):
      SGK(k, b, q, h)

# 8 X past 8 K means X past K
def LK(X: Nat, K: Nat, +h: {Nat.is_lt(Nat.mul(X, 8n), 1n+Nat.mul(K, 8n)) == False{} : Bool}) -> {Nat.is_lt(X, 1n+K) == False{} : Bool}:
  match X K:
    case 0n 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(0n, 1n) == False{} : Bool}, h)
    case 0n 1n+(+k):
      Arr.C1.Bool.clash.tf({Nat.is_lt(0n, 2n+k) == False{} : Bool}, h)
    case 1n+(+x) 0n:
      Nt.lt0(x)
    case 1n+(+x) 1n+(+k):
      LK(x, k, h)

# P below N: N - P positive
def SUBP(N: Nat, P: Nat, +h: {Nat.is_lt(P, N) == True{} : Bool}) -> {Nat.is_lt(0n, Nat.sub(N, P)) == True{} : Bool}:
  match N P:
    case 0n 0n:
      Nt.clash.ft({Nat.is_lt(0n, 0n) == True{} : Bool}, h)
    case 0n 1n+(+q):
      Nt.clash.ft({Nat.is_lt(0n, 0n) == True{} : Bool}, h)
    case 1n+(+a) 0n:
      {==}
    case 1n+(+a) 1n+(+q):
      SUBP(a, q, h)

# U32 facts
# ---------

def NZ0.go(t: Bool, +y: U32, +e: {U32.is_eq(y, 0) == t : Bool}, +h: {Nat.is_lt(0n, U32.to_nat(y)) == True{} : Bool}) -> {U32.is_eq(y, 0) == False{} : Bool}:
  match t:
    case False{}:
      e
    case True{}:
      +ey = Nt.ueq(y, 0, e)
      Nt.clash.ft({U32.is_eq(y, 0) == False{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(0n, U32.to_nat(0)), True{}, {==},
        Equal.trans(Bool, Nat.is_lt(0n, U32.to_nat(0)), Nat.is_lt(0n, U32.to_nat(y)), True{}, Equal.cong(U32, Bool, w => Nat.is_lt(0n, U32.to_nat(w)), 0, y, Equal.sym(U32, y, 0, ey)), h)))

# a positive word is nonzero
def NZ0(+y: U32, +h: {Nat.is_lt(0n, U32.to_nat(y)) == True{} : Bool}) -> {U32.is_eq(y, 0) == False{} : Bool}:
  NZ0.go(U32.is_eq(y, 0), y, {==}, h)

def MIN0.go(c: Bool, +a: U32, +b: U32, +e: {U32.is_lt(a, b) == c : Bool}, +ha: {U32.is_eq(a, 0) == False{} : Bool}, +hb: {U32.is_eq(b, 0) == False{} : Bool}) -> {U32.is_eq(D.pick(c, a, b), 0) == False{} : Bool}:
  match c:
    case True{}:
      ha
    case False{}:
      hb

# the smaller of two nonzero words is nonzero
def MIN0(+a: U32, +b: U32, +ha: {U32.is_eq(a, 0) == False{} : Bool}, +hb: {U32.is_eq(b, 0) == False{} : Bool}) -> {U32.is_eq(W.min(a, b), 0) == False{} : Bool}:
  MIN0.go(U32.is_lt(a, b), a, b, {==}, ha, hb)

def DV0.go(t: Bool, +c: U32, +e: {U32.is_eq(U32.div(c, 6), 0) == t : Bool}, +h6: {Nat.is_lt(U32.to_nat(c), 6n) == False{} : Bool}) -> {U32.is_eq(U32.div(c, 6), 0) == False{} : Bool}:
  match t:
    case False{}:
      e
    case True{}:
      +ed = Nt.ueq(U32.div(c, 6), 0, e)
      +Mn = U32.to_nat(U32.mod(c, 6))
      +e2 = Equal.trans(Nat, Mn, Nat.add(Nat.mul(U32.to_nat(U32.div(c, 6)), U32.to_nat(6)), Mn), U32.to_nat(c),
        Equal.cong(U32, Nat, x => Nat.add(Nat.mul(U32.to_nat(x), U32.to_nat(6)), Mn), 0, U32.div(c, 6), Equal.sym(U32, U32.div(c, 6), 0, ed)),
        Nt.ud.eq(c, 6, DM.div.ok(c, 6, {==}, {==})))
      +hl = Equal.trans(Bool, Nat.is_lt(U32.to_nat(c), 6n), Nat.is_lt(Mn, U32.to_nat(6)), True{},
        Equal.cong(Nat, Bool, x => Nat.is_lt(x, 6n), U32.to_nat(c), Mn, Equal.sym(Nat, Mn, U32.to_nat(c), e2)), Nt.ud.lt(c, 6, DM.div.ok(c, 6, {==}, {==})))
      Arr.C1.Bool.clash.tf({U32.is_eq(U32.div(c, 6), 0) == False{} : Bool}, Equal.trans(Bool, True{}, Nat.is_lt(U32.to_nat(c), 6n), False{}, Equal.sym(Bool, Nat.is_lt(U32.to_nat(c), 6n), True{}, hl), h6))

# a word of 6 or more, divided by 6, is nonzero
def DV0(+c: U32, +h6: {Nat.is_lt(U32.to_nat(c), 6n) == False{} : Bool}) -> {U32.is_eq(U32.div(c, 6), 0) == False{} : Bool}:
  DV0.go(U32.is_eq(U32.div(c, 6), 0), c, {==}, h6)

# Budgets of 64 bytes or more
# ---------------------------

# a header slice runs
def LE64(+b: U32, +X: Nat, +hb: {U32.to_nat(b) == Nat.add(64n, X) : Nat}) -> {U32.is_le(1, b) == True{} : Bool}:
  Equal.trans(Bool, U32.is_le(1, b), Bool.not(Nat.is_lt(U32.to_nat(b), U32.to_nat(1))), True{}, Arr.BP.U.le(1, b),
    Equal.cong(Nat, Bool, x => Bool.not(Nat.is_lt(x, 1n)), U32.to_nat(b), Nat.add(64n, X), hb))

# a Huffman slice has room for symbols
def KI64(+b: U32, +X: Nat, +hb: {U32.to_nat(b) == Nat.add(64n, X) : Nat}) -> {U32.is_eq(Wh.ki(b), 0) == False{} : Bool}:
  +c16 = Equal.trans(Bool, U32.is_lt(16, b), Nat.is_lt(U32.to_nat(16), U32.to_nat(b)), True{}, Arr.AR.u32.lt(16, b),
    Equal.cong(Nat, Bool, x => Nat.is_lt(16n, x), U32.to_nat(b), Nat.add(64n, X), hb))
  +h16 = Equal.cong(Nat, Bool, x => Nat.is_lt(x, 16n), U32.to_nat(b), Nat.add(64n, X), hb)
  +es = Equal.trans(Nat, U32.to_nat((b - 16 : U32)), Nat.sub(U32.to_nat(b), U32.to_nat(16)), Nat.add(48n, X), Arr.BP.U.sub(b, 16, h16),
    Equal.cong(Nat, Nat, x => Nat.sub(x, 16n), U32.to_nat(b), Nat.add(64n, X), hb))
  +h6 = Equal.cong(Nat, Bool, x => Nat.is_lt(x, 6n), U32.to_nat((b - 16 : U32)), Nat.add(48n, X), es)
  Equal.trans(Bool, U32.is_eq(Wh.ki(b), 0), U32.is_eq(U32.div((b - 16 : U32), 6), 0), False{},
    Equal.cong(Bool, Bool, c => U32.is_eq(D.pick(c, U32.div((b - 16 : U32), 6), 0), 0), U32.is_lt(16, b), True{}, c16),
    DV0((b - 16 : U32), h6))

# a stored slice has bytes to copy (X of them past the reader)
def SA64(+b: U32, +X: Nat, +hb: {U32.to_nat(b) == Nat.add(64n, X) : Nat}, +hX: {Nat.is_lt(0n, X) == True{} : Bool}) -> {U32.is_eq(D.pick(U32.is_lt(b, 64), 0, (b - 64 : U32)), 0) == False{} : Bool}:
  +h64 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(b), 64n), Nat.is_lt(Nat.add(64n, X), 64n), False{},
    Equal.cong(Nat, Bool, x => Nat.is_lt(x, 64n), U32.to_nat(b), Nat.add(64n, X), hb), Nt.lt0(X))
  +c64 = Equal.trans(Bool, U32.is_lt(b, 64), Nat.is_lt(U32.to_nat(b), U32.to_nat(64)), False{}, Arr.AR.u32.lt(b, 64), h64)
  +es = Equal.trans(Nat, U32.to_nat((b - 64 : U32)), Nat.sub(U32.to_nat(b), U32.to_nat(64)), X, Arr.BP.U.sub(b, 64, h64),
    Equal.trans(Nat, Nat.sub(U32.to_nat(b), 64n), Nat.sub(X, 0n), X, Equal.cong(Nat, Nat, x => Nat.sub(x, 64n), U32.to_nat(b), Nat.add(64n, X), hb), Lk.sub0(X)))
  Equal.trans(Bool, U32.is_eq(D.pick(U32.is_lt(b, 64), 0, (b - 64 : U32)), 0), U32.is_eq((b - 64 : U32), 0), False{},
    Equal.cong(Bool, Bool, c => U32.is_eq(D.pick(c, 0, (b - 64 : U32)), 0), U32.is_lt(b, 64), False{}, c64),
    NZ0((b - 64 : U32), Equal.trans(Bool, Nat.is_lt(0n, U32.to_nat((b - 64 : U32))), Nat.is_lt(0n, X), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(0n, x), U32.to_nat((b - 64 : U32)), X, es), hX)))

# The reader at the input's end
# -----------------------------

# Exported: at the input's end, a view of the model's bits M then T (128
# or more) has the reader at most 4 bytes past the window's N (the view
# ends xb <= 16 bytes past it)
def EPH(+xb: Nat, +hxb: {Nat.is_lt(16n, xb) == False{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == True{} : Bool}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool},
    +T: List<&2, Bool>, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool}, +P: Nat, +C: Nat, +buf: U32, +hC: {Nat.is_lt(C, 33n) == True{} : Bool}, +M: List<&2, Bool>,
    +hV: {Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), xb), Nat.add(I, P), C, buf) == S.app(M, T) : List<&2, Bool>}) -> {Nat.is_lt(Nat.add(4n, N), P) == False{} : Bool}:
  +Wh = Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), xb), Nat.add(I, P), C, buf)
  +V = Rd.VW(Wp.win(z, I, N), Nat.add(N, xb), P, C, buf)
  +X = Nat.sub(Nat.add(N, xb), P)
  +h1 = Wr.FIT.e(Wh, V, [], M, T, Wr.WX(xb, True{}, z, I, N, hE, hzI, P, C, buf, {==}), hV, hT)
  +h2 = Equal.trans(Bool, Nat.is_lt(Nat.add(C, Nat.mul(X, 8n)), 128n), Nat.is_lt(S.blen(V), 128n), False{},
    Equal.cong(Nat, Bool, x => Nat.is_lt(x, 128n), Nat.add(C, Nat.mul(X, 8n)), S.blen(V), Equal.sym(Nat, S.blen(V), Nat.add(C, Nat.mul(X, 8n)), Dc.vw.len(Wp.win(z, I, N), Nat.add(N, xb), P, C, buf))), h1)
  +h4x = SGK(11n, Nat.add(N, xb), P, Dc.L12(C, X, hC, h2))
  +h4 = Nt.le.nlt(Nat.add(P, 12n), Nat.add(N, 16n), Nt.le.trans(Nat.add(P, 12n), Nat.add(N, xb), Nat.add(N, 16n), Nt.nlt.le(Nat.add(P, 12n), Nat.add(N, xb), h4x), Wr.XLE(N, xb, hxb)))
  Equal.trans(Bool, Nat.is_lt(Nat.add(16n, N), Nat.add(12n, P)), Nat.is_lt(Nat.add(N, 16n), Nat.add(P, 12n)), False{},
    Equal.trans(Bool, Nat.is_lt(Nat.add(16n, N), Nat.add(12n, P)), Nat.is_lt(Nat.add(N, 16n), Nat.add(12n, P)), Nat.is_lt(Nat.add(N, 16n), Nat.add(P, 12n)),
      Equal.cong(Nat, Bool, x => Nat.is_lt(x, Nat.add(12n, P)), Nat.add(16n, N), Nat.add(N, 16n), Arr.C4.Nat.add_comm(16n, N)),
      Equal.cong(Nat, Bool, y => Nat.is_lt(Nat.add(N, 16n), y), Nat.add(12n, P), Nat.add(P, 12n), Arr.C4.Nat.add_comm(12n, P))),
    h4)

# Exported: ... and with a view (C = 0) of A, nonempty, then M and T, the
# reader is before N
def EPS(+xb: Nat, +hxb: {Nat.is_lt(16n, xb) == False{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == True{} : Bool}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool},
    +T: List<&2, Bool>, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool}, +P: Nat, +A: List<&2, Bool>, +M: List<&2, Bool>, +hA: {Nat.is_lt(0n, S.blen(A)) == True{} : Bool},
    +hV: {Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), xb), Nat.add(I, P), 0n, 0) == S.app(S.app(A, M), T) : List<&2, Bool>}) -> {Nat.is_lt(P, N) == True{} : Bool}:
  +Wh = Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), xb), Nat.add(I, P), 0n, 0)
  +V = Rd.VW(Wp.win(z, I, N), Nat.add(N, xb), P, 0n, 0)
  +X = Nat.sub(Nat.add(N, xb), P)
  +B = S.blen(A)
  +h1 = Wr.FIT.e(Wh, V, A, M, T, Wr.WX(xb, True{}, z, I, N, hE, hzI, P, 0n, 0, {==}), hV, hT)
  +a1 = Nt.nlt.le(Nat.add(B, 128n), S.blen(V), h1)
  +a2 = Equal.trans(Bool, Nat.is_lt(129n, 1n+Nat.add(B, 128n)), Nat.is_lt(129n, 1n+Nat.add(128n, B)), True{},
    Equal.cong(Nat, Bool, x => Nat.is_lt(129n, 1n+x), Nat.add(B, 128n), Nat.add(128n, B), Arr.C4.Nat.add_comm(B, 128n)), hA)
  +h2 = Nt.le.nlt(129n, S.blen(V), Nt.le.trans(129n, Nat.add(B, 128n), S.blen(V), a2, a1))
  +h3 = Equal.trans(Bool, Nat.is_lt(Nat.mul(X, 8n), 129n), Nat.is_lt(S.blen(V), 129n), False{},
    Equal.cong(Nat, Bool, x => Nat.is_lt(x, 129n), Nat.mul(X, 8n), S.blen(V), Equal.sym(Nat, S.blen(V), Nat.mul(X, 8n), Dc.vw.len(Wp.win(z, I, N), Nat.add(N, xb), P, 0n, 0))), h2)
  +h4x = SGK(16n, Nat.add(N, xb), P, LK(X, 16n, h3))
  +h4 = Nt.le.nlt(Nat.add(P, 17n), Nat.add(N, 16n), Nt.le.trans(Nat.add(P, 17n), Nat.add(N, xb), Nat.add(N, 16n), Nt.nlt.le(Nat.add(P, 17n), Nat.add(N, xb), h4x), Wr.XLE(N, xb, hxb)))
  +h5 = Equal.trans(Bool, Nat.is_lt(Nat.add(16n, N), Nat.add(17n, P)), Nat.is_lt(Nat.add(N, 16n), Nat.add(P, 17n)), False{},
    Equal.trans(Bool, Nat.is_lt(Nat.add(16n, N), Nat.add(17n, P)), Nat.is_lt(Nat.add(N, 16n), Nat.add(17n, P)), Nat.is_lt(Nat.add(N, 16n), Nat.add(P, 17n)),
      Equal.cong(Nat, Bool, x => Nat.is_lt(x, Nat.add(17n, P)), Nat.add(16n, N), Nat.add(N, 16n), Arr.C4.Nat.add_comm(16n, N)),
      Equal.cong(Nat, Bool, y => Nat.is_lt(Nat.add(N, 16n), y), Nat.add(17n, P), Nat.add(P, 17n), Arr.C4.Nat.add_comm(17n, P))),
    h4)
  Nt.nlt.le(1n+P, N, h5)

def e64() -> {U32.to_nat(64) == 64n : Nat}:
  {==}

# the bytes past the reader (avail's)
def xv(+p: U32, +n: U32) -> U32:
  D.pick(U32.is_lt(p, n), (n - p : U32), 0)

# Exported: the reader at most 4 bytes past the window's end, avail's
# budget at the input's end is the bytes past the reader and 64 more
def TB(+p: U32, +n: U32, +P: Nat, +N: Nat, +hp: {U32.to_nat(p) == P : Nat}, +hn: {U32.to_nat(n) == N : Nat}, +h64: {Nat.is_lt(Nat.add(N, 64n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool},
    +h4: {Nat.is_lt(Nat.add(4n, N), P) == False{} : Bool}) -> {U32.to_nat(Wh.bud(True{}, p, n)) == Nat.add(64n, U32.to_nat(xv(p, n))) : Nat}:
  +X = xv(p, n)
  +Xn = U32.to_nat(X)
  +h8 = Arr.BP.lt.trans(Nat.add(N, 8n), Nat.add(N, 64n), Arr.C4.Nat.up(32n, 1n), Nt.lt.addl(N, 8n, 64n, {==}), h64)
  +ua = Nt.uaeq(n, 8, N, 8n, hn, Rd.eight())
  +e8 = Equal.trans(Nat, U32.to_nat((n + 8 : U32)), Nat.add(U32.to_nat(n), U32.to_nat(8)), Nat.add(N, 8n),
    Arr.BP.U.add(n, 8, Nt.lt.sub(Nat.add(U32.to_nat(n), U32.to_nat(8)), Nat.add(N, 8n), Arr.C4.Nat.up(32n, 1n), ua, h8)), ua)
  +a = Nt.nlt.le(P, Nat.add(4n, N), h4)
  +b = Equal.trans(Bool, Nat.is_lt(Nat.add(4n, N), 1n+Nat.add(N, 8n)), Nat.is_lt(Nat.add(4n, N), 1n+Nat.add(8n, N)), True{},
    Equal.cong(Nat, Bool, y => Nat.is_lt(Nat.add(4n, N), 1n+y), Nat.add(N, 8n), Nat.add(8n, N), Arr.C4.Nat.add_comm(N, 8n)), Nt.le.addl(4n, N))
  +d8 = Nt.le.nlt(P, Nat.add(N, 8n), Nt.le.trans(P, Nat.add(4n, N), Nat.add(N, 8n), a, b))
  +ec = Equal.trans(Bool, U32.is_lt((n + 8 : U32), p), Nat.is_lt(U32.to_nat((n + 8 : U32)), U32.to_nat(p)), False{}, Arr.AR.u32.lt((n + 8 : U32), p),
    Equal.trans(Bool, Nat.is_lt(U32.to_nat((n + 8 : U32)), U32.to_nat(p)), Nat.is_lt(Nat.add(N, 8n), U32.to_nat(p)), False{},
      Equal.cong(Nat, Bool, x => Nat.is_lt(x, U32.to_nat(p)), U32.to_nat((n + 8 : U32)), Nat.add(N, 8n), e8),
      Equal.trans(Bool, Nat.is_lt(Nat.add(N, 8n), U32.to_nat(p)), Nat.is_lt(Nat.add(N, 8n), P), False{}, Equal.cong(Nat, Bool, y => Nat.is_lt(Nat.add(N, 8n), y), U32.to_nat(p), P, hp), d8)))
  +eb = Equal.cong(Bool, U32, c => D.pick(c, 0, (X + 64 : U32)), U32.is_lt((n + 8 : U32), p), False{}, ec)
  +hx = Nt.le.rwb(Xn, Nat.sub(U32.to_nat(n), U32.to_nat(p)), Nat.sub(N, U32.to_nat(p)), Equal.cong(Nat, Nat, y => Nat.sub(y, U32.to_nat(p)), U32.to_nat(n), N, hn), Wr.BUD(p, n))
  +hxN = Nt.le.trans(Xn, Nat.sub(N, U32.to_nat(p)), N, hx, Hb1.sub.le(N, U32.to_nat(p)))
  +hs = Nt.lelt(Nat.add(Xn, 64n), Nat.add(N, 64n), Arr.C4.Nat.up(32n, 1n), Nt.add.le(Xn, 64n, N, 64n, hxN, Nt.le.refl(64n)), h64)
  Equal.trans(Nat, U32.to_nat(Wh.bud(True{}, p, n)), U32.to_nat((X + 64 : U32)), Nat.add(64n, Xn), Equal.cong(U32, Nat, w => U32.to_nat(w), Wh.bud(True{}, p, n), (X + 64 : U32), eb),
    Equal.trans(Nat, U32.to_nat((X + 64 : U32)), Nat.add(Xn, U32.to_nat(64)), Nat.add(64n, Xn),
      Arr.BP.U.add(X, 64, Nt.lt.sub(Nat.add(Xn, U32.to_nat(64)), Nat.add(Xn, 64n), Arr.C4.Nat.up(32n, 1n), Nt.uaeq(X, 64, Xn, 64n, {==}, e64()), hs)),
      Equal.trans(Nat, Nat.add(Xn, U32.to_nat(64)), Nat.add(Xn, 64n), Nat.add(64n, Xn), Nt.uaeq(X, 64, Xn, 64n, {==}, e64()), Arr.C4.Nat.add_comm(Xn, 64n))))

# the bytes past a reader before N are positive
def XPOS(+p: U32, +n: U32, +P: Nat, +N: Nat, +hp: {U32.to_nat(p) == P : Nat}, +hn: {U32.to_nat(n) == N : Nat}, +h: {Nat.is_lt(P, N) == True{} : Bool}) -> {Nat.is_lt(0n, U32.to_nat(xv(p, n))) == True{} : Bool}:
  +eNP = Equal.trans(Bool, Nat.is_lt(U32.to_nat(p), U32.to_nat(n)), Nat.is_lt(P, U32.to_nat(n)), Nat.is_lt(P, N),
    Equal.cong(Nat, Bool, x => Nat.is_lt(x, U32.to_nat(n)), U32.to_nat(p), P, hp), Equal.cong(Nat, Bool, y => Nat.is_lt(P, y), U32.to_nat(n), N, hn))
  +c = Equal.trans(Bool, U32.is_lt(p, n), Nat.is_lt(U32.to_nat(p), U32.to_nat(n)), True{}, Arr.AR.u32.lt(p, n), Equal.trans(Bool, Nat.is_lt(U32.to_nat(p), U32.to_nat(n)), Nat.is_lt(P, N), True{}, eNP, h))
  +hnp = Arr.V.Lt.asym(U32.to_nat(p), U32.to_nat(n), Equal.trans(Bool, Nat.is_lt(U32.to_nat(p), U32.to_nat(n)), Nat.is_lt(P, N), True{}, eNP, h))
  +es = Equal.trans(Nat, U32.to_nat((n - p : U32)), Nat.sub(U32.to_nat(n), U32.to_nat(p)), Nat.sub(N, P), Arr.BP.U.sub(n, p, hnp),
    Equal.trans(Nat, Nat.sub(U32.to_nat(n), U32.to_nat(p)), Nat.sub(N, U32.to_nat(p)), Nat.sub(N, P), Equal.cong(Nat, Nat, x => Nat.sub(x, U32.to_nat(p)), U32.to_nat(n), N, hn), Equal.cong(Nat, Nat, y => Nat.sub(N, y), U32.to_nat(p), P, hp)))
  Equal.trans(Bool, Nat.is_lt(0n, U32.to_nat(xv(p, n))), Nat.is_lt(0n, U32.to_nat((n - p : U32))), True{},
    Equal.cong(Bool, Bool, c2 => Nat.is_lt(0n, U32.to_nat(D.pick(c2, (n - p : U32), 0))), U32.is_lt(p, n), True{}, c),
    Equal.trans(Bool, Nat.is_lt(0n, U32.to_nat((n - p : U32))), Nat.is_lt(0n, Nat.sub(N, P)), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(0n, x), U32.to_nat((n - p : U32)), Nat.sub(N, P), es), SUBP(N, P, h)))

# a stored block's bytes left (left nonzero) have bits
def BSNZ(bs: List<&2, U32>, +left: U32, +hleft: {U32.to_nat(left) == St.lenb(bs) : Nat}, +hl0: {U32.is_eq(left, 0) == False{} : Bool}) -> {Nat.is_lt(0n, S.blen(S.bbits(bs))) == True{} : Bool}:
  match bs:
    case Nil{}:
      +e0 = Nt.uinj(left, 0, hleft)
      Arr.C1.Bool.clash.tf({Nat.is_lt(0n, S.blen(S.bbits([]))) == True{} : Bool}, Equal.trans(Bool, True{}, U32.is_eq(left, 0), False{}, Equal.cong(U32, Bool, w => U32.is_eq(w, 0), 0, left, Equal.sym(U32, left, 0, e0)), hl0))
    case Con{+b, +t}:
      {==}

# Short input before the end
# ---------------------------

# Exported: the input runs short only before its end, less than 1024
# bytes past the reader
def kin(+eof: Bool, +N: Nat, +P: Nat) -> Bool:
  Bool.and(Bool.not(eof), Nat.is_lt(Nat.sub(N, P), 1024n))

def SUB0(N: Nat, P: Nat, +h: {Nat.is_lt(P, N) == False{} : Bool}) -> {Nat.sub(N, P) == 0n : Nat}:
  match N P:
    case 0n 0n:
      {==}
    case 0n 1n+(+q):
      {==}
    case 1n+(+a) 0n:
      Arr.C1.Bool.clash.tf({Nat.sub(1n+a, 0n) == 0n : Nat}, h)
    case 1n+(+a) 1n+(+q):
      SUB0(a, q, h)

# a - P below K puts a below P + K
def SLT(a: Nat, P: Nat, +K: Nat, +h: {Nat.is_lt(Nat.sub(a, P), K) == True{} : Bool}) -> {Nat.is_lt(a, Nat.add(P, K)) == True{} : Bool}:
  match a P:
    case 0n 0n:
      h
    case 0n 1n+(+q):
      {==}
    case 1n+(+b) 0n:
      h
    case 1n+(+b) 1n+(+q):
      SLT(b, q, K, h)

def LOW.go(c: Bool, +p: U32, +n: U32, +P: Nat, +N: Nat, +hp: {U32.to_nat(p) == P : Nat}, +hn: {U32.to_nat(n) == N : Nat}, +e: {U32.is_lt(p, n) == c : Bool},
    +h: {Nat.is_lt(U32.to_nat(D.pick(c, (n - p : U32), 0)), 1024n) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(N, P), 1024n) == True{} : Bool}:
  match c:
    case True{}:
      +eNP = Equal.trans(Bool, Nat.is_lt(U32.to_nat(p), U32.to_nat(n)), Nat.is_lt(P, U32.to_nat(n)), Nat.is_lt(P, N),
      Equal.cong(Nat, Bool, x => Nat.is_lt(x, U32.to_nat(n)), U32.to_nat(p), P, hp), Equal.cong(Nat, Bool, y => Nat.is_lt(P, y), U32.to_nat(n), N, hn))
      +ec = Equal.trans(Bool, Nat.is_lt(P, N), U32.is_lt(p, n), c, Equal.trans(Bool, Nat.is_lt(P, N), Nat.is_lt(U32.to_nat(p), U32.to_nat(n)), U32.is_lt(p, n), Equal.sym(Bool, Nat.is_lt(U32.to_nat(p), U32.to_nat(n)), Nat.is_lt(P, N), eNP), Equal.sym(Bool, U32.is_lt(p, n), Nat.is_lt(U32.to_nat(p), U32.to_nat(n)), Arr.AR.u32.lt(p, n))), e)
      +hnp = Arr.V.Lt.asym(U32.to_nat(p), U32.to_nat(n), Equal.trans(Bool, Nat.is_lt(U32.to_nat(p), U32.to_nat(n)), Nat.is_lt(P, N), True{}, eNP, ec))
      +es = Equal.trans(Nat, U32.to_nat((n - p : U32)), Nat.sub(U32.to_nat(n), U32.to_nat(p)), Nat.sub(N, P), Arr.BP.U.sub(n, p, hnp),
        Equal.trans(Nat, Nat.sub(U32.to_nat(n), U32.to_nat(p)), Nat.sub(N, U32.to_nat(p)), Nat.sub(N, P), Equal.cong(Nat, Nat, x => Nat.sub(x, U32.to_nat(p)), U32.to_nat(n), N, hn), Equal.cong(Nat, Nat, y => Nat.sub(N, y), U32.to_nat(p), P, hp)))
      Equal.trans(Bool, Nat.is_lt(Nat.sub(N, P), 1024n), Nat.is_lt(U32.to_nat((n - p : U32)), 1024n), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, 1024n), Nat.sub(N, P), U32.to_nat((n - p : U32)), Equal.sym(Nat, U32.to_nat((n - p : U32)), Nat.sub(N, P), es)), h)
    case False{}:
      +eNP = Equal.trans(Bool, Nat.is_lt(U32.to_nat(p), U32.to_nat(n)), Nat.is_lt(P, U32.to_nat(n)), Nat.is_lt(P, N),
      Equal.cong(Nat, Bool, x => Nat.is_lt(x, U32.to_nat(n)), U32.to_nat(p), P, hp), Equal.cong(Nat, Bool, y => Nat.is_lt(P, y), U32.to_nat(n), N, hn))
      +ec = Equal.trans(Bool, Nat.is_lt(P, N), U32.is_lt(p, n), c, Equal.trans(Bool, Nat.is_lt(P, N), Nat.is_lt(U32.to_nat(p), U32.to_nat(n)), U32.is_lt(p, n), Equal.sym(Bool, Nat.is_lt(U32.to_nat(p), U32.to_nat(n)), Nat.is_lt(P, N), eNP), Equal.sym(Bool, U32.is_lt(p, n), Nat.is_lt(U32.to_nat(p), U32.to_nat(n)), Arr.AR.u32.lt(p, n))), e)
      Equal.cong(Nat, Bool, x => Nat.is_lt(x, 1024n), Nat.sub(N, P), 0n, SUB0(N, P, ec))

# fewer than 1024 bytes past the reader: N - P below 1024
def LOW(+p: U32, +n: U32, +P: Nat, +N: Nat, +hp: {U32.to_nat(p) == P : Nat}, +hn: {U32.to_nat(n) == N : Nat}, +h: {Nat.is_lt(U32.to_nat(xv(p, n)), 1024n) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(N, P), 1024n) == True{} : Bool}:
  LOW.go(U32.is_lt(p, n), p, n, P, N, hp, hn, {==}, h)

def MINZ.go(c: Bool, +a: U32, +b: U32, +e: {U32.is_lt(a, b) == c : Bool}, +ha: {U32.is_eq(a, 0) == False{} : Bool}, +h: {U32.is_eq(D.pick(c, a, b), 0) == True{} : Bool}) -> {U32.is_eq(b, 0) == True{} : Bool}:
  match c:
    case True{}:
      Nt.clash.ft({U32.is_eq(b, 0) == True{} : Bool}, Equal.trans(Bool, False{}, U32.is_eq(a, 0), True{}, Equal.sym(Bool, U32.is_eq(a, 0), False{}, ha), h))
    case False{}:
      h

# the smaller of a nonzero word and b zero: b zero
def MINZ(+a: U32, +b: U32, +ha: {U32.is_eq(a, 0) == False{} : Bool}, +h: {U32.is_eq(W.min(a, b), 0) == True{} : Bool}) -> {U32.is_eq(b, 0) == True{} : Bool}:
  MINZ.go(U32.is_lt(a, b), a, b, {==}, ha, h)

# a zero word is below 1024
def ZLT(+X: U32, +h: {U32.is_eq(X, 0) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(X), 1024n) == True{} : Bool}:
  Equal.cong(U32, Bool, w => Nat.is_lt(U32.to_nat(w), 1024n), X, 0, Nt.ueq(X, 0, h))

def KIZ.go(c: Bool, +X: U32, +e: {U32.is_lt(16, X) == c : Bool}, +h: {U32.is_eq(D.pick(c, U32.div((X - 16 : U32), 6), 0), 0) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(X), 1024n) == True{} : Bool}:
  match c:
    case False{}:
      +el = Equal.trans(Bool, Nat.is_lt(16n, U32.to_nat(X)), U32.is_lt(16, X), c, Equal.sym(Bool, U32.is_lt(16, X), Nat.is_lt(U32.to_nat(16), U32.to_nat(X)), Arr.AR.u32.lt(16, X)), e)
      Arr.BP.lt.trans(U32.to_nat(X), 17n, 1024n, Nt.nlt.le(U32.to_nat(X), 16n, el), {==})
    case True{}:
      +el = Equal.trans(Bool, Nat.is_lt(16n, U32.to_nat(X)), U32.is_lt(16, X), c, Equal.sym(Bool, U32.is_lt(16, X), Nat.is_lt(U32.to_nat(16), U32.to_nat(X)), Arr.AR.u32.lt(16, X)), e)
      +c6 = (X - 16 : U32)
      +ed = Nt.ueq(U32.div(c6, 6), 0, h)
      +Mn = U32.to_nat(U32.mod(c6, 6))
      +e2 = Equal.trans(Nat, Mn, Nat.add(Nat.mul(U32.to_nat(U32.div(c6, 6)), U32.to_nat(6)), Mn), U32.to_nat(c6),
        Equal.cong(U32, Nat, x => Nat.add(Nat.mul(U32.to_nat(x), U32.to_nat(6)), Mn), 0, U32.div(c6, 6), Equal.sym(U32, U32.div(c6, 6), 0, ed)),
        Nt.ud.eq(c6, 6, DM.div.ok(c6, 6, {==}, {==})))
      +h6 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(c6), 6n), Nat.is_lt(Mn, U32.to_nat(6)), True{},
        Equal.cong(Nat, Bool, x => Nat.is_lt(x, 6n), U32.to_nat(c6), Mn, Equal.sym(Nat, Mn, U32.to_nat(c6), e2)), Nt.ud.lt(c6, 6, DM.div.ok(c6, 6, {==}, {==})))
      +h16 = Arr.V.Lt.asym(16n, U32.to_nat(X), el)
      +es = Arr.BP.U.sub(X, 16, h16)
      +h7 = Equal.trans(Bool, Nat.is_lt(Nat.sub(U32.to_nat(X), 16n), 6n), Nat.is_lt(U32.to_nat(c6), 6n), True{},
        Equal.cong(Nat, Bool, x => Nat.is_lt(x, 6n), Nat.sub(U32.to_nat(X), 16n), U32.to_nat(c6), Equal.sym(Nat, U32.to_nat(c6), Nat.sub(U32.to_nat(X), U32.to_nat(16)), es)), h6)
      Arr.BP.lt.trans(U32.to_nat(X), 22n, 1024n, SLT(U32.to_nat(X), 16n, 6n, h7), {==})

# no symbol's room in a budget: below 1024
def KIZ(+X: U32, +h: {U32.is_eq(Wh.ki(X), 0) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(X), 1024n) == True{} : Bool}:
  KIZ.go(U32.is_lt(16, X), X, {==}, h)

def NOTF(b: Bool, +h: {Bool.not(b) == False{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      Arr.C1.Bool.clash.tf({False{} == True{} : Bool}, h)

# The PIn stops
# -------------

# Exported: a header slice stops short of input only before the input's
# end, and with less than 1024 bytes past the reader
def NEH(+xb: Nat, +hxb: {Nat.is_lt(16n, xb) == False{} : Bool}, eof: Bool, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool},
    +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hN64: {Nat.is_lt(Nat.add(N, 64n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +T: List<&2, Bool>, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool},
    +r: Hb.RS, +M: List<&2, Bool>, +hi: {Hb.rinv(r) == True{} : Bool}, +hV: {Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), xb), Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r)) == S.app(M, T) : List<&2, Bool>},
    +ec: {U32.is_le(D.pick(eof, 1, 1024), Wh.bud(eof, Hb.rpos(r), n)) == False{} : Bool}) -> {kin(eof, N, Hb.rP(r)) == True{} : Bool}:
  match eof:
    case False{}:
      +X = xv(Hb.rpos(r), n)
      +h1 = Equal.trans(Bool, Bool.not(Nat.is_lt(U32.to_nat(X), U32.to_nat(1024))), U32.is_le(1024, X), False{}, Equal.sym(Bool, U32.is_le(1024, X), Bool.not(Nat.is_lt(U32.to_nat(X), U32.to_nat(1024))), Arr.BP.U.le(1024, X)), ec)
      LOW(Hb.rpos(r), n, Hb.rP(r), N, Hb.ri.P(r, hi), hn, NOTF(Nat.is_lt(U32.to_nat(X), U32.to_nat(1024)), h1))
    case True{}:
      +h4 = EPH(xb, hxb, z, I, N, hE, hzI, T, hT, Hb.rP(r), Hb.rC(r), Hb.rbuf(r), Hb.ri.c33(r, hi), M, hV)
      +eb = TB(Hb.rpos(r), n, Hb.rP(r), N, Hb.ri.P(r, hi), hn, hN64, h4)
      Arr.C1.Bool.clash.tf({kin(True{}, N, Hb.rP(r)) == True{} : Bool}, Equal.trans(Bool, True{}, U32.is_le(1, Wh.bud(True{}, Hb.rpos(r), n)), False{},
        Equal.sym(Bool, U32.is_le(1, Wh.bud(True{}, Hb.rpos(r), n)), True{}, LE64(Wh.bud(True{}, Hb.rpos(r), n), U32.to_nat(xv(Hb.rpos(r), n)), eb)), ec))

# Exported: a Huffman slice with room stops short of input only before
# the input's end
def NEU(+xb: Nat, +hxb: {Nat.is_lt(16n, xb) == False{} : Bool}, eof: Bool, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool},
    +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hN64: {Nat.is_lt(Nat.add(N, 64n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +T: List<&2, Bool>, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool},
    +r: Hb.RS, +M: List<&2, Bool>, +hi: {Hb.rinv(r) == True{} : Bool}, +hV: {Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), xb), Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r)) == S.app(M, T) : List<&2, Bool>},
    +pos: U32, +lim: U32, +e1: {U32.is_eq(Wh.kr(pos, lim), 0) == False{} : Bool}, +e2: {U32.is_eq(Wh.kk(eof, r, n, pos, lim), 0) == True{} : Bool}) -> {kin(eof, N, Hb.rP(r)) == True{} : Bool}:
  match eof:
    case False{}:
      LOW(Hb.rpos(r), n, Hb.rP(r), N, Hb.ri.P(r, hi), hn, KIZ(xv(Hb.rpos(r), n), MINZ(Wh.kr(pos, lim), Wh.ki(xv(Hb.rpos(r), n)), e1, e2)))
    case True{}:
      +h4 = EPH(xb, hxb, z, I, N, hE, hzI, T, hT, Hb.rP(r), Hb.rC(r), Hb.rbuf(r), Hb.ri.c33(r, hi), M, hV)
      +eb = TB(Hb.rpos(r), n, Hb.rP(r), N, Hb.ri.P(r, hi), hn, hN64, h4)
      +b = Wh.bud(True{}, Hb.rpos(r), n)
      Arr.C1.Bool.clash.tf({kin(True{}, N, Hb.rP(r)) == True{} : Bool}, Equal.trans(Bool, True{}, U32.is_eq(Wh.kk(True{}, r, n, pos, lim), 0), False{},
        Equal.sym(Bool, U32.is_eq(Wh.kk(True{}, r, n, pos, lim), 0), True{}, e2), MIN0(Wh.kr(pos, lim), Wh.ki(b), e1, KI64(b, U32.to_nat(xv(Hb.rpos(r), n)), eb))))

# Exported: a stored slice with room stops short of input only before the
# input's end
def NES(+xb: Nat, +hxb: {Nat.is_lt(16n, xb) == False{} : Bool}, eof: Bool, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool},
    +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hN64: {Nat.is_lt(Nat.add(N, 64n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +T: List<&2, Bool>, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool},
    +p: U32, +P: Nat, +bs: List<&2, U32>, +fin: Bool, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +left: U32,
    +hi: {Hb.rinv(Hb.RS{p, 0, 0, P, 0n}) == True{} : Bool}, +hV: {Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), xb), Nat.add(I, Hb.rP(Hb.RS{p, 0, 0, P, 0n})), Hb.rC(Hb.RS{p, 0, 0, P, 0n}), Hb.rbuf(Hb.RS{p, 0, 0, P, 0n})) == S.app(Wm.menc(Wm.MS{bs, fin, o, fs, ps}), T) : List<&2, Bool>},
    +hleft: {U32.to_nat(left) == St.lenb(bs) : Nat}, +hl0: {U32.is_eq(left, 0) == False{} : Bool},
    +pos: U32, +lim: U32, +e1: {U32.is_eq(W.room(pos, lim), 0) == False{} : Bool}, +e2: {U32.is_eq(Wh.sm(eof, p, n, left, pos, lim), 0) == True{} : Bool}) -> {kin(eof, N, P) == True{} : Bool}:
  match eof:
    case False{}:
      +m1 = MIN0(left, W.room(pos, lim), hl0, e1)
      LOW(p, n, P, N, Hb.ri.P(Hb.RS{p, 0, 0, P, 0n}, hi), hn, ZLT(xv(p, n), MINZ(W.min(left, W.room(pos, lim)), xv(p, n), m1, e2)))
    case True{}:
      +hp = Hb.ri.P(Hb.RS{p, 0, 0, P, 0n}, hi)
      +hPN = EPS(xb, hxb, z, I, N, hE, hzI, T, hT, P, S.bbits(bs), St.encp(fs, ps, o), BSNZ(bs, left, hleft, hl0), hV)
      +h4 = Nt.le.nlt(P, Nat.add(4n, N), Nt.lt.le(N, P, 1n+Nat.add(4n, N), hPN, Nt.le.addl(5n, N)))
      +eb = TB(p, n, P, N, hp, hn, hN64, h4)
      +b = Wh.bud(True{}, p, n)
      +m1 = MIN0(left, W.room(pos, lim), hl0, e1)
      +m2 = MIN0(W.min(left, W.room(pos, lim)), Wh.sa(True{}, p, n), m1, SA64(b, U32.to_nat(xv(p, n)), eb, XPOS(p, n, P, N, hp, hn, hPN)))
      Arr.C1.Bool.clash.tf({kin(True{}, N, P) == True{} : Bool}, Equal.trans(Bool, True{}, U32.is_eq(Wh.sm(True{}, p, n, left, pos, lim), 0), False{},
        Equal.sym(Bool, U32.is_eq(Wh.sm(True{}, p, n, left, pos, lim), 0), True{}, e2), m2))
