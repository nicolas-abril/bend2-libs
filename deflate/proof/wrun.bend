# Step 5 of PROOF-PLAN.md's "Streaming": W.run over one input window. The
# whole input z (rev_onto(z, []), byte j its j-th) is viewed from the
# window's start inb plus the reader's byte P, to Ez = |z| + xb (zeros past
# z); the window win(z, inb, n) is viewed to n mid-stream, to n + xb at the
# input's end (eof: inb + n == |z|). xb is 16 for wdrive's raw streams and
# 8 for gzip-frame's members (xparam.py threads it through the files). A
# slice reads bits enc of the model's bits left (wmodel's menc) within the
# window's view with 128 to spare;
# the whole input's view after it is the model's bits after them, then the
# same tail T.
import Base
import ./spec.bend as S
import ./rbits.bend as RB
import ./reader.bend as Rd
import ./wput.bend as Wp
import ./wview.bend as Wv
import ./decoder.bend as Dc
import ./wslice.bend as Ws
import ../deflate.bend as D
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

# Small facts
# -----------

def subI(I: Nat, +a: Nat, +b: Nat) -> {Nat.sub(Nat.add(I, a), Nat.add(I, b)) == Nat.sub(a, b) : Nat}:
  match I:
    case 0n:
      {==}
    case 1n+(+p):
      subI(p, a, b)

def ltI(I: Nat, +a: Nat, +b: Nat) -> {Nat.is_lt(Nat.add(I, a), Nat.add(I, b)) == Nat.is_lt(a, b) : Bool}:
  match I:
    case 0n:
      {==}
    case 1n+(+p):
      ltI(p, a, b)

# Exported: the window holds n bytes when z has them
def wlen(+z: List<&2, U32>, +I: Nat, +n: Nat, +h: {Nat.is_lt(Pk.lenn(z), Nat.add(I, n)) == False{} : Bool}) -> {Pk.lenn(Wp.win(z, I, n)) == n : Nat}:
  +D = List.drop(&2, U32, z, I)
  +T = List.take(&2, U32, D, n)
  +hd = Equal.trans(Bool, Nat.is_lt(Pk.lenn(D), n), Nat.is_lt(Nat.sub(Pk.lenn(z), I), n), False{},
    Equal.cong(Nat, Bool, y => Nat.is_lt(y, n), Pk.lenn(D), Nat.sub(Pk.lenn(z), I), Wp.dlen(z, I)), Wp.sub.ge(Pk.lenn(z), I, n, h))
  Equal.trans(Nat, Pk.lenn(Lk.rev_onto(T, [])), Nat.add(Pk.lenn(T), 0n), n, Lk.ro.len(T, []),
    Equal.trans(Nat, Nat.add(Pk.lenn(T), 0n), Pk.lenn(T), n, Arr.C4.Nat.add_zero(Pk.lenn(T)), Wp.tlen(D, n, hd)))

# Byte j of the window is byte I + j of the input, past the window too
# when it reaches the input's end (both zero)
def SPA.go(c: Bool, +z: List<&2, U32>, +I: Nat, +n: Nat, +hI: {Nat.add(I, n) == Pk.lenn(z) : Nat}, +j: Nat, +e: {Nat.is_lt(j, n) == c : Bool}) -> {Pk.Sp(Wp.win(z, I, n), j) == Pk.Sp(Lk.rev_onto(z, []), Nat.add(I, j)) : U32}:
  match c:
    case True{}:
      Wv.SPW(z, I, n, j, e)
    case False{}:
      +w = Wp.win(z, I, n)
      +zr = Lk.rev_onto(z, [])
      +hz = Equal.trans(Bool, Nat.is_lt(Pk.lenn(z), Nat.add(I, n)), Nat.is_lt(Nat.add(I, n), Nat.add(I, n)), False{},
        Equal.cong(Nat, Bool, y => Nat.is_lt(y, Nat.add(I, n)), Pk.lenn(z), Nat.add(I, n), Equal.sym(Nat, Nat.add(I, n), Pk.lenn(z), hI)), Pk.lt.irrefl(Nat.add(I, n)))
      +hw = Equal.trans(Bool, Nat.is_lt(j, Pk.lenn(w)), Nat.is_lt(j, n), False{},
        Equal.cong(Nat, Bool, y => Nat.is_lt(j, y), Pk.lenn(w), n, wlen(z, I, n, hz)), e)
      +ez = Equal.trans(Nat, Pk.lenn(zr), Nat.add(Pk.lenn(z), 0n), Nat.add(I, n), Lk.ro.len(z, []),
        Equal.trans(Nat, Nat.add(Pk.lenn(z), 0n), Pk.lenn(z), Nat.add(I, n), Arr.C4.Nat.add_zero(Pk.lenn(z)), Equal.sym(Nat, Nat.add(I, n), Pk.lenn(z), hI)))
      +hr = Equal.trans(Bool, Nat.is_lt(Nat.add(I, j), Pk.lenn(zr)), Nat.is_lt(Nat.add(I, j), Nat.add(I, n)), False{},
        Equal.cong(Nat, Bool, y => Nat.is_lt(Nat.add(I, j), y), Pk.lenn(zr), Nat.add(I, n), ez),
        Equal.trans(Bool, Nat.is_lt(Nat.add(I, j), Nat.add(I, n)), Nat.is_lt(j, n), False{}, ltI(I, j, n), e))
      Equal.trans(U32, Pk.Sp(w, j), 0, Pk.Sp(zr, Nat.add(I, j)), Pk.Sp.high(w, j, hw), Equal.sym(U32, Pk.Sp(zr, Nat.add(I, j)), 0, Pk.Sp.high(zr, Nat.add(I, j), hr)))

def SPA(+z: List<&2, U32>, +I: Nat, +n: Nat, +hI: {Nat.add(I, n) == Pk.lenn(z) : Nat}, +j: Nat) -> {Pk.Sp(Wp.win(z, I, n), j) == Pk.Sp(Lk.rev_onto(z, []), Nat.add(I, j)) : U32}:
  SPA.go(Nat.is_lt(j, n), z, I, n, hI, j, {==})

def segE(m: Nat, +z: List<&2, U32>, +I: Nat, +n: Nat, +hI: {Nat.add(I, n) == Pk.lenn(z) : Nat}, +P: Nat) -> {Rd.seg(m, Wp.win(z, I, n), P) == Rd.seg(m, Lk.rev_onto(z, []), Nat.add(I, P)) : List<&2, U32>}:
  match m:
    case 0n:
      {==}
    case 1n+(+k):
      +zr = Lk.rev_onto(z, [])
      +w = Wp.win(z, I, n)
      +et = Equal.trans(List<&2, U32>, Rd.seg(k, w, 1n+P), Rd.seg(k, zr, Nat.add(I, 1n+P)), Rd.seg(k, zr, 1n+Nat.add(I, P)), segE(k, z, I, n, hI, 1n+P),
        Equal.cong(Nat, List<&2, U32>, y => Rd.seg(k, zr, y), Nat.add(I, 1n+P), 1n+Nat.add(I, P), Arr.C4.Nat.add_succ(I, P)))
      Equal.trans(List<&2, U32>, Con{Pk.Sp(w, P), Rd.seg(k, w, 1n+P)}, Con{Pk.Sp(zr, Nat.add(I, P)), Rd.seg(k, w, 1n+P)}, Con{Pk.Sp(zr, Nat.add(I, P)), Rd.seg(k, zr, 1n+Nat.add(I, P))},
        Equal.cong(U32, List<&2, U32>, y => Con{y, Rd.seg(k, w, 1n+P)}, Pk.Sp(w, P), Pk.Sp(zr, Nat.add(I, P)), SPA(z, I, n, hI, P)),
        Equal.cong(List<&2, U32>, List<&2, U32>, y => Con{Pk.Sp(zr, Nat.add(I, P)), y}, Rd.seg(k, w, 1n+P), Rd.seg(k, zr, 1n+Nat.add(I, P)), et))

# Exported: at the input's end (inb + n == |z|) the window's view to n + k
# is the input's view to |z| + k
def VWE(+z: List<&2, U32>, +I: Nat, +n: Nat, +hI: {Nat.add(I, n) == Pk.lenn(z) : Nat}, +k: Nat, +P: Nat, +C: Nat, +buf: U32) -> {Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), k), Nat.add(I, P), C, buf) == Rd.VW(Wp.win(z, I, n), Nat.add(n, k), P, C, buf) : List<&2, Bool>}:
  +zr = Lk.rev_onto(z, [])
  +w = Wp.win(z, I, n)
  +L = Pk.lenn(z)
  +e1 = Equal.trans(Nat, Nat.add(L, k), Nat.add(Nat.add(I, n), k), Nat.add(I, Nat.add(n, k)),
    Equal.cong(Nat, Nat, y => Nat.add(y, k), L, Nat.add(I, n), Equal.sym(Nat, Nat.add(I, n), L, hI)), Arr.C4.Nat.add_assoc(I, n, k))
  +e2 = Equal.trans(Nat, Nat.sub(Nat.add(L, k), Nat.add(I, P)), Nat.sub(Nat.add(I, Nat.add(n, k)), Nat.add(I, P)), Nat.sub(Nat.add(n, k), P),
    Equal.cong(Nat, Nat, y => Nat.sub(y, Nat.add(I, P)), Nat.add(L, k), Nat.add(I, Nat.add(n, k)), e1), subI(I, Nat.add(n, k), P))
  +M = Nat.sub(Nat.add(n, k), P)
  Equal.trans(List<&2, Bool>, S.app(S.bitsn(C, buf), S.bbits(Rd.seg(Nat.sub(Nat.add(L, k), Nat.add(I, P)), zr, Nat.add(I, P)))), S.app(S.bitsn(C, buf), S.bbits(Rd.seg(M, zr, Nat.add(I, P)))), S.app(S.bitsn(C, buf), S.bbits(Rd.seg(M, w, P))),
    Equal.cong(Nat, List<&2, Bool>, y => S.app(S.bitsn(C, buf), S.bbits(Rd.seg(y, zr, Nat.add(I, P)))), Nat.sub(Nat.add(L, k), Nat.add(I, P)), M, e2),
    Equal.cong(List<&2, U32>, List<&2, Bool>, y => S.app(S.bitsn(C, buf), S.bbits(y)), Rd.seg(M, zr, Nat.add(I, P)), Rd.seg(M, w, P), Equal.sym(List<&2, U32>, Rd.seg(M, w, P), Rd.seg(M, zr, Nat.add(I, P)), segE(M, z, I, n, hI, P))))

# A slice's bits
# --------------

def le.w(+a: Nat, +b: Nat, +k: Nat, +h: {Nat.is_lt(a, Nat.add(b, k)) == False{} : Bool}) -> {Nat.is_lt(a, b) == False{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+(+q):
      h
    case 1n+(+p) 0n:
      {==}
    case 1n+(+p) 1n+(+q):
      le.w(p, q, k, h)

# Exported: the whole input's view Wh is the window's V then Y, and the
# model's bits enc then M then the tail T; V holds enc with 128 bits to
# spare. Then V is enc then R (VT.a), |R| >= 128 (VT.b), and R then Y is M
# then T (VT.c): a reader whose window view is R has the whole view M, T.
def VT.e(+Wh: List<&2, Bool>, +V: List<&2, Bool>, +Y: List<&2, Bool>, +enc: List<&2, Bool>, +M: List<&2, Bool>, +T: List<&2, Bool>, +e1: {Wh == S.app(V, Y) : List<&2, Bool>}, +e2: {Wh == S.app(S.app(enc, M), T) : List<&2, Bool>}) -> {S.app(V, Y) == S.app(enc, S.app(M, T)) : List<&2, Bool>}:
  Equal.trans(List<&2, Bool>, S.app(V, Y), Wh, S.app(enc, S.app(M, T)), Equal.sym(List<&2, Bool>, Wh, S.app(V, Y), e1),
    Equal.trans(List<&2, Bool>, Wh, S.app(S.app(enc, M), T), S.app(enc, S.app(M, T)), e2, RB.app.assoc(enc, M, T)))

def VT.a(+Wh: List<&2, Bool>, +V: List<&2, Bool>, +Y: List<&2, Bool>, +enc: List<&2, Bool>, +M: List<&2, Bool>, +T: List<&2, Bool>, +e1: {Wh == S.app(V, Y) : List<&2, Bool>}, +e2: {Wh == S.app(S.app(enc, M), T) : List<&2, Bool>}, +h: {Nat.is_lt(S.blen(V), Nat.add(S.blen(enc), 128n)) == False{} : Bool}) -> {V == S.app(enc, Wv.bdrop(S.blen(enc), V)) : List<&2, Bool>}:
  Wv.PFX(enc, V, Y, S.app(M, T), VT.e(Wh, V, Y, enc, M, T, e1, e2), le.w(S.blen(V), S.blen(enc), 128n, h))

def VT.b(+V: List<&2, Bool>, +enc: List<&2, Bool>, +h: {Nat.is_lt(S.blen(V), Nat.add(S.blen(enc), 128n)) == False{} : Bool}) -> {Nat.is_lt(S.blen(Wv.bdrop(S.blen(enc), V)), 128n) == False{} : Bool}:
  Wv.PFX.len(enc, V, 128n, h)

def VT.c(+Wh: List<&2, Bool>, +V: List<&2, Bool>, +Y: List<&2, Bool>, +enc: List<&2, Bool>, +M: List<&2, Bool>, +T: List<&2, Bool>, +e1: {Wh == S.app(V, Y) : List<&2, Bool>}, +e2: {Wh == S.app(S.app(enc, M), T) : List<&2, Bool>}, +h: {Nat.is_lt(S.blen(V), Nat.add(S.blen(enc), 128n)) == False{} : Bool}, +R2: List<&2, Bool>, +hR2: {R2 == Wv.bdrop(S.blen(enc), V) : List<&2, Bool>}) -> {S.app(R2, Y) == S.app(M, T) : List<&2, Bool>}:
  +R = Wv.bdrop(S.blen(enc), V)
  Equal.trans(List<&2, Bool>, S.app(R2, Y), S.app(R, Y), S.app(M, T),
    Equal.cong(List<&2, Bool>, List<&2, Bool>, x => S.app(x, Y), R2, R, hR2),
    Equal.sym(List<&2, Bool>, S.app(M, T), S.app(R, Y), Wv.PFX.r(enc, V, Y, S.app(M, T), VT.e(Wh, V, Y, enc, M, T, e1, e2), le.w(S.blen(V), S.blen(enc), 128n, h))))

# The window's view by phase of the input
# ---------------------------------------

# the window's view end: n mid-stream, n + xb at the input's end (xb = 16
# for wdrive's raw streams, 8 for a gzip member: its trailer follows)
def ew(+xb: Nat, eof: Bool, +N: Nat) -> Nat:
  match eof:
    case True{}:
      Nat.add(N, xb)
    case False{}:
      N

# Exported: xb <= 16 puts N + xb at most N + 16
def XLE(N: Nat, +xb: Nat, +hxb: {Nat.is_lt(16n, xb) == False{} : Bool}) -> {Nat.is_lt(Nat.add(N, xb), 1n+Nat.add(N, 16n)) == True{} : Bool}:
  match N:
    case 0n:
      Nt.nlt.le(xb, 16n, hxb)
    case 1n+(+p):
      XLE(p, xb, hxb)

# the input's bits past the window's view
def wy(+xb: Nat, eof: Bool, +z: List<&2, U32>, +I: Nat, +N: Nat) -> List<&2, Bool>:
  match eof:
    case True{}:
      []
    case False{}:
      S.bbits(Rd.seg(Nat.sub(Nat.add(Pk.lenn(z), xb), Nat.add(I, N)), Lk.rev_onto(z, []), Nat.add(I, N)))

def ge.addr(L: Nat, +X: Nat, +k: Nat, +h: {Nat.is_lt(L, X) == False{} : Bool}) -> {Nat.is_lt(Nat.add(L, k), X) == False{} : Bool}:
  match L X:
    case 0n 0n:
      Nt.lt0(k)
    case 0n 1n+(+q):
      Arr.C1.Bool.clash.tf({Nat.is_lt(Nat.add(0n, k), 1n+q) == False{} : Bool}, h)
    case 1n+(+p) 0n:
      Nt.lt0(Nat.add(1n+p, k))
    case 1n+(+p) 1n+(+q):
      ge.addr(p, q, k, h)

# Exported: the input's view from I + P is the window's view from P (to
# ew), then wy. Mid-stream the reader is within the window (P <= n); at
# the input's end (I + n == |z|) anywhere.
def WX(+xb: Nat, eof: Bool, +z: List<&2, U32>, +I: Nat, +N: Nat, +he: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +P: Nat, +C: Nat, +buf: U32, +hP: {Bool.and(Bool.not(eof), Nat.is_lt(N, P)) == False{} : Bool}) -> {Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), xb), Nat.add(I, P), C, buf) == S.app(Rd.VW(Wp.win(z, I, N), ew(xb, eof, N), P, C, buf), wy(xb, eof, z, I, N)) : List<&2, Bool>}:
  match eof:
    case True{}:
      +V = Rd.VW(Wp.win(z, I, N), Nat.add(N, xb), P, C, buf)
      Equal.trans(List<&2, Bool>, Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), xb), Nat.add(I, P), C, buf), V, S.app(V, []),
        VWE(z, I, N, Pk.eq.true(Nat.add(I, N), Pk.lenn(z), he), xb, P, C, buf), Equal.sym(List<&2, Bool>, S.app(V, []), V, RB.app.nil(V)))
    case False{}:
      Wv.VWS(z, Nat.add(Pk.lenn(z), xb), I, N, P, C, buf, hP, ge.addr(Pk.lenn(z), Nat.add(I, N), xb, hzI))

# Exported: the strong end-of-input fact (eof iff the window reaches the
# input's end) gives the weak one the slices take (eof -> the end): a
# caller that does not know the input's size has eof False at its end
def WK(+z: List<&2, U32>, +I: Nat, +N: Nat, eof: Bool, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == eof : Bool})
    -> {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}:
  match eof:
    case True{}:
      hE
    case False{}:
      {==}

# Exported: at the input's end every slice fits: the window's view V is
# all the input's view, the model's bits enc, M, then T of 128 or more
def FIT.e(+Wh: List<&2, Bool>, +V: List<&2, Bool>, +enc: List<&2, Bool>, +M: List<&2, Bool>, +T: List<&2, Bool>, +e1: {Wh == S.app(V, []) : List<&2, Bool>}, +e2: {Wh == S.app(S.app(enc, M), T) : List<&2, Bool>}, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool}) -> {Nat.is_lt(S.blen(V), Nat.add(S.blen(enc), 128n)) == False{} : Bool}:
  +a = S.blen(enc)
  +b = S.blen(M)
  +c = S.blen(T)
  +eW = Equal.trans(List<&2, Bool>, V, S.app(V, []), S.app(enc, S.app(M, T)), Equal.sym(List<&2, Bool>, S.app(V, []), V, RB.app.nil(V)),
    Equal.trans(List<&2, Bool>, S.app(V, []), Wh, S.app(enc, S.app(M, T)), Equal.sym(List<&2, Bool>, Wh, S.app(V, []), e1),
      Equal.trans(List<&2, Bool>, Wh, S.app(S.app(enc, M), T), S.app(enc, S.app(M, T)), e2, RB.app.assoc(enc, M, T))))
  +eL = Equal.trans(Nat, S.blen(V), S.blen(S.app(enc, S.app(M, T))), Nat.add(a, Nat.add(b, c)),
    Equal.cong(List<&2, Bool>, Nat, x => S.blen(x), V, S.app(enc, S.app(M, T)), eW),
    Equal.trans(Nat, S.blen(S.app(enc, S.app(M, T))), Nat.add(a, S.blen(S.app(M, T))), Nat.add(a, Nat.add(b, c)), RB.app.len(enc, S.app(M, T)),
      Equal.cong(Nat, Nat, x => Nat.add(a, x), S.blen(S.app(M, T)), Nat.add(b, c), RB.app.len(M, T))))
  Equal.trans(Bool, Nat.is_lt(S.blen(V), Nat.add(a, 128n)), Nat.is_lt(Nat.add(a, Nat.add(b, c)), Nat.add(a, 128n)), False{},
    Equal.cong(Nat, Bool, x => Nat.is_lt(x, Nat.add(a, 128n)), S.blen(V), Nat.add(a, Nat.add(b, c)), eL),
    Equal.trans(Bool, Nat.is_lt(Nat.add(a, Nat.add(b, c)), Nat.add(a, 128n)), Nat.is_lt(Nat.add(b, c), 128n), False{}, ltI(a, Nat.add(b, c), 128n), Dc.ge.add(b, c, 128n, hT)))

# Mid-stream budgets
# ------------------

def m68(K: Nat) -> {Nat.mul(Nat.mul(K, 6n), 8n) == Nat.mul(K, 48n) : Nat}:
  match K:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Nat, Nat.mul(Nat.add(6n, Nat.mul(p, 6n)), 8n), Nat.add(Nat.mul(6n, 8n), Nat.mul(Nat.mul(p, 6n), 8n)), Nat.add(48n, Nat.mul(p, 48n)),
        Arr.V.Mul.add.l(6n, Nat.mul(p, 6n), 8n),
        Equal.cong(Nat, Nat, x => Nat.add(Nat.mul(6n, 8n), x), Nat.mul(Nat.mul(p, 6n), 8n), Nat.mul(p, 48n), m68(p)))

def e128(+K: Nat) -> {Nat.mul(Nat.add(Nat.mul(K, 6n), 16n), 8n) == Nat.add(Nat.mul(K, 48n), 128n) : Nat}:
  Equal.trans(Nat, Nat.mul(Nat.add(Nat.mul(K, 6n), 16n), 8n), Nat.add(Nat.mul(Nat.mul(K, 6n), 8n), Nat.mul(16n, 8n)), Nat.add(Nat.mul(K, 48n), 128n),
    Arr.V.Mul.add.l(Nat.mul(K, 6n), 16n, 8n),
    Equal.cong(Nat, Nat, x => Nat.add(x, Nat.mul(16n, 8n)), Nat.mul(Nat.mul(K, 6n), 8n), Nat.mul(K, 48n), m68(K)))

def BUD.go(c: Bool, +p: U32, +n: U32, +e: {U32.is_lt(p, n) == c : Bool}) -> {Nat.is_lt(U32.to_nat(D.pick(c, (n - p : U32), 0)), 1n+Nat.sub(U32.to_nat(n), U32.to_nat(p))) == True{} : Bool}:
  match c:
    case True{}:
      +S0 = Nat.sub(U32.to_nat(n), U32.to_nat(p))
      Equal.trans(Bool, Nat.is_lt(U32.to_nat((n - p : U32)), 1n+S0), Nat.is_lt(S0, 1n+S0), True{},
        Equal.cong(Nat, Bool, x => Nat.is_lt(x, 1n+S0), U32.to_nat((n - p : U32)), S0, Arr.BP.U.sub(n, p, Arr.V.Lt.asym(U32.to_nat(p), U32.to_nat(n), Nt.u.lt(p, n, e)))),
        Nt.le.refl(S0))
    case False{}:
      {==}

# Exported: mid-stream, a slice's budget (avail's: the window's bytes past
# the reader) is at most n - P
def BUD(+p: U32, +n: U32) -> {Nat.is_lt(U32.to_nat(D.pick(U32.is_lt(p, n), (n - p : U32), 0)), 1n+Nat.sub(U32.to_nat(n), U32.to_nat(p))) == True{} : Bool}:
  BUD.go(U32.is_lt(p, n), p, n, {==})

# Exported: mid-stream, K symbols of at most 48 bits each (enc) within a
# budget B >= 6K + 16 of the window's N - P bytes past the reader fit its
# view with 128 bits to spare
def FIT.h(+rs: List<&2, U32>, +N: Nat, +P: Nat, +C: Nat, +buf: U32, +enc: List<&2, Bool>, +K: Nat, +B: Nat, +hE: {Nat.is_lt(S.blen(enc), 1n+Nat.mul(K, 48n)) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(Nat.mul(K, 6n), 16n), 1n+B) == True{} : Bool}, +hB: {Nat.is_lt(B, 1n+Nat.sub(N, P)) == True{} : Bool}) -> {Nat.is_lt(S.blen(Rd.VW(rs, N, P, C, buf)), Nat.add(S.blen(enc), 128n)) == False{} : Bool}:
  +SP = Nat.sub(N, P)
  +X = Nat.add(S.blen(enc), 128n)
  +l1 = Nt.add.le.l(S.blen(enc), Nat.mul(K, 48n), 128n, hE)
  +l2 = Nt.le.rwb(X, Nat.add(Nat.mul(K, 48n), 128n), Nat.mul(Nat.add(Nat.mul(K, 6n), 16n), 8n), Equal.sym(Nat, Nat.mul(Nat.add(Nat.mul(K, 6n), 16n), 8n), Nat.add(Nat.mul(K, 48n), 128n), e128(K)), l1)
  +l3 = Nt.le.trans(X, Nat.mul(Nat.add(Nat.mul(K, 6n), 16n), 8n), Nat.mul(B, 8n), l2, Ws.mul.lec(Nat.add(Nat.mul(K, 6n), 16n), B, 8n, hb))
  +l4 = Nt.le.trans(X, Nat.mul(B, 8n), Nat.mul(SP, 8n), l3, Ws.mul.lec(B, SP, 8n, hB))
  +l5 = Nt.le.trans(X, Nat.mul(SP, 8n), Nat.add(C, Nat.mul(SP, 8n)), l4,
    Nt.le.rwb(Nat.mul(SP, 8n), Nat.add(Nat.mul(SP, 8n), C), Nat.add(C, Nat.mul(SP, 8n)), Arr.C4.Nat.add_comm(Nat.mul(SP, 8n), C), Nt.le.addr(Nat.mul(SP, 8n), C)))
  +l6 = Nt.le.rwb(X, Nat.add(C, Nat.mul(SP, 8n)), S.blen(Rd.VW(rs, N, P, C, buf)), Equal.sym(Nat, S.blen(Rd.VW(rs, N, P, C, buf)), Nat.add(C, Nat.mul(SP, 8n)), Dc.vw.len(rs, N, P, C, buf)), l5)
  Nt.le.nlt(X, S.blen(Rd.VW(rs, N, P, C, buf)), l6)

# The reader stays in the window
# ------------------------------

def sub12(N: Nat, P: Nat, +h: {Nat.is_lt(Nat.sub(N, P), 12n) == False{} : Bool}) -> {Nat.is_lt(N, P) == False{} : Bool}:
  match N P:
    case 0n 0n:
      {==}
    case 0n 1n+(+q):
      Arr.C1.Bool.clash.tf({Nat.is_lt(0n, 1n+q) == False{} : Bool}, h)
    case 1n+(+a) 0n:
      {==}
    case 1n+(+a) 1n+(+b):
      sub12(a, b, h)

# Exported: a view to N with 128 bits or more (C <= 32 of them in the
# buffer) has its reader within N: so after a slice whose window view is
# R, |R| >= 128, the reader is still in the window
def PIN(+rs: List<&2, U32>, +N: Nat, +P: Nat, +C: Nat, +buf: U32, +hC33: {Nat.is_lt(C, 33n) == True{} : Bool}, +h: {Nat.is_lt(S.blen(Rd.VW(rs, N, P, C, buf)), 128n) == False{} : Bool}) -> {Nat.is_lt(N, P) == False{} : Bool}:
  +h2 = Equal.trans(Bool, Nat.is_lt(Nat.add(C, Nat.mul(Nat.sub(N, P), 8n)), 128n), Nat.is_lt(S.blen(Rd.VW(rs, N, P, C, buf)), 128n), False{},
    Equal.cong(Nat, Bool, x => Nat.is_lt(x, 128n), Nat.add(C, Nat.mul(Nat.sub(N, P), 8n)), S.blen(Rd.VW(rs, N, P, C, buf)), Equal.sym(Nat, S.blen(Rd.VW(rs, N, P, C, buf)), Nat.add(C, Nat.mul(Nat.sub(N, P), 8n)), Dc.vw.len(rs, N, P, C, buf))), h)
  sub12(N, P, Dc.L12(C, Nat.sub(N, P), hC33, h2))
