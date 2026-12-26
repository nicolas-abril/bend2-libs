# Liveness (S6, source_ends; xgs 25; hand-written): numbers for go's
# steps (gl4's MORE). A member's data run from a live reader r0 (bits C0
# in its buffer, at window byte P0, absolute bit X0 = 8 (I + P0) - C0) to
# r1 with c bits taken (lwr's SQ: c + |view r1| = |view r0|, the views
# zero padded to E): X1 = X0 + c (XQ), so the measure (gl1's mu) does not
# grow when the output moves KK <= 766 c bytes (MUQ); the reader's bits
# stay within its bytes (CW1: C < 8 (1 + P)). A byte reader moving on
# lowers the measure (MUX).
import Base
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/hblock.bend as Hb
import ../../deflate/proof/decoder.bend as Dc
import ../../deflate/proof/topa.bend as Ta
import ../../deflate/proof/lwa.bend as Lwa
import ../../deflate/proof/ffm.bend as Fm
import ../../deflate/proof/wfill.bend as Wf
import ./gl1.bend as L1
import ./gl2.bend as L2
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/array.bend as Arr

# Sums
# ----

def pd(+x: Nat) -> Nat:
  match x:
    case 0n:
      0n
    case 1n+(+p):
      p

# Exported: a + x == a + y gives x == y
def CANE(+a: Nat, +x: Nat, +y: Nat, +e: {Nat.add(a, x) == Nat.add(a, y) : Nat}) -> {x == y : Nat}:
  match a:
    case 0n:
      e
    case 1n+(+b):
      CANE(b, x, y, Equal.cong(Nat, Nat, v => pd(v), Nat.add(1n+b, x), Nat.add(1n+b, y), e))

# Exported: x + a == y + a gives x == y
def CANR(+a: Nat, +x: Nat, +y: Nat, +e: {Nat.add(x, a) == Nat.add(y, a) : Nat}) -> {x == y : Nat}:
  CANE(a, x, y, Equal.trans(Nat, Nat.add(a, x), Nat.add(x, a), Nat.add(a, y), Arr.C4.Nat.add_comm(a, x), Equal.trans(Nat, Nat.add(x, a), Nat.add(y, a), Nat.add(a, y), e, Arr.C4.Nat.add_comm(y, a))))

# (a + b) + c == b + (a + c)
def SW(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(b, Nat.add(a, c)) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(a, b), c), Nat.add(Nat.add(b, a), c), Nat.add(b, Nat.add(a, c)), Equal.cong(Nat, Nat, v => Nat.add(v, c), Nat.add(a, b), Nat.add(b, a), Arr.C4.Nat.add_comm(a, b)), Arr.C4.Nat.add_assoc(b, a, c))

# a < b, b == c: a < c
def LTR(+a: Nat, +b: Nat, +c: Nat, +e: {b == c : Nat}, +h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(a, c) == True{} : Bool}:
  Wf.RWR(a, c, b, True{}, Equal.sym(Nat, b, c, e), h)

# Exported: not b < a gives not I + b < I + a
def NLTA(+I: Nat, +b: Nat, +a: Nat, +h: {Nat.is_lt(b, a) == False{} : Bool}) -> {Nat.is_lt(Nat.add(I, b), Nat.add(I, a)) == False{} : Bool}:
  match I:
    case 0n:
      h
    case 1n+(+i):
      NLTA(i, b, a, h)

# Exported: W7 of a sum
def W7A(+a: Nat, +b: Nat) -> {Fm.W7(Nat.add(a, b)) == Nat.add(Fm.W7(a), Fm.W7(b)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Nat, Fm.W7(Nat.add(1n+p, b)), Nat.add(766n, Nat.add(Fm.W7(p), Fm.W7(b))), Nat.add(Fm.W7(1n+p), Fm.W7(b)),
        Equal.cong(Nat, Nat, v => Nat.add(766n, v), Fm.W7(Nat.add(p, b)), Nat.add(Fm.W7(p), Fm.W7(b)), W7A(p, b)),
        Equal.sym(Nat, Nat.add(Fm.W7(1n+p), Fm.W7(b)), Nat.add(766n, Nat.add(Fm.W7(p), Fm.W7(b))), Arr.C4.Nat.add_assoc(766n, Fm.W7(p), Fm.W7(b))))

# Exported: x * 8 is d8(x)
def M8(+x: Nat) -> {Nat.mul(x, 8n) == Ta.d8(x) : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, v => Nat.add(8n, v), Nat.mul(p, 8n), Ta.d8(p), M8(p))

# Exported: (a + x) - x == a
def SAX(+a: Nat, +x: Nat) -> {Nat.sub(Nat.add(a, x), x) == a : Nat}:
  Equal.trans(Nat, Nat.sub(Nat.add(a, x), x), Nat.sub(Nat.add(x, a), x), a, Equal.cong(Nat, Nat, v => Nat.sub(v, x), Nat.add(a, x), Nat.add(x, a), Arr.C4.Nat.add_comm(a, x)), Lwa.SUBK(x, a))

# Exported: x + c <= T: T - x == (T - (x + c)) + c
def SB(+T: Nat, +x: Nat, +c: Nat, +h: {Nat.is_lt(Nat.add(x, c), 1n+T) == True{} : Bool}) -> {Nat.sub(T, x) == Nat.add(Nat.sub(T, Nat.add(x, c)), c) : Nat}:
  +a = Nat.sub(T, Nat.add(x, c))
  +e1 = L1.SUBADD(T, Nat.add(x, c), h)
  +e2 = Equal.trans(Nat, Nat.add(a, Nat.add(x, c)), Nat.add(a, Nat.add(c, x)), Nat.add(Nat.add(a, c), x), Equal.cong(Nat, Nat, v => Nat.add(a, v), Nat.add(x, c), Nat.add(c, x), Arr.C4.Nat.add_comm(x, c)), Equal.sym(Nat, Nat.add(Nat.add(a, c), x), Nat.add(a, Nat.add(c, x)), Arr.C4.Nat.add_assoc(a, c, x)))
  +e3 = Equal.trans(Nat, T, Nat.add(a, Nat.add(x, c)), Nat.add(Nat.add(a, c), x), Equal.sym(Nat, Nat.add(a, Nat.add(x, c)), T, e1), e2)
  Equal.trans(Nat, Nat.sub(T, x), Nat.sub(Nat.add(Nat.add(a, c), x), x), Nat.add(a, c), Equal.cong(Nat, Nat, v => Nat.sub(v, x), T, Nat.add(Nat.add(a, c), x), e3), SAX(Nat.add(a, c), x))

# Exported: T - x' <= T - x for x <= x'
def SUBAN(+T: Nat, +x: Nat, +y: Nat, +h: {Nat.is_lt(y, x) == False{} : Bool}) -> {Nat.is_lt(Nat.sub(T, y), 1n+Nat.sub(T, x)) == True{} : Bool}:
  match T x y:
    case 0n 0n 0n:
      {==}
    case 0n 0n 1n+(+j):
      {==}
    case 0n 1n+(+k) 0n:
      {==}
    case 0n 1n+(+k) 1n+(+j):
      {==}
    case 1n+(+t) 0n 0n:
      L2.SUBLE(1n+t, 0n)
    case 1n+(+t) 0n 1n+(+j):
      L2.SUBLE(1n+t, 1n+j)
    case 1n+(+t) 1n+(+k) 0n:
      Nt.clash.ft({Nat.is_lt(Nat.sub(1n+t, 0n), 1n+Nat.sub(1n+t, 1n+k)) == True{} : Bool}, Equal.sym(Bool, True{}, False{}, h))
    case 1n+(+t) 1n+(+k) 1n+(+j):
      SUBAN(t, k, j, h)

# The view
# --------

# Exported: a reader's view to E and its place: |view| + 8 (I + P) ==
# C + 8 (I + E) for P <= E
def VE(+rs: List<&2, U32>, +E: Nat, +I: Nat, +r: Hb.RS, +hPE: {Nat.is_lt(Hb.rP(r), 1n+E) == True{} : Bool}) -> {Nat.add(S.blen(Hb.rview(rs, E, r)), Ta.d8(Nat.add(I, Hb.rP(r)))) == Nat.add(Hb.rC(r), Ta.d8(Nat.add(I, E))) : Nat}:
  +P = Hb.rP(r)
  +C = Hb.rC(r)
  +a = Nat.sub(E, P)
  +e0 = Equal.trans(Nat, S.blen(Hb.rview(rs, E, r)), Nat.add(C, Nat.mul(a, 8n)), Nat.add(C, Ta.d8(a)), Dc.vw.len(rs, E, P, C, Hb.rbuf(r)), Equal.cong(Nat, Nat, v => Nat.add(C, v), Nat.mul(a, 8n), Ta.d8(a), M8(a)))
  +eS = Equal.trans(Nat, Nat.add(a, Nat.add(I, P)), Nat.add(a, Nat.add(P, I)), Nat.add(I, E), Equal.cong(Nat, Nat, v => Nat.add(a, v), Nat.add(I, P), Nat.add(P, I), Arr.C4.Nat.add_comm(I, P)),
    Equal.trans(Nat, Nat.add(a, Nat.add(P, I)), Nat.add(Nat.add(a, P), I), Nat.add(I, E), Equal.sym(Nat, Nat.add(Nat.add(a, P), I), Nat.add(a, Nat.add(P, I)), Arr.C4.Nat.add_assoc(a, P, I)),
      Equal.trans(Nat, Nat.add(Nat.add(a, P), I), Nat.add(E, I), Nat.add(I, E), Equal.cong(Nat, Nat, v => Nat.add(v, I), Nat.add(a, P), E, L1.SUBADD(E, P, hPE)), Arr.C4.Nat.add_comm(E, I))))
  +eD = Equal.trans(Nat, Nat.add(Ta.d8(a), Ta.d8(Nat.add(I, P))), Ta.d8(Nat.add(a, Nat.add(I, P))), Ta.d8(Nat.add(I, E)), Equal.sym(Nat, Ta.d8(Nat.add(a, Nat.add(I, P))), Nat.add(Ta.d8(a), Ta.d8(Nat.add(I, P))), Ta.d8.add(a, Nat.add(I, P))), Equal.cong(Nat, Nat, v => Ta.d8(v), Nat.add(a, Nat.add(I, P)), Nat.add(I, E), eS))
  Equal.trans(Nat, Nat.add(S.blen(Hb.rview(rs, E, r)), Ta.d8(Nat.add(I, P))), Nat.add(Nat.add(C, Ta.d8(a)), Ta.d8(Nat.add(I, P))), Nat.add(C, Ta.d8(Nat.add(I, E))),
    Equal.cong(Nat, Nat, v => Nat.add(v, Ta.d8(Nat.add(I, P))), S.blen(Hb.rview(rs, E, r)), Nat.add(C, Ta.d8(a)), e0),
    Equal.trans(Nat, Nat.add(Nat.add(C, Ta.d8(a)), Ta.d8(Nat.add(I, P))), Nat.add(C, Nat.add(Ta.d8(a), Ta.d8(Nat.add(I, P)))), Nat.add(C, Ta.d8(Nat.add(I, E))), Arr.C4.Nat.add_assoc(C, Ta.d8(a), Ta.d8(Nat.add(I, P))),
      Equal.cong(Nat, Nat, v => Nat.add(C, v), Nat.add(Ta.d8(a), Ta.d8(Nat.add(I, P))), Ta.d8(Nat.add(I, E)), eD)))

# A + V == C1 + K and (B + c) + V == C0 + K, C0 <= B: A == C1 + ((B - C0) + c)
def XC(+A: Nat, +B: Nat, +C0: Nat, +C1: Nat, +c: Nat, +K: Nat, +V: Nat, +h1: {Nat.add(A, V) == Nat.add(C1, K) : Nat}, +h2: {Nat.add(Nat.add(B, c), V) == Nat.add(C0, K) : Nat}, +h3: {Nat.is_lt(C0, 1n+B) == True{} : Bool}) -> {A == Nat.add(C1, Nat.add(Nat.sub(B, C0), c)) : Nat}:
  +X = Nat.sub(B, C0)
  +eB = L1.SUBADD(B, C0, h3)
  +e1 = Equal.trans(Nat, Nat.add(Nat.add(B, c), V), Nat.add(Nat.add(Nat.add(X, C0), c), V), Nat.add(C0, Nat.add(Nat.add(X, c), V)),
    Equal.cong(Nat, Nat, v => Nat.add(Nat.add(v, c), V), B, Nat.add(X, C0), Equal.sym(Nat, Nat.add(X, C0), B, eB)),
    Equal.trans(Nat, Nat.add(Nat.add(Nat.add(X, C0), c), V), Nat.add(Nat.add(C0, Nat.add(X, c)), V), Nat.add(C0, Nat.add(Nat.add(X, c), V)), Equal.cong(Nat, Nat, v => Nat.add(v, V), Nat.add(Nat.add(X, C0), c), Nat.add(C0, Nat.add(X, c)), SW(X, C0, c)), Arr.C4.Nat.add_assoc(C0, Nat.add(X, c), V)))
  +e2 = CANE(C0, Nat.add(Nat.add(X, c), V), K, Equal.trans(Nat, Nat.add(C0, Nat.add(Nat.add(X, c), V)), Nat.add(Nat.add(B, c), V), Nat.add(C0, K), Equal.sym(Nat, Nat.add(Nat.add(B, c), V), Nat.add(C0, Nat.add(Nat.add(X, c), V)), e1), h2))
  +e3 = Equal.trans(Nat, Nat.add(A, V), Nat.add(C1, K), Nat.add(Nat.add(C1, Nat.add(X, c)), V), h1,
    Equal.trans(Nat, Nat.add(C1, K), Nat.add(C1, Nat.add(Nat.add(X, c), V)), Nat.add(Nat.add(C1, Nat.add(X, c)), V), Equal.cong(Nat, Nat, v => Nat.add(C1, v), K, Nat.add(Nat.add(X, c), V), Equal.sym(Nat, Nat.add(Nat.add(X, c), V), K, e2)),
      Equal.sym(Nat, Nat.add(Nat.add(C1, Nat.add(X, c)), V), Nat.add(C1, Nat.add(Nat.add(X, c), V)), Arr.C4.Nat.add_assoc(C1, Nat.add(X, c), V))))
  CANR(V, A, Nat.add(C1, Nat.add(X, c)), e3)

# Exported: a run from r0 to r1 with c bits taken (c + |view r1| ==
# |view r0|, both readers at or before E, C0 <= 8 (I + P0)): 8 (I + P1) ==
# C1 + (X0 + c)
def XQ(+rs: List<&2, U32>, +E: Nat, +I: Nat, +r0: Hb.RS, +r1: Hb.RS, +c: Nat, +hA: {Nat.add(c, S.blen(Hb.rview(rs, E, r1))) == S.blen(Hb.rview(rs, E, r0)) : Nat},
    +h0: {Nat.is_lt(Hb.rP(r0), 1n+E) == True{} : Bool}, +h1: {Nat.is_lt(Hb.rP(r1), 1n+E) == True{} : Bool}, +hX: {Nat.is_lt(Hb.rC(r0), 1n+Ta.d8(Nat.add(I, Hb.rP(r0)))) == True{} : Bool})
    -> {Ta.d8(Nat.add(I, Hb.rP(r1))) == Nat.add(Hb.rC(r1), Nat.add(L1.xb(I, Hb.rP(r0), Hb.rC(r0)), c)) : Nat}:
  +A = Ta.d8(Nat.add(I, Hb.rP(r1)))
  +B = Ta.d8(Nat.add(I, Hb.rP(r0)))
  +K = Ta.d8(Nat.add(I, E))
  +V = S.blen(Hb.rview(rs, E, r1))
  +V0 = S.blen(Hb.rview(rs, E, r0))
  +g1 = Equal.trans(Nat, Nat.add(A, V), Nat.add(V, A), Nat.add(Hb.rC(r1), K), Arr.C4.Nat.add_comm(A, V), VE(rs, E, I, r1, h1))
  +g2 = Equal.trans(Nat, Nat.add(Nat.add(B, c), V), Nat.add(B, Nat.add(c, V)), Nat.add(Hb.rC(r0), K), Arr.C4.Nat.add_assoc(B, c, V),
    Equal.trans(Nat, Nat.add(B, Nat.add(c, V)), Nat.add(B, V0), Nat.add(Hb.rC(r0), K), Equal.cong(Nat, Nat, v => Nat.add(B, v), Nat.add(c, V), V0, hA),
      Equal.trans(Nat, Nat.add(B, V0), Nat.add(V0, B), Nat.add(Hb.rC(r0), K), Arr.C4.Nat.add_comm(B, V0), VE(rs, E, I, r0, h0))))
  XC(A, B, Hb.rC(r0), Hb.rC(r1), c, K, V, g1, g2, hX)

# Exported: from XQ, C1 <= 8 (I + P1)
def XQC(+A: Nat, +C1: Nat, +y: Nat, +e: {A == Nat.add(C1, y) : Nat}) -> {Nat.is_lt(C1, 1n+A) == True{} : Bool}:
  Nt.le.rwb(C1, Nat.add(C1, y), A, Equal.sym(Nat, A, Nat.add(C1, y), e), Nt.le.addr(C1, y))

# Exported: from XQ, X1 == X0 + c
def XQX(+A: Nat, +C1: Nat, +y: Nat, +e: {A == Nat.add(C1, y) : Nat}) -> {Nat.sub(A, C1) == y : Nat}:
  Equal.trans(Nat, Nat.sub(A, C1), Nat.sub(Nat.add(C1, y), C1), y, Equal.cong(Nat, Nat, v => Nat.sub(v, C1), A, Nat.add(C1, y), e), Lwa.SUBK(C1, y))

# Exported: the run keeps C < 8 (1 + P) (window places, I = 0)
def CW1(+rs: List<&2, U32>, +E: Nat, +r0: Hb.RS, +r1: Hb.RS, +c: Nat, +hA: {Nat.add(c, S.blen(Hb.rview(rs, E, r1))) == S.blen(Hb.rview(rs, E, r0)) : Nat},
    +h0: {Nat.is_lt(Hb.rP(r0), 1n+E) == True{} : Bool}, +h1: {Nat.is_lt(Hb.rP(r1), 1n+E) == True{} : Bool}, +hC: {Nat.is_lt(Hb.rC(r0), Ta.d8(1n+Hb.rP(r0))) == True{} : Bool})
    -> {Nat.is_lt(Hb.rC(r1), Ta.d8(1n+Hb.rP(r1))) == True{} : Bool}:
  +P0 = Ta.d8(Hb.rP(r0))
  +P1 = Ta.d8(Hb.rP(r1))
  +D = Ta.d8(E)
  +V = S.blen(Hb.rview(rs, E, r1))
  +V0 = S.blen(Hb.rview(rs, E, r0))
  +C0 = Hb.rC(r0)
  +C1 = Hb.rC(r1)
  +q0 = VE(rs, E, 0n, r0, h0)
  +q1 = VE(rs, E, 0n, r1, h1)
  # P0 + (c + V) == C0 + D < (8 + P0) + D == P0 + (8 + D)
  +l1 = Nt.add.le.l(1n+C0, Nat.add(8n, P0), D, hC)
  +e1 = Equal.trans(Nat, Nat.add(P0, Nat.add(c, V)), Nat.add(V0, P0), Nat.add(C0, D), Equal.trans(Nat, Nat.add(P0, Nat.add(c, V)), Nat.add(P0, V0), Nat.add(V0, P0), Equal.cong(Nat, Nat, v => Nat.add(P0, v), Nat.add(c, V), V0, hA), Arr.C4.Nat.add_comm(P0, V0)), q0)
  +l2 = Nt.le.rw(1n+Nat.add(P0, Nat.add(c, V)), 1n+Nat.add(C0, D), Nat.add(Nat.add(8n, P0), D), Equal.cong(Nat, Nat, v => 1n+v, Nat.add(P0, Nat.add(c, V)), Nat.add(C0, D), e1), l1)
  +l3 = Nt.le.rwb(1n+Nat.add(P0, Nat.add(c, V)), Nat.add(Nat.add(8n, P0), D), Nat.add(P0, Nat.add(8n, D)), SW(8n, P0, D), l2)
  +l4 = Nt.lt.addl.inv(P0, Nat.add(c, V), Nat.add(8n, D), l3)
  +l5 = Nt.le.lt(V, Nat.add(c, V), Nat.add(8n, D), Nt.le.addl(c, V), l4)
  # C1 + D == V + P1 < (8 + D) + P1 == (8 + P1) + D
  +l6 = Nt.lt.rw(Nat.add(C1, D), Nat.add(P1, V), Nat.add(P1, Nat.add(8n, D)), Equal.trans(Nat, Nat.add(C1, D), Nat.add(V, P1), Nat.add(P1, V), Equal.sym(Nat, Nat.add(V, P1), Nat.add(C1, D), q1), Arr.C4.Nat.add_comm(V, P1)), Nt.lt.addl(P1, V, Nat.add(8n, D), l5))
  +l7 = LTR(Nat.add(C1, D), Nat.add(P1, Nat.add(8n, D)), Nat.add(Nat.add(8n, P1), D), Equal.sym(Nat, Nat.add(Nat.add(8n, P1), D), Nat.add(P1, Nat.add(8n, D)), SW(8n, P1, D)), l6)
  +l8 = Nt.lt.addl.inv(D, C1, Nat.add(8n, P1), LTR(Nat.add(D, C1), Nat.add(Nat.add(8n, P1), D), Nat.add(D, Nat.add(8n, P1)), Arr.C4.Nat.add_comm(Nat.add(8n, P1), D), Nt.lt.rw(Nat.add(D, C1), Nat.add(C1, D), Nat.add(Nat.add(8n, P1), D), Arr.C4.Nat.add_comm(D, C1), l7)))
  l8

# The measure
# -----------

# Exported: a run that took c bits (X1 = X0 + c within TT) and put out KK
# <= 766 c bytes keeps the measure
def MUQ(+Q: Nat, +Z: Nat, +I: Nat, +N: Nat, +X0: Nat, +X1: Nat, +c: Nat, +pos0: U32, +pos1: U32, +KK: Nat, +M: Nat, +eX: {X1 == Nat.add(X0, c) : Nat}, +hT: {Nat.is_lt(X1, 1n+L1.TT(Z)) == True{} : Bool}, +hK: {Nat.is_lt(KK, 1n+Fm.W7(c)) == True{} : Bool}, +hp: {U32.to_nat(pos1) == Nat.add(U32.to_nat(pos0), KK) : Nat},
    +hm: {Nat.is_lt(L1.mu(Q, Z, I, N, X0, pos0), 1n+M) == True{} : Bool}) -> {Nat.is_lt(L1.mu(Q, Z, I, N, X1, pos1), 1n+M) == True{} : Bool}:
  +T = L1.TT(Z)
  +F = L1.FQ(Q, Nat.sub(Z, Nat.add(I, N)))
  +W = Fm.W7(Nat.sub(T, X1))
  +w = Fm.W7(c)
  +B0 = U32.to_nat(pos0)
  +hT2 = Nt.le.rw(Nat.add(X0, c), X1, T, Equal.sym(Nat, X1, Nat.add(X0, c), eX), hT)
  +eS = Equal.trans(Nat, Nat.sub(T, X0), Nat.add(Nat.sub(T, Nat.add(X0, c)), c), Nat.add(Nat.sub(T, X1), c), SB(T, X0, c, hT2), Equal.cong(Nat, Nat, v => Nat.add(Nat.sub(T, v), c), Nat.add(X0, c), X1, Equal.sym(Nat, X1, Nat.add(X0, c), eX)))
  +eW = Equal.trans(Nat, Fm.W7(Nat.sub(T, X0)), Fm.W7(Nat.add(Nat.sub(T, X1), c)), Nat.add(W, w), Equal.cong(Nat, Nat, v => Fm.W7(v), Nat.sub(T, X0), Nat.add(Nat.sub(T, X1), c), eS), W7A(Nat.sub(T, X1), c))
  # mu0 == (F + W) + (w + B0)
  +e0 = Equal.trans(Nat, L1.mu(Q, Z, I, N, X0, pos0), Nat.add(Nat.add(F, Nat.add(W, w)), B0), Nat.add(Nat.add(F, W), Nat.add(w, B0)),
    Equal.cong(Nat, Nat, v => Nat.add(Nat.add(F, v), B0), Fm.W7(Nat.sub(T, X0)), Nat.add(W, w), eW),
    Equal.trans(Nat, Nat.add(Nat.add(F, Nat.add(W, w)), B0), Nat.add(Nat.add(Nat.add(F, W), w), B0), Nat.add(Nat.add(F, W), Nat.add(w, B0)), Equal.cong(Nat, Nat, v => Nat.add(v, B0), Nat.add(F, Nat.add(W, w)), Nat.add(Nat.add(F, W), w), Equal.sym(Nat, Nat.add(Nat.add(F, W), w), Nat.add(F, Nat.add(W, w)), Arr.C4.Nat.add_assoc(F, W, w))), Arr.C4.Nat.add_assoc(Nat.add(F, W), w, B0)))
  # mu1 == (F + W) + (KK + B0) <= (F + W) + (w + B0)
  +e1 = Equal.cong(Nat, Nat, v => Nat.add(Nat.add(F, W), v), U32.to_nat(pos1), Nat.add(KK, B0), Equal.trans(Nat, U32.to_nat(pos1), Nat.add(B0, KK), Nat.add(KK, B0), hp, Arr.C4.Nat.add_comm(B0, KK)))
  +l1 = Nt.add.le.r(Nat.add(F, W), Nat.add(KK, B0), Nat.add(w, B0), Nt.add.le.l(KK, w, B0, hK))
  +hm0 = Nt.le.rw(Nat.add(Nat.add(F, W), Nat.add(w, B0)), L1.mu(Q, Z, I, N, X0, pos0), M, Equal.sym(Nat, L1.mu(Q, Z, I, N, X0, pos0), Nat.add(Nat.add(F, W), Nat.add(w, B0)), e0), hm)
  Nt.le.rw(L1.mu(Q, Z, I, N, X1, pos1), Nat.add(Nat.add(F, W), Nat.add(KK, B0)), M, e1, Nt.le.trans(Nat.add(Nat.add(F, W), Nat.add(KK, B0)), Nat.add(Nat.add(F, W), Nat.add(w, B0)), M, l1, hm0))

# Exported: a later absolute bit (X <= X1), the same output place: the
# measure does not grow
def MUX(+Q: Nat, +Z: Nat, +I: Nat, +N: Nat, +X0: Nat, +X1: Nat, +pos: U32, +M: Nat, +h: {Nat.is_lt(X1, X0) == False{} : Bool}, +hm: {Nat.is_lt(L1.mu(Q, Z, I, N, X0, pos), 1n+M) == True{} : Bool}) -> {Nat.is_lt(L1.mu(Q, Z, I, N, X1, pos), 1n+M) == True{} : Bool}:
  +T = L1.TT(Z)
  +F = L1.FQ(Q, Nat.sub(Z, Nat.add(I, N)))
  +l1 = Lwa.W7M(Nat.sub(T, X1), Nat.sub(T, X0), SUBAN(T, X0, X1, h))
  +l2 = Nt.add.le.l(Nat.add(F, Fm.W7(Nat.sub(T, X1))), Nat.add(F, Fm.W7(Nat.sub(T, X0))), U32.to_nat(pos), Nt.add.le.r(F, Fm.W7(Nat.sub(T, X1)), Fm.W7(Nat.sub(T, X0)), l1))
  Nt.le.trans(L1.mu(Q, Z, I, N, X1, pos), L1.mu(Q, Z, I, N, X0, pos), M, l2, hm)

# Exported: d8 keeps <=
def D8LE(+a: Nat, +b: Nat, +h: {Nat.is_lt(b, a) == False{} : Bool}) -> {Nat.is_lt(Ta.d8(b), Ta.d8(a)) == False{} : Bool}:
  +e1 = Arr.BP.dbl.lt(Nat.double(Nat.double(b)), Nat.double(Nat.double(a)))
  +e2 = Arr.BP.dbl.lt(Nat.double(b), Nat.double(a))
  +e3 = Arr.BP.dbl.lt(b, a)
  Equal.trans(Bool, Nat.is_lt(Ta.d8(b), Ta.d8(a)), Nat.is_lt(b, a), False{}, Equal.trans(Bool, Nat.is_lt(Ta.d8(b), Ta.d8(a)), Nat.is_lt(Nat.double(Nat.double(b)), Nat.double(Nat.double(a))), Nat.is_lt(b, a), e1, Equal.trans(Bool, Nat.is_lt(Nat.double(Nat.double(b)), Nat.double(Nat.double(a))), Nat.is_lt(Nat.double(b), Nat.double(a)), Nat.is_lt(b, a), e2, e3)), h)

# Exported: d8 a < d8 b gives a < b
def D8LT(+a: Nat, +b: Nat, +h: {Nat.is_lt(Ta.d8(a), Ta.d8(b)) == True{} : Bool}) -> {Nat.is_lt(a, b) == True{} : Bool}:
  +e1 = Arr.BP.dbl.lt(Nat.double(Nat.double(a)), Nat.double(Nat.double(b)))
  +e2 = Arr.BP.dbl.lt(Nat.double(a), Nat.double(b))
  +e3 = Arr.BP.dbl.lt(a, b)
  Equal.trans(Bool, Nat.is_lt(a, b), Nat.is_lt(Ta.d8(a), Ta.d8(b)), True{}, Equal.sym(Bool, Nat.is_lt(Ta.d8(a), Ta.d8(b)), Nat.is_lt(a, b), Equal.trans(Bool, Nat.is_lt(Ta.d8(a), Ta.d8(b)), Nat.is_lt(Nat.double(Nat.double(a)), Nat.double(Nat.double(b))), Nat.is_lt(a, b), e1, Equal.trans(Bool, Nat.is_lt(Nat.double(Nat.double(a)), Nat.double(Nat.double(b))), Nat.is_lt(Nat.double(a), Nat.double(b)), Nat.is_lt(a, b), e2, e3))), h)

# Exported: a byte reader moved on from P to P2 >= P
def MUB(+Q: Nat, +Z: Nat, +I: Nat, +N: Nat, +P: Nat, +P2: Nat, +pos: U32, +M: Nat, +h: {Nat.is_lt(P2, P) == False{} : Bool}, +hm: {Nat.is_lt(L1.mu(Q, Z, I, N, L1.xb(I, P, 0n), pos), 1n+M) == True{} : Bool}) -> {Nat.is_lt(L1.mu(Q, Z, I, N, L1.xb(I, P2, 0n), pos), 1n+M) == True{} : Bool}:
  +a = Ta.d8(Nat.add(I, P))
  +b = Ta.d8(Nat.add(I, P2))
  +hab = D8LE(Nat.add(I, P), Nat.add(I, P2), NLTA(I, P2, P, h))
  +h2 = Wf.RWR(Nat.sub(b, 0n), Nat.sub(a, 0n), a, False{}, L2.SUB0(a), Wf.RWL(Nat.sub(b, 0n), b, a, False{}, L2.SUB0(b), hab))
  MUX(Q, Z, I, N, L1.xb(I, P, 0n), L1.xb(I, P2, 0n), pos, M, h2, hm)
