# The batch output bound (BLEN, PROOF-PLAN.md "Final"), part 0: the Nat
# arithmetic, generic. A chunk of L bytes whose writer's bits are within
# W(F, L) = 160 F + 9 L (F = L / 256 + 4) writes x < H + 11 bytes with
# 2 H <= 160 + 3 L, so 2 x <= 182 + 3 L (HHG, TWO); full chunks hold at
# most B = 317531 bytes, 2 B <= 3 C; so a batch of N = Pm C + L bytes writes
# T <= Pm B + x, 2 T <= 3 N + 182 (SUMB, FIN). Level 0: T <= 1 + 5 (q + 1)
# + N with 65535 q <= N gives 2 T <= 3 N + 12 (A0).
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/lists.bend as Lk
import ./sink.bend as Sk
import ./chunks2.bend as C2
import ./topa.bend as Ta
import ./lz77.bend as Lz
import ./lzr.bend as Lr
import ./sharp0.bend as Sz
import ./hb3.bend as H3b
import ../../proof-kit/nat.bend as Nt

# three times x
def t3(+x: Nat) -> Nat:
  Nat.add(x, Nat.double(x))

# 2L + (2 d8 L + 2L) <= d8 L + 2 d8 L
def KC(+L: Nat) -> {Nat.is_lt(Nat.add(Nat.double(L), Nat.add(Nat.double(Ta.d8(L)), Nat.double(L))), 1n+Nat.add(Ta.d8(L), Nat.double(Ta.d8(L)))) == True{} : Bool}:
  +dL = Nat.double(L)
  +D = Nat.double(Ta.d8(L))
  +e1 = Equal.cong(Nat, Nat, z => Nat.add(dL, z), Nat.add(D, dL), Nat.add(dL, D), Arr.C4.Nat.add_comm(D, dL))
  +e2 = Equal.sym(Nat, Nat.add(Nat.add(dL, dL), D), Nat.add(dL, Nat.add(dL, D)), Arr.C4.Nat.add_assoc(dL, dL, D))
  +h = Nt.le.rw(Nat.add(dL, dL), Nat.double(dL), Ta.d8(L), Equal.sym(Nat, Nat.double(dL), Nat.add(dL, dL), Arr.V.Dbl.add(dL)), Sz.LE2(Nat.double(dL)))
  +h2 = Nt.add.le.l(Nat.add(dL, dL), Ta.d8(L), D, h)
  Nt.le.rw(Nat.add(dL, Nat.add(D, dL)), Nat.add(Nat.add(dL, dL), D), Nat.add(Ta.d8(L), D), Equal.trans(Nat, Nat.add(dL, Nat.add(D, dL)), Nat.add(dL, Nat.add(dL, D)), Nat.add(Nat.add(dL, dL), D), e1, e2), h2)

# 2 ((640 + L) + (d8 L + L)) <= d8 (160 + 3 L)
def K(+L: Nat) -> {Nat.is_lt(Nat.double(Nat.add(Nat.add(640n, L), Nat.add(Ta.d8(L), L))), 1n+Ta.d8(Nat.add(160n, t3(L)))) == True{} : Bool}:
  +dL = Nat.double(L)
  +D = Nat.double(Ta.d8(L))
  +a1 = Arr.C4.Nat.double_add(Nat.add(640n, L), Nat.add(Ta.d8(L), L))
  +b1 = Equal.cong(Nat, Nat, z => Nat.add(z, Nat.double(Nat.add(Ta.d8(L), L))), Nat.double(Nat.add(640n, L)), Nat.add(Nat.double(640n), dL), Arr.C4.Nat.double_add(640n, L))
  +b2 = Equal.cong(Nat, Nat, z => Nat.add(Nat.add(Nat.double(640n), dL), z), Nat.double(Nat.add(Ta.d8(L), L)), Nat.add(D, dL), Arr.C4.Nat.double_add(Ta.d8(L), L))
  +a5 = Arr.C4.Nat.add_assoc(Nat.double(640n), dL, Nat.add(D, dL))
  +eL = Equal.trans(Nat, Nat.double(Nat.add(Nat.add(640n, L), Nat.add(Ta.d8(L), L))), Nat.add(Nat.double(Nat.add(640n, L)), Nat.double(Nat.add(Ta.d8(L), L))), Nat.add(Nat.double(640n), Nat.add(dL, Nat.add(D, dL))), a1,
    Equal.trans(Nat, Nat.add(Nat.double(Nat.add(640n, L)), Nat.double(Nat.add(Ta.d8(L), L))), Nat.add(Nat.add(Nat.double(640n), dL), Nat.double(Nat.add(Ta.d8(L), L))), Nat.add(Nat.double(640n), Nat.add(dL, Nat.add(D, dL))), b1,
      Equal.trans(Nat, Nat.add(Nat.add(Nat.double(640n), dL), Nat.double(Nat.add(Ta.d8(L), L))), Nat.add(Nat.add(Nat.double(640n), dL), Nat.add(D, dL)), Nat.add(Nat.double(640n), Nat.add(dL, Nat.add(D, dL))), b2, a5)))
  +f1 = Ta.d8.add(160n, t3(L))
  +f2 = Equal.cong(Nat, Nat, z => Nat.add(Ta.d8(160n), z), Ta.d8(t3(L)), Nat.add(Ta.d8(L), D), Ta.d8.add(L, dL))
  +eR = Equal.trans(Nat, Ta.d8(Nat.add(160n, t3(L))), Nat.add(Ta.d8(160n), Ta.d8(t3(L))), Nat.add(Nat.double(640n), Nat.add(Ta.d8(L), D)), f1, f2)
  +h = Nt.add.le.r(Nat.double(640n), Nat.add(dL, Nat.add(D, dL)), Nat.add(Ta.d8(L), D), KC(L))
  Nt.le.rwb(Nat.double(Nat.add(Nat.add(640n, L), Nat.add(Ta.d8(L), L))), Nat.add(Nat.double(640n), Nat.add(Ta.d8(L), D)), Ta.d8(Nat.add(160n, t3(L))), Equal.sym(Nat, Ta.d8(Nat.add(160n, t3(L))), Nat.add(Nat.double(640n), Nat.add(Ta.d8(L), D)), eR),
    Nt.le.rw(Nat.double(Nat.add(Nat.add(640n, L), Nat.add(Ta.d8(L), L))), Nat.add(Nat.double(640n), Nat.add(dL, Nat.add(D, dL))), Nat.add(Nat.double(640n), Nat.add(Ta.d8(L), D)), eL, h))

# Exported: d8 H <= W(F, L) and 160 F <= 640 + L give 2 H <= 160 + 3 L
def HHG(+F: Nat, +L: Nat, +H: Nat, +hF: {Nat.is_lt(Sz.F160(F), 1n+Nat.add(640n, L)) == True{} : Bool}, +hY: {Nat.is_lt(Ta.d8(H), 1n+Sz.W(F, L)) == True{} : Bool}) -> {Nat.is_lt(Nat.double(H), 1n+Nat.add(160n, t3(L))) == True{} : Bool}:
  +A = Nat.add(Nat.add(640n, L), Nat.add(Ta.d8(L), L))
  +s1 = Nt.le.trans(Ta.d8(H), Sz.W(F, L), A, hY, Nt.add.le.l(Sz.F160(F), Nat.add(640n, L), Nat.add(Ta.d8(L), L), hF))
  +s2 = Lz.dbl.le(Ta.d8(H), A, s1)
  +s4 = Nt.le.trans(Ta.d8(Nat.double(H)), Nat.double(A), Ta.d8(Nat.add(160n, t3(L))), s2, K(L))
  Sz.D8L(Nat.double(H), Nat.add(160n, t3(L)), s4)

# Exported: x < H + 11 and 2 H <= R give 2 x <= R + 22
def TWO(+x: Nat, +H: Nat, +R: Nat, +h1: {Nat.is_lt(x, Nat.add(H, 11n)) == True{} : Bool}, +h2: {Nat.is_lt(Nat.double(H), 1n+R) == True{} : Bool}) -> {Nat.is_lt(Nat.double(x), 1n+Nat.add(R, 22n)) == True{} : Bool}:
  +d1 = Lz.dbl.le(x, Nat.add(H, 11n), Arr.V.Lt.succ(x, Nat.add(H, 11n), h1))
  +d2 = Nt.le.rwb(Nat.double(x), Nat.double(Nat.add(H, 11n)), Nat.add(Nat.double(H), 22n), Arr.C4.Nat.double_add(H, 11n), d1)
  Nt.le.trans(Nat.double(x), Nat.add(Nat.double(H), 22n), Nat.add(R, 22n), d2, Nt.add.le.l(Nat.double(H), R, 22n, h2))

# t3 is additive
def T3A(+a: Nat, +b: Nat) -> {t3(Nat.add(a, b)) == Nat.add(t3(a), t3(b)) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(a, b), Nat.double(Nat.add(a, b))), Nat.add(Nat.add(a, b), Nat.add(Nat.double(a), Nat.double(b))), Nat.add(Nat.add(a, Nat.double(a)), Nat.add(b, Nat.double(b))),
    Equal.cong(Nat, Nat, z => Nat.add(Nat.add(a, b), z), Nat.double(Nat.add(a, b)), Nat.add(Nat.double(a), Nat.double(b)), Arr.C4.Nat.double_add(a, b)),
    Sz.SW4(a, b, Nat.double(a), Nat.double(b)))

# t3 M + (t3 C + R) == t3 (C + M) + R
def T3S(+M: Nat, +C: Nat, +R: Nat) -> {Nat.add(t3(M), Nat.add(t3(C), R)) == Nat.add(t3(Nat.add(C, M)), R) : Nat}:
  Equal.trans(Nat, Nat.add(t3(M), Nat.add(t3(C), R)), Nat.add(t3(C), Nat.add(t3(M), R)), Nat.add(t3(Nat.add(C, M)), R), Ta.add.lsw(t3(M), t3(C), R),
    Equal.trans(Nat, Nat.add(t3(C), Nat.add(t3(M), R)), Nat.add(Nat.add(t3(C), t3(M)), R), Nat.add(t3(Nat.add(C, M)), R),
      Equal.sym(Nat, Nat.add(Nat.add(t3(C), t3(M)), R), Nat.add(t3(C), Nat.add(t3(M), R)), Arr.C4.Nat.add_assoc(t3(C), t3(M), R)),
      Equal.cong(Nat, Nat, z => Nat.add(z, R), Nat.add(t3(C), t3(M)), t3(Nat.add(C, M)), Equal.sym(Nat, t3(Nat.add(C, M)), Nat.add(t3(C), t3(M)), T3A(C, M)))))

# Exported: m chunks of at most B bytes (2 B <= 3 C) after X bytes (2 X <= R)
def SUMB(m: Nat, +X: Nat, +B: Nat, +C: Nat, +R: Nat, +hB: {Nat.is_lt(Nat.double(B), 1n+t3(C)) == True{} : Bool}, +hX: {Nat.is_lt(Nat.double(X), 1n+R) == True{} : Bool}) -> {Nat.is_lt(Nat.double(H3b.bnd(m, X, B)), 1n+Nat.add(t3(Nat.mul(m, C)), R)) == True{} : Bool}:
  match m:
    case 0n:
      hX
    case 1n+(+p):
      +hX3 = Nt.le.rw(Nat.double(Nat.add(B, X)), Nat.add(Nat.double(B), Nat.double(X)), Nat.add(t3(C), R), Arr.C4.Nat.double_add(B, X), Nt.add.le(Nat.double(B), Nat.double(X), t3(C), R, hB, hX))
      Nt.le.rwb(Nat.double(H3b.bnd(p, Nat.add(B, X), B)), Nat.add(t3(Nat.mul(p, C)), Nat.add(t3(C), R)), Nat.add(t3(Nat.mul(1n+p, C)), R), T3S(Nat.mul(p, C), C, R),
        SUMB(p, Nat.add(B, X), B, C, Nat.add(t3(C), R), hB, hX3))

# Y + 160 + 22 == Y + 182
def E182(+Y: Nat) -> {Nat.add(Nat.add(160n, Y), 22n) == Nat.add(Y, 182n) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(160n, Y), 22n), Nat.add(160n, Nat.add(Y, 22n)), Nat.add(Y, 182n), Arr.C4.Nat.add_assoc(160n, Y, 22n),
    Equal.trans(Nat, Nat.add(160n, Nat.add(Y, 22n)), Nat.add(Nat.add(Y, 22n), 160n), Nat.add(Y, 182n), Arr.C4.Nat.add_comm(160n, Nat.add(Y, 22n)), Arr.C4.Nat.add_assoc(Y, 22n, 160n)))

# Exported: 2 T <= 3 M + ((160 + 3 L) + 22) with M + L == N gives 2 T <= 3 N + Cb (Cb > 182)
def FIN(+T: Nat, +M: Nat, +L: Nat, +N: Nat, +Cb: Nat, +eN: {Nat.add(M, L) == N : Nat}, +hCb: {Nat.is_lt(182n, Cb) == True{} : Bool},
    +h: {Nat.is_lt(Nat.double(T), 1n+Nat.add(t3(M), Nat.add(Nat.add(160n, t3(L)), 22n))) == True{} : Bool}) -> {Nat.is_lt(Nat.double(T), 1n+Nat.add(t3(N), Cb)) == True{} : Bool}:
  +h1 = Nt.le.rw(Nat.add(Nat.add(160n, t3(L)), 22n), Nat.add(t3(L), 182n), Nat.add(t3(L), Cb), E182(t3(L)), Nt.add.le.r(t3(L), 182n, Cb, Nt.lt.le1(182n, Cb, hCb)))
  +h2 = Nt.add.le.r(t3(M), Nat.add(Nat.add(160n, t3(L)), 22n), Nat.add(t3(L), Cb), h1)
  +e1 = Equal.trans(Nat, Nat.add(t3(M), Nat.add(t3(L), Cb)), Nat.add(Nat.add(t3(M), t3(L)), Cb), Nat.add(t3(N), Cb), Equal.sym(Nat, Nat.add(Nat.add(t3(M), t3(L)), Cb), Nat.add(t3(M), Nat.add(t3(L), Cb)), Arr.C4.Nat.add_assoc(t3(M), t3(L), Cb)),
    Equal.cong(Nat, Nat, z => Nat.add(z, Cb), Nat.add(t3(M), t3(L)), t3(N), Equal.trans(Nat, Nat.add(t3(M), t3(L)), t3(Nat.add(M, L)), t3(N), Equal.sym(Nat, t3(Nat.add(M, L)), Nat.add(t3(M), t3(L)), T3A(M, L)), Equal.cong(Nat, Nat, z => t3(z), Nat.add(M, L), N, eN))))
  Nt.le.trans(Nat.double(T), Nat.add(t3(M), Nat.add(Nat.add(160n, t3(L)), 22n)), Nat.add(t3(N), Cb), h, Nt.le.rwb(Nat.add(t3(M), Nat.add(Nat.add(160n, t3(L)), 22n)), Nat.add(t3(M), Nat.add(t3(L), Cb)), Nat.add(t3(N), Cb), e1, h2))

# Exported: c + A == D + N, c + Bs == D + K, Bs <= A give K + (A - Bs) == N
def SUBL(+c: Nat, +A: Nat, +Bs: Nat, +D: Nat, +N: Nat, +K: Nat, +e1: {Nat.add(c, A) == Nat.add(D, N) : Nat}, +e2: {Nat.add(c, Bs) == Nat.add(D, K) : Nat}, +hB: {Nat.is_lt(Bs, 1n+A) == True{} : Bool}) -> {Nat.add(K, Nat.sub(A, Bs)) == N : Nat}:
  +s = Nat.sub(A, Bs)
  +f1 = Equal.cong(Nat, Nat, z => Nat.add(c, z), Nat.add(Bs, s), A, Lr.addsub(Bs, A, hB))
  +f2 = Equal.trans(Nat, Nat.add(Nat.add(c, Bs), s), Nat.add(c, Nat.add(Bs, s)), Nat.add(D, N), Arr.C4.Nat.add_assoc(c, Bs, s), Equal.trans(Nat, Nat.add(c, Nat.add(Bs, s)), Nat.add(c, A), Nat.add(D, N), f1, e1))
  +f3 = Equal.trans(Nat, Nat.add(D, Nat.add(K, s)), Nat.add(Nat.add(D, K), s), Nat.add(D, N), Equal.sym(Nat, Nat.add(Nat.add(D, K), s), Nat.add(D, Nat.add(K, s)), Arr.C4.Nat.add_assoc(D, K, s)),
    Equal.trans(Nat, Nat.add(Nat.add(D, K), s), Nat.add(Nat.add(c, Bs), s), Nat.add(D, N), Equal.cong(Nat, Nat, z => Nat.add(z, s), Nat.add(D, K), Nat.add(c, Bs), Equal.sym(Nat, Nat.add(c, Bs), Nat.add(D, K), e2)), f2))
  C2.add.cancel(D, Nat.add(K, s), N, f3)

# Level 0
# -------

# 2 f5(q) <= q W for W >= 10
def F10(q: Nat, +W: Nat, +hW: {Nat.is_lt(10n, 1n+W) == True{} : Bool}) -> {Nat.is_lt(Nat.double(Ta.f5(q)), 1n+Nat.mul(q, W)) == True{} : Bool}:
  match q:
    case 0n:
      {==}
    case 1n+(+p):
      Nt.add.le(10n, Nat.double(Ta.f5(p)), W, Nat.mul(p, W), hW, F10(p, W, hW))

# Exported: X <= 1 + (f5 (1 + q) + N), q W <= N, W >= 10, 12 < Cb give 2 X <= 3 N + Cb
def A0(+X: Nat, +q: Nat, +N: Nat, +W: Nat, +Cb: Nat, +hX: {Nat.is_lt(X, 2n+Nat.add(Ta.f5(1n+q), N)) == True{} : Bool}, +hq: {Nat.is_lt(Nat.mul(q, W), 1n+N) == True{} : Bool}, +hW: {Nat.is_lt(10n, 1n+W) == True{} : Bool}, +hCb: {Nat.is_lt(12n, 1n+Cb) == True{} : Bool}) -> {Nat.is_lt(Nat.double(X), 1n+Nat.add(t3(N), Cb)) == True{} : Bool}:
  +F = Ta.f5(q)
  +d1 = Lz.dbl.le(X, 1n+Nat.add(Ta.f5(1n+q), N), hX)
  +d2 = Nt.le.rwb(Nat.double(X), 12n+Nat.double(Nat.add(F, N)), 12n+Nat.add(Nat.double(F), Nat.double(N)), Equal.cong(Nat, Nat, z => 12n+z, Nat.double(Nat.add(F, N)), Nat.add(Nat.double(F), Nat.double(N)), Arr.C4.Nat.double_add(F, N)), d1)
  +h3 = Nt.add.le.l(Nat.double(F), N, Nat.double(N), Nt.le.trans(Nat.double(F), Nat.mul(q, W), N, F10(q, W, hW), hq))
  +h4 = Nt.add.le(12n, Nat.add(Nat.double(F), Nat.double(N)), Cb, t3(N), hCb, h3)
  Nt.le.trans(Nat.double(X), 12n+Nat.add(Nat.double(F), Nat.double(N)), Nat.add(t3(N), Cb), d2, Nt.le.rwb(12n+Nat.add(Nat.double(F), Nat.double(N)), Nat.add(Cb, t3(N)), Nat.add(t3(N), Cb), Arr.C4.Nat.add_comm(Cb, t3(N)), h4))

# Exported: the empty batch, at most 10 bytes
def E10(+X: Nat, +N: Nat, +Cb: Nat, +hX: {Nat.is_lt(X, 11n) == True{} : Bool}, +hCb: {Nat.is_lt(182n, Cb) == True{} : Bool}) -> {Nat.is_lt(Nat.double(X), 1n+Nat.add(t3(N), Cb)) == True{} : Bool}:
  +h1 = Nt.le.trans(Nat.double(X), 20n, Cb, Lz.dbl.le(X, 10n, hX), Nt.le.trans(20n, 182n, Cb, {==}, Nt.lt.le1(182n, Cb, hCb)))
  Nt.le.trans(Nat.double(X), Cb, Nat.add(t3(N), Cb), h1, Nt.le.addl(t3(N), Cb))

# 182 < Bd(6 + k)
def B182(+k: Nat) -> {Nat.is_lt(182n, Lk.Bd(6n+k)) == True{} : Bool}:
  +P = Arr.AR.P2(k)
  +q1 = Lz.dbl.le(1n, P, Arr.AR.p2.pos(k))
  +q2 = Lz.dbl.le(Nat.double(1n), Nat.double(P), q1)
  +q3 = Lz.dbl.le(Nat.double(Nat.double(1n)), Nat.double(Nat.double(P)), q2)
  +q4 = Lz.dbl.le(Nat.double(Nat.double(Nat.double(1n))), Nat.double(Nat.double(Nat.double(P))), q3)
  +q5 = Lz.dbl.le(Ta.d8(Nat.double(1n)), Ta.d8(Nat.double(P)), q4)
  +q6 = Lz.dbl.le(Nat.double(Ta.d8(Nat.double(1n))), Nat.double(Ta.d8(Nat.double(P))), q5)
  +q7 = Lz.dbl.le(Nat.double(Nat.double(Ta.d8(Nat.double(1n)))), Nat.double(Nat.double(Ta.d8(Nat.double(P)))), q6)
  +q8 = Lz.dbl.le(Ta.d8(Ta.d8(Nat.double(1n))), Ta.d8(Ta.d8(Nat.double(P))), q7)
  Nt.lt.le2(182n, Nat.double(Ta.d8(Ta.d8(Nat.double(1n)))), Lk.Bd(6n+k), {==}, q8)

def B182e(+e: Nat, +k: Nat, +he: {6n+k == e : Nat}) -> {Nat.is_lt(182n, Lk.Bd(e)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(182n, Lk.Bd(e)), Nat.is_lt(182n, Lk.Bd(6n+k)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(182n, Lk.Bd(z)), e, 6n+k, Equal.sym(Nat, 6n+k, e, he)), B182(k))
