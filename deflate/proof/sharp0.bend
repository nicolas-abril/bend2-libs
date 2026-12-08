# Room at 18, part 0 (PROOF-PLAN.md, "Room at 18"): Nat facts for the
# sharp block sizes. A block of coverage C grows the writer's bits by at
# most GB(C) = 160 + 9 C (8 C + 40 (C / 65535 + 1) + 8 for a dynamic
# block, plus the writer's < 32 pending bits; 8 (C + 20 q + 20) for a
# stored one), so its bytes by at most G2(C) = 20 + 2 C.
import Base
import ../../proof-kit/array.bend as Arr
import ./chunks2.bend as C2
import ./lz77.bend as Lz
import ./topa.bend as Ta
import ./l0loop.bend as L0l
import ../../proof-kit/divmod.bend as DM
import ./tables.bend as Tb
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt

# the sharp growth of a block of coverage C: in bits, and in bytes
def GB(+C: Nat) -> Nat:
  Nat.add(160n, Nat.add(Ta.d8(C), C))

def G2(+C: Nat) -> Nat:
  Nat.add(20n, Nat.double(C))

# Products
# --------

def MZR(k: Nat) -> {Nat.mul(k, 0n) == 0n : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+j:
      MZR(j)

# k (1 + x) == k + k x
def MS(k: Nat, +x: Nat) -> {Nat.mul(k, 1n+x) == Nat.add(k, Nat.mul(k, x)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+j):
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(x, Nat.mul(j, 1n+x)), Nat.add(j, Nat.add(x, Nat.mul(j, x))),
        Equal.trans(Nat, Nat.add(x, Nat.mul(j, 1n+x)), Nat.add(x, Nat.add(j, Nat.mul(j, x))), Nat.add(j, Nat.add(x, Nat.mul(j, x))),
          Equal.cong(Nat, Nat, z => Nat.add(x, z), Nat.mul(j, 1n+x), Nat.add(j, Nat.mul(j, x)), MS(j, x)),
          L0l.add.sk(j, x, Nat.mul(j, x))))

def MC(k: Nat, +x: Nat) -> {Nat.mul(k, x) == Nat.mul(x, k) : Nat}:
  match k:
    case 0n:
      Equal.sym(Nat, Nat.mul(x, 0n), 0n, MZR(x))
    case 1n+(+j):
      Equal.trans(Nat, Nat.add(x, Nat.mul(j, x)), Nat.add(x, Nat.mul(x, j)), Nat.mul(x, 1n+j),
        Equal.cong(Nat, Nat, z => Nat.add(x, z), Nat.mul(j, x), Nat.mul(x, j), MC(j, x)),
        Equal.sym(Nat, Nat.mul(x, 1n+j), Nat.add(x, Nat.mul(x, j)), MS(x, j)))

# K <= W gives Q K <= Q W
def MMG(Q: Nat, +K: Nat, +W: Nat, +hW: {Nat.is_lt(W, K) == False{} : Bool}) -> {Nat.is_lt(Nat.mul(Q, K), 1n+Nat.mul(Q, W)) == True{} : Bool}:
  match Q:
    case 0n:
      {==}
    case 1n+(+j):
      Nt.add.le(K, Nat.mul(j, K), W, Nat.mul(j, W), Nt.nlt.le(K, W, hW), MMG(j, K, W, hW))

# Q 65535 <= cov for Q = cov / 65535
def Q65(+cov: U32) -> {Nat.is_lt(Nat.mul(U32.to_nat((cov / 65535 : U32)), U32.to_nat(65535)), 1n+U32.to_nat(cov)) == True{} : Bool}:
  +q = U32.to_nat((cov / 65535 : U32))
  +eD = L0l.OUT.d(cov, DM.div.ok(cov, 65535, L0l.c.pos65(), L0l.c.big65()), U32.to_nat(65535), {==})
  Nt.nlt.le(Nat.mul(q, U32.to_nat(65535)), U32.to_nat(cov), L0l.jle(Nat.mul(q, U32.to_nat(65535)), U32.to_nat((cov % 65535 : U32)), U32.to_nat(cov), eD))

# Q K <= cov for K <= 65535
def QK(+cov: U32, +K: Nat, +hK: {Nat.is_lt(U32.to_nat(65535), K) == False{} : Bool}) -> {Nat.is_lt(Nat.mul(U32.to_nat((cov / 65535 : U32)), K), 1n+U32.to_nat(cov)) == True{} : Bool}:
  +q = U32.to_nat((cov / 65535 : U32))
  Nt.le.trans(Nat.mul(q, K), Nat.mul(q, U32.to_nat(65535)), U32.to_nat(cov), MMG(q, K, U32.to_nat(65535), hK), Q65(cov))

# 8 C as a product
def MD8(+C: Nat) -> {Nat.mul(8n, C) == Ta.d8(C) : Nat}:
  +e1 = Arr.C4.Nat.add_zero(C)
  +e2 = Equal.trans(Nat, Nat.mul(2n, C), Nat.double(Nat.mul(1n, C)), Nat.double(C), DM.mul_dbl(1n, C), Equal.cong(Nat, Nat, z => Nat.double(z), Nat.mul(1n, C), C, e1))
  +e4 = Equal.trans(Nat, Nat.mul(4n, C), Nat.double(Nat.mul(2n, C)), Nat.double(Nat.double(C)), DM.mul_dbl(2n, C), Equal.cong(Nat, Nat, z => Nat.double(z), Nat.mul(2n, C), Nat.double(C), e2))
  Equal.trans(Nat, Nat.mul(8n, C), Nat.double(Nat.mul(4n, C)), Ta.d8(C), DM.mul_dbl(4n, C), Equal.cong(Nat, Nat, z => Nat.double(z), Nat.mul(4n, C), Nat.double(Nat.double(C)), e4))

# d8 (Q 20) == Q 160
def D8Q(Q: Nat) -> {Ta.d8(Nat.mul(Q, 20n)) == Nat.mul(Q, 160n) : Nat}:
  match Q:
    case 0n:
      {==}
    case 1n+(+j):
      Equal.cong(Nat, Nat, z => Nat.add(160n, z), Ta.d8(Nat.mul(j, 20n)), Nat.mul(j, 160n), D8Q(j))

# Scaling by 8
# ------------

def D8E(+a: Nat, +b: Nat) -> {Nat.is_lt(Ta.d8(a), Ta.d8(b)) == Nat.is_lt(a, b) : Bool}:
  Equal.trans(Bool, Nat.is_lt(Ta.d8(a), Ta.d8(b)), Nat.is_lt(Nat.double(Nat.double(a)), Nat.double(Nat.double(b))), Nat.is_lt(a, b), Arr.BP.dbl.lt(Nat.double(Nat.double(a)), Nat.double(Nat.double(b))),
    Equal.trans(Bool, Nat.is_lt(Nat.double(Nat.double(a)), Nat.double(Nat.double(b))), Nat.is_lt(Nat.double(a), Nat.double(b)), Nat.is_lt(a, b), Arr.BP.dbl.lt(Nat.double(a), Nat.double(b)), Arr.BP.dbl.lt(a, b)))

# d8 a <= d8 b gives a <= b
def D8L(+a: Nat, +b: Nat, h: {Nat.is_lt(Ta.d8(a), 1n+Ta.d8(b)) == True{} : Bool}) -> {Nat.is_lt(a, 1n+b) == True{} : Bool}:
  Nt.nlt.le(a, b, Equal.trans(Bool, Nat.is_lt(b, a), Nat.is_lt(Ta.d8(b), Ta.d8(a)), False{}, Equal.sym(Bool, Nat.is_lt(Ta.d8(b), Ta.d8(a)), Nat.is_lt(b, a), D8E(b, a)), Nt.le.flip(Ta.d8(a), Ta.d8(b), h)))

# a <= b gives d8 a <= d8 b
def D8U(+a: Nat, +b: Nat, h: {Nat.is_lt(a, 1n+b) == True{} : Bool}) -> {Nat.is_lt(Ta.d8(a), 1n+Ta.d8(b)) == True{} : Bool}:
  Nt.nlt.le(Ta.d8(a), Ta.d8(b), Equal.trans(Bool, Nat.is_lt(Ta.d8(b), Ta.d8(a)), Nat.is_lt(b, a), False{}, D8E(b, a), Nt.le.flip(a, b, h)))

def LE2(+x: Nat) -> {Nat.is_lt(x, 1n+Nat.double(x)) == True{} : Bool}:
  Nt.le.rwb(x, Nat.add(x, x), Nat.double(x), Equal.sym(Nat, Nat.double(x), Nat.add(x, x), Arr.V.Dbl.add(x)), Nt.le.addr(x, x))

def LE8(+x: Nat) -> {Nat.is_lt(x, 1n+Ta.d8(x)) == True{} : Bool}:
  Nt.le.trans(x, Nat.double(x), Ta.d8(x), LE2(x), Nt.le.trans(Nat.double(x), Nat.double(Nat.double(x)), Ta.d8(x), LE2(Nat.double(x)), LE2(Nat.double(Nat.double(x)))))

# Per-block growth
# ----------------

# a stored block's bound 16 + X <= 36 + C + 20 Q + H in bits, for 160 Q <= C
def SST(+X: Nat, +H: Nat, +C: Nat, +Q: Nat, +hQ: {Nat.is_lt(Nat.mul(Q, 160n), 1n+C) == True{} : Bool},
    +h: {Nat.is_lt(Nat.add(16n, X), 1n+Nat.add(Nat.add(36n, Nat.add(C, Nat.mul(Q, 20n))), H)) == True{} : Bool})
    -> {Nat.is_lt(Ta.d8(X), 1n+Nat.add(Ta.d8(H), GB(C))) == True{} : Bool}:
  +Y = Nat.add(C, Nat.mul(Q, 20n))
  +A1 = Nat.add(Nat.add(Ta.d8(C), Nat.mul(Q, 160n)), Ta.d8(H))
  +Z = Nat.add(Ta.d8(C), C)
  +A2 = Nat.add(Z, Ta.d8(H))
  +h8 = D8U(Nat.add(16n, X), Nat.add(Nat.add(36n, Y), H), h)
  +E1 = Equal.trans(Nat, Ta.d8(Nat.add(Y, H)), Nat.add(Ta.d8(Y), Ta.d8(H)), A1, Ta.d8.add(Y, H),
    Equal.cong(Nat, Nat, z => Nat.add(z, Ta.d8(H)), Ta.d8(Y), Nat.add(Ta.d8(C), Nat.mul(Q, 160n)),
      Equal.trans(Nat, Ta.d8(Y), Nat.add(Ta.d8(C), Ta.d8(Nat.mul(Q, 20n))), Nat.add(Ta.d8(C), Nat.mul(Q, 160n)), Ta.d8.add(C, Nat.mul(Q, 20n)),
        Equal.cong(Nat, Nat, z => Nat.add(Ta.d8(C), z), Ta.d8(Nat.mul(Q, 20n)), Nat.mul(Q, 160n), D8Q(Q)))))
  +h9 = Nt.le.rwb(Ta.d8(X), Nat.add(160n, Ta.d8(Nat.add(Y, H))), Nat.add(160n, A1), Equal.cong(Nat, Nat, z => Nat.add(160n, z), Ta.d8(Nat.add(Y, H)), A1, E1), h8)
  +hle = Nt.add.le.l(Nat.add(Ta.d8(C), Nat.mul(Q, 160n)), Z, Ta.d8(H), Nt.add.le.r(Ta.d8(C), Nat.mul(Q, 160n), C, hQ))
  +h10 = Nt.le.trans(Ta.d8(X), Nat.add(160n, A1), Nat.add(160n, A2), h9, Nt.add.le.r(160n, A1, A2, hle))
  Nt.le.rwb(Ta.d8(X), Nat.add(160n, A2), Nat.add(Ta.d8(H), GB(C)), Arr.C4.Nat.add_comm(Nat.add(160n, Z), Ta.d8(H)), h10)

# a dynamic block: the writer's bits d8 X + cA are d8 H + cn + bl with
# cn < 32 and bl <= 8 C + 40 (1 + Q) + 8, for 40 Q <= C
def DFIN(+X: Nat, +H: Nat, +cA: Nat, +cn: Nat, +bl: Nat, +C: Nat, +Q: Nat,
    +e: {Nat.add(Ta.d8(X), cA) == Nat.add(Nat.add(Ta.d8(H), cn), bl) : Nat},
    +hc: {Nat.is_lt(cn, 32n) == True{} : Bool},
    +hb: {Nat.is_lt(bl, 1n+Nat.add(Nat.add(Nat.mul(8n, C), Nat.mul(40n, 1n+Q)), 8n)) == True{} : Bool},
    +hQ: {Nat.is_lt(Nat.mul(Q, 40n), 1n+C) == True{} : Bool})
    -> {Nat.is_lt(Ta.d8(X), 1n+Nat.add(Ta.d8(H), GB(C))) == True{} : Bool}:
  +Z = Nat.add(Ta.d8(C), C)
  +Bb = Nat.add(Nat.add(Ta.d8(C), Nat.add(40n, C)), 8n)
  +le8 = Nt.le.rw(Nat.mul(8n, C), Ta.d8(C), Ta.d8(C), MD8(C), Nt.le.refl(Ta.d8(C)))
  +le40 = Nt.le.rw(Nat.mul(40n, 1n+Q), Nat.add(40n, Nat.mul(40n, Q)), Nat.add(40n, C), MS(40n, Q), Nt.add.le.r(40n, Nat.mul(40n, Q), C, Nt.le.rw(Nat.mul(40n, Q), Nat.mul(Q, 40n), C, MC(40n, Q), hQ)))
  +hbB = Nt.le.trans(bl, Nat.add(Nat.add(Nat.mul(8n, C), Nat.mul(40n, 1n+Q)), 8n), Bb, hb, Nt.add.le.l(Nat.add(Nat.mul(8n, C), Nat.mul(40n, 1n+Q)), Nat.add(Ta.d8(C), Nat.add(40n, C)), 8n, Nt.add.le(Nat.mul(8n, C), Nat.mul(40n, 1n+Q), Ta.d8(C), Nat.add(40n, C), le8, le40)))
  +s1 = Nt.le.rw(Ta.d8(X), Ta.d8(X), Nat.add(Nat.add(Ta.d8(H), cn), bl), {==}, Nt.le.rwb(Ta.d8(X), Nat.add(Ta.d8(X), cA), Nat.add(Nat.add(Ta.d8(H), cn), bl), e, Nt.le.addr(Ta.d8(X), cA)))
  +s2 = Nt.add.le(Nat.add(Ta.d8(H), cn), bl, Nat.add(Ta.d8(H), 31n), Bb, Nt.add.le.r(Ta.d8(H), cn, 31n, hc), hbB)
  +eB = Equal.trans(Nat, Bb, Nat.add(Nat.add(40n, Z), 8n), Nat.add(48n, Z),
    Equal.cong(Nat, Nat, z => Nat.add(z, 8n), Nat.add(Ta.d8(C), Nat.add(40n, C)), Nat.add(40n, Z), L0l.add.sk(40n, Ta.d8(C), C)),
    Equal.cong(Nat, Nat, z => Nat.add(40n, z), Nat.add(Z, 8n), Nat.add(8n, Z), Arr.C4.Nat.add_comm(Z, 8n)))
  +s3 = Nt.le.rw(Nat.add(31n, Bb), Nat.add(31n, Nat.add(48n, Z)), Nat.add(160n, Z), Equal.cong(Nat, Nat, z => Nat.add(31n, z), Bb, Nat.add(48n, Z), eB), Nt.le.addl(81n, Z))
  +s4 = Nt.le.rw(Nat.add(Nat.add(Ta.d8(H), 31n), Bb), Nat.add(Ta.d8(H), Nat.add(31n, Bb)), Nat.add(Ta.d8(H), GB(C)), Arr.C4.Nat.add_assoc(Ta.d8(H), 31n, Bb), Nt.add.le.r(Ta.d8(H), Nat.add(31n, Bb), GB(C), s3))
  Nt.le.trans(Ta.d8(X), Nat.add(Nat.add(Ta.d8(H), cn), bl), Nat.add(Ta.d8(H), GB(C)), s1, Nt.le.trans(Nat.add(Nat.add(Ta.d8(H), cn), bl), Nat.add(Nat.add(Ta.d8(H), 31n), Bb), Nat.add(Ta.d8(H), GB(C)), s2, s4))

# bits to bytes: d8 X <= d8 H + GB(C) gives X <= H + G2(C)
def SHY(+X: Nat, +H: Nat, +C: Nat, h: {Nat.is_lt(Ta.d8(X), 1n+Nat.add(Ta.d8(H), GB(C))) == True{} : Bool}) -> {Nat.is_lt(X, 1n+Nat.add(H, G2(C))) == True{} : Bool}:
  +D2 = Nat.add(160n, Nat.double(Ta.d8(C)))
  +e1 = Equal.trans(Nat, Ta.d8(Nat.add(H, G2(C))), Nat.add(Ta.d8(H), Ta.d8(G2(C))), Nat.add(Ta.d8(H), D2), Ta.d8.add(H, G2(C)),
    Equal.cong(Nat, Nat, z => Nat.add(Ta.d8(H), Nat.add(160n, z)), Ta.d8(Nat.double(C)), Nat.double(Ta.d8(C)), {==}))
  +h2 = Nt.add.le.r(Ta.d8(H), GB(C), D2, Nt.add.le.r(160n, Nat.add(Ta.d8(C), C), Nat.double(Ta.d8(C)),
    Nt.le.rwb(Nat.add(Ta.d8(C), C), Nat.add(Ta.d8(C), Ta.d8(C)), Nat.double(Ta.d8(C)), Equal.sym(Nat, Nat.double(Ta.d8(C)), Nat.add(Ta.d8(C), Ta.d8(C)), Arr.V.Dbl.add(Ta.d8(C))), Nt.add.le.r(Ta.d8(C), C, Ta.d8(C), LE8(C)))))
  +h3 = Nt.le.trans(Ta.d8(X), Nat.add(Ta.d8(H), GB(C)), Nat.add(Ta.d8(H), D2), h, h2)
  D8L(X, Nat.add(H, G2(C)), Nt.le.rwb(Ta.d8(X), Nat.add(Ta.d8(H), D2), Ta.d8(Nat.add(H, G2(C))), Equal.sym(Nat, Ta.d8(Nat.add(H, G2(C))), Nat.add(Ta.d8(H), D2), e1), h3))

# N - B == C + (N - (B + C)) for B + C <= N
def SUBK(+N: Nat, +B: Nat, +C: Nat, +h: {Nat.is_lt(Nat.add(B, C), 1n+N) == True{} : Bool}) -> {Nat.sub(N, B) == Nat.add(C, Nat.sub(N, Nat.add(B, C))) : Nat}:
  +S = Nat.sub(N, Nat.add(B, C))
  +eN = Equal.trans(Nat, N, Nat.add(Nat.add(B, C), S), Nat.add(B, Nat.add(C, S)), Equal.sym(Nat, Nat.add(Nat.add(B, C), S), N, Arr.V.Sub.back(N, Nat.add(B, C), Nt.le.flip(Nat.add(B, C), N, h))), Arr.C4.Nat.add_assoc(B, C, S))
  Equal.trans(Nat, Nat.sub(N, B), Nat.sub(Nat.add(B, Nat.add(C, S)), B), Nat.add(C, S), Equal.cong(Nat, Nat, z => Nat.sub(z, B), N, Nat.add(B, Nat.add(C, S)), eN), Arr.V.Sub.add(B, Nat.add(C, S)))

# (a + b) + (c + d) == (a + c) + (b + d)
def SW4(+a: Nat, +b: Nat, +c: Nat, +d: Nat) -> {Nat.add(Nat.add(a, b), Nat.add(c, d)) == Nat.add(Nat.add(a, c), Nat.add(b, d)) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(a, b), Nat.add(c, d)), Nat.add(a, Nat.add(b, Nat.add(c, d))), Nat.add(Nat.add(a, c), Nat.add(b, d)), Arr.C4.Nat.add_assoc(a, b, Nat.add(c, d)),
    Equal.trans(Nat, Nat.add(a, Nat.add(b, Nat.add(c, d))), Nat.add(a, Nat.add(c, Nat.add(b, d))), Nat.add(Nat.add(a, c), Nat.add(b, d)), Equal.cong(Nat, Nat, z => Nat.add(a, z), Nat.add(b, Nat.add(c, d)), Nat.add(c, Nat.add(b, d)), L0l.add.sk(c, b, d)),
      Equal.sym(Nat, Nat.add(Nat.add(a, c), Nat.add(b, d)), Nat.add(a, Nat.add(c, Nat.add(b, d))), Arr.C4.Nat.add_assoc(a, c, Nat.add(b, d)))))

# The room budget (bytes)
# -----------------------
# rc(fuel, Ex, N, B) = 20 fuel + KR(Ex) + 2 (N - B): every block's crude
# write room is at most KR(Ex) + 64 + 2 C (DF1's hs terms and the stored
# allowance), and it grows the writer by at most G2(C) = 20 + 2 C

def F20(f: Nat) -> Nat:
  match f:
    case 0n:
      0n
    case 1n+p:
      Nat.add(20n, F20(p))

def KR(+Ex: Nat) -> Nat:
  Nat.add(4252n, Arr.AR.P2(3n+Ex))

def rc(+fuel: Nat, +Ex: Nat, +N: Nat, +B: Nat) -> Nat:
  Nat.add(F20(fuel), Nat.add(KR(Ex), Nat.double(Nat.sub(N, B))))

# a round that goes on keeps the budget
def RCC(+p: Nat, +Ex: Nat, +N: Nat, +B: Nat, +Hh: Nat, +Bv: Nat, +hr: {Nat.is_lt(Nat.add(rc(1n+p, Ex, N, B), Hh), Bv) == True{} : Bool}) -> {Nat.is_lt(Nat.add(rc(p, Ex, N, B), Hh), Bv) == True{} : Bool}:
  Tb.lt.addl(20n, Nat.add(rc(p, Ex, N, B), Hh), Bv, hr)

# an emitting round: the block's crude room (DF1's hs with j1 = SCf + 0)
# from the budget, given its terms' bounds
def CRN(+P1: Nat, +P2: Nat, +R1: Nat, +T: Nat, +Ex: Nat, +C: Nat, +p: Nat, +N: Nat, +B: Nat, +Hh: Nat, +Bv: Nat,
    +h1: {Nat.is_lt(P1, 21n) == True{} : Bool}, +h2: {Nat.is_lt(P2, 77n) == True{} : Bool}, +h3: {Nat.is_lt(R1, 4089n) == True{} : Bool}, +h4: {Nat.is_lt(T, 1n+Arr.AR.P2(3n+Ex)) == True{} : Bool},
    +hC: {Nat.is_lt(C, 1n+Nat.sub(N, B)) == True{} : Bool}, +hr: {Nat.is_lt(Nat.add(rc(1n+p, Ex, N, B), Hh), Bv) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(Nat.add(P1, Nat.add(P2, Nat.add(R1, Nat.add(T, 4n+Nat.add(Nat.add(64n, Nat.double(C)), 0n))))), Hh), Bv) == True{} : Bool}:
  +Pq = Arr.AR.P2(3n+Ex)
  +dC = Nat.double(C)
  +dS = Nat.double(Nat.sub(N, B))
  +j = Nat.add(Nat.add(64n, dC), 0n)
  +l1 = Nt.add.le.l(T, Pq, 4n+j, h4)
  +l2 = Nt.add.le(R1, Nat.add(T, 4n+j), 4088n, Nat.add(Pq, 4n+j), h3, l1)
  +l3 = Nt.add.le(P2, Nat.add(R1, Nat.add(T, 4n+j)), 76n, Nat.add(4088n, Nat.add(Pq, 4n+j)), h2, l2)
  +l4 = Nt.add.le(P1, Nat.add(P2, Nat.add(R1, Nat.add(T, 4n+j))), 20n, Nat.add(76n, Nat.add(4088n, Nat.add(Pq, 4n+j))), h1, l3)
  +e1 = Equal.cong(Nat, Nat, z => Nat.add(4184n, z), Nat.add(Pq, 4n+j), Nat.add(68n, Nat.add(Pq, Nat.add(dC, 0n))), L0l.add.sk(68n, Pq, Nat.add(dC, 0n)))
  +lc = Nt.le.rw(Nat.add(dC, 0n), dC, dS, Arr.C4.Nat.add_zero(dC), Lz.dbl.le(C, Nat.sub(N, B), hC))
  +l5 = Nt.le.rw(Nat.add(4184n, Nat.add(Pq, 4n+j)), Nat.add(4252n, Nat.add(Pq, Nat.add(dC, 0n))), Nat.add(KR(Ex), dS), e1, Nt.add.le.r(4252n, Nat.add(Pq, Nat.add(dC, 0n)), Nat.add(Pq, dS), Nt.add.le.r(Pq, Nat.add(dC, 0n), dS, lc)))
  +l6 = Nt.le.trans(Nat.add(4184n, Nat.add(Pq, 4n+j)), Nat.add(KR(Ex), dS), rc(1n+p, Ex, N, B), l5, Nt.le.addl(Nat.add(20n, F20(p)), Nat.add(KR(Ex), dS)))
  +l7 = Nt.le.trans(Nat.add(P1, Nat.add(P2, Nat.add(R1, Nat.add(T, 4n+j)))), Nat.add(4184n, Nat.add(Pq, 4n+j)), rc(1n+p, Ex, N, B), l4, l6)
  Nt.le.lt(Nat.add(Nat.add(P1, Nat.add(P2, Nat.add(R1, Nat.add(T, 4n+j)))), Hh), Nat.add(rc(1n+p, Ex, N, B), Hh), Bv, Nt.add.le.l(Nat.add(P1, Nat.add(P2, Nat.add(R1, Nat.add(T, 4n+j)))), rc(1n+p, Ex, N, B), Hh, l7), hr)

# an emitting round: the budget after the block, which ends at B2 = B + C
# and grows the writer from H to X <= H + G2(C) bytes
def RCN(+p: Nat, +Ex: Nat, +N: Nat, +B: Nat, +C: Nat, +B2: Nat, +eB: {Nat.add(B, C) == B2 : Nat}, +hBN: {Nat.is_lt(B2, 1n+N) == True{} : Bool},
    +H: Nat, +X: Nat, +hX: {Nat.is_lt(X, 1n+Nat.add(H, G2(C))) == True{} : Bool}, +Bv: Nat,
    +hr: {Nat.is_lt(Nat.add(rc(1n+p, Ex, N, B), Nat.add(16n, H)), Bv) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(rc(p, Ex, N, B2), Nat.add(16n, X)), Bv) == True{} : Bool}:
  +F = F20(p)
  +K = KR(Ex)
  +S2 = Nat.sub(N, B2)
  +D = Nat.double(S2)
  +dC = Nat.double(C)
  +Z = Nat.add(F, Nat.add(K, D))
  +Hh = Nat.add(16n, H)
  +eS = Equal.trans(Nat, Nat.sub(N, B), Nat.add(C, Nat.sub(N, Nat.add(B, C))), Nat.add(C, S2), SUBK(N, B, C, Nt.le.rw(Nat.add(B, C), B2, N, eB, hBN)), Equal.cong(Nat, Nat, z => Nat.add(C, Nat.sub(N, z)), Nat.add(B, C), B2, eB))
  +eD = Equal.trans(Nat, Nat.double(Nat.sub(N, B)), Nat.double(Nat.add(C, S2)), Nat.add(dC, D), Equal.cong(Nat, Nat, z => Nat.double(z), Nat.sub(N, B), Nat.add(C, S2), eS), Arr.C4.Nat.double_add(C, S2))
  +e1 = Equal.cong(Nat, Nat, z => Nat.add(Nat.add(Nat.add(20n, F), Nat.add(K, z)), Hh), Nat.double(Nat.sub(N, B)), Nat.add(dC, D), eD)
  +eR = Equal.trans(Nat, Nat.add(F, Nat.add(K, Nat.add(dC, D))), Nat.add(F, Nat.add(dC, Nat.add(K, D))), Nat.add(dC, Z), Equal.cong(Nat, Nat, z => Nat.add(F, z), Nat.add(K, Nat.add(dC, D)), Nat.add(dC, Nat.add(K, D)), L0l.add.sk(dC, K, D)), L0l.add.sk(dC, F, Nat.add(K, D)))
  +eRH = Equal.trans(Nat, Nat.add(Nat.add(F, Nat.add(K, Nat.add(dC, D))), Hh), Nat.add(Nat.add(dC, Z), Hh), Nat.add(dC, Nat.add(Z, Hh)), Equal.cong(Nat, Nat, z => Nat.add(z, Hh), Nat.add(F, Nat.add(K, Nat.add(dC, D))), Nat.add(dC, Z), eR), Arr.C4.Nat.add_assoc(dC, Z, Hh))
  +eL1 = Equal.trans(Nat, Nat.add(16n, Nat.add(H, dC)), Nat.add(16n, Nat.add(dC, H)), Nat.add(dC, Hh), Equal.cong(Nat, Nat, z => Nat.add(16n, z), Nat.add(H, dC), Nat.add(dC, H), Arr.C4.Nat.add_comm(H, dC)), Equal.sym(Nat, Nat.add(dC, Hh), Nat.add(16n, Nat.add(dC, H)), L0l.add.sk(16n, dC, H)))
  +eLH = Equal.trans(Nat, Nat.add(Z, Nat.add(16n, Nat.add(H, dC))), Nat.add(Z, Nat.add(dC, Hh)), Nat.add(dC, Nat.add(Z, Hh)), Equal.cong(Nat, Nat, z => Nat.add(Z, z), Nat.add(16n, Nat.add(H, dC)), Nat.add(dC, Hh), eL1), L0l.add.sk(dC, Z, Hh))
  +e3a = Equal.cong(Nat, Nat, z => Nat.add(Z, Nat.add(16n, z)), Nat.add(H, G2(C)), Nat.add(20n, Nat.add(H, dC)), L0l.add.sk(20n, H, dC))
  +e3b = L0l.add.sk(20n, Z, Nat.add(16n, Nat.add(H, dC)))
  +e3 = Equal.trans(Nat, Nat.add(Z, Nat.add(16n, Nat.add(H, G2(C)))), Nat.add(Z, Nat.add(20n, Nat.add(16n, Nat.add(H, dC)))), Nat.add(20n, Nat.add(Z, Nat.add(16n, Nat.add(H, dC)))), e3a, e3b)
  +e4 = Equal.trans(Nat, Nat.add(Z, Nat.add(16n, Nat.add(H, G2(C)))), Nat.add(20n, Nat.add(Z, Nat.add(16n, Nat.add(H, dC)))), Nat.add(20n, Nat.add(Nat.add(F, Nat.add(K, Nat.add(dC, D))), Hh)), e3,
    Equal.cong(Nat, Nat, z => Nat.add(20n, z), Nat.add(Z, Nat.add(16n, Nat.add(H, dC))), Nat.add(Nat.add(F, Nat.add(K, Nat.add(dC, D))), Hh), Equal.trans(Nat, Nat.add(Z, Nat.add(16n, Nat.add(H, dC))), Nat.add(dC, Nat.add(Z, Hh)), Nat.add(Nat.add(F, Nat.add(K, Nat.add(dC, D))), Hh), eLH, Equal.sym(Nat, Nat.add(Nat.add(F, Nat.add(K, Nat.add(dC, D))), Hh), Nat.add(dC, Nat.add(Z, Hh)), eRH))))
  +e5 = Equal.trans(Nat, Nat.add(Z, Nat.add(16n, Nat.add(H, G2(C)))), Nat.add(20n, Nat.add(Nat.add(F, Nat.add(K, Nat.add(dC, D))), Hh)), Nat.add(rc(1n+p, Ex, N, B), Hh), e4, Equal.sym(Nat, Nat.add(rc(1n+p, Ex, N, B), Hh), Nat.add(Nat.add(Nat.add(20n, F), Nat.add(K, Nat.add(dC, D))), Hh), e1))
  +l1 = Nt.add.le.r(Z, Nat.add(16n, X), Nat.add(16n, Nat.add(H, G2(C))), Nt.add.le.r(16n, X, Nat.add(H, G2(C)), hX))
  Nt.le.lt(Nat.add(Z, Nat.add(16n, X)), Nat.add(rc(1n+p, Ex, N, B), Hh), Bv, Nt.le.rwb(Nat.add(Z, Nat.add(16n, X)), Nat.add(Z, Nat.add(16n, Nat.add(H, G2(C)))), Nat.add(rc(1n+p, Ex, N, B), Hh), e5, l1), hr)

# The written bits (for the output bound)
# ---------------------------------------
# W(fuel, s) = 160 fuel + 9 s: d8 hn(a) + W(fuel, N - B) stays below a fixed Y

def F160(f: Nat) -> Nat:
  match f:
    case 0n:
      0n
    case 1n+p:
      Nat.add(160n, F160(p))

def W(+f: Nat, +s: Nat) -> Nat:
  Nat.add(F160(f), Nat.add(Ta.d8(s), s))

def HYC(+p: Nat, +s: Nat, +H: Nat, +Y: Nat, +hy: {Nat.is_lt(Nat.add(Ta.d8(H), W(1n+p, s)), 1n+Y) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Ta.d8(H), W(p, s)), 1n+Y) == True{} : Bool}:
  Nt.le.trans(Nat.add(Ta.d8(H), W(p, s)), Nat.add(Ta.d8(H), W(1n+p, s)), Y, Nt.add.le.r(Ta.d8(H), W(p, s), W(1n+p, s), Nt.le.addl(160n, W(p, s))), hy)

def HYN(+p: Nat, +N: Nat, +B: Nat, +C: Nat, +B2: Nat, +eB: {Nat.add(B, C) == B2 : Nat}, +hBN: {Nat.is_lt(B2, 1n+N) == True{} : Bool},
    +H: Nat, +X: Nat, +hX: {Nat.is_lt(Ta.d8(X), 1n+Nat.add(Ta.d8(H), GB(C))) == True{} : Bool}, +Y: Nat,
    +hy: {Nat.is_lt(Nat.add(Ta.d8(H), W(1n+p, Nat.sub(N, B))), 1n+Y) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(Ta.d8(X), W(p, Nat.sub(N, B2))), 1n+Y) == True{} : Bool}:
  +F = F160(p)
  +S2 = Nat.sub(N, B2)
  +w = Nat.add(Ta.d8(S2), S2)
  +Z = Nat.add(Ta.d8(C), C)
  +eS = Equal.trans(Nat, Nat.sub(N, B), Nat.add(C, Nat.sub(N, Nat.add(B, C))), Nat.add(C, S2), SUBK(N, B, C, Nt.le.rw(Nat.add(B, C), B2, N, eB, hBN)), Equal.cong(Nat, Nat, z => Nat.add(C, Nat.sub(N, z)), Nat.add(B, C), B2, eB))
  +eI = Equal.trans(Nat, Nat.add(Ta.d8(Nat.add(C, S2)), Nat.add(C, S2)), Nat.add(Nat.add(Ta.d8(C), Ta.d8(S2)), Nat.add(C, S2)), Nat.add(Z, w), Equal.cong(Nat, Nat, z => Nat.add(z, Nat.add(C, S2)), Ta.d8(Nat.add(C, S2)), Nat.add(Ta.d8(C), Ta.d8(S2)), Ta.d8.add(C, S2)), SW4(Ta.d8(C), Ta.d8(S2), C, S2))
  +eW = Equal.trans(Nat, W(1n+p, Nat.sub(N, B)), W(1n+p, Nat.add(C, S2)), Nat.add(160n, Nat.add(F, Nat.add(Z, w))), Equal.cong(Nat, Nat, z => W(1n+p, z), Nat.sub(N, B), Nat.add(C, S2), eS), Equal.cong(Nat, Nat, z => Nat.add(160n, Nat.add(F, z)), Nat.add(Ta.d8(Nat.add(C, S2)), Nat.add(C, S2)), Nat.add(Z, w), eI))
  +eT = Equal.trans(Nat, Nat.add(Nat.add(Ta.d8(H), GB(C)), Nat.add(F, w)), Nat.add(Ta.d8(H), Nat.add(GB(C), Nat.add(F, w))), Nat.add(Ta.d8(H), Nat.add(160n, Nat.add(F, Nat.add(Z, w)))), Arr.C4.Nat.add_assoc(Ta.d8(H), GB(C), Nat.add(F, w)),
    Equal.cong(Nat, Nat, z => Nat.add(Ta.d8(H), Nat.add(160n, z)), Nat.add(Z, Nat.add(F, w)), Nat.add(F, Nat.add(Z, w)), L0l.add.sk(F, Z, w)))
  +eT2 = Equal.trans(Nat, Nat.add(Nat.add(Ta.d8(H), GB(C)), Nat.add(F, w)), Nat.add(Ta.d8(H), Nat.add(160n, Nat.add(F, Nat.add(Z, w)))), Nat.add(Ta.d8(H), W(1n+p, Nat.sub(N, B))), eT, Equal.cong(Nat, Nat, z => Nat.add(Ta.d8(H), z), Nat.add(160n, Nat.add(F, Nat.add(Z, w))), W(1n+p, Nat.sub(N, B)), Equal.sym(Nat, W(1n+p, Nat.sub(N, B)), Nat.add(160n, Nat.add(F, Nat.add(Z, w))), eW)))
  +l1 = Nt.add.le.l(Ta.d8(X), Nat.add(Ta.d8(H), GB(C)), Nat.add(F, w), hX)
  Nt.le.trans(Nat.add(Ta.d8(X), W(p, S2)), Nat.add(Ta.d8(H), W(1n+p, Nat.sub(N, B))), Y, Nt.le.rwb(Nat.add(Ta.d8(X), W(p, S2)), Nat.add(Nat.add(Ta.d8(H), GB(C)), Nat.add(F, w)), Nat.add(Ta.d8(H), W(1n+p, Nat.sub(N, B))), eT2, l1), hy)

# x <= (1 + k) x
def MLE(+k: Nat, +x: Nat) -> {Nat.is_lt(x, 1n+Nat.mul(1n+k, x)) == True{} : Bool}:
  Nt.le.addr(x, Nat.mul(k, x))

# the room a dynamic block's bits need, against 16 Bd: SB(Bd) = 8 Bd + 40 + Bd + 8
def SB(+Bd: Nat) -> Nat:
  Nat.add(Nat.add(Ta.d8(Bd), Nat.add(40n, Bd)), 8n)

def BUX(+A: Nat, +c: Nat, +Bd: Nat, +hc: {Nat.is_lt(c, 1n+31n) == True{} : Bool}, +hA: {Nat.is_lt(A, 1n+Ta.d8(Bd)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(A, c), 1n+SB(Bd)) == True{} : Bool}:
  Nt.le.trans(Nat.add(A, c), Nat.add(Ta.d8(Bd), 31n), SB(Bd), Nt.add.le(A, c, Ta.d8(Bd), 31n, hA, hc),
    Nt.le.trans(Nat.add(Ta.d8(Bd), 31n), Nat.add(Ta.d8(Bd), Nat.add(40n, Bd)), SB(Bd), Nt.add.le.r(Ta.d8(Bd), 31n, Nat.add(40n, Bd), {==}), Nt.le.addr(Nat.add(Ta.d8(Bd), Nat.add(40n, Bd)), 8n)))

def SBX(+C: Nat, +Q: Nat, +Bd: Nat, +hC: {Nat.is_lt(C, 1n+Bd) == True{} : Bool}, +hQ: {Nat.is_lt(Nat.mul(Q, 40n), 1n+C) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.add(Nat.mul(8n, C), Nat.mul(40n, 1n+Q)), 8n), 1n+SB(Bd)) == True{} : Bool}:
  +le8 = Nt.le.rw(Nat.mul(8n, C), Ta.d8(C), Ta.d8(Bd), MD8(C), D8U(C, Bd, hC))
  +le40 = Nt.le.rw(Nat.mul(40n, 1n+Q), Nat.add(40n, Nat.mul(40n, Q)), Nat.add(40n, Bd), MS(40n, Q), Nt.add.le.r(40n, Nat.mul(40n, Q), Bd, Nt.le.trans(Nat.mul(40n, Q), C, Bd, Nt.le.rw(Nat.mul(40n, Q), Nat.mul(Q, 40n), C, MC(40n, Q), hQ), hC)))
  Nt.add.le.l(Nat.add(Nat.mul(8n, C), Nat.mul(40n, 1n+Q)), Nat.add(Ta.d8(Bd), Nat.add(40n, Bd)), 8n, Nt.add.le(Nat.mul(8n, C), Nat.mul(40n, 1n+Q), Ta.d8(Bd), Nat.add(40n, Bd), le8, le40))

# C <= N - B for B + C <= N
def CLE(+N: Nat, +B: Nat, +C: Nat, +h: {Nat.is_lt(Nat.add(B, C), 1n+N) == True{} : Bool}) -> {Nat.is_lt(C, 1n+Nat.sub(N, B)) == True{} : Bool}:
  Nt.le.rwb(C, Nat.add(C, Nat.sub(N, Nat.add(B, C))), Nat.sub(N, B), Equal.sym(Nat, Nat.sub(N, B), Nat.add(C, Nat.sub(N, Nat.add(B, C))), SUBK(N, B, C, h)), Nt.le.addr(C, Nat.sub(N, Nat.add(B, C))))

# a block's coverage is within the budget's bound
def CBD(+p: Nat, +Ex: Nat, +N: Nat, +B: Nat, +C: Nat, +Hh: Nat, +Bv: Nat, +hC: {Nat.is_lt(C, 1n+Nat.sub(N, B)) == True{} : Bool}, +hr: {Nat.is_lt(Nat.add(rc(1n+p, Ex, N, B), Hh), Bv) == True{} : Bool}) -> {Nat.is_lt(C, 1n+Bv) == True{} : Bool}:
  +S = Nat.sub(N, B)
  +l1 = Nt.le.trans(C, S, Nat.double(S), hC, LE2(S))
  +l2 = Nt.le.trans(C, Nat.double(S), Nat.add(KR(Ex), Nat.double(S)), l1, Nt.le.addl(KR(Ex), Nat.double(S)))
  +l3 = Nt.le.trans(C, Nat.add(KR(Ex), Nat.double(S)), rc(1n+p, Ex, N, B), l2, Nt.le.addl(Nat.add(20n, F20(p)), Nat.add(KR(Ex), Nat.double(S))))
  +l4 = Nt.le.trans(C, rc(1n+p, Ex, N, B), Nat.add(rc(1n+p, Ex, N, B), Hh), l3, Nt.le.addr(rc(1n+p, Ex, N, B), Hh))
  Nt.lt.le1(C, Bv, Nt.le.lt(C, Nat.add(rc(1n+p, Ex, N, B), Hh), Bv, l4, hr))

def rfl(+x: Nat) -> {x == x : Nat}:
  {==}

# SB(4 (1 + y)) < 32 (4 (1 + y))
def SBY(+y: Nat) -> {Nat.is_lt(SB(Nat.double(Nat.double(1n+y))), Nat.double(Nat.double(Nat.double(Nat.double(Nat.double(Nat.double(Nat.double(1n+y)))))))) == True{} : Bool}:
  +A = Ta.d8(Nat.double(Nat.double(y)))
  +B2 = Nat.double(Nat.double(y))
  +W = Nat.double(Nat.double(A))
  +ez = Equal.trans(Nat, Nat.add(Nat.add(A, Nat.add(44n, B2)), 8n), Nat.add(Nat.add(44n, Nat.add(A, B2)), 8n), Nat.add(52n, Nat.add(A, B2)),
    Equal.cong(Nat, Nat, z => Nat.add(z, 8n), Nat.add(A, Nat.add(44n, B2)), Nat.add(44n, Nat.add(A, B2)), L0l.add.sk(44n, A, B2)),
    Equal.cong(Nat, Nat, z => Nat.add(44n, z), Nat.add(Nat.add(A, B2), 8n), Nat.add(8n, Nat.add(A, B2)), Arr.C4.Nat.add_comm(Nat.add(A, B2), 8n)))
  +l1 = Nt.le.rwb(Nat.add(A, B2), Nat.add(A, A), Nat.double(A), Equal.sym(Nat, Nat.double(A), Nat.add(A, A), Arr.V.Dbl.add(A)), Nt.add.le.r(A, B2, A, LE8(B2)))
  +l2 = Nt.le.trans(Nat.add(A, B2), Nat.double(A), W, l1, LE2(Nat.double(A)))
  +l3 = Nt.add.le.r(52n, Nat.add(A, B2), W, l2)
  +l4 = Nt.le.lt(Nat.add(52n, Nat.add(A, B2)), Nat.add(52n, W), Nat.add(96n, W), l3, Nt.le.addl(43n, W))
  Nt.lt.rw(Nat.add(Nat.add(A, Nat.add(44n, B2)), 8n), Nat.add(52n, Nat.add(A, B2)), Nat.add(96n, W), ez, l4)

# Exported: a dynamic block's room against 2^32, for 7 + dm < 32
def SBU(+dm: Nat, +h7: {Nat.is_lt(7n+dm, 32n) == True{} : Bool}) -> {Nat.is_lt(SB(Lk.Bd(dm)), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  +y = Nat.sub(Arr.AR.P2(dm), 1n)
  +e = C2.succ.pred(Arr.AR.P2(dm), Arr.AR.p2.pos(dm))
  +h = Equal.trans(Bool, Nat.is_lt(SB(Nat.double(Nat.double(Arr.AR.P2(dm)))), Nat.double(Nat.double(Nat.double(Nat.double(Nat.double(Nat.double(Nat.double(Arr.AR.P2(dm))))))))), Nat.is_lt(SB(Nat.double(Nat.double(1n+y))), Nat.double(Nat.double(Nat.double(Nat.double(Nat.double(Nat.double(Nat.double(1n+y)))))))), True{},
    Equal.cong(Nat, Bool, x => Nat.is_lt(SB(Nat.double(Nat.double(x))), Nat.double(Nat.double(Nat.double(Nat.double(Nat.double(Nat.double(Nat.double(x)))))))), Arr.AR.P2(dm), 1n+y, e), SBY(y))
  Tb.ub(SB(Lk.Bd(dm)), 7n+dm, 32n, h, h7)
