# Multi-member gzip, part 2: the numbers of a member step (PROOF-PLAN.md in
# gralha-deflate, "Multi-member gzip"). ENDA: the reader after a member's
# blocks (BL.end: its byte P, bits C < 33 in the buffer, the view's length
# C + 8 (E - P) the pad's and K whole bytes after the stream) puts the
# stream's end B at P - (C >> 3). CAP: the walk's inflate cap 2^32 - 1025
# leaves room for any output under 2^31 (no unary 2^32: U32 comparisons and
# Arr.AR.pow.val). ULE: a count under 2^30 passes the walk's 2^30 checks.
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt
import ../../deflate/proof/hbits.bend as Hi
import ../../deflate/proof/cs2.bend as C2
import ../../deflate/proof/dsz.bend as Z
import ../../byte-words/lists.bend as BL

# Nats
# ----

def CANL(u: Nat, +x: Nat, +y: Nat, h: {Nat.add(u, x) == Nat.add(u, y) : Nat}) -> {x == y : Nat}:
  match u:
    case 0n:
      h
    case 1n+(+p):
      CANL(p, x, y, Equal.cong(Nat, Nat, k => Nt.prd(k), 1n+Nat.add(p, x), 1n+Nat.add(p, y), h))

def SUB0(+b: Nat) -> {Nat.sub(b, 0n) == b : Nat}:
  match b:
    case 0n:
      {==}
    case 1n+(+p):
      {==}

def SUBADD.go(h: Nat, +b: Nat) -> {Nat.sub(Nat.add(h, b), h) == b : Nat}:
  match h:
    case 0n:
      SUB0(b)
    case 1n+(+p):
      SUBADD.go(p, b)

# (b + h) - h = b
def SUBADD(+h: Nat, +b: Nat) -> {Nat.sub(Nat.add(b, h), h) == b : Nat}:
  +e = Equal.cong(Nat, Nat, k => Nat.sub(k, h), Nat.add(b, h), Nat.add(h, b), Arr.C4.Nat.add_comm(b, h))
  Equal.trans(Nat, Nat.sub(Nat.add(b, h), h), Nat.sub(Nat.add(h, b), h), b, e, SUBADD.go(h, b))

# eight more on the left of an add
def A8(+c: Nat, +y: Nat) -> {Nat.add(c, Nat.add(8n, y)) == 8n+Nat.add(y, c) : Nat}:
  Arr.C4.Nat.add_comm(c, Nat.add(8n, y))

# a number under 8, halved three times, is 0 (G.i: i more on the left)
def H0.k8(+r: Nat, +h: {Nat.is_lt(r, 0n) == True{} : Bool}) -> {C2.halfk(3n, 8n+r) == 0n : Nat}:
  Nt.lt0.no({C2.halfk(3n, 8n+r) == 0n : Nat}, r, h)

def H0.k7(p: Nat, +h: {Nat.is_lt(p, 1n) == True{} : Bool}) -> {C2.halfk(3n, 7n+p) == 0n : Nat}:
  match p:
    case 0n:
      {==}
    case 1n+(+r):
      H0.k8(r, h)

def H0.k6(p: Nat, +h: {Nat.is_lt(p, 2n) == True{} : Bool}) -> {C2.halfk(3n, 6n+p) == 0n : Nat}:
  match p:
    case 0n:
      {==}
    case 1n+(+r):
      H0.k7(r, h)

def H0.k5(p: Nat, +h: {Nat.is_lt(p, 3n) == True{} : Bool}) -> {C2.halfk(3n, 5n+p) == 0n : Nat}:
  match p:
    case 0n:
      {==}
    case 1n+(+r):
      H0.k6(r, h)

def H0.k4(p: Nat, +h: {Nat.is_lt(p, 4n) == True{} : Bool}) -> {C2.halfk(3n, 4n+p) == 0n : Nat}:
  match p:
    case 0n:
      {==}
    case 1n+(+r):
      H0.k5(r, h)

def H0.k3(p: Nat, +h: {Nat.is_lt(p, 5n) == True{} : Bool}) -> {C2.halfk(3n, 3n+p) == 0n : Nat}:
  match p:
    case 0n:
      {==}
    case 1n+(+r):
      H0.k4(r, h)

def H0.k2(p: Nat, +h: {Nat.is_lt(p, 6n) == True{} : Bool}) -> {C2.halfk(3n, 2n+p) == 0n : Nat}:
  match p:
    case 0n:
      {==}
    case 1n+(+r):
      H0.k3(r, h)

def H0.k1(p: Nat, +h: {Nat.is_lt(p, 7n) == True{} : Bool}) -> {C2.halfk(3n, 1n+p) == 0n : Nat}:
  match p:
    case 0n:
      {==}
    case 1n+(+r):
      H0.k2(r, h)

def H0.k0(p: Nat, +h: {Nat.is_lt(p, 8n) == True{} : Bool}) -> {C2.halfk(3n, p) == 0n : Nat}:
  match p:
    case 0n:
      {==}
    case 1n+(+r):
      H0.k1(r, h)

def H0(+p: Nat, +h: {Nat.is_lt(p, 8n) == True{} : Bool}) -> {C2.halfk(3n, p) == 0n : Nat}:
  H0.k0(p, h)

# (pd + 8 K) >> 3 = K for pd < 8
def H8(K: Nat, +pd: Nat, +hpd: {Nat.is_lt(pd, 8n) == True{} : Bool}) -> {C2.halfk(3n, Nat.add(pd, Nat.mul(K, 8n))) == K : Nat}:
  match K:
    case 0n:
      Equal.trans(Nat, C2.halfk(3n, Nat.add(pd, 0n)), C2.halfk(3n, pd), 0n, Equal.cong(Nat, Nat, k => C2.halfk(3n, k), Nat.add(pd, 0n), pd, Arr.C4.Nat.add_zero(pd)), H0(pd, hpd))
    case 1n+(+k):
      Equal.trans(Nat, C2.halfk(3n, Nat.add(pd, Nat.add(8n, Nat.mul(k, 8n)))), C2.halfk(3n, 8n+Nat.add(Nat.mul(k, 8n), pd)), 1n+k,
        Equal.cong(Nat, Nat, x => C2.halfk(3n, x), Nat.add(pd, Nat.add(8n, Nat.mul(k, 8n))), 8n+Nat.add(Nat.mul(k, 8n), pd), A8(pd, Nat.mul(k, 8n))),
        Equal.cong(Nat, Nat, x => 1n+x, C2.halfk(3n, Nat.add(Nat.mul(k, 8n), pd)), k,
          Equal.trans(Nat, C2.halfk(3n, Nat.add(Nat.mul(k, 8n), pd)), C2.halfk(3n, Nat.add(pd, Nat.mul(k, 8n))), k, Equal.cong(Nat, Nat, x => C2.halfk(3n, x), Nat.add(Nat.mul(k, 8n), pd), Nat.add(pd, Nat.mul(k, 8n)), Arr.C4.Nat.add_comm(Nat.mul(k, 8n), pd)), H8(k, pd, hpd))))

def GE8(+y: Nat) -> {Nat.is_lt(8n+y, 8n) == False{} : Bool}:
  match y:
    case 0n:
      {==}
    case 1n+(+r):
      {==}

# C + 8 u = pd + 8 K, pd < 8: u + C / 8 = K
def HU(u: Nat, +C: Nat, +K: Nat, +pd: Nat, +hpd: {Nat.is_lt(pd, 8n) == True{} : Bool}, +h: {Nat.add(C, Nat.mul(u, 8n)) == Nat.add(pd, Nat.mul(K, 8n)) : Nat}) -> {Nat.add(u, C2.halfk(3n, C)) == K : Nat}:
  match u K:
    case 0n _:
      Equal.trans(Nat, C2.halfk(3n, C), C2.halfk(3n, Nat.add(pd, Nat.mul(K, 8n))), K,
        Equal.cong(Nat, Nat, x => C2.halfk(3n, x), C, Nat.add(pd, Nat.mul(K, 8n)), Equal.trans(Nat, C, Nat.add(C, 0n), Nat.add(pd, Nat.mul(K, 8n)), Equal.sym(Nat, Nat.add(C, 0n), C, Arr.C4.Nat.add_zero(C)), h)),
        H8(K, pd, hpd))
    case 1n+(+p) 0n:
      +h1 = Equal.trans(Nat, 8n+Nat.add(Nat.mul(p, 8n), C), Nat.add(C, Nat.add(8n, Nat.mul(p, 8n))), Nat.add(pd, 0n), Equal.sym(Nat, Nat.add(C, Nat.add(8n, Nat.mul(p, 8n))), 8n+Nat.add(Nat.mul(p, 8n), C), A8(C, Nat.mul(p, 8n))), h)
      +e = Equal.trans(Nat, 8n+Nat.add(Nat.mul(p, 8n), C), Nat.add(pd, 0n), pd, h1, Arr.C4.Nat.add_zero(pd))
      Nt.clash.ft({1n+Nat.add(p, C2.halfk(3n, C)) == 0n : Nat}, Equal.trans(Bool, False{}, Nat.is_lt(8n+Nat.add(Nat.mul(p, 8n), C), 8n), True{}, Equal.sym(Bool, Nat.is_lt(8n+Nat.add(Nat.mul(p, 8n), C), 8n), False{}, GE8(Nat.add(Nat.mul(p, 8n), C))), Equal.trans(Bool, Nat.is_lt(8n+Nat.add(Nat.mul(p, 8n), C), 8n), Nat.is_lt(pd, 8n), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, 8n), 8n+Nat.add(Nat.mul(p, 8n), C), pd, e), hpd)))
    case 1n+(+p) 1n+(+k):
      +h1 = Equal.trans(Nat, 8n+Nat.add(Nat.mul(p, 8n), C), Nat.add(C, Nat.add(8n, Nat.mul(p, 8n))), Nat.add(pd, Nat.add(8n, Nat.mul(k, 8n))), Equal.sym(Nat, Nat.add(C, Nat.add(8n, Nat.mul(p, 8n))), 8n+Nat.add(Nat.mul(p, 8n), C), A8(C, Nat.mul(p, 8n))), h)
      +e1 = Equal.trans(Nat, 8n+Nat.add(Nat.mul(p, 8n), C), Nat.add(pd, Nat.add(8n, Nat.mul(k, 8n))), 8n+Nat.add(Nat.mul(k, 8n), pd), h1, A8(pd, Nat.mul(k, 8n)))
      +e2 = CANL(8n, Nat.add(Nat.mul(p, 8n), C), Nat.add(Nat.mul(k, 8n), pd), e1)
      +e3 = Equal.trans(Nat, Nat.add(C, Nat.mul(p, 8n)), Nat.add(Nat.mul(p, 8n), C), Nat.add(pd, Nat.mul(k, 8n)), Arr.C4.Nat.add_comm(C, Nat.mul(p, 8n)),
        Equal.trans(Nat, Nat.add(Nat.mul(p, 8n), C), Nat.add(Nat.mul(k, 8n), pd), Nat.add(pd, Nat.mul(k, 8n)), e2, Arr.C4.Nat.add_comm(Nat.mul(k, 8n), pd)))
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, C2.halfk(3n, C)), k, HU(p, C, k, pd, hpd, e3))

# Exported: the stream's end. The view after the blocks is C + 8 (E - P)
# bits, pd + 8 K (a pad pd < 8, then the K bytes after the stream, which
# ends at B = E - K), and P + 12 <= E (decoder.bend's VB): B + C / 8 = P
def ENDA(+P: Nat, +C: Nat, +E: Nat, +B: Nat, +K: Nat, +pd: Nat, +hpd: {Nat.is_lt(pd, 8n) == True{} : Bool}, +hPE: {Nat.is_lt(Nat.add(12n, P), 1n+E) == True{} : Bool}, +hE: {Nat.add(B, K) == E : Nat}, +h: {Nat.add(C, Nat.mul(Nat.sub(E, P), 8n)) == Nat.add(pd, Nat.mul(K, 8n)) : Nat}) -> {Nat.add(B, C2.halfk(3n, C)) == P : Nat}:
  +u = Nat.sub(E, P)
  +h3 = C2.halfk(3n, C)
  +hu = HU(u, C, K, pd, hpd, h)
  +hP = Arr.BP.le.lt.trans(P, Nat.add(12n, P), 1n+E, Lk.ge.addl(12n, P, P, Pk.lt.irrefl(P)), hPE)
  +eE = Z.add.sub(P, E, Nt.le.flip(P, E, hP))
  +e1 = Equal.trans(Nat, Nat.add(u, P), Nat.add(P, u), Nat.add(B, K), Arr.C4.Nat.add_comm(u, P), Equal.trans(Nat, Nat.add(P, u), E, Nat.add(B, K), eE, Equal.sym(Nat, Nat.add(B, K), E, hE)))
  +e2 = Equal.trans(Nat, Nat.add(B, K), Nat.add(B, Nat.add(u, h3)), Nat.add(u, Nat.add(B, h3)), Equal.cong(Nat, Nat, x => Nat.add(B, x), K, Nat.add(u, h3), Equal.sym(Nat, Nat.add(u, h3), K, hu)),
    Equal.trans(Nat, Nat.add(B, Nat.add(u, h3)), Nat.add(Nat.add(B, u), h3), Nat.add(u, Nat.add(B, h3)), Equal.sym(Nat, Nat.add(Nat.add(B, u), h3), Nat.add(B, Nat.add(u, h3)), Arr.C4.Nat.add_assoc(B, u, h3)),
      Equal.trans(Nat, Nat.add(Nat.add(B, u), h3), Nat.add(Nat.add(u, B), h3), Nat.add(u, Nat.add(B, h3)), Equal.cong(Nat, Nat, x => Nat.add(x, h3), Nat.add(B, u), Nat.add(u, B), Arr.C4.Nat.add_comm(B, u)), Arr.C4.Nat.add_assoc(u, B, h3))))
  Equal.sym(Nat, P, Nat.add(B, h3), CANL(u, P, Nat.add(B, h3), Equal.trans(Nat, Nat.add(u, P), Nat.add(B, K), Nat.add(u, Nat.add(B, h3)), e1, e2)))

# U32s
# ----

def PW(k: Nat) -> {BL.pow2(k) == U32.shln(1, k) : U32}:
  match k:
    case 0n:
      {==}
    case 1n+(+i):
      Equal.cong(U32, U32, w => U32.shl(w), BL.pow2(i), U32.shln(1, i), PW(i))

def PWV(+k: Nat, +hk: {Nat.is_lt(k, 32n) == True{} : Bool}) -> {U32.to_nat(BL.pow2(k)) == Arr.AR.P2(k) : Nat}:
  Equal.trans(Nat, U32.to_nat(BL.pow2(k)), U32.to_nat(Arr.AR.A.pow(k)), Arr.AR.P2(k),
    Equal.cong(U32, Nat, u => U32.to_nat(u), BL.pow2(k), Arr.AR.A.pow(k), Equal.trans(U32, BL.pow2(k), U32.shln(1, k), Arr.AR.A.pow(k), PW(k), Nt.shln1(k))),
    Arr.AR.pow.val(k, hk))

# a U32 comparison as its values'
def ULT(+a: U32, +b: U32) -> {U32.is_lt(a, b) == Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), U32.cmp(a, b), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), Equal.sym(Cmp, Nat.cmp(U32.to_nat(a), U32.to_nat(b)), U32.cmp(a, b), Arr.BP.U.cmp(a, b)))

# Exported: x <= 2^30 passes the walk's 2^30 checks (q = 29 at the laws)
def ULE(+x: U32, +X: Nat, +hx: {U32.to_nat(x) == X : Nat}, +q: Nat, +hq1: {Nat.is_lt(1n+q, 32n) == True{} : Bool}, +hq: {BL.pow2(30n) == BL.pow2(1n+q) : U32}, +hX: {Nat.is_lt(X, 1n+Arr.AR.P2(1n+q)) == True{} : Bool}) -> {U32.is_le(x, 1073741824) == True{} : Bool}:
  +Q = BL.pow2(1n+q)
  +P = Arr.AR.P2(1n+q)
  +e0 = Equal.cong(U32, Bool, c => U32.is_le(x, c), 1073741824, Q, Equal.trans(U32, 1073741824, BL.pow2(30n), Q, {==}, hq))
  Equal.trans(Bool, U32.is_le(x, 1073741824), U32.is_le(x, Q), True{}, e0,
    Equal.trans(Bool, U32.is_le(x, Q), Bool.not(Nat.is_lt(U32.to_nat(Q), U32.to_nat(x))), True{}, Arr.BP.U.le(x, Q),
      Equal.trans(Bool, Bool.not(Nat.is_lt(U32.to_nat(Q), U32.to_nat(x))), Bool.not(Nat.is_lt(P, X)), True{},
        Equal.trans(Bool, Bool.not(Nat.is_lt(U32.to_nat(Q), U32.to_nat(x))), Bool.not(Nat.is_lt(P, U32.to_nat(x))), Bool.not(Nat.is_lt(P, X)),
          Equal.cong(Nat, Bool, y => Bool.not(Nat.is_lt(y, U32.to_nat(x))), U32.to_nat(Q), P, PWV(1n+q, hq1)),
          Equal.cong(Nat, Bool, y => Bool.not(Nat.is_lt(P, y)), U32.to_nat(x), X, hx)),
        Equal.cong(Bool, Bool, b => Bool.not(b), Nat.is_lt(P, X), False{}, Nt.le.flip(X, P, hX)))))


# Exported: the cap 2^32 - 1025 leaves room for X <= 2^(1+q) bytes, given
# 2^(1+q) under it as U32s (hcap: {==} at q = 29, a U32 comparison)
def CAP(+X: Nat, +q: Nat, +hq1: {Nat.is_lt(1n+q, 32n) == True{} : Bool}, +hcap: {U32.is_lt(BL.pow2(1n+q), (4294966271 + 1024 : U32)) == True{} : Bool}, +hX: {Nat.is_lt(X, 1n+Arr.AR.P2(1n+q)) == True{} : Bool}) -> {Nat.is_lt(X, U32.to_nat((4294966271 + 1024 : U32))) == True{} : Bool}:
  +U = U32.to_nat((4294966271 + 1024 : U32))
  +P = Arr.AR.P2(1n+q)
  +e1 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(BL.pow2(1n+q)), U), U32.is_lt(BL.pow2(1n+q), (4294966271 + 1024 : U32)), True{}, Equal.sym(Bool, U32.is_lt(BL.pow2(1n+q), (4294966271 + 1024 : U32)), Nat.is_lt(U32.to_nat(BL.pow2(1n+q)), U), ULT(BL.pow2(1n+q), (4294966271 + 1024 : U32))), hcap)
  +e2 = Equal.trans(Bool, Nat.is_lt(P, U), Nat.is_lt(U32.to_nat(BL.pow2(1n+q)), U), True{}, Equal.cong(Nat, Bool, y => Nat.is_lt(y, U), P, U32.to_nat(BL.pow2(1n+q)), Equal.sym(Nat, U32.to_nat(BL.pow2(1n+q)), P, PWV(1n+q, hq1))), e1)
  Nt.le.lt(X, P, U, hX, e2)

def CAP29(+X: Nat, +hX: {Nat.is_lt(X, 1n+Arr.AR.P2(30n)) == True{} : Bool}) -> {Nat.is_lt(X, U32.to_nat((4294966271 + 1024 : U32))) == True{} : Bool}:
  CAP(X, 29n, {==}, {==}, hX)

def ULE29(+x: U32, +X: Nat, +hx: {U32.to_nat(x) == X : Nat}, +hX: {Nat.is_lt(X, 1n+Arr.AR.P2(30n)) == True{} : Bool}) -> {U32.is_le(x, 1073741824) == True{} : Bool}:
  ULE(x, X, hx, 29n, {==}, {==}, hX)
