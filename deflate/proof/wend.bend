# Step 5 of PROOF-PLAN.md's "Streaming", where the drive ends: at the
# stream's end (SE) the whole input's view from the reader is T, pd < 8
# pad bits and K whole bytes, so inb + (bp - bc / 8) is the stream's end
# byte B = |z| + 16 - K (ENDW), through wasc's UASC when the buffered
# bytes were slid out of the input window. The Nat section (CANL .. ENDA)
# and DEND.go are copies of gzip-frame/proof/gzw2.bend's and gzw3.bend's
# (deflate's proofs do not import gzip-frame's).
import Base
import ./spec.bend as S
import ./reader.bend as Rd
import ./decoder.bend as Dc
import ./hblock.bend as Hb
import ./cs2.bend as C2
import ./dsz.bend as Z
import ./wasc.bend as Wa
import ./wfill.bend as Wf
import ./wu64.bend as Wu
import ../wdrive.bend as Wd
import ../../u64/u64.bend as U64
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt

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

def DEND.go(+rs: List<&2, U32>, +E: Nat, +T: List<&2, Bool>, +pos: U32, +buf: U32, +cnt: U32, +P: Nat, +C: Nat, +hP: {U32.to_nat(pos) == P : Nat}, +hC: {U32.to_nat(cnt) == C : Nat}, +hC33: {Nat.is_lt(C, 33n) == True{} : Bool}, +hv: {Rd.VW(rs, E, P, C, buf) == T : List<&2, Bool>}, +B: Nat, +K: Nat, +pd: Nat, +hpd: {Nat.is_lt(pd, 8n) == True{} : Bool}, +hE: {Nat.add(B, K) == E : Nat}, +hTl: {S.blen(T) == Nat.add(pd, Nat.mul(K, 8n)) : Nat}, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool}) -> {U32.to_nat((pos - (cnt >> 3n) : U32)) == B : Nat}:
  +h3 = C2.halfk(3n, C)
  +hPE = Dc.VB(rs, E, P, C, buf, [], T, hv, hT, hC33)
  +hlen = Equal.trans(Nat, Nat.add(C, Nat.mul(Nat.sub(E, P), 8n)), S.blen(Rd.VW(rs, E, P, C, buf)), Nat.add(pd, Nat.mul(K, 8n)), Equal.sym(Nat, S.blen(Rd.VW(rs, E, P, C, buf)), Nat.add(C, Nat.mul(Nat.sub(E, P), 8n)), Dc.vw.len(rs, E, P, C, buf)),
    Equal.trans(Nat, S.blen(Rd.VW(rs, E, P, C, buf)), S.blen(T), Nat.add(pd, Nat.mul(K, 8n)), Equal.cong(List<&2, Bool>, Nat, l => S.blen(l), Rd.VW(rs, E, P, C, buf), T, hv), hTl))
  +eB = ENDA(P, C, E, B, K, pd, hpd, hPE, hE, hlen)
  +e8 = Equal.trans(Nat, U32.to_nat(U32.shrn(cnt, 3n)), C2.halfk(3n, U32.to_nat(cnt)), h3, C2.shrn.nat(cnt, 3n), Equal.cong(Nat, Nat, x => C2.halfk(3n, x), U32.to_nat(cnt), C, hC))
  +hge = Equal.trans(Bool, Nat.is_lt(U32.to_nat(pos), U32.to_nat(U32.shrn(cnt, 3n))), Nat.is_lt(Nat.add(B, h3), h3), False{},
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(pos), U32.to_nat(U32.shrn(cnt, 3n))), Nat.is_lt(P, h3), Nat.is_lt(Nat.add(B, h3), h3),
      Equal.trans(Bool, Nat.is_lt(U32.to_nat(pos), U32.to_nat(U32.shrn(cnt, 3n))), Nat.is_lt(P, U32.to_nat(U32.shrn(cnt, 3n))), Nat.is_lt(P, h3), Equal.cong(Nat, Bool, x => Nat.is_lt(x, U32.to_nat(U32.shrn(cnt, 3n))), U32.to_nat(pos), P, hP), Equal.cong(Nat, Bool, x => Nat.is_lt(P, x), U32.to_nat(U32.shrn(cnt, 3n)), h3, e8)),
      Equal.cong(Nat, Bool, x => Nat.is_lt(x, h3), P, Nat.add(B, h3), Equal.sym(Nat, Nat.add(B, h3), P, eB))),
    Lk.ge.addl(B, h3, h3, Pk.lt.irrefl(h3)))
  Equal.trans(Nat, U32.to_nat((pos - (cnt >> 3n) : U32)), Nat.sub(U32.to_nat(pos), U32.to_nat(U32.shrn(cnt, 3n))), B, Arr.BP.U.sub(pos, U32.shrn(cnt, 3n), hge),
    Equal.trans(Nat, Nat.sub(U32.to_nat(pos), U32.to_nat(U32.shrn(cnt, 3n))), Nat.sub(Nat.add(B, h3), h3), B,
      Equal.trans(Nat, Nat.sub(U32.to_nat(pos), U32.to_nat(U32.shrn(cnt, 3n))), Nat.sub(P, h3), Nat.sub(Nat.add(B, h3), h3),
        Equal.trans(Nat, Nat.sub(U32.to_nat(pos), U32.to_nat(U32.shrn(cnt, 3n))), Nat.sub(P, U32.to_nat(U32.shrn(cnt, 3n))), Nat.sub(P, h3), Equal.cong(Nat, Nat, x => Nat.sub(x, U32.to_nat(U32.shrn(cnt, 3n))), U32.to_nat(pos), P, hP), Equal.cong(Nat, Nat, x => Nat.sub(P, x), U32.to_nat(U32.shrn(cnt, 3n)), h3, e8)),
        Equal.cong(Nat, Nat, x => Nat.sub(x, h3), P, Nat.add(B, h3), Equal.sym(Nat, Nat.add(B, h3), P, eB))),
      SUBADD(h3, B)))

# The end byte's two cases over Nat, from B + q = I + p (p the reader's
# byte in the window, q = rcnt / 8 the bytes still in its buffer)
def SWAP(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(a, Nat.add(b, c)) == Nat.add(b, Nat.add(a, c)) : Nat}:
  Equal.trans(Nat, Nat.add(a, Nat.add(b, c)), Nat.add(Nat.add(a, b), c), Nat.add(b, Nat.add(a, c)), Equal.sym(Nat, Nat.add(Nat.add(a, b), c), Nat.add(a, Nat.add(b, c)), Arr.C4.Nat.add_assoc(a, b, c)),
    Equal.trans(Nat, Nat.add(Nat.add(a, b), c), Nat.add(Nat.add(b, a), c), Nat.add(b, Nat.add(a, c)), Equal.cong(Nat, Nat, x => Nat.add(x, c), Nat.add(a, b), Nat.add(b, a), Arr.C4.Nat.add_comm(a, b)), Arr.C4.Nat.add_assoc(b, a, c)))

# q <= p: the end is I + (p - q)
def ENA(+I: Nat, +p: Nat, +q: Nat, +B: Nat, +e: {Nat.add(B, q) == Nat.add(I, p) : Nat}, +h: {Nat.is_lt(p, q) == False{} : Bool}) -> {Nat.add(I, Nat.sub(p, q)) == B : Nat}:
  +d = Nat.sub(p, q)
  +eq = Z.add.sub(q, p, h)
  +e1 = Equal.trans(Nat, Nat.add(q, B), Nat.add(B, q), Nat.add(q, Nat.add(I, d)), Arr.C4.Nat.add_comm(q, B),
    Equal.trans(Nat, Nat.add(B, q), Nat.add(I, p), Nat.add(q, Nat.add(I, d)), e,
      Equal.trans(Nat, Nat.add(I, p), Nat.add(I, Nat.add(q, d)), Nat.add(q, Nat.add(I, d)), Equal.cong(Nat, Nat, x => Nat.add(I, x), p, Nat.add(q, d), Equal.sym(Nat, Nat.add(q, d), p, eq)), SWAP(I, q, d))))
  Equal.sym(Nat, B, Nat.add(I, d), CANL(q, B, Nat.add(I, d), e1))

# p < q: B + (q - p) = I
def ENS(+I: Nat, +p: Nat, +q: Nat, +B: Nat, +e: {Nat.add(B, q) == Nat.add(I, p) : Nat}, +h: {Nat.is_lt(p, q) == True{} : Bool}) -> {Nat.add(B, Nat.sub(q, p)) == I : Nat}:
  +d = Nat.sub(q, p)
  +eq = Z.add.sub(p, q, Nt.le.flip(p, q, Nt.lt.succ(p, q, h)))
  +e1 = Equal.trans(Nat, Nat.add(p, Nat.add(B, d)), Nat.add(B, Nat.add(p, d)), Nat.add(p, I), Equal.sym(Nat, Nat.add(B, Nat.add(p, d)), Nat.add(p, Nat.add(B, d)), SWAP(B, p, d)),
    Equal.trans(Nat, Nat.add(B, Nat.add(p, d)), Nat.add(B, q), Nat.add(p, I), Equal.cong(Nat, Nat, x => Nat.add(B, x), Nat.add(p, d), q, eq),
      Equal.trans(Nat, Nat.add(B, q), Nat.add(I, p), Nat.add(p, I), e, Arr.C4.Nat.add_comm(I, p))))
  CANL(p, Nat.add(B, d), I, e1)

# the end byte by the reader's case
def ENDC(+inb: U64.U64, +I: Nat, +hi: {U64.to_nat(inb) == I : Nat}, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +a: U32, +b: U32, +p: Nat, +q: Nat, +ha: {U32.to_nat(a) == p : Nat}, +hb: {U32.to_nat(b) == q : Nat},
    +B: Nat, +eB: {Nat.add(B, q) == Nat.add(I, p) : Nat}, +hBW: {Nat.is_lt(B, W) == True{} : Bool}, c: Bool, +hc: {Nat.is_lt(p, q) == c : Bool}) -> {U64.to_nat(Wd.end_at(c, inb, a, b)) == B : Nat}:
  match c:
    case True{}:
      +eS = ENS(I, p, q, B, eB, hc)
      +hv = Wf.USUB(b, a, q, p, hb, ha, Nt.le.flip(p, q, Nt.lt.succ(p, q, hc)))
      +hge = Wf.RWL(I, Nat.add(B, Nat.sub(q, p)), Nat.sub(q, p), False{}, Equal.sym(Nat, Nat.add(B, Nat.sub(q, p)), I, eS), Lk.ge.addl(B, Nat.sub(q, p), Nat.sub(q, p), Pk.lt.irrefl(Nat.sub(q, p))))
      Equal.trans(Nat, U64.to_nat(U64.sub_u32(inb, (b - a : U32))), Nat.sub(I, U32.to_nat((b - a : U32))), B, Wu.SUB32(inb, (b - a : U32), I, hi, Wf.RWR(I, U32.to_nat((b - a : U32)), Nat.sub(q, p), False{}, hv, hge)),
        Equal.trans(Nat, Nat.sub(I, U32.to_nat((b - a : U32))), Nat.sub(I, Nat.sub(q, p)), B, Equal.cong(Nat, Nat, x => Nat.sub(I, x), U32.to_nat((b - a : U32)), Nat.sub(q, p), hv),
          Equal.trans(Nat, Nat.sub(I, Nat.sub(q, p)), Nat.sub(Nat.add(B, Nat.sub(q, p)), Nat.sub(q, p)), B, Equal.cong(Nat, Nat, x => Nat.sub(x, Nat.sub(q, p)), I, Nat.add(B, Nat.sub(q, p)), Equal.sym(Nat, Nat.add(B, Nat.sub(q, p)), I, eS)), SUBADD(Nat.sub(q, p), B))))
    case False{}:
      +eA = ENA(I, p, q, B, eB, hc)
      +hv = Wf.USUB(a, b, p, q, ha, hb, hc)
      +eX = Equal.trans(Nat, Nat.add(I, U32.to_nat((a - b : U32))), Nat.add(I, Nat.sub(p, q)), B, Equal.cong(Nat, Nat, x => Nat.add(I, x), U32.to_nat((a - b : U32)), Nat.sub(p, q), hv), eA)
      Equal.trans(Nat, U64.to_nat(U64.add_u32(inb, (a - b : U32))), Nat.add(I, U32.to_nat((a - b : U32))), B, Wu.ADD32(inb, (a - b : U32), I, hi, W, hW, Wf.RWL(Nat.add(I, U32.to_nat((a - b : U32))), B, W, True{}, eX, hBW)), eX)

# Exported: the drive's end byte. At SE the model has no blocks left, so
# the whole input's view from the reader (absolute byte I + rP, I = inb the
# window's start) is T: pd < 8 pad bits and K whole bytes, E = |z| + 16 =
# B + K; so B + rcnt / 8 = I + rpos and end_at (inb - (q - rpos) or inb +
# (rpos - q), q = rcnt / 8: the buffer can hold bytes slid out of the
# window) is B, for B below W = 2^64
def ENDW(+z: List<&2, U32>, +I: Nat, +inb: U64.U64, +hi: {U64.to_nat(inb) == I : Nat}, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +r: Hb.RS, +hr: {Hb.rinv(r) == True{} : Bool}, +T: List<&2, Bool>,
    +hv: {Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), 16n), Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r)) == T : List<&2, Bool>}, +B: Nat, +K: Nat, +pd: Nat, +hpd: {Nat.is_lt(pd, 8n) == True{} : Bool}, +hE: {Nat.add(B, K) == Nat.add(Pk.lenn(z), 16n) : Nat}, +hTl: {S.blen(T) == Nat.add(pd, Nat.mul(K, 8n)) : Nat}, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool},
    +hBW: {Nat.is_lt(B, W) == True{} : Bool})
    -> {U64.to_nat(Wd.end_at(U32.is_lt(Hb.rpos(r), (Hb.rcnt(r) >> 3n : U32)), inb, Hb.rpos(r), (Hb.rcnt(r) >> 3n : U32))) == B : Nat}:
  +E = Nat.add(Pk.lenn(z), 16n)
  +rs = Lk.rev_onto(z, [])
  +X = Nat.add(I, Hb.rP(r))
  +C = Hb.rC(r)
  +q = C2.halfk(3n, C)
  +qu = U32.shrn(Hb.rcnt(r), 3n)
  +hC33 = Hb.ri.c33(r, hr)
  +hPE = Dc.VB(rs, E, X, C, Hb.rbuf(r), [], T, hv, hT, hC33)
  +hlen = Equal.trans(Nat, Nat.add(C, Nat.mul(Nat.sub(E, X), 8n)), S.blen(Rd.VW(rs, E, X, C, Hb.rbuf(r))), Nat.add(pd, Nat.mul(K, 8n)), Equal.sym(Nat, S.blen(Rd.VW(rs, E, X, C, Hb.rbuf(r))), Nat.add(C, Nat.mul(Nat.sub(E, X), 8n)), Dc.vw.len(rs, E, X, C, Hb.rbuf(r))),
    Equal.trans(Nat, S.blen(Rd.VW(rs, E, X, C, Hb.rbuf(r))), S.blen(T), Nat.add(pd, Nat.mul(K, 8n)), Equal.cong(List<&2, Bool>, Nat, l => S.blen(l), Rd.VW(rs, E, X, C, Hb.rbuf(r)), T, hv), hTl))
  +eB = ENDA(X, C, E, B, K, pd, hpd, hPE, hE, hlen)
  +e8 = Equal.trans(Nat, U32.to_nat(qu), C2.halfk(3n, U32.to_nat(Hb.rcnt(r))), q, C2.shrn.nat(Hb.rcnt(r), 3n), Equal.cong(Nat, Nat, x => C2.halfk(3n, x), U32.to_nat(Hb.rcnt(r)), C, Hb.ri.C(r, hr)))
  +hP = Hb.ri.P(r, hr)
  +hc = Equal.trans(Bool, Nat.is_lt(Hb.rP(r), q), Nat.is_lt(U32.to_nat(Hb.rpos(r)), U32.to_nat(qu)), U32.is_lt(Hb.rpos(r), qu),
    Equal.trans(Bool, Nat.is_lt(Hb.rP(r), q), Nat.is_lt(U32.to_nat(Hb.rpos(r)), q), Nat.is_lt(U32.to_nat(Hb.rpos(r)), U32.to_nat(qu)), Equal.cong(Nat, Bool, x => Nat.is_lt(x, q), Hb.rP(r), U32.to_nat(Hb.rpos(r)), Equal.sym(Nat, U32.to_nat(Hb.rpos(r)), Hb.rP(r), hP)),
      Equal.cong(Nat, Bool, x => Nat.is_lt(U32.to_nat(Hb.rpos(r)), x), q, U32.to_nat(qu), Equal.sym(Nat, U32.to_nat(qu), q, e8))),
    Equal.sym(Bool, U32.is_lt(Hb.rpos(r), qu), Nat.is_lt(U32.to_nat(Hb.rpos(r)), U32.to_nat(qu)), Arr.AR.u32.lt(Hb.rpos(r), qu)))
  ENDC(inb, I, hi, W, hW, Hb.rpos(r), qu, Hb.rP(r), q, hP, e8, B, eB, hBW, U32.is_lt(Hb.rpos(r), qu), hc)

# The stream ends within z
# ------------------------
# (wdrive's dw_end says done only when the end byte is at most |z|: the
# reader reads zeros past z, so a stream cut short could end in them)

# pd + 8 K >= 8 j, pd < 8: K >= j
def KG(K: Nat, j: Nat, +pd: Nat, +hpd: {Nat.is_lt(pd, 8n) == True{} : Bool}, +h: {Nat.is_lt(Nat.add(pd, Nat.mul(K, 8n)), Nat.mul(j, 8n)) == False{} : Bool}) -> {Nat.is_lt(K, j) == False{} : Bool}:
  match K j:
    case _ 0n:
      Nt.lt0(K)
    case 0n 1n+(+q):
      +h8 = Nt.LTLE(pd, 8n, Nat.add(8n, Nat.mul(q, 8n)), hpd, Nt.le.addr(8n, Nat.mul(q, 8n)))
      +h0 = Equal.trans(Bool, False{}, Nat.is_lt(Nat.add(pd, 0n), Nat.add(8n, Nat.mul(q, 8n))), True{}, Equal.sym(Bool, Nat.is_lt(Nat.add(pd, 0n), Nat.add(8n, Nat.mul(q, 8n))), False{}, h),
        Equal.trans(Bool, Nat.is_lt(Nat.add(pd, 0n), Nat.add(8n, Nat.mul(q, 8n))), Nat.is_lt(pd, Nat.add(8n, Nat.mul(q, 8n))), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, Nat.add(8n, Nat.mul(q, 8n))), Nat.add(pd, 0n), pd, Arr.C4.Nat.add_zero(pd)), h8))
      Nt.clash.ft({Nat.is_lt(0n, 1n+q) == False{} : Bool}, h0)
    case 1n+(+k) 1n+(+q):
      +h1 = Equal.trans(Bool, Nat.is_lt(Nat.add(pd, Nat.mul(k, 8n)), Nat.mul(q, 8n)), Nat.is_lt(8n+Nat.add(Nat.mul(k, 8n), pd), Nat.add(8n, Nat.mul(q, 8n))), False{},
        Equal.cong(Nat, Bool, x => Nat.is_lt(8n+x, Nat.add(8n, Nat.mul(q, 8n))), Nat.add(pd, Nat.mul(k, 8n)), Nat.add(Nat.mul(k, 8n), pd), Arr.C4.Nat.add_comm(pd, Nat.mul(k, 8n))),
        Equal.trans(Bool, Nat.is_lt(8n+Nat.add(Nat.mul(k, 8n), pd), Nat.add(8n, Nat.mul(q, 8n))), Nat.is_lt(Nat.add(pd, Nat.add(8n, Nat.mul(k, 8n))), Nat.add(8n, Nat.mul(q, 8n))), False{},
          Equal.cong(Nat, Bool, x => Nat.is_lt(x, Nat.add(8n, Nat.mul(q, 8n))), 8n+Nat.add(Nat.mul(k, 8n), pd), Nat.add(pd, Nat.add(8n, Nat.mul(k, 8n))), Equal.sym(Nat, Nat.add(pd, Nat.add(8n, Nat.mul(k, 8n))), 8n+Nat.add(Nat.mul(k, 8n), pd), A8(pd, Nat.mul(k, 8n)))), h))
      KG(k, q, pd, hpd, h1)

# B + K = Z + j, K >= j: B <= Z
def KB(+B: Nat, +Z: Nat, K: Nat, j: Nat, +hE: {Nat.add(B, K) == Nat.add(Z, j) : Nat}, +hK: {Nat.is_lt(K, j) == False{} : Bool}) -> {Nat.is_lt(B, 1n+Z) == True{} : Bool}:
  match K j:
    case _ 0n:
      Nt.le.rwb(B, Nat.add(B, K), Z, Equal.trans(Nat, Nat.add(B, K), Nat.add(Z, 0n), Z, hE, Arr.C4.Nat.add_zero(Z)), Nt.le.addr(B, K))
    case 0n 1n+(+q):
      Nt.clash.ft({Nat.is_lt(B, 1n+Z) == True{} : Bool}, Equal.sym(Bool, Nat.is_lt(0n, 1n+q), False{}, hK))
    case 1n+(+k) 1n+(+q):
      +e1 = Equal.trans(Nat, 1n+Nat.add(k, B), Nat.add(B, 1n+k), 1n+Nat.add(q, Z), Equal.sym(Nat, Nat.add(B, 1n+k), Nat.add(1n+k, B), Arr.C4.Nat.add_comm(B, 1n+k)),
        Equal.trans(Nat, Nat.add(B, 1n+k), Nat.add(Z, 1n+q), 1n+Nat.add(q, Z), hE, Arr.C4.Nat.add_comm(Z, 1n+q)))
      +e2 = Equal.cong(Nat, Nat, x => Nt.prd(x), 1n+Nat.add(k, B), 1n+Nat.add(q, Z), e1)
      +e3 = Equal.trans(Nat, Nat.add(B, k), Nat.add(k, B), Nat.add(Z, q), Arr.C4.Nat.add_comm(B, k), Equal.trans(Nat, Nat.add(k, B), Nat.add(q, Z), Nat.add(Z, q), e2, Arr.C4.Nat.add_comm(q, Z)))
      KB(B, Z, k, q, e3, hK)

def LEG(a: Nat, b: Nat, +h: {Nat.is_lt(a, 1n+b) == True{} : Bool}) -> {Nat.is_le(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+(+q):
      {==}
    case 1n+(+p) 0n:
      Nt.lt0.no({Nat.is_le(1n+p, 0n) == True{} : Bool}, p, h)
    case 1n+(+p) 1n+(+q):
      LEG(p, q, h)

# Exported: at the stream's end, B + K = Z + 16 with pd + 8 K >= 128 bits
# of view (pd < 8): K >= 16, so the stream ends at B <= Z
def ENDZ(+B: Nat, +K: Nat, +Z: Nat, +pd: Nat, +hpd: {Nat.is_lt(pd, 8n) == True{} : Bool}, +T: List<&2, Bool>, +hE: {Nat.add(B, K) == Nat.add(Z, 16n) : Nat}, +hTl: {S.blen(T) == Nat.add(pd, Nat.mul(K, 8n)) : Nat}, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool}) -> {Nat.is_le(B, Z) == True{} : Bool}:
  +h = Equal.trans(Bool, Nat.is_lt(Nat.add(pd, Nat.mul(K, 8n)), Nat.mul(16n, 8n)), Nat.is_lt(S.blen(T), 128n), False{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, 128n), Nat.add(pd, Nat.mul(K, 8n)), S.blen(T), Equal.sym(Nat, S.blen(T), Nat.add(pd, Nat.mul(K, 8n)), hTl)), hT)
  LEG(B, Z, KB(B, Z, K, 16n, hE, KG(K, 16n, pd, hpd, h)))
