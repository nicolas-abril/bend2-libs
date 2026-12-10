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

# Exported: the drive's end byte. At SE the model has no blocks left, so
# the whole input's view from the reader (absolute byte I + rP, I = inb the
# window's start) is T: pd < 8 pad bits and K whole bytes, E = |z| + 16 =
# B + K; then inb + (rpos - rcnt / 8) is B
def ENDW(+z: List<&2, U32>, +I: Nat, +inb: U32, +hi: {U32.to_nat(inb) == I : Nat}, +hz64: {Nat.is_lt(Nat.add(Pk.lenn(z), 64n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +r: Hb.RS, +hr: {Hb.rinv(r) == True{} : Bool}, +T: List<&2, Bool>,
    +hv: {Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), 16n), Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r)) == T : List<&2, Bool>}, +B: Nat, +K: Nat, +pd: Nat, +hpd: {Nat.is_lt(pd, 8n) == True{} : Bool}, +hE: {Nat.add(B, K) == Nat.add(Pk.lenn(z), 16n) : Nat}, +hTl: {S.blen(T) == Nat.add(pd, Nat.mul(K, 8n)) : Nat}, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool})
    -> {U32.to_nat((inb + (Hb.rpos(r) - (Hb.rcnt(r) >> 3n)) : U32)) == B : Nat}:
  +E = Nat.add(Pk.lenn(z), 16n)
  +X = Nat.add(I, Hb.rP(r))
  +hC33 = Hb.ri.c33(r, hr)
  +hPE = Dc.VB(Lk.rev_onto(z, []), E, X, Hb.rC(r), Hb.rbuf(r), [], T, hv, hT, hC33)
  +a2 = Nt.le.trans(X, Nat.add(12n, X), E, Nt.le.addl(12n, X), hPE)
  +a4 = Nt.le.trans(X, E, Nat.add(Pk.lenn(z), 64n), a2, Nt.add.le.r(Pk.lenn(z), 16n, 64n, {==}))
  +hX = Nt.lelt(X, Nat.add(Pk.lenn(z), 64n), Arr.C4.Nat.up(32n, 1n), a4, hz64)
  +hPu = Wf.UADD(inb, Hb.rpos(r), I, Hb.rP(r), hi, Hb.ri.P(r, hr), hX)
  +q = U32.shrn(Hb.rcnt(r), 3n)
  Equal.trans(Nat, U32.to_nat((inb + (Hb.rpos(r) - q : U32) : U32)), U32.to_nat(((inb + Hb.rpos(r) : U32) - q : U32)), B,
    Equal.cong(U32, Nat, u => U32.to_nat(u), (inb + (Hb.rpos(r) - q : U32) : U32), ((inb + Hb.rpos(r) : U32) - q : U32), Wa.UASC(inb, Hb.rpos(r), q)),
    DEND.go(Lk.rev_onto(z, []), E, T, (inb + Hb.rpos(r) : U32), Hb.rbuf(r), Hb.rcnt(r), X, Hb.rC(r), hPu, Hb.ri.C(r, hr), hC33, hv, B, K, pd, hpd, hE, hTl, hT))
