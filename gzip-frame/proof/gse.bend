# The end of a member's deflate data over the input window (law
# source_complete; gralha-deflate's PROOF-PLAN.md, "Streaming"). The whole
# input's view from the reader (absolute byte I + rP, I the window's start)
# is checked against the member's model (wstep's INV, xb = 8: E = |z| + 8).
# ENDW8: at the stream's end the view is T, pd < 8 pad bits then K whole
# bytes (the trailer, the rest of z, 8 zero bytes), so the stream ends at
# B = E - K; when the window starts at or before B (I <= B: the reader's
# compact_in keeps the bit buffer's bytes in the window), the reader's
# window byte rpos - rcnt / 8 (mem_end's trailer byte) is B - I, with no
# wrap. UAB: mid-stream (the view the model's bits M then T), the reader's
# first unused byte is at most B: X <= B + C / 8 (X = I + rP), so a slide
# to it keeps I <= B. Window-relative: no bound on |z|.
import Base
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/reader.bend as Rd
import ../../deflate/proof/decoder.bend as Dc
import ../../deflate/proof/hblock.bend as Hb
import ../../deflate/proof/cs2.bend as C2
import ../../deflate/proof/rbits.bend as Rb
import ../../deflate/proof/wend.bend as Wn
import ../../deflate/proof/wfill.bend as Wf
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/divmod.bend as DM

# Nats
# ----

# (Z + 8 K) / 8 >= K
def HK(K: Nat, +Z: Nat) -> {Nat.is_lt(C2.halfk(3n, Nat.add(Z, Nat.mul(K, 8n))), K) == False{} : Bool}:
  match K:
    case 0n:
      Nt.lt0(C2.halfk(3n, Nat.add(Z, 0n)))
    case 1n+(+k):
      +e = Equal.trans(Nat, C2.halfk(3n, Nat.add(Z, Nat.add(8n, Nat.mul(k, 8n)))), 1n+C2.halfk(3n, Nat.add(Nat.mul(k, 8n), Z)), 1n+C2.halfk(3n, Nat.add(Z, Nat.mul(k, 8n))),
        Equal.cong(Nat, Nat, x => C2.halfk(3n, x), Nat.add(Z, Nat.add(8n, Nat.mul(k, 8n))), 8n+Nat.add(Nat.mul(k, 8n), Z), Wn.A8(Z, Nat.mul(k, 8n))),
        Equal.cong(Nat, Nat, x => 1n+C2.halfk(3n, x), Nat.add(Nat.mul(k, 8n), Z), Nat.add(Z, Nat.mul(k, 8n)), Arr.C4.Nat.add_comm(Nat.mul(k, 8n), Z)))
      Equal.trans(Bool, Nat.is_lt(C2.halfk(3n, Nat.add(Z, Nat.add(8n, Nat.mul(k, 8n)))), 1n+k), Nat.is_lt(1n+C2.halfk(3n, Nat.add(Z, Nat.mul(k, 8n))), 1n+k), False{},
        Equal.cong(Nat, Bool, x => Nat.is_lt(x, 1n+k), C2.halfk(3n, Nat.add(Z, Nat.add(8n, Nat.mul(k, 8n)))), 1n+C2.halfk(3n, Nat.add(Z, Nat.mul(k, 8n))), e),
        HK(k, Z))

# C + 8 u = Z + 8 K: K <= u + C / 8
def KLE(u: Nat, +C: Nat, K: Nat, +Z: Nat, +h: {Nat.add(C, Nat.mul(u, 8n)) == Nat.add(Z, Nat.mul(K, 8n)) : Nat}) -> {Nat.is_lt(Nat.add(u, C2.halfk(3n, C)), K) == False{} : Bool}:
  match u K:
    case 0n 0n:
      Nt.lt0(C2.halfk(3n, C))
    case 1n+(+p) 0n:
      Nt.lt0(1n+Nat.add(p, C2.halfk(3n, C)))
    case 0n 1n+(+k):
      +eC = Equal.trans(Nat, C, Nat.add(C, 0n), Nat.add(Z, Nat.mul(1n+k, 8n)), Equal.sym(Nat, Nat.add(C, 0n), C, Arr.C4.Nat.add_zero(C)), h)
      Equal.trans(Bool, Nat.is_lt(C2.halfk(3n, C), 1n+k), Nat.is_lt(C2.halfk(3n, Nat.add(Z, Nat.mul(1n+k, 8n))), 1n+k), False{},
        Equal.cong(Nat, Bool, x => Nat.is_lt(C2.halfk(3n, x), 1n+k), C, Nat.add(Z, Nat.mul(1n+k, 8n)), eC),
        HK(1n+k, Z))
    case 1n+(+p) 1n+(+k):
      +h1 = Equal.trans(Nat, 8n+Nat.add(Nat.mul(p, 8n), C), Nat.add(C, Nat.add(8n, Nat.mul(p, 8n))), Nat.add(Z, Nat.add(8n, Nat.mul(k, 8n))), Equal.sym(Nat, Nat.add(C, Nat.add(8n, Nat.mul(p, 8n))), 8n+Nat.add(Nat.mul(p, 8n), C), Wn.A8(C, Nat.mul(p, 8n))), h)
      +e1 = Equal.trans(Nat, 8n+Nat.add(Nat.mul(p, 8n), C), Nat.add(Z, Nat.add(8n, Nat.mul(k, 8n))), 8n+Nat.add(Nat.mul(k, 8n), Z), h1, Wn.A8(Z, Nat.mul(k, 8n)))
      +e2 = Wn.CANL(8n, Nat.add(Nat.mul(p, 8n), C), Nat.add(Nat.mul(k, 8n), Z), e1)
      +e3 = Equal.trans(Nat, Nat.add(C, Nat.mul(p, 8n)), Nat.add(Nat.mul(p, 8n), C), Nat.add(Z, Nat.mul(k, 8n)), Arr.C4.Nat.add_comm(C, Nat.mul(p, 8n)),
        Equal.trans(Nat, Nat.add(Nat.mul(p, 8n), C), Nat.add(Nat.mul(k, 8n), Z), Nat.add(Z, Nat.mul(k, 8n)), e2, Arr.C4.Nat.add_comm(Nat.mul(k, 8n), Z)))
      KLE(p, C, k, Z, e3)

# u + a < u + b is false: a < b is false
def CNL(u: Nat, +a: Nat, +b: Nat, +h: {Nat.is_lt(Nat.add(u, a), Nat.add(u, b)) == False{} : Bool}) -> {Nat.is_lt(a, b) == False{} : Bool}:
  match u:
    case 0n:
      h
    case 1n+(+p):
      CNL(p, a, b, h)

# B + h == I + p, I <= B: (B - I) + h == p
def BI(+I: Nat, +B: Nat, +p: Nat, +h: Nat, +e: {Nat.add(B, h) == Nat.add(I, p) : Nat}, +hIB: {Nat.is_lt(B, I) == False{} : Bool}) -> {Nat.add(Nat.sub(B, I), h) == p : Nat}:
  +eB = DM.add_sub(I, B, hIB)
  +e1 = Equal.trans(Nat, Nat.add(I, Nat.add(Nat.sub(B, I), h)), Nat.add(Nat.add(I, Nat.sub(B, I)), h), Nat.add(I, p),
    Equal.sym(Nat, Nat.add(Nat.add(I, Nat.sub(B, I)), h), Nat.add(I, Nat.add(Nat.sub(B, I), h)), Arr.C4.Nat.add_assoc(I, Nat.sub(B, I), h)),
    Equal.trans(Nat, Nat.add(Nat.add(I, Nat.sub(B, I)), h), Nat.add(B, h), Nat.add(I, p), Equal.cong(Nat, Nat, x => Nat.add(x, h), Nat.add(I, Nat.sub(B, I)), B, eB), e))
  Wn.CANL(I, Nat.add(Nat.sub(B, I), h), p, e1)

# The view's length
# -----------------

# the view M ++ T, T pd + 8 K bits: C + 8 (E - X) == (|M| + pd) + 8 K
def VLEN(+rs: List<&2, U32>, +E: Nat, +X: Nat, +C: Nat, +buf: U32, +M: List<&2, Bool>, +T: List<&2, Bool>, +hv: {Rd.VW(rs, E, X, C, buf) == S.app(M, T) : List<&2, Bool>}, +K: Nat, +pd: Nat, +hTl: {S.blen(T) == Nat.add(pd, Nat.mul(K, 8n)) : Nat})
    -> {Nat.add(C, Nat.mul(Nat.sub(E, X), 8n)) == Nat.add(Nat.add(S.blen(M), pd), Nat.mul(K, 8n)) : Nat}:
  Equal.trans(Nat, Nat.add(C, Nat.mul(Nat.sub(E, X), 8n)), S.blen(Rd.VW(rs, E, X, C, buf)), Nat.add(Nat.add(S.blen(M), pd), Nat.mul(K, 8n)), Equal.sym(Nat, S.blen(Rd.VW(rs, E, X, C, buf)), Nat.add(C, Nat.mul(Nat.sub(E, X), 8n)), Dc.vw.len(rs, E, X, C, buf)),
    Equal.trans(Nat, S.blen(Rd.VW(rs, E, X, C, buf)), S.blen(S.app(M, T)), Nat.add(Nat.add(S.blen(M), pd), Nat.mul(K, 8n)), Equal.cong(List<&2, Bool>, Nat, l => S.blen(l), Rd.VW(rs, E, X, C, buf), S.app(M, T), hv),
      Equal.trans(Nat, S.blen(S.app(M, T)), Nat.add(S.blen(M), S.blen(T)), Nat.add(Nat.add(S.blen(M), pd), Nat.mul(K, 8n)), Rb.app.len(M, T),
        Equal.trans(Nat, Nat.add(S.blen(M), S.blen(T)), Nat.add(S.blen(M), Nat.add(pd, Nat.mul(K, 8n))), Nat.add(Nat.add(S.blen(M), pd), Nat.mul(K, 8n)), Equal.cong(Nat, Nat, x => Nat.add(S.blen(M), x), S.blen(T), Nat.add(pd, Nat.mul(K, 8n)), hTl),
          Equal.sym(Nat, Nat.add(Nat.add(S.blen(M), pd), Nat.mul(K, 8n)), Nat.add(S.blen(M), Nat.add(pd, Nat.mul(K, 8n))), Arr.C4.Nat.add_assoc(S.blen(M), pd, Nat.mul(K, 8n)))))))

# the reader's byte at most E
def XE(+rs: List<&2, U32>, +E: Nat, +X: Nat, +C: Nat, +buf: U32, +M: List<&2, Bool>, +T: List<&2, Bool>, +hv: {Rd.VW(rs, E, X, C, buf) == S.app(M, T) : List<&2, Bool>}, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool}, +hC33: {Nat.is_lt(C, 33n) == True{} : Bool}) -> {Nat.is_lt(E, X) == False{} : Bool}:
  Nt.le.nlt(X, E, Nt.le.trans(X, Nat.add(12n, X), E, Nt.le.addl(12n, X), Dc.VB(rs, E, X, C, buf, M, T, hv, hT, hC33)))

# Exported: mid-stream, the reader's first unused byte X - C / 8 is at
# most the stream's end byte B: X <= B + C / 8
def UAB(+rs: List<&2, U32>, +E: Nat, +X: Nat, +C: Nat, +buf: U32, +M: List<&2, Bool>, +T: List<&2, Bool>, +hv: {Rd.VW(rs, E, X, C, buf) == S.app(M, T) : List<&2, Bool>}, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool}, +hC33: {Nat.is_lt(C, 33n) == True{} : Bool},
    +B: Nat, +K: Nat, +pd: Nat, +hE: {Nat.add(B, K) == E : Nat}, +hTl: {S.blen(T) == Nat.add(pd, Nat.mul(K, 8n)) : Nat}) -> {Nat.is_lt(Nat.add(B, C2.halfk(3n, C)), X) == False{} : Bool}:
  +u = Nat.sub(E, X)
  +q = C2.halfk(3n, C)
  +kle = KLE(u, C, K, Nat.add(S.blen(M), pd), VLEN(rs, E, X, C, buf, M, T, hv, K, pd, hTl))
  +eE = Equal.trans(Nat, Nat.add(u, X), Nat.add(X, u), E, Arr.C4.Nat.add_comm(u, X), DM.add_sub(X, E, XE(rs, E, X, C, buf, M, T, hv, hT, hC33)))
  +eA = Equal.trans(Nat, Nat.add(B, Nat.add(u, q)), Nat.add(Nat.add(B, u), q), Nat.add(u, Nat.add(B, q)), Equal.sym(Nat, Nat.add(Nat.add(B, u), q), Nat.add(B, Nat.add(u, q)), Arr.C4.Nat.add_assoc(B, u, q)),
    Equal.trans(Nat, Nat.add(Nat.add(B, u), q), Nat.add(Nat.add(u, B), q), Nat.add(u, Nat.add(B, q)), Equal.cong(Nat, Nat, x => Nat.add(x, q), Nat.add(B, u), Nat.add(u, B), Arr.C4.Nat.add_comm(B, u)), Arr.C4.Nat.add_assoc(u, B, q)))
  +hle = Nt.le.rwb(Nat.add(B, K), Nat.add(B, Nat.add(u, q)), Nat.add(u, Nat.add(B, q)), eA, Nt.add.le.r(B, K, Nat.add(u, q), Nt.nlt.le(K, Nat.add(u, q), kle)))
  +hle2 = Nt.le.rw(E, Nat.add(B, K), Nat.add(u, Nat.add(B, q)), Equal.sym(Nat, Nat.add(B, K), E, hE), hle)
  +h1 = Nt.le.nlt(E, Nat.add(u, Nat.add(B, q)), hle2)
  +h2 = Equal.trans(Bool, Nat.is_lt(Nat.add(u, Nat.add(B, q)), Nat.add(u, X)), Nat.is_lt(Nat.add(u, Nat.add(B, q)), E), False{}, Equal.cong(Nat, Bool, x => Nat.is_lt(Nat.add(u, Nat.add(B, q)), x), Nat.add(u, X), E, eE), h1)
  CNL(u, Nat.add(B, q), X, h2)

# The stream's end
# ----------------

# Exported: at the stream's end (the view is T: pd < 8 pad bits, K bytes,
# B + K = |z| + 8), with the window from I <= B: the reader's window byte
# rpos - rcnt / 8 is B - I
def ENDW8(+z: List<&2, U32>, +I: Nat, +r: Hb.RS, +hr: {Hb.rinv(r) == True{} : Bool}, +T: List<&2, Bool>,
    +hv: {Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), 8n), Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r)) == T : List<&2, Bool>}, +B: Nat, +K: Nat, +pd: Nat, +hpd: {Nat.is_lt(pd, 8n) == True{} : Bool}, +hE: {Nat.add(B, K) == Nat.add(Pk.lenn(z), 8n) : Nat}, +hTl: {S.blen(T) == Nat.add(pd, Nat.mul(K, 8n)) : Nat}, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool},
    +hIB: {Nat.is_lt(B, I) == False{} : Bool}) -> {U32.to_nat((Hb.rpos(r) - (Hb.rcnt(r) >> 3n) : U32)) == Nat.sub(B, I) : Nat}:
  +E = Nat.add(Pk.lenn(z), 8n)
  +X = Nat.add(I, Hb.rP(r))
  +C = Hb.rC(r)
  +q = C2.halfk(3n, C)
  +hC33 = Hb.ri.c33(r, hr)
  +hPE = Dc.VB(Lk.rev_onto(z, []), E, X, C, Hb.rbuf(r), [], T, hv, hT, hC33)
  +hlen = VLEN(Lk.rev_onto(z, []), E, X, C, Hb.rbuf(r), [], T, hv, K, pd, hTl)
  +eB = Wn.ENDA(X, C, E, B, K, pd, hpd, hPE, hE, hlen)
  +eP = BI(I, B, Hb.rP(r), q, eB, hIB)
  +e8 = Equal.trans(Nat, U32.to_nat(U32.shrn(Hb.rcnt(r), 3n)), C2.halfk(3n, U32.to_nat(Hb.rcnt(r))), q, C2.shrn.nat(Hb.rcnt(r), 3n), Equal.cong(Nat, Nat, x => C2.halfk(3n, x), U32.to_nat(Hb.rcnt(r)), C, Hb.ri.C(r, hr)))
  +hge = Wf.RWL(Hb.rP(r), Nat.add(Nat.sub(B, I), q), q, False{}, Equal.sym(Nat, Nat.add(Nat.sub(B, I), q), Hb.rP(r), eP), Lk.ge.addl(Nat.sub(B, I), q, q, Pk.lt.irrefl(q)))
  Equal.trans(Nat, U32.to_nat((Hb.rpos(r) - U32.shrn(Hb.rcnt(r), 3n) : U32)), Nat.sub(Hb.rP(r), q), Nat.sub(B, I),
    Wf.USUB(Hb.rpos(r), U32.shrn(Hb.rcnt(r), 3n), Hb.rP(r), q, Hb.ri.P(r, hr), e8, hge),
    Equal.trans(Nat, Nat.sub(Hb.rP(r), q), Nat.sub(Nat.add(Nat.sub(B, I), q), q), Nat.sub(B, I), Equal.cong(Nat, Nat, x => Nat.sub(x, q), Hb.rP(r), Nat.add(Nat.sub(B, I), q), Equal.sym(Nat, Nat.add(Nat.sub(B, I), q), Hb.rP(r), eP)), Wn.SUBADD(q, Nat.sub(B, I))))
