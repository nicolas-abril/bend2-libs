# The metadata members' archive, part 3 (proof/bm3): what the walk needs
# of a member's head length. head_len(h) is 512, or 1024 + n + pad32(n)
# for the records' length n, with no U32 wrap (n below Bd(25), br8's
# RLEN): HLn, HLC, HL.h; it is a multiple of 4 (HL4) and 512 or more
# (HL5); the offset past a head (OFS); one member's entry of bm2's RDS
# (RD1) from read_head's and head_len's conclusions.
import Base
import ../ustar.bend as Ustar
import ../hdr.bend as Hd
import ../tar.bend as T
import ../../u64/u64.bend as U64
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt
import ./px.bend as PX
import ./hx.bend as HX
import ./tar5.bend as T5
import ./sl.bend as SL
import ./bs5.bend as B5
import ./bs7.bend as B7
import ./bs8.bend as B8
import ./bs9.bend as B9
import ./br8.bend as R8
import ./bm2.bend as M2

# head_len as a Nat
# -----------------

def HLn(c: Bool, +n: U32) -> Nat:
  match c:
    case True{}:
      512n
    case False{}:
      Nat.add(Nat.add(1024n, U32.to_nat(n)), U32.to_nat(Ustar.pad32(n)))

# 2048 <= Bd(15 + e)
def B2K(e: Nat) -> {Nat.is_lt(2047n, Lk.Bd(15n+e)) == True{} : Bool}:
  match e:
    case 0n:
      {==}
    case 1n+(+f):
      Nt.lt.le(Lk.Bd(15n+f), 2047n, Lk.Bd(16n+f), B2K(f), Nt.LE2(Lk.Bd(15n+f)))

# (1024 + A) + P below Bd(1 + D) for A below Bd(D), P below 512, D at
# least 2048
def SUMB(+D: Nat, +A: Nat, +P: Nat, +hD: {Nat.is_lt(2047n, Lk.Bd(D)) == True{} : Bool}, +hA: {Nat.is_lt(A, Lk.Bd(D)) == True{} : Bool}, +hP: {Nat.is_lt(P, 512n) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.add(1024n, A), P), Lk.Bd(1n+D)) == True{} : Bool}:
  +B = Lk.Bd(D)
  +h1k = Nt.LTLE(P, 512n, 1024n, hP, {==})
  +hK = Equal.trans(Bool, Nat.is_lt(Nat.add(1024n, P), 2048n), Nat.is_lt(P, 1024n), True{}, {==}, h1k)
  +hKB = Nt.ltB(Nat.add(1024n, P), 2047n, B, hK, hD)
  +hs = Nt.addlt(Nat.add(1024n, P), A, B, Nt.lt.le1(Nat.add(1024n, P), B, hKB), hA)
  +e = Equal.cong(Nat, Nat, z => Nat.add(1024n, z), Nat.add(A, P), Nat.add(P, A), Arr.C4.Nat.add_comm(A, P))
  Nt.lt.sub(Nat.add(Nat.add(1024n, A), P), Nat.add(Nat.add(1024n, P), A), Lk.Bd(1n+D), e, hs)

# the U32 sum does not wrap for n below Bd(25)
def HLC(c: Bool, +n: U32, +hA: {Nat.is_lt(U32.to_nat(n), Lk.Bd(15n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+0n)))))))))))) == True{} : Bool}) -> {U32.to_nat(Hd.pick(c, 512, (1024 + n + Ustar.pad32(n) : U32))) == HLn(c, n) : Nat}:
  match c:
    case True{}:
      {==}
    case False{}:
      +A = U32.to_nat(n)
      +P = U32.to_nat(Ustar.pad32(n))
      +U = Arr.C4.Nat.up(32n, 1n)
      +E : Nat = 15n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+0n))))))))))
      +S = Nat.add(Nat.add(1024n, A), P)
      +hS = SUMB(E, A, P, B2K((1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+0n))))))))))), hA, HX.PDL(n))
      +hS32 = Nt.lelt(S, Lk.Bd(1n+E), U, Nt.lt.le1(S, Lk.Bd(1n+E), hS), Lk.Bd.lt(1n+E, {==}))
      +hI32 = Nt.ltB(Nat.add(1024n, A), S, U, Nt.le.addr(Nat.add(1024n, A), P), hS32)
      +u1 = B9.UADD(1024, n, 1024n, A, {==}, {==}, U, {==}, hI32)
      B9.UADD((1024 + n : U32), Ustar.pad32(n), Nat.add(1024n, A), P, u1, {==}, U, {==}, hS32)

# head_len(h) as a Nat, for any header h_okn accepts
def HL.h(+h: Hd.Mh, +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +ok: {T.h_okn(N, h) == True{} : Bool}) -> {U32.to_nat(Hd.head_len(h)) == HLn(U32.is_eq(Ustar.slen(Hd.recs(h), 0), 0), Ustar.slen(Hd.recs(h), 0)) : Nat}:
  +r = Hd.recs(h)
  +n = Ustar.slen(r, 0)
  +U = Arr.C4.Nat.up(32n, 1n)
  +E : Nat = 15n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+0n))))))))))
  +hR = Nt.lt.rw(B7.LEN(BL.str_bytes(r)), String.length(r), U, B5.SNL(r), R8.RLEN32(h, N, eN, ok))
  +eA = Equal.trans(Nat, U32.to_nat(n), B7.LEN(BL.str_bytes(r)), String.length(r), B8.SLB(r, U, {==}, hR), B5.SNL(r))
  +hA = Nt.lt.rw(U32.to_nat(n), String.length(r), Lk.Bd(E), eA, R8.RLEN(h, N, eN, ok))
  +W = Hd.pick(U32.is_eq(n, 0), 512, (1024 + n + Ustar.pad32(n) : U32))
  +eW : {Hd.head_len(h) == W : U32} = {==}
  Equal.trans(Nat, U32.to_nat(Hd.head_len(h)), U32.to_nat(W), HLn(U32.is_eq(n, 0), n), Equal.cong(U32, Nat, w => U32.to_nat(w), Hd.head_len(h), W, eW), HLC(U32.is_eq(n, 0), n, hA))

# a multiple of 4 ...
def HL4(c: Bool, +n: U32) -> {Nat.double(Nat.double(Pk.q4(HLn(c, n)))) == HLn(c, n) : Nat}:
  match c:
    case True{}:
      {==}
    case False{}:
      +A = U32.to_nat(n)
      +P = U32.to_nat(Ustar.pad32(n))
      +X = Nat.add(A, P)
      +q = Pk.q4(X)
      +Y = Nat.add(Nat.add(1024n, A), P)
      +W = Nat.double(Nat.double(Nat.add(256n, q)))
      +eY = Equal.trans(Nat, Y, Nat.add(1024n, X), W, Arr.C4.Nat.add_assoc(1024n, A, P),
        Equal.trans(Nat, Nat.add(1024n, X), Nat.add(1024n, Nat.double(Nat.double(q))), W, Equal.cong(Nat, Nat, z => Nat.add(1024n, z), X, Nat.double(Nat.double(q)), Equal.sym(Nat, Nat.double(Nat.double(q)), X, T5.PADq(n))), Equal.sym(Nat, W, Nat.add(1024n, Nat.double(Nat.double(q))), Nt.DDA(256n, q))))
      Equal.trans(Nat, Nat.double(Nat.double(Pk.q4(Y))), Nat.double(Nat.double(Pk.q4(W))), Y, Equal.cong(Nat, Nat, z => Nat.double(Nat.double(Pk.q4(z))), Y, W, eY),
        Equal.trans(Nat, Nat.double(Nat.double(Pk.q4(W))), W, Y, Equal.cong(Nat, Nat, z => Nat.double(Nat.double(z)), Pk.q4(W), Nat.add(256n, q), Pk.q4.c0(Nat.add(256n, q))), Equal.sym(Nat, Y, W, eY)))

# ... and 512 or more
def HL5(c: Bool, +n: U32) -> {Nat.add(512n, Nat.sub(HLn(c, n), 512n)) == HLn(c, n) : Nat}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

# the offset past a head of K bytes at off (L bytes in), K = 512 + E
def SUB512(+x: U32, +X: Nat, +hx: {U32.to_nat(x) == Nat.add(X, 512n) : Nat}) -> {U32.to_nat((x - 512 : U32)) == X : Nat}:
  +hl = Equal.trans(Bool, Nat.is_lt(U32.to_nat(x), U32.to_nat(512)), Nat.is_lt(Nat.add(X, 512n), 512n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(512)), U32.to_nat(x), Nat.add(X, 512n), hx), PX.nlt.add(X, 512n, 512n, {==}))
  Equal.trans(Nat, U32.to_nat((x - 512 : U32)), Nat.sub(U32.to_nat(x), U32.to_nat(512)), X, Arr.BP.U.sub(x, 512, hl),
    Equal.trans(Nat, Nat.sub(U32.to_nat(x), U32.to_nat(512)), Nat.sub(Nat.add(X, 512n), 512n), X, Equal.cong(Nat, Nat, z => Nat.sub(z, 512n), U32.to_nat(x), Nat.add(X, 512n), hx),
      Equal.trans(Nat, Nat.sub(Nat.add(X, 512n), 512n), Nat.sub(Nat.add(512n, X), 512n), X, Equal.cong(Nat, Nat, z => Nat.sub(z, 512n), Nat.add(X, 512n), Nat.add(512n, X), Arr.C4.Nat.add_comm(X, 512n)), Arr.V.Sub.add(512n, X))))

def OFS(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +off: U32, +HL: U32, +L: Nat, +K: Nat, +hoff: {U32.to_nat(off) == L : Nat}, +eK: {U32.to_nat(HL) == K : Nat}, +e4: {Nat.add(512n, Nat.sub(K, 512n)) == K : Nat}, +hB: {Nat.is_lt(Nat.add(L, K), Lk.Bd(d)) == True{} : Bool}) -> {U32.to_nat(((off + HL - 512 : U32) + 512 : U32)) == Nat.add(L, K) : Nat}:
  +E = Nat.sub(K, 512n)
  +u1 = Lk.uadd(d, h2, off, HL, L, K, hoff, eK, hB)
  +eLK = Equal.trans(Nat, Nat.add(L, K), Nat.add(L, Nat.add(512n, E)), Nat.add(Nat.add(L, E), 512n), Equal.cong(Nat, Nat, z => Nat.add(L, z), K, Nat.add(512n, E), Equal.sym(Nat, Nat.add(512n, E), K, e4)),
    Equal.trans(Nat, Nat.add(L, Nat.add(512n, E)), Nat.add(L, Nat.add(E, 512n)), Nat.add(Nat.add(L, E), 512n), Equal.cong(Nat, Nat, z => Nat.add(L, z), Nat.add(512n, E), Nat.add(E, 512n), Arr.C4.Nat.add_comm(512n, E)), Equal.sym(Nat, Nat.add(Nat.add(L, E), 512n), Nat.add(L, Nat.add(E, 512n)), Arr.C4.Nat.add_assoc(L, E, 512n))))
  +s = SUB512((off + HL : U32), Nat.add(L, E), Equal.trans(Nat, U32.to_nat((off + HL : U32)), Nat.add(L, K), Nat.add(Nat.add(L, E), 512n), u1, eLK))
  +u2 = Lk.uadd(d, h2, (off + HL - 512 : U32), 512, Nat.add(L, E), 512n, s, {==}, Nt.lt.sub(Nat.add(Nat.add(L, E), 512n), Nat.add(L, K), Lk.Bd(d), Equal.sym(Nat, Nat.add(L, K), Nat.add(Nat.add(L, E), 512n), eLK), hB))
  Equal.trans(Nat, U32.to_nat(((off + HL - 512 : U32) + 512 : U32)), Nat.add(Nat.add(L, E), 512n), Nat.add(L, K), u2, Equal.sym(Nat, Nat.add(L, K), Nat.add(Nat.add(L, E), 512n), eLK))

# One member's entry of RDS
# -------------------------

# the head's byte count is head_len (head_len's conclusion eL)
def HBL(+H: Hd.Mh, +eL: {String.length(Hd.head(H)) == U32.to_nat(Hd.head_len(H)) : Nat}) -> {U32.to_nat(Hd.head_len(H)) == Pk.lenn(BL.str_bytes(Hd.head(H))) : Nat}:
  +S = BL.str_bytes(Hd.head(H))
  Equal.trans(Nat, U32.to_nat(Hd.head_len(H)), String.length(Hd.head(H)), Pk.lenn(S), Equal.sym(Nat, String.length(Hd.head(H)), U32.to_nat(Hd.head_len(H)), eL),
    Equal.trans(Nat, String.length(Hd.head(H)), List.length(&2, U32, S), Pk.lenn(S), Equal.sym(Nat, List.length(&2, U32, S), String.length(Hd.head(H)), B5.SNL(Hd.head(H))), SL.LEN(S)))

# e1 from read_head, e2..e4 from head_len, for a member whose head ends
# within Bd(d) bytes
def RD1(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +n: U32, +pre: List<&2, U32>, +off: U32, +h: Hd.Mh, +data: List<&2, U32>,
    +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +hB: {Nat.is_lt(Nat.add(Pk.lenn(pre), Pk.lenn(M2.HB(h, data))), Lk.Bd(d)) == True{} : Bool},
    +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +ok: {T.h_okn(N, T.sized(h, data)) == True{} : Bool},
    +eL: {String.length(Hd.head(T.sized(h, data))) == U32.to_nat(Hd.head_len(T.sized(h, data))) : Nat},
    +e1: {Ustar.header_at_x(M2.PA(d, xs), off, n) == Ustar.Hdr{M2.PA(d, xs), T.mh_path(h), T.size_of(data), T.mh_kind(h), (off + Hd.head_len(T.sized(h, data)) - 512 : U32), False{}} : Ustar.Hdr})
    -> M2.P2({Ustar.header_at_x(M2.PA(d, xs), off, n) == Ustar.Hdr{M2.PA(d, xs), T.mh_path(h), T.size_of(data), T.mh_kind(h), (off + Hd.head_len(T.sized(h, data)) - 512 : U32), False{}} : Ustar.Hdr}, M2.P2({U32.to_nat(((off + Hd.head_len(T.sized(h, data)) - 512 : U32) + 512 : U32)) == Nat.add(Pk.lenn(pre), Pk.lenn(M2.HB(h, data))) : Nat}, M2.P2({Nat.double(Nat.double(Pk.q4(Pk.lenn(M2.HB(h, data))))) == Pk.lenn(M2.HB(h, data)) : Nat}, {Nat.add(512n, Nat.sub(Pk.lenn(M2.HB(h, data)), 512n)) == Pk.lenn(M2.HB(h, data)) : Nat}))):
  +H = T.sized(h, data)
  +K = Pk.lenn(M2.HB(h, data))
  +c = U32.is_eq(Ustar.slen(Hd.recs(H), 0), 0)
  +m = Ustar.slen(Hd.recs(H), 0)
  +eK = HBL(H, eL)
  +eQ = Equal.trans(Nat, K, U32.to_nat(Hd.head_len(H)), HLn(c, m), Equal.sym(Nat, U32.to_nat(Hd.head_len(H)), K, eK), HL.h(H, N, eN, ok))
  +e3 = Equal.trans(Nat, Nat.double(Nat.double(Pk.q4(K))), Nat.double(Nat.double(Pk.q4(HLn(c, m)))), K, Equal.cong(Nat, Nat, z => Nat.double(Nat.double(Pk.q4(z))), K, HLn(c, m), eQ),
    Equal.trans(Nat, Nat.double(Nat.double(Pk.q4(HLn(c, m)))), HLn(c, m), K, HL4(c, m), Equal.sym(Nat, K, HLn(c, m), eQ)))
  +e4 = Equal.trans(Nat, Nat.add(512n, Nat.sub(K, 512n)), Nat.add(512n, Nat.sub(HLn(c, m), 512n)), K, Equal.cong(Nat, Nat, z => Nat.add(512n, Nat.sub(z, 512n)), K, HLn(c, m), eQ),
    Equal.trans(Nat, Nat.add(512n, Nat.sub(HLn(c, m), 512n)), HLn(c, m), K, HL5(c, m), Equal.sym(Nat, K, HLn(c, m), eQ)))
  +e2 = OFS(d, h2, off, Hd.head_len(H), Pk.lenn(pre), K, hoff, eK, e4, hB)
  (e1, (e2, (e3, e4)))
