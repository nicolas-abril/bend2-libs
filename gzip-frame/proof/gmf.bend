# A member's floor in the streaming reader (gralha-deflate's PROOF-PLAN.md,
# "Streaming"). The reader stands in a member's data with AMem{seen}: what
# the member has put out, up to 32768; st_mem runs the decoder with the
# floor mem_floor(from, seen) = from - min(seen, from), so a copy reaching
# before the member's first byte is rejected. Between runs the invariant
# (gs4's RM) is wstep's INV at the floor mem_floor(pos, seen): the model
# is well formed after the member's part of the window, min(seen, pos)
# bytes (FL.len). RUNM: after a run of k bytes, at the new floor
# mem_floor(pos + k, mem_seen(seen, k)) (the part min(seen', pos + k) is
# as long as the run's, or 32768 bytes or more); DROPM: the window's
# oldest bytes dropped (at least 32768 stay), at mem_floor(pos', seen);
# STARTM: a member's start (seen = 0), from the model well formed after
# no history. INV.re moves INV to another floor.
import Base
import ../reader.bend as Rr
import ../../deflate/deflate.bend as D
import ../../deflate/window.bend as Wn
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/hdec.bend as Hdc
import ../../deflate/proof/wmem.bend as Mw
import ../../deflate/proof/wmodel.bend as Wm
import ../../deflate/proof/hufflens.bend as Hl
import ../../deflate/proof/hblock.bend as Hb
import ../../deflate/proof/whuf.bend as Wh
import ../../deflate/proof/wstep.bend as Ws
import ../../deflate/proof/enhist.bend as Eh
import ../../proof-kit/divmod.bend as DM
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

# Nat's min
# ---------

def nmc(c: Bool, +a: Nat, +b: Nat) -> Nat:
  match c:
    case True{}:
      a
    case False{}:
      b

def nm(+a: Nat, +b: Nat) -> Nat:
  nmc(Nat.is_lt(a, b), a, b)

def nm.l.c(c: Bool, +a: Nat, +b: Nat, +e: {Nat.is_lt(a, b) == c : Bool}) -> {Nat.is_lt(nmc(c, a, b), 1n+a) == True{} : Bool}:
  match c:
    case True{}:
      Nt.le.refl(a)
    case False{}:
      Nt.nlt.le(b, a, e)

def nm.r.c(c: Bool, +a: Nat, +b: Nat, +e: {Nat.is_lt(a, b) == c : Bool}) -> {Nat.is_lt(nmc(c, a, b), 1n+b) == True{} : Bool}:
  match c:
    case True{}:
      Nt.lt.le1(a, b, e)
    case False{}:
      Nt.le.refl(b)

# min(a, b) <= a, <= b
def nm.l(+a: Nat, +b: Nat) -> {Nat.is_lt(nm(a, b), 1n+a) == True{} : Bool}:
  nm.l.c(Nat.is_lt(a, b), a, b, {==})

def nm.r(+a: Nat, +b: Nat) -> {Nat.is_lt(nm(a, b), 1n+b) == True{} : Bool}:
  nm.r.c(Nat.is_lt(a, b), a, b, {==})

def UMIN.c(c: Bool, +a: U32, +b: U32) -> {U32.to_nat(D.pick(c, a, b)) == nmc(c, U32.to_nat(a), U32.to_nat(b)) : Nat}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

# W.min's value
def UMIN(+a: U32, +b: U32) -> {U32.to_nat(Wn.min(a, b)) == nm(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  Equal.trans(Nat, U32.to_nat(D.pick(U32.is_lt(a, b), a, b)), U32.to_nat(D.pick(Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), a, b)), nm(U32.to_nat(a), U32.to_nat(b)),
    Equal.cong(Bool, Nat, c => U32.to_nat(D.pick(c, a, b)), U32.is_lt(a, b), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), Arr.AR.u32.lt(a, b)),
    UMIN.c(Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), a, b))

# Small facts
# -----------

def subl(a: Nat, m: Nat) -> {Nat.is_lt(Nat.sub(a, m), 1n+a) == True{} : Bool}:
  match a m:
    case 0n m:
      {==}
    case 1n+(+p) 0n:
      Nt.le.refl(1n+p)
    case 1n+(+p) 1n+(+q):
      Nt.lt.succ(Nat.sub(p, q), 1n+p, subl(p, q))

# P - (P - M) == M, M <= P
def subsub(+P: Nat, +M: Nat, +h: {Nat.is_lt(P, M) == False{} : Bool}) -> {Nat.sub(P, Nat.sub(P, M)) == M : Nat}:
  +X = Nat.sub(P, M)
  +e1 = DM.add_sub(M, P, h)
  Equal.trans(Nat, Nat.sub(P, X), Nat.sub(Nat.add(X, M), X), M,
    Equal.cong(Nat, Nat, y => Nat.sub(y, X), P, Nat.add(X, M), Equal.trans(Nat, P, Nat.add(M, X), Nat.add(X, M), Equal.sym(Nat, Nat.add(M, X), P, e1), Arr.C4.Nat.add_comm(M, X))),
    Hdc.sub.add(X, M))

# (P + K) - (P - M) == K + M, M <= P
def subrun(+P: Nat, +K: Nat, +M: Nat, +h: {Nat.is_lt(P, M) == False{} : Bool}) -> {Nat.sub(Nat.add(P, K), Nat.sub(P, M)) == Nat.add(K, M) : Nat}:
  +X = Nat.sub(P, M)
  +e1 = DM.add_sub(M, P, h)
  +e2 : {Nat.add(P, K) == Nat.add(X, Nat.add(K, M)) : Nat} = Equal.trans(Nat, Nat.add(P, K), Nat.add(Nat.add(M, X), K), Nat.add(X, Nat.add(K, M)),
    Equal.cong(Nat, Nat, y => Nat.add(y, K), P, Nat.add(M, X), Equal.sym(Nat, Nat.add(M, X), P, e1)),
    Equal.trans(Nat, Nat.add(Nat.add(M, X), K), Nat.add(Nat.add(X, M), K), Nat.add(X, Nat.add(K, M)),
      Equal.cong(Nat, Nat, y => Nat.add(y, K), Nat.add(M, X), Nat.add(X, M), Arr.C4.Nat.add_comm(M, X)),
      Equal.trans(Nat, Nat.add(Nat.add(X, M), K), Nat.add(X, Nat.add(M, K)), Nat.add(X, Nat.add(K, M)), Arr.C4.Nat.add_assoc(X, M, K),
        Equal.cong(Nat, Nat, y => Nat.add(X, y), Nat.add(M, K), Nat.add(K, M), Arr.C4.Nat.add_comm(M, K)))))
  Equal.trans(Nat, Nat.sub(Nat.add(P, K), X), Nat.sub(Nat.add(X, Nat.add(K, M)), X), Nat.add(K, M),
    Equal.cong(Nat, Nat, y => Nat.sub(y, X), Nat.add(P, K), Nat.add(X, Nat.add(K, M)), e2), Hdc.sub.add(X, Nat.add(K, M)))

def nlt.self(+x: Nat) -> {Nat.is_lt(x, x) == False{} : Bool}:
  Nt.le.nlt(x, x, Nt.le.refl(x))

def orl(a: Bool, +b: Bool, +h: {a == False{} : Bool}) -> {Bool.or(Bool.not(a), b) == True{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      Nt.clash.ft({Bool.or(Bool.not(True{}), b) == True{} : Bool}, Equal.sym(Bool, True{}, False{}, h))

def orr(a: Bool, b: Bool, +h: {b == False{} : Bool}) -> {Bool.or(a, Bool.not(b)) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      match b:
        case False{}:
          {==}
        case True{}:
          Nt.clash.ft({Bool.or(False{}, Bool.not(True{})) == True{} : Bool}, Equal.sym(Bool, True{}, False{}, h))

# The floor
# ---------

# Exported: the floor's value: pos - min(seen, pos)
def FL.n(+pos: U32, +seen: U32) -> {U32.to_nat(Rr.mem_floor(pos, seen)) == Nat.sub(U32.to_nat(pos), nm(U32.to_nat(seen), U32.to_nat(pos))) : Nat}:
  +P = U32.to_nat(pos)
  +M = nm(U32.to_nat(seen), P)
  +hm = UMIN(seen, pos)
  +h = Equal.trans(Bool, Nat.is_lt(P, U32.to_nat(Wn.min(seen, pos))), Nat.is_lt(P, M), False{}, Equal.cong(Nat, Bool, y => Nat.is_lt(P, y), U32.to_nat(Wn.min(seen, pos)), M, hm), Nt.le.nlt(M, P, nm.r(U32.to_nat(seen), P)))
  Equal.trans(Nat, U32.to_nat(U32.sub(pos, Wn.min(seen, pos))), Nat.sub(P, U32.to_nat(Wn.min(seen, pos))), Nat.sub(P, M), Arr.BP.U.sub(pos, Wn.min(seen, pos), h),
    Equal.cong(Nat, Nat, y => Nat.sub(P, y), U32.to_nat(Wn.min(seen, pos)), M, hm))

# Exported: the member's part of the window os (its length pos) at the
# floor: min(seen, pos) bytes
def FL.len(+os: List<&2, U32>, +pos: U32, +seen: U32, +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}) -> {Nat.sub(Pk.lenn(os), U32.to_nat(Rr.mem_floor(pos, seen))) == nm(U32.to_nat(seen), U32.to_nat(pos)) : Nat}:
  +P = U32.to_nat(pos)
  +M = nm(U32.to_nat(seen), P)
  Equal.trans(Nat, Nat.sub(Pk.lenn(os), U32.to_nat(Rr.mem_floor(pos, seen))), Nat.sub(P, Nat.sub(P, M)), M,
    Equal.trans(Nat, Nat.sub(Pk.lenn(os), U32.to_nat(Rr.mem_floor(pos, seen))), Nat.sub(P, U32.to_nat(Rr.mem_floor(pos, seen))), Nat.sub(P, Nat.sub(P, M)),
      Equal.cong(Nat, Nat, y => Nat.sub(y, U32.to_nat(Rr.mem_floor(pos, seen))), Pk.lenn(os), P, Equal.sym(Nat, P, Pk.lenn(os), hat)),
      Equal.cong(Nat, Nat, y => Nat.sub(P, y), U32.to_nat(Rr.mem_floor(pos, seen)), Nat.sub(P, M), FL.n(pos, seen))),
    subsub(P, M, Nt.le.nlt(M, P, nm.r(U32.to_nat(seen), P))))

# Exported: the floor is in the window
def FL.ge(+os: List<&2, U32>, +pos: U32, +seen: U32, +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}) -> {Nat.is_lt(Pk.lenn(os), U32.to_nat(Rr.mem_floor(pos, seen))) == False{} : Bool}:
  +P = U32.to_nat(pos)
  +M = nm(U32.to_nat(seen), P)
  Equal.trans(Bool, Nat.is_lt(Pk.lenn(os), U32.to_nat(Rr.mem_floor(pos, seen))), Nat.is_lt(P, Nat.sub(P, M)), False{},
    Equal.trans(Bool, Nat.is_lt(Pk.lenn(os), U32.to_nat(Rr.mem_floor(pos, seen))), Nat.is_lt(P, U32.to_nat(Rr.mem_floor(pos, seen))), Nat.is_lt(P, Nat.sub(P, M)),
      Equal.cong(Nat, Bool, y => Nat.is_lt(y, U32.to_nat(Rr.mem_floor(pos, seen))), Pk.lenn(os), P, Equal.sym(Nat, P, Pk.lenn(os), hat)),
      Equal.cong(Nat, Bool, y => Nat.is_lt(P, y), U32.to_nat(Rr.mem_floor(pos, seen)), Nat.sub(P, M), FL.n(pos, seen))),
    Nt.le.nlt(Nat.sub(P, M), P, subl(P, M)))

# A run's floor and the next
# --------------------------

def G3(c: Bool, +S: Nat, +Q: Nat, +K: Nat, +L0: Nat, +e: {Nat.is_lt(S, Q) == c : Bool}, +hL: {Nat.is_lt(Nat.add(S, K), L0) == False{} : Bool})
    -> {Bool.or(Bool.not(Nat.is_lt(Nat.add(nmc(c, S, Q), K), L0)), Bool.not(Nat.is_lt(Nat.add(nmc(c, S, Q), K), Q))) == True{} : Bool}:
  match c:
    case True{}:
      orl(Nat.is_lt(Nat.add(S, K), L0), Bool.not(Nat.is_lt(Nat.add(S, K), Q)), hL)
    case False{}:
      orr(Bool.not(Nat.is_lt(Nat.add(Q, K), L0)), Nat.is_lt(Nat.add(Q, K), Q), Nt.le.nlt(Q, Nat.add(Q, K), Nt.le.addr(Q, K)))

def G2(c: Bool, +A: Nat, +L0: Nat, +Q: Nat, +e: {Nat.is_lt(A, Q) == c : Bool}, +hA: {Bool.or(Bool.not(Nat.is_lt(A, L0)), Bool.not(Nat.is_lt(A, Q))) == True{} : Bool})
    -> {Bool.or(Bool.not(Nat.is_lt(nmc(c, A, Q), L0)), Bool.not(Nat.is_lt(nmc(c, A, Q), Q))) == True{} : Bool}:
  match c:
    case True{}:
      hA
    case False{}:
      orr(Bool.not(Nat.is_lt(Q, L0)), Nat.is_lt(Q, Q), nlt.self(Q))

def G1(c: Bool, +X: Nat, +P2: Nat, +L0: Nat, +Q: Nat, +e: {Nat.is_lt(X, P2) == c : Bool}, +hP: {Nat.is_lt(P2, L0) == False{} : Bool}, +hX: {Bool.or(Bool.not(Nat.is_lt(X, L0)), Bool.not(Nat.is_lt(X, Q))) == True{} : Bool})
    -> {Bool.or(Bool.not(Nat.is_lt(nmc(c, X, P2), L0)), Bool.not(Nat.is_lt(nmc(c, X, P2), Q))) == True{} : Bool}:
  match c:
    case True{}:
      hX
    case False{}:
      orl(Nat.is_lt(P2, L0), Bool.not(Nat.is_lt(P2, Q)), hP)

def XQ(c: Bool, +A: Nat, +Q: Nat, +e: {Nat.is_lt(A, Q) == c : Bool}, +h: {Nat.is_lt(A, Q) == False{} : Bool}) -> {Nat.is_lt(nmc(c, A, Q), Q) == False{} : Bool}:
  match c:
    case True{}:
      Nt.clash.ft({Nat.is_lt(nmc(True{}, A, Q), Q) == False{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(A, Q), True{}, Equal.sym(Bool, Nat.is_lt(A, Q), False{}, h), e))
    case False{}:
      nlt.self(Q)

# the run's part (K bytes on min(S, P)) against the next part min(S', P + K),
# S' = min(min(S, Q) + min(K, Q), Q): as long, or Q bytes or more
def CORE.c(c: Bool, +S: Nat, +P: Nat, +P2: Nat, +K: Nat, +Q: Nat, +eK: {Nat.add(P, K) == P2 : Nat}, +e: {Nat.is_lt(K, Q) == c : Bool})
    -> {Bool.or(Bool.not(Nat.is_lt(nm(nm(Nat.add(nm(S, Q), nmc(c, K, Q)), Q), P2), Nat.add(K, nm(S, P)))), Bool.not(Nat.is_lt(nm(nm(Nat.add(nm(S, Q), nmc(c, K, Q)), Q), P2), Q))) == True{} : Bool}:
  match c:
    case True{}:
      +M = nm(S, P)
      +L0 = Nat.add(K, M)
      +hP = Nt.le.nlt(L0, P2, Nt.le.rwb(L0, Nat.add(K, P), P2, Equal.trans(Nat, Nat.add(K, P), Nat.add(P, K), P2, Arr.C4.Nat.add_comm(K, P), eK), Nt.add.le.r(K, M, P, nm.r(S, P))))
      +A = Nat.add(nm(S, Q), K)
      +X = nm(A, Q)
      +hL = Nt.le.nlt(L0, Nat.add(S, K), Nt.le.rwb(L0, Nat.add(K, S), Nat.add(S, K), Arr.C4.Nat.add_comm(K, S), Nt.add.le.r(K, M, S, nm.l(S, P))))
      +hA = G3(Nat.is_lt(S, Q), S, Q, K, L0, {==}, hL)
      +hX = G2(Nat.is_lt(A, Q), A, L0, Q, {==}, hA)
      G1(Nat.is_lt(X, P2), X, P2, L0, Q, {==}, hP, hX)
    case False{}:
      +M = nm(S, P)
      +L0 = Nat.add(K, M)
      +hP = Nt.le.nlt(L0, P2, Nt.le.rwb(L0, Nat.add(K, P), P2, Equal.trans(Nat, Nat.add(K, P), Nat.add(P, K), P2, Arr.C4.Nat.add_comm(K, P), eK), Nt.add.le.r(K, M, P, nm.r(S, P))))
      +A = Nat.add(nm(S, Q), Q)
      +X = nm(A, Q)
      +hAQ = Nt.le.nlt(Q, A, Nt.le.rwb(Q, Nat.add(Q, nm(S, Q)), A, Arr.C4.Nat.add_comm(Q, nm(S, Q)), Nt.le.addr(Q, nm(S, Q))))
      +hX = orr(Bool.not(Nat.is_lt(X, L0)), Nat.is_lt(X, Q), XQ(Nat.is_lt(A, Q), A, Q, {==}, hAQ))
      G1(Nat.is_lt(X, P2), X, P2, L0, Q, {==}, hP, hX)

def CORE(+S: Nat, +P: Nat, +P2: Nat, +K: Nat, +Q: Nat, +eK: {Nat.add(P, K) == P2 : Nat})
    -> {Bool.or(Bool.not(Nat.is_lt(nm(nm(Nat.add(nm(S, Q), nm(K, Q)), Q), P2), Nat.add(K, nm(S, P)))), Bool.not(Nat.is_lt(nm(nm(Nat.add(nm(S, Q), nm(K, Q)), Q), P2), Q))) == True{} : Bool}:
  CORE.c(Nat.is_lt(K, Q), S, P, P2, K, Q, eK, {==})

def UPS(+k: Nat) -> {Arr.AR.P2(1n+k) == Nat.double(Arr.AR.P2(k)) : Nat}:
  {==}

# Q + Q fits a U32
def QQ(+Q: Nat, +hQ: {S.p2(15n) == Q : Nat}) -> {Nat.is_lt(Nat.add(Q, Q), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  +U = Arr.AR.P2(15n)
  +eU = Equal.trans(Nat, U, S.p2(15n), Q, Hl.PP(15n), hQ)
  +e = Equal.trans(Nat, Nat.add(Q, Q), Nat.double(Q), Arr.AR.P2(16n), Equal.sym(Nat, Nat.double(Q), Nat.add(Q, Q), Nt.dbl.add(Q)),
    Equal.trans(Nat, Nat.double(Q), Nat.double(U), Arr.AR.P2(16n), Equal.cong(Nat, Nat, x => Nat.double(x), Q, U, Equal.sym(Nat, U, Q, eU)), Equal.sym(Nat, Arr.AR.P2(16n), Nat.double(U), UPS(15n))))
  Equal.trans(Bool, Nat.is_lt(Nat.add(Q, Q), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(Arr.AR.P2(16n), Arr.C4.Nat.up(32n, 1n)), True{},
    Equal.cong(Nat, Bool, x => Nat.is_lt(x, Arr.C4.Nat.up(32n, 1n)), Nat.add(Q, Q), Arr.AR.P2(16n), e), Arr.AR.p2.lt(16n, 32n, {==}))

# Exported: mem_seen's value
def SEEN(+seen: U32, +k: U32, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat})
    -> {U32.to_nat(Rr.mem_seen(seen, k)) == nm(Nat.add(nm(U32.to_nat(seen), Q), nm(U32.to_nat(k), Q)), Q) : Nat}:
  +eq = Hl.e32768(Q, hQ)
  +S = U32.to_nat(seen)
  +K = U32.to_nat(k)
  +QN = U32.to_nat(32768)
  +w = Wn.min(seen, 32768)
  +v = Wn.min(k, 32768)
  +x = U32.add(w, v)
  +ew = UMIN(seen, 32768)
  +ev = UMIN(k, 32768)
  +hw = Nt.le.rw(U32.to_nat(w), nm(S, QN), Q, ew, Nt.le.rwb(nm(S, QN), QN, Q, eq, nm.r(S, QN)))
  +hv = Nt.le.rw(U32.to_nat(v), nm(K, QN), Q, ev, Nt.le.rwb(nm(K, QN), QN, Q, eq, nm.r(K, QN)))
  +hx = Nt.lelt(Nat.add(U32.to_nat(w), U32.to_nat(v)), Nat.add(Q, Q), Arr.C4.Nat.up(32n, 1n), Nt.le.trans(Nat.add(U32.to_nat(w), U32.to_nat(v)), Nat.add(Q, U32.to_nat(v)), Nat.add(Q, Q), Nt.add.le.l(U32.to_nat(w), Q, U32.to_nat(v), hw), Nt.add.le.r(Q, U32.to_nat(v), Q, hv)), QQ(Q, hQ))
  +ex = Equal.trans(Nat, U32.to_nat(x), Nat.add(U32.to_nat(w), U32.to_nat(v)), Nat.add(nm(S, QN), nm(K, QN)), Arr.BP.U.add(w, v, hx),
    Equal.trans(Nat, Nat.add(U32.to_nat(w), U32.to_nat(v)), Nat.add(nm(S, QN), U32.to_nat(v)), Nat.add(nm(S, QN), nm(K, QN)),
      Equal.cong(Nat, Nat, y => Nat.add(y, U32.to_nat(v)), U32.to_nat(w), nm(S, QN), ew),
      Equal.cong(Nat, Nat, y => Nat.add(nm(S, QN), y), U32.to_nat(v), nm(K, QN), ev)))
  Equal.trans(Nat, U32.to_nat(Wn.min(x, 32768)), nm(U32.to_nat(x), QN), nm(Nat.add(nm(S, Q), nm(K, Q)), Q), UMIN(x, 32768),
    Equal.trans(Nat, nm(U32.to_nat(x), QN), nm(Nat.add(nm(S, QN), nm(K, QN)), QN), nm(Nat.add(nm(S, Q), nm(K, Q)), Q),
      Equal.cong(Nat, Nat, y => nm(y, QN), U32.to_nat(x), Nat.add(nm(S, QN), nm(K, QN)), ex),
      Equal.cong(Nat, Nat, q => nm(Nat.add(nm(S, q), nm(K, q)), q), QN, Q, eq)))

# Exported: after a run from pos to pos2 at the floor mem_floor(pos,
# seen), the member's part at the next run's floor
def RUNM(+m: Wm.Mp, +os2: List<&2, U32>, +pos: U32, +pos2: U32, +seen: U32, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat},
    +hat2: {U32.to_nat(pos2) == Pk.lenn(os2) : Nat}, +hpp: {Nat.is_lt(U32.to_nat(pos2), U32.to_nat(pos)) == False{} : Bool},
    +h: {Mw.mwm(m, os2, Rr.mem_floor(pos, seen), Q) == True{} : Bool})
    -> {Mw.mwm(m, os2, Rr.mem_floor(pos2, Rr.mem_seen(seen, (pos2 - pos : U32))), Q) == True{} : Bool}:
  +S = U32.to_nat(seen)
  +P = U32.to_nat(pos)
  +P2 = U32.to_nat(pos2)
  +k = (pos2 - pos : U32)
  +K = U32.to_nat(k)
  +s2 = Rr.mem_seen(seen, k)
  +f0 = Rr.mem_floor(pos, seen)
  +f1 = Rr.mem_floor(pos2, s2)
  +M = nm(S, P)
  +eK0 = Arr.BP.U.sub(pos2, pos, hpp)
  +eK = Equal.trans(Nat, Nat.add(P, K), Nat.add(P, Nat.sub(P2, P)), P2, Equal.cong(Nat, Nat, y => Nat.add(P, y), K, Nat.sub(P2, P), eK0), DM.add_sub(P, P2, hpp))
  +S1 = nm(Nat.add(nm(S, Q), nm(K, Q)), Q)
  +e1 = Equal.trans(Nat, Nat.sub(Pk.lenn(os2), U32.to_nat(f1)), nm(U32.to_nat(s2), P2), nm(S1, P2), FL.len(os2, pos2, s2, hat2),
    Equal.cong(Nat, Nat, y => nm(y, P2), U32.to_nat(s2), S1, SEEN(seen, k, Q, hQ)))
  +e0 = Equal.trans(Nat, Nat.sub(Pk.lenn(os2), U32.to_nat(f0)), Nat.sub(P2, Nat.sub(P, M)), Nat.add(K, M),
    Equal.trans(Nat, Nat.sub(Pk.lenn(os2), U32.to_nat(f0)), Nat.sub(P2, U32.to_nat(f0)), Nat.sub(P2, Nat.sub(P, M)),
      Equal.cong(Nat, Nat, y => Nat.sub(y, U32.to_nat(f0)), Pk.lenn(os2), P2, Equal.sym(Nat, P2, Pk.lenn(os2), hat2)),
      Equal.cong(Nat, Nat, y => Nat.sub(P2, y), U32.to_nat(f0), Nat.sub(P, M), FL.n(pos, seen))),
    Equal.trans(Nat, Nat.sub(P2, Nat.sub(P, M)), Nat.sub(Nat.add(P, K), Nat.sub(P, M)), Nat.add(K, M),
      Equal.cong(Nat, Nat, y => Nat.sub(y, Nat.sub(P, M)), P2, Nat.add(P, K), Equal.sym(Nat, Nat.add(P, K), P2, eK)),
      subrun(P, K, M, Nt.le.nlt(M, P, nm.r(S, P)))))
  +c = CORE(S, P, P2, K, Q, eK)
  +hc = Equal.trans(Bool, Bool.or(Bool.not(Nat.is_lt(Nat.sub(Pk.lenn(os2), U32.to_nat(f1)), Nat.sub(Pk.lenn(os2), U32.to_nat(f0)))), Bool.not(Nat.is_lt(Nat.sub(Pk.lenn(os2), U32.to_nat(f1)), Q))),
    Bool.or(Bool.not(Nat.is_lt(nm(S1, P2), Nat.add(K, M))), Bool.not(Nat.is_lt(nm(S1, P2), Q))), True{},
    Equal.trans(Bool, Bool.or(Bool.not(Nat.is_lt(Nat.sub(Pk.lenn(os2), U32.to_nat(f1)), Nat.sub(Pk.lenn(os2), U32.to_nat(f0)))), Bool.not(Nat.is_lt(Nat.sub(Pk.lenn(os2), U32.to_nat(f1)), Q))),
      Bool.or(Bool.not(Nat.is_lt(nm(S1, P2), Nat.sub(Pk.lenn(os2), U32.to_nat(f0)))), Bool.not(Nat.is_lt(nm(S1, P2), Q))),
      Bool.or(Bool.not(Nat.is_lt(nm(S1, P2), Nat.add(K, M))), Bool.not(Nat.is_lt(nm(S1, P2), Q))),
      Equal.cong(Nat, Bool, x => Bool.or(Bool.not(Nat.is_lt(x, Nat.sub(Pk.lenn(os2), U32.to_nat(f0)))), Bool.not(Nat.is_lt(x, Q))), Nat.sub(Pk.lenn(os2), U32.to_nat(f1)), nm(S1, P2), e1),
      Equal.cong(Nat, Bool, y => Bool.or(Bool.not(Nat.is_lt(nm(S1, P2), y)), Bool.not(Nat.is_lt(nm(S1, P2), Q))), Nat.sub(Pk.lenn(os2), U32.to_nat(f0)), Nat.add(K, M), e0)),
    c)
  Mw.MWM.ge(m, os2, f0, os2, f1, Q, hQ, h, FL.ge(os2, pos2, s2, hat2), hc)

def D1(c: Bool, +S: Nat, +P2: Nat, +P: Nat, +Q: Nat, +e: {Nat.is_lt(S, P2) == c : Bool}, +hbig: {Nat.is_lt(P2, Q) == False{} : Bool})
    -> {Bool.or(Bool.not(Nat.is_lt(nmc(c, S, P2), nm(S, P))), Bool.not(Nat.is_lt(nmc(c, S, P2), Q))) == True{} : Bool}:
  match c:
    case True{}:
      orl(Nat.is_lt(S, nm(S, P)), Bool.not(Nat.is_lt(S, Q)), Nt.le.nlt(nm(S, P), S, nm.l(S, P)))
    case False{}:
      orr(Bool.not(Nat.is_lt(P2, nm(S, P))), Nat.is_lt(P2, Q), hbig)

# Exported: the window os down to os2 (its newest bytes, at least Q of
# them), the member's part at the new floor
def DROPM(+m: Wm.Mp, +os: List<&2, U32>, +os2: List<&2, U32>, +pos: U32, +pos2: U32, +seen: U32, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat},
    +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hat2: {U32.to_nat(pos2) == Pk.lenn(os2) : Nat}, +hbig: {Nat.is_lt(Pk.lenn(os2), Q) == False{} : Bool},
    +h: {Mw.mwm(m, os, Rr.mem_floor(pos, seen), Q) == True{} : Bool})
    -> {Mw.mwm(m, os2, Rr.mem_floor(pos2, seen), Q) == True{} : Bool}:
  +S = U32.to_nat(seen)
  +P = U32.to_nat(pos)
  +P2 = U32.to_nat(pos2)
  +f0 = Rr.mem_floor(pos, seen)
  +f1 = Rr.mem_floor(pos2, seen)
  +hb2 = Equal.trans(Bool, Nat.is_lt(P2, Q), Nat.is_lt(Pk.lenn(os2), Q), False{}, Equal.cong(Nat, Bool, y => Nat.is_lt(y, Q), P2, Pk.lenn(os2), hat2), hbig)
  +c = D1(Nat.is_lt(S, P2), S, P2, P, Q, {==}, hb2)
  +hc = Equal.trans(Bool, Bool.or(Bool.not(Nat.is_lt(Nat.sub(Pk.lenn(os2), U32.to_nat(f1)), Nat.sub(Pk.lenn(os), U32.to_nat(f0)))), Bool.not(Nat.is_lt(Nat.sub(Pk.lenn(os2), U32.to_nat(f1)), Q))),
    Bool.or(Bool.not(Nat.is_lt(nm(S, P2), nm(S, P))), Bool.not(Nat.is_lt(nm(S, P2), Q))), True{},
    Equal.trans(Bool, Bool.or(Bool.not(Nat.is_lt(Nat.sub(Pk.lenn(os2), U32.to_nat(f1)), Nat.sub(Pk.lenn(os), U32.to_nat(f0)))), Bool.not(Nat.is_lt(Nat.sub(Pk.lenn(os2), U32.to_nat(f1)), Q))),
      Bool.or(Bool.not(Nat.is_lt(nm(S, P2), Nat.sub(Pk.lenn(os), U32.to_nat(f0)))), Bool.not(Nat.is_lt(nm(S, P2), Q))),
      Bool.or(Bool.not(Nat.is_lt(nm(S, P2), nm(S, P))), Bool.not(Nat.is_lt(nm(S, P2), Q))),
      Equal.cong(Nat, Bool, x => Bool.or(Bool.not(Nat.is_lt(x, Nat.sub(Pk.lenn(os), U32.to_nat(f0)))), Bool.not(Nat.is_lt(x, Q))), Nat.sub(Pk.lenn(os2), U32.to_nat(f1)), nm(S, P2), FL.len(os2, pos2, seen, hat2)),
      Equal.cong(Nat, Bool, y => Bool.or(Bool.not(Nat.is_lt(nm(S, P2), y)), Bool.not(Nat.is_lt(nm(S, P2), Q))), Nat.sub(Pk.lenn(os), U32.to_nat(f0)), nm(S, P), FL.len(os, pos, seen, hat))),
    c)
  Mw.MWM.ge(m, os, f0, os2, f1, Q, hQ, h, FL.ge(os2, pos2, seen, hat2), hc)

# Exported: a member's start (seen = 0), from its model well formed after
# no history
def STARTM(+m: Wm.Mp, +os: List<&2, U32>, +pos: U32, +Q: Nat, +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +w: {Wm.mwf(m, [], Q) == True{} : Bool})
    -> {Mw.mwm(m, os, Rr.mem_floor(pos, 0), Q) == True{} : Bool}:
  Mw.MWM.nil(m, os, Rr.mem_floor(pos, 0), Q, w, FL.ge(os, pos, 0, hat))

# Another floor
# -------------

# Exported: GI at the floor mfl1, given the member's part for it
def GI.re(+mfl: U32, +mfl1: U32, +xb: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +T: List<&2, Bool>, +Q: Nat, +F: List<&2, U32>, +m: Wm.Mp, +r: Hb.RS, +os: List<&2, U32>, +G: List<&2, U32>, +pos: U32,
    +g: Wh.GI(mfl, xb, z, I, N, eof, T, Q, F, m, r, os, G, pos), +hm: {Mw.mwm(m, os, mfl1, Q) == True{} : Bool}) -> Wh.GI(mfl1, xb, z, I, N, eof, T, Q, F, m, r, os, G, pos):
  match g:
    case (+hi, +g1):
      match g1:
        case (+hP, +g2):
          match g2:
            case (+hV, +g3):
              match g3:
                case (+hp, +g4):
                  match g4:
                    case (+hg, +g5):
                      match g5:
                        case (+hw, +hs):
                          (hi, (hP, (hV, (hp, (hg, (Eh.and.tt(Wm.mwf(m, Lk.lapp(os, G), Q), Mw.mwm(m, os, mfl1, Q), Arr.BP.and.l(Wm.mwf(m, Lk.lapp(os, G), Q), Mw.mwm(m, os, mfl, Q), hw), hm), hs))))))

# Exported: GI's member part
def GI.m(+mfl: U32, +xb: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +T: List<&2, Bool>, +Q: Nat, +F: List<&2, U32>, +m: Wm.Mp, +r: Hb.RS, +os: List<&2, U32>, +G: List<&2, U32>, +pos: U32,
    +g: Wh.GI(mfl, xb, z, I, N, eof, T, Q, F, m, r, os, G, pos)) -> {Mw.mwm(m, os, mfl, Q) == True{} : Bool}:
  match g:
    case (+hi, +g1):
      match g1:
        case (+hP, +g2):
          match g2:
            case (+hV, +g3):
              match g3:
                case (+hp, +g4):
                  match g4:
                    case (+hg, +g5):
                      match g5:
                        case (+hw, +hs):
                          Arr.BP.and.r(Wm.mwf(m, Lk.lapp(os, G), Q), Mw.mwm(m, os, mfl, Q), hw)

# Exported: INV at the floor mfl1
def INV.re(+mfl: U32, +mfl1: U32, +xb: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +T: List<&2, Bool>, +Q: Nat, +F: List<&2, U32>, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp,
    +hI: Ws.INV(mfl, xb, z, I, N, eof, T, Q, F, G, os, pos, s), +hm: {Mw.mwm(Ws.smod(s), os, mfl1, Q) == True{} : Bool}) -> Ws.INV(mfl1, xb, z, I, N, eof, T, Q, F, G, os, pos, s):
  match hI:
    case (+g, +q):
      (GI.re(mfl, mfl1, xb, z, I, N, eof, T, Q, F, Ws.smod(s), Ws.srd(s), os, G, pos, g, hm), q)

# Exported: INV's member part
def INV.m(+mfl: U32, +xb: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +T: List<&2, Bool>, +Q: Nat, +F: List<&2, U32>, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp,
    +hI: Ws.INV(mfl, xb, z, I, N, eof, T, Q, F, G, os, pos, s)) -> {Mw.mwm(Ws.smod(s), os, mfl, Q) == True{} : Bool}:
  match hI:
    case (+g, +q):
      GI.m(mfl, xb, z, I, N, eof, T, Q, F, Ws.smod(s), Ws.srd(s), os, G, pos, g)

# Exported: GI at the floor 0, from any floor's: the window holds the
# whole history or Q bytes of it (gok), so the model is well formed after
# the window alone (whuf's MW0)
def GI.z(+mfl: U32, +xb: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +T: List<&2, Bool>, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +F: List<&2, U32>, +m: Wm.Mp, +r: Hb.RS, +os: List<&2, U32>, +G: List<&2, U32>, +pos: U32,
    +g: Wh.GI(mfl, xb, z, I, N, eof, T, Q, F, m, r, os, G, pos)) -> Wh.GI(0, xb, z, I, N, eof, T, Q, F, m, r, os, G, pos):
  match g:
    case (+hi, +g1):
      match g1:
        case (+hP, +g2):
          match g2:
            case (+hV, +g3):
              match g3:
                case (+hp, +g4):
                  match g4:
                    case (+hg, +g5):
                      match g5:
                        case (+hw, +hs):
                          +w = Arr.BP.and.l(Wm.mwf(m, Lk.lapp(os, G), Q), Mw.mwm(m, os, mfl, Q), hw)
                          (hi, (hP, (hV, (hp, (hg, (Eh.and.tt(Wm.mwf(m, Lk.lapp(os, G), Q), Mw.mwm(m, os, 0, Q), w, Wh.MW0(m, os, G, Q, hQ, hg, w)), hs))))))

# Exported: INV at the floor 0, from any floor's (GI.z)
def INV.z(+mfl: U32, +xb: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +T: List<&2, Bool>, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +F: List<&2, U32>, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp,
    +hI: Ws.INV(mfl, xb, z, I, N, eof, T, Q, F, G, os, pos, s)) -> Ws.INV(0, xb, z, I, N, eof, T, Q, F, G, os, pos, s):
  match hI:
    case (+g, +q):
      (GI.z(mfl, xb, z, I, N, eof, T, Q, hQ, F, Ws.smod(s), Ws.srd(s), os, G, pos, g), q)

# Exported: the member's part at floor 0 kept when the window os goes down
# to os2, still of Q bytes or more (a lane window cut to its newest bytes)
def MWZ.dn(+m: Wm.Mp, +os: List<&2, U32>, +os2: List<&2, U32>, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +hbig: {Nat.is_lt(Pk.lenn(os2), Q) == False{} : Bool},
    +h: {Mw.mwm(m, os, 0, Q) == True{} : Bool}) -> {Mw.mwm(m, os2, 0, Q) == True{} : Bool}:
  +hb = Equal.trans(Bool, Nat.is_lt(Nat.sub(Pk.lenn(os2), U32.to_nat(0)), Q), Nat.is_lt(Pk.lenn(os2), Q), False{}, Equal.cong(Nat, Bool, y => Nat.is_lt(y, Q), Nat.sub(Pk.lenn(os2), U32.to_nat(0)), Pk.lenn(os2), Mw.sub0(Pk.lenn(os2))), hbig)
  Mw.MWM.ge(m, os, 0, os2, 0, Q, hQ, h, Nt.lt0(Pk.lenn(os2)), orr(Bool.not(Nat.is_lt(Nat.sub(Pk.lenn(os2), U32.to_nat(0)), Nat.sub(Pk.lenn(os), U32.to_nat(0)))), Nat.is_lt(Nat.sub(Pk.lenn(os2), U32.to_nat(0)), Q), hb))

# Exported: the history's size as the machine has it is 2^15
def U15() -> {U32.to_nat(32768) == S.p2(15n) : Nat}:
  Equal.trans(Nat, U32.to_nat(32768), Arr.AR.P2(15n), S.p2(15n), Equal.trans(Nat, U32.to_nat(32768), U32.to_nat(Arr.AR.A.pow(15n)), Arr.AR.P2(15n), Equal.cong(U32, Nat, w => U32.to_nat(w), 32768, Arr.AR.A.pow(15n), {==}), Arr.AR.pow.val(15n, {==})), Hl.PP(15n))

def P15(+Q: Nat, +hh: {U32.to_nat(32768) == Q : Nat}) -> {S.p2(15n) == Q : Nat}:
  Equal.trans(Nat, S.p2(15n), U32.to_nat(32768), Q, Equal.sym(Nat, U32.to_nat(32768), S.p2(15n), U15()), hh)

def SAT.c(c: Bool, +S: Nat, +P: Nat, +Q: Nat, +e: {Nat.is_lt(S, P) == c : Bool}, +hS: {S == Q : Nat})
    -> {Bool.or(Bool.not(Nat.is_lt(nmc(c, S, P), P)), Bool.not(Nat.is_lt(nmc(c, S, P), Q))) == True{} : Bool}:
  match c:
    case True{}:
      orr(Bool.not(Nat.is_lt(S, P)), Nat.is_lt(S, Q), (%hS : {Nat.is_lt(S, _) == False{} : Bool}; nlt.self(S)))
    case False{}:
      orl(Nat.is_lt(P, P), Bool.not(Nat.is_lt(P, Q)), nlt.self(P))

# Exported: the member's part at floor 0 is so at the floor of a member
# taken as Q bytes along (seen = 32768: chain.bend's accepted regions)
def SATM(+m: Wm.Mp, +os: List<&2, U32>, +pos: U32, +seen: U32, +Q: Nat, +hS: {U32.to_nat(seen) == Q : Nat}, +hQ: {S.p2(15n) == Q : Nat}, +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat},
    +h: {Mw.mwm(m, os, 0, Q) == True{} : Bool}) -> {Mw.mwm(m, os, Rr.mem_floor(pos, seen), Q) == True{} : Bool}:
  +S = U32.to_nat(seen)
  +P = U32.to_nat(pos)
  +L = Pk.lenn(os)
  +f1 = Rr.mem_floor(pos, seen)
  +c = SAT.c(Nat.is_lt(S, P), S, P, Q, {==}, hS)
  +hc : {Bool.or(Bool.not(Nat.is_lt(Nat.sub(L, U32.to_nat(f1)), Nat.sub(L, U32.to_nat(0)))), Bool.not(Nat.is_lt(Nat.sub(L, U32.to_nat(f1)), Q))) == True{} : Bool} =
    (%Equal.sym(Nat, Nat.sub(L, U32.to_nat(f1)), nm(S, P), FL.len(os, pos, seen, hat)) : {Bool.or(Bool.not(Nat.is_lt(_, Nat.sub(L, U32.to_nat(0)))), Bool.not(Nat.is_lt(_, Q))) == True{} : Bool};
     %Equal.sym(Nat, Nat.sub(L, 0n), L, Mw.sub0(L)) : {Bool.or(Bool.not(Nat.is_lt(nm(S, P), _)), Bool.not(Nat.is_lt(nm(S, P), Q))) == True{} : Bool};
     %hat : {Bool.or(Bool.not(Nat.is_lt(nm(S, P), _)), Bool.not(Nat.is_lt(nm(S, P), Q))) == True{} : Bool};
     c)
  Mw.MWM.ge(m, os, 0, os, f1, Q, hQ, h, FL.ge(os, pos, seen, hat), hc)

# Exported: a history that is well formed has the member's part at floor 0
def MWH(+m: Wm.Mp, +os: List<&2, U32>, +Q: Nat, +hw: {Wm.mwf(m, os, Q) == True{} : Bool}) -> {Mw.mwm(m, os, 0, Q) == True{} : Bool}:
  Mw.MWZ(m, os, Q, Mw.mwf.G(m, os, Mw.hz(Pk.lenn(os)), Q, hw, Equal.trans(Bool, Nat.is_lt(Pk.lenn(Mw.hz(Pk.lenn(os))), Pk.lenn(os)), Nat.is_lt(Pk.lenn(os), Pk.lenn(os)), False{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, Pk.lenn(os)), Pk.lenn(Mw.hz(Pk.lenn(os))), Pk.lenn(os), Mw.hz.len(Pk.lenn(os))), Mw.nlt.self(Pk.lenn(os)))))
