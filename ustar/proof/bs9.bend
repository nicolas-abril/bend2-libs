# head_spec, part 9: names, the scans. A string's bytes at an index
# (SAT, HIS), reversed (SRV); U32 addition below 2^32 (UADD); the
# trailing "/" and "/." count (TK, TKL, TR, TRS: Hd.trail is SPEC's
# trail.go with U32 counts), the last component's length (CL), the last
# slash in a range (SB). U is 2^32, never evaluated (eU).
import Base
import ../SPEC.bend as U
import ../ustar.bend as Ustar
import ../hdr.bend as Hd
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ./bs5.bend as B5
import ./bs7.bend as B7

def LEN(+S: List<&2, U32>) -> Nat:
  List.length(&2, U32, S)

# bytes
# -----

def SAT(s: String, i: Nat) -> {Ustar.sat(s, i) == U.at(BL.str_bytes(s), i) : U32}:
  match s i:
    case SNil{} k:
      {==}
    case SCon{Chr{c}, t} 0n:
      {==}
    case SCon{Chr{c}, t} 1n+p:
      SAT(t, p)

def HIS(s: String, +c: U32) -> {Ustar.head_is(s, c) == U32.is_eq(U.at(BL.str_bytes(s), 0n), c) : Bool}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{d}, t}:
      {==}

def SRV(s: String, +acc: String) -> {BL.str_bytes(Ustar.srev(s, acc)) == List.reverse.go(&2, U32, BL.str_bytes(s), BL.str_bytes(acc)) : List<&2, U32>}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{c}, t}:
      SRV(t, SCon{Chr{c}, acc})

# U32 addition below 2^32
def UADD(+a: U32, +b: U32, +A: Nat, +B: Nat, +ha: {U32.to_nat(a) == A : Nat}, +hb: {U32.to_nat(b) == B : Nat}, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +h: {Nat.is_lt(Nat.add(A, B), U) == True{} : Bool}) -> {U32.to_nat((a + b : U32)) == Nat.add(A, B) : Nat}:
  +e = Nt.uaeq(a, b, A, B, ha, hb)
  +h32 = Nt.to32(Nat.add(A, B), U, Equal.sym(Nat, Arr.C4.Nat.up(32n, 1n), U, eU), h)
  Equal.trans(Nat, U32.to_nat((a + b : U32)), Nat.add(U32.to_nat(a), U32.to_nat(b)), Nat.add(A, B), Arr.BP.U.add(a, b, Nt.lt.sub(Nat.add(U32.to_nat(a), U32.to_nat(b)), Nat.add(A, B), Arr.C4.Nat.up(32n, 1n), e, h32)), e)

# a pick of U32s as a pick of Nats
def PKN(c: Bool, +a: U32, +b: U32, +A: Nat, +B: Nat, +ha: {U32.to_nat(a) == A : Nat}, +hb: {U32.to_nat(b) == B : Nat}) -> {U32.to_nat(Hd.pick(c, a, b)) == U.npick(c, A, B) : Nat}:
  match c:
    case True{}:
      ha
    case False{}:
      hb

# the trailing count
# ------------------

def trm(t: Hd.Tr) -> U.Trail:
  match t:
    case Hd.Tr{r, n, sl}:
      U.Trail{BL.str_bytes(r), U32.to_nat(n), sl}

def TKc(c1: Bool, c2: Bool) -> {U32.to_nat(Hd.pick(c1, 1, Hd.pick(c2, 2, 0))) == U.npick(c1, 1n, U.npick(c2, 2n, 0n)) : Nat}:
  match c1 c2:
    case True{} x:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def TK(r: String) -> {U32.to_nat(Hd.trail_k(r)) == U.trail_k(BL.str_bytes(r)) : Nat}:
  match r:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, t}:
      match t:
        case SNil{}:
          TKc(U32.is_eq(c, 47), Bool.and(U32.is_eq(c, 46), U32.is_eq(0, 47)))
        case SCon{Chr{+d}, u}:
          TKc(U32.is_eq(c, 47), Bool.and(U32.is_eq(c, 46), U32.is_eq(d, 47)))

def NPA(c1: Bool, x: Bool) -> {Nat.is_lt(U.npick(c1, 1n, U.npick(Bool.and(x, False{}), 2n, 0n)), 2n) == True{} : Bool}:
  match c1 x:
    case True{} y:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def NPB(c1: Bool, c2: Bool, +L: Nat) -> {Nat.is_lt(U.npick(c1, 1n, U.npick(c2, 2n, 0n)), 3n+L) == True{} : Bool}:
  match c1 c2:
    case True{} y:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

# the count is at most the length
def TKL(X: List<&2, U32>) -> {Nat.is_lt(U.trail_k(X), 1n+LEN(X)) == True{} : Bool}:
  match X:
    case Nil{}:
      {==}
    case +b <> t:
      match t:
        case Nil{}:
          NPA(U32.is_eq(b, 47), U32.is_eq(b, 46))
        case +c <> +u:
          NPB(U32.is_eq(b, 47), Bool.and(U32.is_eq(b, 46), U32.is_eq(c, 47)), LEN(u))

# dropping K bytes of X (K at most its length) moves K to the count
def DRA(X: List<&2, U32>, K: Nat, +N: Nat, hK: {Nat.is_lt(K, 1n+LEN(X)) == True{} : Bool}) -> {Nat.add(LEN(List.drop(&2, U32, X, K)), Nat.add(K, N)) == Nat.add(LEN(X), N) : Nat}:
  match X K:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+p:
      Nt.lt0.no({Nat.add(LEN(List.drop(&2, U32, [], 1n+p)), Nat.add(1n+p, N)) == Nat.add(LEN([]), N) : Nat}, p, hK)
    case h <> t 0n:
      {==}
    case h <> +t 1n+(+p):
      +D = LEN(List.drop(&2, U32, t, p))
      Equal.trans(Nat, Nat.add(D, 1n+Nat.add(p, N)), 1n+Nat.add(D, Nat.add(p, N)), 1n+Nat.add(LEN(t), N), Arr.C4.Nat.add_succ(D, Nat.add(p, N)),
        Equal.cong(Nat, Nat, z => 1n+z, Nat.add(D, Nat.add(p, N)), Nat.add(LEN(t), N), DRA(t, p, N, hK)))

def TR(fuel: Nat, stop: Bool, +r: String, +n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +sl: Bool, +k: U32, +K: Nat, +hk: {U32.to_nat(k) == K : Nat}, +hK: {Nat.is_lt(K, 1n+LEN(BL.str_bytes(r))) == True{} : Bool}, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +hb: {Nat.is_lt(Nat.add(LEN(BL.str_bytes(r)), N), U) == True{} : Bool}) -> {trm(Hd.trail(fuel, r, n, sl, k, stop)) == U.trail.go(fuel, BL.str_bytes(r), N, sl, K, stop) : U.Trail}:
  match fuel stop:
    case f True{}:
      Equal.cong(Nat, U.Trail, z => U.Trail{BL.str_bytes(r), z, sl}, U32.to_nat(n), N, hn)
    case 0n False{}:
      Equal.cong(Nat, U.Trail, z => U.Trail{BL.str_bytes(r), z, sl}, U32.to_nat(n), N, hn)
    case 1n+p False{}:
      +R = BL.str_bytes(r)
      +r2 = Ustar.sdrop(U32.to_nat(k), r)
      +k2 = Hd.trail_k(r2)
      +R2 = List.drop(&2, U32, R, K)
      +B2 = BL.str_bytes(r2)
      +K2 = U.trail_k(B2)
      +eR = Equal.trans(List<&2, U32>, B2, List.drop(&2, U32, R, U32.to_nat(k)), R2, B5.SDR(U32.to_nat(k), r), Equal.cong(Nat, List<&2, U32>, z => List.drop(&2, U32, R, z), U32.to_nat(k), K, hk))
      +eL = Equal.trans(Nat, Nat.add(LEN(B2), Nat.add(N, K)), Nat.add(LEN(R2), Nat.add(K, N)), Nat.add(LEN(R), N),
        Equal.trans(Nat, Nat.add(LEN(B2), Nat.add(N, K)), Nat.add(LEN(R2), Nat.add(N, K)), Nat.add(LEN(R2), Nat.add(K, N)),
          Equal.cong(List<&2, U32>, Nat, z => Nat.add(LEN(z), Nat.add(N, K)), B2, R2, eR),
          Equal.cong(Nat, Nat, z => Nat.add(LEN(R2), z), Nat.add(N, K), Nat.add(K, N), Nt.add.comm(N, K))),
        DRA(R, K, N, hK))
      +hb2 = Nt.lt.sub(Nat.add(LEN(B2), Nat.add(N, K)), Nat.add(LEN(R), N), U, eL, hb)
      +hn2 = UADD(n, k, N, K, hn, hk, U, eU, Nt.lt.k(LEN(B2), Nat.add(N, K), U, hb2))
      +e0 = B7.UEQ(k2, 0, K2, 0n, TK(r2), {==})
      Equal.trans(U.Trail, trm(Hd.trail(p, r2, (n + k : U32), True{}, k2, U32.is_eq(k2, 0))), trm(Hd.trail(p, r2, (n + k : U32), True{}, k2, Nat.is_eq(K2, 0n))), U.trail.go(p, R2, Nat.add(N, K), True{}, U.trail_k(R2), Nat.is_eq(U.trail_k(R2), 0n)),
        Equal.cong(Bool, U.Trail, z => trm(Hd.trail(p, r2, (n + k : U32), True{}, k2, z)), U32.is_eq(k2, 0), Nat.is_eq(K2, 0n), e0),
        Equal.trans(U.Trail, trm(Hd.trail(p, r2, (n + k : U32), True{}, k2, Nat.is_eq(K2, 0n))), U.trail.go(p, B2, Nat.add(N, K), True{}, K2, Nat.is_eq(K2, 0n)), U.trail.go(p, R2, Nat.add(N, K), True{}, U.trail_k(R2), Nat.is_eq(U.trail_k(R2), 0n)),
          TR(p, Nat.is_eq(K2, 0n), r2, (n + k : U32), Nat.add(N, K), hn2, True{}, k2, K2, TK(r2), TKL(B2), U, eU, hb2),
          Equal.cong(List<&2, U32>, U.Trail, z => U.trail.go(p, z, Nat.add(N, K), True{}, U.trail_k(z), Nat.is_eq(U.trail_k(z), 0n)), B2, R2, eR)))

def TRS(+len: U32, +L: Nat, +hl: {U32.to_nat(len) == L : Nat}, +r: String, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +hb: {Nat.is_lt(LEN(BL.str_bytes(r)), U) == True{} : Bool}) -> {trm(Hd.trail_s(len, r)) == U.trail.go(L, BL.str_bytes(r), 0n, False{}, U.trail_k(BL.str_bytes(r)), Nat.is_eq(U.trail_k(BL.str_bytes(r)), 0n)) : U.Trail}:
  +R = BL.str_bytes(r)
  +k = Hd.trail_k(r)
  +K = U.trail_k(R)
  +hb0 = Nt.lt.sub(Nat.add(LEN(R), 0n), LEN(R), U, Arr.C4.Nat.add_zero(LEN(R)), hb)
  Equal.trans(U.Trail, trm(Hd.trail(U32.to_nat(len), r, 0, False{}, k, U32.is_eq(k, 0))), trm(Hd.trail(U32.to_nat(len), r, 0, False{}, k, Nat.is_eq(K, 0n))), U.trail.go(L, R, 0n, False{}, K, Nat.is_eq(K, 0n)),
    Equal.cong(Bool, U.Trail, z => trm(Hd.trail(U32.to_nat(len), r, 0, False{}, k, z)), U32.is_eq(k, 0), Nat.is_eq(K, 0n), B7.UEQ(k, 0, K, 0n, TK(r), {==})),
    Equal.trans(U.Trail, trm(Hd.trail(U32.to_nat(len), r, 0, False{}, k, Nat.is_eq(K, 0n))), U.trail.go(U32.to_nat(len), R, 0n, False{}, K, Nat.is_eq(K, 0n)), U.trail.go(L, R, 0n, False{}, K, Nat.is_eq(K, 0n)),
      TR(U32.to_nat(len), Nat.is_eq(K, 0n), r, 0, 0n, {==}, False{}, k, K, TK(r), TKL(R), U, eU, hb0),
      Equal.cong(Nat, U.Trail, z => U.trail.go(z, R, 0n, False{}, K, Nat.is_eq(K, 0n)), U32.to_nat(len), L, hl)))

# the last component's length
# ---------------------------

def CL(r: String, stop: Bool, +n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +hb: {Nat.is_lt(Nat.add(LEN(BL.str_bytes(r)), N), U) == True{} : Bool}) -> {U32.to_nat(Hd.comp_len(r, n, stop)) == Nat.add(U.comp_len(BL.str_bytes(r), stop), N) : Nat}:
  match r stop:
    case k True{}:
      hn
    case SNil{} False{}:
      hn
    case SCon{Chr{c}, +t} False{}:
      +T = BL.str_bytes(t)
      +Y = U32.is_eq(U.at(T, 0n), 47)
      +C = U.comp_len(T, Y)
      +h1 = Nt.le.lt(1n+N, 1n+Nat.add(LEN(T), N), U, Nt.le.addl(LEN(T), N), hb)
      +hs = B7.SUC(n, N, hn, U, eU, h1)
      +hbt = Nt.lt.sub(Nat.add(LEN(T), 1n+N), 1n+Nat.add(LEN(T), N), U, Arr.C4.Nat.add_succ(LEN(T), N), hb)
      Equal.trans(Nat, U32.to_nat(Hd.comp_len(t, (n + 1 : U32), Ustar.head_is(t, 47))), U32.to_nat(Hd.comp_len(t, (n + 1 : U32), Y)), 1n+Nat.add(C, N),
        Equal.cong(Bool, Nat, z => U32.to_nat(Hd.comp_len(t, (n + 1 : U32), z)), Ustar.head_is(t, 47), Y, HIS(t, 47)),
        Equal.trans(Nat, U32.to_nat(Hd.comp_len(t, (n + 1 : U32), Y)), Nat.add(C, 1n+N), 1n+Nat.add(C, N),
          CL(t, Y, (n + 1 : U32), 1n+N, hs, U, eU, hbt),
          Arr.C4.Nat.add_succ(C, N)))

# the last slash in [1, k]
# -----------------------

def SB(s: String, +i: U32, +I: Nat, +hi: {U32.to_nat(i) == I : Nat}, +k: U32, +K: Nat, +hk: {U32.to_nat(k) == K : Nat}, +best: U32, +Bs: Nat, +hB: {U32.to_nat(best) == Bs : Nat}, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +hb: {Nat.is_lt(Nat.add(LEN(BL.str_bytes(s)), I), U) == True{} : Bool}) -> {U32.to_nat(Hd.slash_back(s, i, k, best)) == U.slash_back(BL.str_bytes(s), I, K, Bs) : Nat}:
  match s:
    case SNil{}:
      hB
    case SCon{Chr{+c}, +t}:
      +T = BL.str_bytes(t)
      +cH = Bool.and(Bool.and(U32.is_lt(0, i), U32.is_le(i, k)), U32.is_eq(c, 47))
      +cN = Bool.and(Bool.and(Nat.is_lt(0n, I), Nat.is_le(I, K)), U32.is_eq(c, 47))
      +ec = Equal.trans(Bool, cH, Bool.and(Bool.and(Nat.is_lt(0n, I), U32.is_le(i, k)), U32.is_eq(c, 47)), cN,
        Equal.cong(Bool, Bool, z => Bool.and(Bool.and(z, U32.is_le(i, k)), U32.is_eq(c, 47)), U32.is_lt(0, i), Nat.is_lt(0n, I), B7.ULT(0, i, 0n, I, {==}, hi)),
        Equal.cong(Bool, Bool, z => Bool.and(Bool.and(Nat.is_lt(0n, I), z), U32.is_eq(c, 47)), U32.is_le(i, k), Nat.is_le(I, K), B7.ULE(i, k, I, K, hi, hk)))
      +bst = Hd.pick(cN, i, best)
      +h1 = Nt.le.lt(1n+I, 1n+Nat.add(LEN(T), I), U, Nt.le.addl(LEN(T), I), hb)
      +hs = B7.SUC(i, I, hi, U, eU, h1)
      +hbt = Nt.lt.sub(Nat.add(LEN(T), 1n+I), 1n+Nat.add(LEN(T), I), U, Arr.C4.Nat.add_succ(LEN(T), I), hb)
      Equal.trans(Nat, U32.to_nat(Hd.slash_back(t, (i + 1 : U32), k, Hd.pick(cH, i, best))), U32.to_nat(Hd.slash_back(t, (i + 1 : U32), k, bst)), U.slash_back(T, 1n+I, K, U.npick(cN, I, Bs)),
        Equal.cong(Bool, Nat, z => U32.to_nat(Hd.slash_back(t, (i + 1 : U32), k, Hd.pick(z, i, best))), cH, cN, ec),
        SB(t, (i + 1 : U32), 1n+I, hs, k, K, hk, bst, U.npick(cN, I, Bs), PKN(cN, i, best, I, Bs, hi, hB), U, eU, hbt))
