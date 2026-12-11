# head_spec, part 10: what entry_name needs. U32 subtraction without a
# wrap (USUB), picks as min (MINP), min/sub/add bounds, the lengths of
# take, drop, reverse, comp_len and slash_back's result (CLL, SBLE), the
# trailing count's invariant (TRI: the rest's length plus the count is
# kept), the pick of index + 1 after a slash (PEL, PELE).
import Base
import ../SPEC.bend as U
import ../ustar.bend as Ustar
import ../hdr.bend as Hd
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ./bs5.bend as B5
import ./bs7.bend as B7
import ./bs9.bend as B9

def LEN(+S: List<&2, U32>) -> Nat:
  List.length(&2, U32, S)

# arithmetic
# ----------

def USUB(+a: U32, +b: U32, +A: Nat, +B: Nat, +ha: {U32.to_nat(a) == A : Nat}, +hb: {U32.to_nat(b) == B : Nat}, +h: {Nat.is_lt(A, B) == False{} : Bool}) -> {U32.to_nat((a - b : U32)) == Nat.sub(A, B) : Nat}:
  +h2 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), Nat.is_lt(A, B), False{},
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), Nat.is_lt(A, U32.to_nat(b)), Nat.is_lt(A, B), Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(b)), U32.to_nat(a), A, ha), Equal.cong(Nat, Bool, z => Nat.is_lt(A, z), U32.to_nat(b), B, hb)), h)
  Equal.trans(Nat, U32.to_nat((a - b : U32)), Nat.sub(U32.to_nat(a), U32.to_nat(b)), Nat.sub(A, B), Arr.BP.U.sub(a, b, h2),
    Equal.trans(Nat, Nat.sub(U32.to_nat(a), U32.to_nat(b)), Nat.sub(A, U32.to_nat(b)), Nat.sub(A, B), Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(b)), U32.to_nat(a), A, ha), Equal.cong(Nat, Nat, z => Nat.sub(A, z), U32.to_nat(b), B, hb)))

def NPS(c: Bool, +a: Nat, +b: Nat) -> {U.npick(c, 1n+a, 1n+b) == 1n+U.npick(c, a, b) : Nat}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def MINP(a: Nat, b: Nat) -> {U.npick(Nat.is_lt(a, b), a, b) == Nat.min(a, b) : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+(+q):
      {==}
    case 1n+(+p) 0n:
      {==}
    case 1n+(+p) 1n+(+q):
      Equal.trans(Nat, U.npick(Nat.is_lt(p, q), 1n+p, 1n+q), 1n+U.npick(Nat.is_lt(p, q), p, q), 1n+Nat.min(p, q), NPS(Nat.is_lt(p, q), p, q), Equal.cong(Nat, Nat, z => 1n+z, U.npick(Nat.is_lt(p, q), p, q), Nat.min(p, q), MINP(p, q)))

# a U32 pick read as min
def UMIN(+a: U32, +b: U32, +A: Nat, +B: Nat, +ha: {U32.to_nat(a) == A : Nat}, +hb: {U32.to_nat(b) == B : Nat}) -> {U32.to_nat(Hd.pick(U32.is_lt(a, b), a, b)) == Nat.min(A, B) : Nat}:
  Equal.trans(Nat, U32.to_nat(Hd.pick(U32.is_lt(a, b), a, b)), U32.to_nat(Hd.pick(Nat.is_lt(A, B), a, b)), Nat.min(A, B),
    Equal.cong(Bool, Nat, z => U32.to_nat(Hd.pick(z, a, b)), U32.is_lt(a, b), Nat.is_lt(A, B), B7.ULT(a, b, A, B, ha, hb)),
    Equal.trans(Nat, U32.to_nat(Hd.pick(Nat.is_lt(A, B), a, b)), U.npick(Nat.is_lt(A, B), A, B), Nat.min(A, B), B9.PKN(Nat.is_lt(A, B), a, b, A, B, ha, hb), MINP(A, B)))

def MINGE(x: Nat, a: Nat, b: Nat, h1: {Nat.is_lt(x, 1n+a) == True{} : Bool}, h2: {Nat.is_lt(x, 1n+b) == True{} : Bool}) -> {Nat.is_lt(x, 1n+Nat.min(a, b)) == True{} : Bool}:
  match x a b:
    case 0n p q:
      {==}
    case 1n+(+y) 0n q:
      Nt.lt0.no({Nat.is_lt(1n+y, 1n+Nat.min(0n, q)) == True{} : Bool}, y, h1)
    case 1n+(+y) 1n+(+p) 0n:
      Nt.lt0.no({Nat.is_lt(1n+y, 1n+Nat.min(1n+p, 0n)) == True{} : Bool}, y, h2)
    case 1n+(+y) 1n+(+p) 1n+(+q):
      MINGE(y, p, q, h1, h2)

def MINL2(a: Nat, b: Nat) -> {Nat.is_lt(Nat.min(a, b), 1n+b) == True{} : Bool}:
  match a b:
    case 0n q:
      {==}
    case 1n+(+p) 0n:
      {==}
    case 1n+(+p) 1n+(+q):
      MINL2(p, q)

def SUBLE(a: Nat, b: Nat) -> {Nat.is_lt(Nat.sub(a, b), 1n+a) == True{} : Bool}:
  match a b:
    case 0n q:
      {==}
    case 1n+(+p) 0n:
      Nt.lt.self2(1n+p)
    case 1n+(+p) 1n+(+q):
      Nt.lt.succ(Nat.sub(p, q), 1n+p, SUBLE(p, q))

def SUBLE2(a: Nat, b: Nat, +c: Nat, h: {Nat.is_lt(a, 1n+Nat.add(b, c)) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(a, b), 1n+c) == True{} : Bool}:
  match a b:
    case 0n q:
      {==}
    case 1n+(+p) 0n:
      h
    case 1n+(+p) 1n+(+q):
      SUBLE2(p, q, c, h)

def Lk0(X: Nat) -> {Nat.sub(X, 0n) == X : Nat}:
  match X:
    case 0n:
      {==}
    case 1n+(+p):
      {==}

def SUBA(D: Nat, +X: Nat) -> {Nat.sub(Nat.add(D, X), D) == X : Nat}:
  match D:
    case 0n:
      Lk0(X)
    case 1n+(+p):
      SUBA(p, X)

def ADDGE(D: Nat, +X: Nat) -> {Nat.is_lt(Nat.add(D, X), D) == False{} : Bool}:
  match D:
    case 0n:
      Nt.lt0(X)
    case 1n+(+p):
      ADDGE(p, X)

# a <= M and b <= 512 (or the other way) with 512 + M below U
def BNDa(+a: Nat, +b: Nat, +M: Nat, +U: Nat, +ha: {Nat.is_lt(a, 513n) == True{} : Bool}, +hb: {Nat.is_lt(b, 1n+M) == True{} : Bool}, +hW: {Nat.is_lt(Nat.add(512n, M), U) == True{} : Bool}) -> {Nat.is_lt(Nat.add(a, b), U) == True{} : Bool}:
  Nt.lelt(Nat.add(a, b), Nat.add(512n, M), U, Nt.add.le(a, b, 512n, M, ha, hb), hW)

def BNDb(+a: Nat, +b: Nat, +M: Nat, +U: Nat, +ha: {Nat.is_lt(a, 1n+M) == True{} : Bool}, +hb: {Nat.is_lt(b, 513n) == True{} : Bool}, +hW: {Nat.is_lt(Nat.add(512n, M), U) == True{} : Bool}) -> {Nat.is_lt(Nat.add(a, b), U) == True{} : Bool}:
  Nt.lt.sub(Nat.add(a, b), Nat.add(b, a), U, Nt.add.comm(a, b), BNDa(b, a, M, U, hb, ha, hW))

# x <= M is below U
def BNDM(+x: Nat, +M: Nat, +U: Nat, +h: {Nat.is_lt(x, 1n+M) == True{} : Bool}, +hW: {Nat.is_lt(Nat.add(512n, M), U) == True{} : Bool}) -> {Nat.is_lt(x, U) == True{} : Bool}:
  Nt.lelt(x, M, U, h, Nt.lt.k(512n, M, U, hW))

# lengths
# -------

def TKN(X: List<&2, U32>, n: Nat) -> {Nat.is_lt(LEN(List.take(&2, U32, X, n)), 1n+n) == True{} : Bool}:
  match X n:
    case Nil{} k:
      {==}
    case +h <> +t 0n:
      {==}
    case +h <> +t 1n+(+p):
      TKN(t, p)

def TKLEN(X: List<&2, U32>, n: Nat, h: {Nat.is_lt(n, 1n+LEN(X)) == True{} : Bool}) -> {LEN(List.take(&2, U32, X, n)) == n : Nat}:
  match X n:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+(+p):
      Nt.lt0.no({LEN(List.take(&2, U32, [], 1n+p)) == 1n+p : Nat}, p, h)
    case +b <> +t 0n:
      {==}
    case +b <> +t 1n+(+p):
      Equal.cong(Nat, Nat, z => 1n+z, LEN(List.take(&2, U32, t, p)), p, TKLEN(t, p, h))

def DRLE(X: List<&2, U32>, n: Nat) -> {Nat.is_lt(LEN(List.drop(&2, U32, X, n)), 1n+LEN(X)) == True{} : Bool}:
  match X n:
    case Nil{} k:
      {==}
    case +h <> +t 0n:
      Nt.lt.self2(LEN(h <> t))
    case +h <> +t 1n+(+p):
      Nt.lt.succ(LEN(List.drop(&2, U32, t, p)), 1n+LEN(t), DRLE(t, p))

def RVL(X: List<&2, U32>, +A: List<&2, U32>) -> {LEN(List.reverse.go(&2, U32, X, A)) == Nat.add(LEN(X), LEN(A)) : Nat}:
  match X:
    case Nil{}:
      {==}
    case +h <> +t:
      Equal.trans(Nat, LEN(List.reverse.go(&2, U32, t, h <> A)), Nat.add(LEN(t), 1n+LEN(A)), 1n+Nat.add(LEN(t), LEN(A)), RVL(t, h <> A), Arr.C4.Nat.add_succ(LEN(t), LEN(A)))

def CLL(X: List<&2, U32>, stop: Bool) -> {Nat.is_lt(U.comp_len(X, stop), 1n+LEN(X)) == True{} : Bool}:
  match X stop:
    case Y True{}:
      {==}
    case Nil{} False{}:
      {==}
    case +c <> +t False{}:
      CLL(t, U32.is_eq(U.at(t, 0n), 47))

# slash_back's result is at most k when best is
def SBLc(x: Bool, c2: Bool, y: Bool, +I: Nat, +K: Nat, +Bs: Nat, +e2: {Nat.is_le(I, K) == c2 : Bool}, +hB: {Nat.is_lt(Bs, 1n+K) == True{} : Bool}) -> {Nat.is_lt(U.npick(Bool.and(Bool.and(x, c2), y), I, Bs), 1n+K) == True{} : Bool}:
  match x c2 y:
    case False{} q z:
      hB
    case True{} False{} z:
      hB
    case True{} True{} False{}:
      hB
    case True{} True{} True{}:
      Equal.trans(Bool, Nat.is_lt(I, 1n+K), Nat.is_le(I, K), True{}, Equal.sym(Bool, Nat.is_le(I, K), Nat.is_lt(I, 1n+K), B7.NLT1(I, K)), e2)

def SBLE(S: List<&2, U32>, +I: Nat, +K: Nat, +Bs: Nat, +hB: {Nat.is_lt(Bs, 1n+K) == True{} : Bool}) -> {Nat.is_lt(U.slash_back(S, I, K, Bs), 1n+K) == True{} : Bool}:
  match S:
    case Nil{}:
      hB
    case +c <> +t:
      SBLE(t, 1n+I, K, U.npick(Bool.and(Bool.and(Nat.is_lt(0n, I), Nat.is_le(I, K)), U32.is_eq(c, 47)), I, Bs), SBLc(Nat.is_lt(0n, I), Nat.is_le(I, K), U32.is_eq(c, 47), I, K, Bs, {==}, hB))

# the trailing count's invariant
# ------------------------------

def trn(t: U.Trail) -> Nat:
  match t:
    case U.Trail{r, n, sl}:
      n

def trr(t: U.Trail) -> List<&2, U32>:
  match t:
    case U.Trail{r, n, sl}:
      r

def TRI(fuel: Nat, stop: Bool, +R: List<&2, U32>, +N: Nat, +sl: Bool, +K: Nat, +hK: {Nat.is_lt(K, 1n+LEN(R)) == True{} : Bool}) -> {Nat.add(LEN(trr(U.trail.go(fuel, R, N, sl, K, stop))), trn(U.trail.go(fuel, R, N, sl, K, stop))) == Nat.add(LEN(R), N) : Nat}:
  match fuel stop:
    case f True{}:
      {==}
    case 0n False{}:
      {==}
    case 1n+(+p) False{}:
      +R2 = List.drop(&2, U32, R, K)
      +K2 = U.trail_k(R2)
      +G = U.trail.go(p, R2, Nat.add(N, K), True{}, K2, Nat.is_eq(K2, 0n))
      Equal.trans(Nat, Nat.add(LEN(trr(G)), trn(G)), Nat.add(LEN(R2), Nat.add(N, K)), Nat.add(LEN(R), N),
        TRI(p, Nat.is_eq(K2, 0n), R2, Nat.add(N, K), True{}, K2, B9.TKL(R2)),
        Equal.trans(Nat, Nat.add(LEN(R2), Nat.add(N, K)), Nat.add(LEN(R2), Nat.add(K, N)), Nat.add(LEN(R), N),
          Equal.cong(Nat, Nat, z => Nat.add(LEN(R2), z), Nat.add(N, K), Nat.add(K, N), Nt.add.comm(N, K)),
          B9.DRA(R, K, N, hK)))

# index + 1 after a slash
# -----------------------

def PELc(c: Bool, +y: Bool, +a: U32, +A: Nat, +ha: {U32.to_nat(a) == A : Nat}, +F: Nat, +hc: {Nat.is_lt(A, F) == c : Bool}, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +hF: {Nat.is_lt(F, U) == True{} : Bool}) -> {U32.to_nat(Hd.pick(Bool.and(c, y), (a + 1 : U32), a)) == U.npick(Bool.and(c, y), 1n+A, A) : Nat}:
  match c:
    case False{}:
      ha
    case True{}:
      B9.PKN(y, (a + 1 : U32), a, 1n+A, A, B7.SUC(a, A, ha, U, eU, Nt.lt.st(A, F, U, hc, hF)), ha)

def PEL(+a: U32, +A: Nat, +ha: {U32.to_nat(a) == A : Nat}, +f: U32, +F: Nat, +hf: {U32.to_nat(f) == F : Nat}, +w: String, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +hF: {Nat.is_lt(F, U) == True{} : Bool}) -> {U32.to_nat(Hd.pick(Bool.and(U32.is_lt(a, f), U32.is_eq(Hd.at(w, a), 47)), (a + 1 : U32), a)) == U.npick(Bool.and(Nat.is_lt(A, F), U32.is_eq(U.at(BL.str_bytes(w), A), 47)), 1n+A, A) : Nat}:
  +W = BL.str_bytes(w)
  +y = U32.is_eq(U.at(W, A), 47)
  +ey = Equal.trans(U32, Hd.at(w, a), U.at(W, U32.to_nat(a)), U.at(W, A), B9.SAT(w, U32.to_nat(a)), Equal.cong(Nat, U32, z => U.at(W, z), U32.to_nat(a), A, ha))
  Equal.trans(Nat, U32.to_nat(Hd.pick(Bool.and(U32.is_lt(a, f), U32.is_eq(Hd.at(w, a), 47)), (a + 1 : U32), a)), U32.to_nat(Hd.pick(Bool.and(Nat.is_lt(A, F), y), (a + 1 : U32), a)), U.npick(Bool.and(Nat.is_lt(A, F), y), 1n+A, A),
    Equal.trans(Nat, U32.to_nat(Hd.pick(Bool.and(U32.is_lt(a, f), U32.is_eq(Hd.at(w, a), 47)), (a + 1 : U32), a)), U32.to_nat(Hd.pick(Bool.and(Nat.is_lt(A, F), U32.is_eq(Hd.at(w, a), 47)), (a + 1 : U32), a)), U32.to_nat(Hd.pick(Bool.and(Nat.is_lt(A, F), y), (a + 1 : U32), a)),
      Equal.cong(Bool, Nat, z => U32.to_nat(Hd.pick(Bool.and(z, U32.is_eq(Hd.at(w, a), 47)), (a + 1 : U32), a)), U32.is_lt(a, f), Nat.is_lt(A, F), B7.ULT(a, f, A, F, ha, hf)),
      Equal.cong(U32, Nat, z => U32.to_nat(Hd.pick(Bool.and(Nat.is_lt(A, F), U32.is_eq(z, 47)), (a + 1 : U32), a)), Hd.at(w, a), U.at(W, A), ey)),
    PELc(Nat.is_lt(A, F), y, a, A, ha, F, {==}, U, eU, hF))

# the result is at most F when A is
def PELEc(c: Bool, +y: Bool, +A: Nat, +F: Nat, +hc: {Nat.is_lt(A, F) == c : Bool}, +hA: {Nat.is_lt(A, 1n+F) == True{} : Bool}) -> {Nat.is_lt(U.npick(Bool.and(c, y), 1n+A, A), 1n+F) == True{} : Bool}:
  match c y:
    case False{} z:
      hA
    case True{} False{}:
      hA
    case True{} True{}:
      hc

def PELE(+y: Bool, +A: Nat, +F: Nat, +hA: {Nat.is_lt(A, 1n+F) == True{} : Bool}) -> {Nat.is_lt(U.npick(Bool.and(Nat.is_lt(A, F), y), 1n+A, A), 1n+F) == True{} : Bool}:
  PELEc(Nat.is_lt(A, F), y, A, F, {==}, hA)

# a Bool.pick of U32s as a pick of Nats
def PKB(c: Bool, +a: U32, +b: U32, +A: Nat, +B: Nat, +ha: {U32.to_nat(a) == A : Nat}, +hb: {U32.to_nat(b) == B : Nat}) -> {U32.to_nat(Bool.pick(U32, c, a, b)) == U.npick(c, A, B) : Nat}:
  match c:
    case True{}:
      ha
    case False{}:
      hb

# the room for the file name
def SL0(ns: Bool, ins: Bool) -> {U32.to_nat((Hd.pick(ns, 97, 98) - Hd.pick(ins, 11, 0) : U32)) == Nat.sub(U.npick(ns, 97n, 98n), U.npick(ins, 11n, 0n)) : Nat}:
  match ns ins:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def SL0B(ns: Bool, ins: Bool) -> {Nat.is_lt(Nat.sub(U.npick(ns, 97n, 98n), U.npick(ins, 11n, 0n)), 513n) == True{} : Bool}:
  match ns ins:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def PXS(ins: Bool) -> {BL.str_bytes(Hd.pick_s(ins, "PaxHeader/", "")) == U.bpick(ins, U.PAXHEADER(), []) : List<&2, U32>}:
  match ins:
    case True{}:
      {==}
    case False{}:
      {==}

def SLS(ns: Bool) -> {BL.str_bytes(Hd.pick_s(ns, "/", "")) == U.bpick(ns, [47], []) : List<&2, U32>}:
  match ns:
    case True{}:
      {==}
    case False{}:
      {==}
