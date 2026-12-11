# SPEC.bend's lists against byte-words' (lists.bend): Base's append,
# length, take, drop over BL.app (LA, LEN, TKA, TK0, DR0, TKX); sums of
# bytes as Nats (sumN: SUMV for SPEC's sum, SSV for ssum); octal digits
# written by octal and read by octn and oct32 (OGA, ONV, OU).
import Base
import ../SPEC.bend as U
import ../ustar.bend as Ustar
import ../../byte-words/lists.bend as BL
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ./tar2.bend as T2

# Lists
# -----

def LA(a: List<&2, U32>, +b: List<&2, U32>) -> {List.append(&2, U32, a, b) == BL.app(a, b) : List<&2, U32>}:
  match a:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      %LA(t, b) : {Con{h, List.append(&2, U32, t, b)} == Con{h, _} : List<&2, U32>}
      {==}

def LEN(a: List<&2, U32>) -> {List.length(&2, U32, a) == Pk.lenn(a) : Nat}:
  match a:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      %LEN(t) : {1n+List.length(&2, U32, t) == 1n+_ : Nat}
      {==}

def TKA(X: List<&2, U32>, +Y: List<&2, U32>, +j: Nat) -> {List.take(&2, U32, BL.app(X, Y), Nat.add(Pk.lenn(X), j)) == BL.app(X, List.take(&2, U32, Y, j)) : List<&2, U32>}:
  match X:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      %TKA(t, Y, j) : {Con{h, List.take(&2, U32, BL.app(t, Y), Nat.add(Pk.lenn(t), j))} == Con{h, _} : List<&2, U32>}
      {==}

def TK0(Y: List<&2, U32>) -> {List.take(&2, U32, Y, 0n) == [] : List<&2, U32>}:
  match Y:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      {==}

def DR0(Y: List<&2, U32>) -> {List.drop(&2, U32, Y, 0n) == Y : List<&2, U32>}:
  match Y:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      {==}

# the first k of X ++ Y, k = |X|
def TKX(+X: List<&2, U32>, +Y: List<&2, U32>) -> {List.take(&2, U32, BL.app(X, Y), Pk.lenn(X)) == X : List<&2, U32>}:
  +L = Pk.lenn(X)
  Equal.trans(List<&2, U32>, List.take(&2, U32, BL.app(X, Y), L), List.take(&2, U32, BL.app(X, Y), Nat.add(L, 0n)), X, Equal.cong(Nat, List<&2, U32>, z => List.take(&2, U32, BL.app(X, Y), z), L, Nat.add(L, 0n), Equal.sym(Nat, Nat.add(L, 0n), L, Arr.C4.Nat.add_zero(L))),
    Equal.trans(List<&2, U32>, List.take(&2, U32, BL.app(X, Y), Nat.add(L, 0n)), BL.app(X, List.take(&2, U32, Y, 0n)), X, TKA(X, Y, 0n),
      Equal.trans(List<&2, U32>, BL.app(X, List.take(&2, U32, Y, 0n)), BL.app(X, []), X, Equal.cong(List<&2, U32>, List<&2, U32>, z => BL.app(X, z), List.take(&2, U32, Y, 0n), [], TK0(Y)), Lk.app.nil(X))))

# Names
# -----

# Sums
# ----

def sumN(bs: List<&2, U32>) -> Nat:
  match bs:
    case Nil{}:
      0n
    case Con{b, t}:
      Nat.add(U32.to_nat(b), sumN(t))

def SNA(X: List<&2, U32>, +Y: List<&2, U32>) -> {sumN(BL.app(X, Y)) == Nat.add(sumN(X), sumN(Y)) : Nat}:
  match X:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.trans(Nat, Nat.add(U32.to_nat(h), sumN(BL.app(t, Y))), Nat.add(U32.to_nat(h), Nat.add(sumN(t), sumN(Y))), Nat.add(Nat.add(U32.to_nat(h), sumN(t)), sumN(Y)), Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(h), z), sumN(BL.app(t, Y)), Nat.add(sumN(t), sumN(Y)), SNA(t, Y)), Equal.sym(Nat, Nat.add(Nat.add(U32.to_nat(h), sumN(t)), sumN(Y)), Nat.add(U32.to_nat(h), Nat.add(sumN(t), sumN(Y))), Arr.C4.Nat.add_assoc(U32.to_nat(h), sumN(t), sumN(Y))))

# a + b below B: b below B
def LTR(+a: Nat, +b: Nat, +B: Nat, +h: {Nat.is_lt(Nat.add(a, b), B) == True{} : Bool}) -> {Nat.is_lt(b, B) == True{} : Bool}:
  Arr.V.Lt.mono(b, a, B, Nt.lt.sub(Nat.add(b, a), Nat.add(a, b), B, Arr.C4.Nat.add_comm(b, a), h))

# SPEC's sum, when it does not wrap (below Bd(D), D a variable: a closed
# 2^32 in a context is expanded when an error prints it)
def SUMV(bs: List<&2, U32>, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hs: {Nat.is_lt(sumN(bs), Lk.Bd(D)) == True{} : Bool}) -> {U32.to_nat(U.sum(bs)) == sumN(bs) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      +ih = SUMV(t, D, h2, LTR(U32.to_nat(b), sumN(t), Lk.Bd(D), hs))
      Lk.uadd(D, h2, b, U.sum(t), U32.to_nat(b), sumN(t), {==}, ih, hs)

# ssum from a, when it does not wrap
def SSV(s: String, +a: U32, +A: Nat, +ha: {U32.to_nat(a) == A : Nat}, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hs: {Nat.is_lt(Nat.add(A, sumN(BL.str_bytes(s))), Lk.Bd(D)) == True{} : Bool}) -> {U32.to_nat(Ustar.ssum(s, a)) == Nat.add(A, sumN(BL.str_bytes(s))) : Nat}:
  match s:
    case SNil{}:
      Equal.trans(Nat, U32.to_nat(a), A, Nat.add(A, 0n), ha, Equal.sym(Nat, Nat.add(A, 0n), A, Arr.C4.Nat.add_zero(A)))
    case SCon{Chr{+c}, +t}:
      +C = U32.to_nat(c)
      +St = sumN(BL.str_bytes(t))
      +eas = Arr.C4.Nat.add_assoc(A, C, St)
      +h3 = Nt.lt.sub(Nat.add(Nat.add(A, C), St), Nat.add(A, Nat.add(C, St)), Lk.Bd(D), eas, hs)
      +e1 = Lk.uadd(D, h2, a, c, A, C, ha, {==}, Arr.V.Lt.mono(Nat.add(A, C), St, Lk.Bd(D), h3))
      Equal.trans(Nat, U32.to_nat(Ustar.ssum(t, (a + c : U32))), Nat.add(Nat.add(A, C), St), Nat.add(A, Nat.add(C, St)), SSV(t, (a + c : U32), Nat.add(A, C), e1, D, h2, h3), eas)

# Octal digits
# ------------

def OGA(X: List<&2, U32>, +Y: List<&2, U32>, +acc: Nat) -> {U.octn.go(BL.app(X, Y), acc) == U.octn.go(Y, U.octn.go(X, acc)) : Nat}:
  match X:
    case Nil{}:
      {==}
    case Con{+d, +t}:
      OGA(t, Y, Nat.add(Nat.mul(acc, 8n), U32.to_nat((d - 48 : U32))))

# v below 8^k: octn reads its k digits back as v
def ONV(k: Nat, +v: U32, +hv: {Nat.is_lt(U32.to_nat(v), T2.E8(k)) == True{} : Bool}) -> {U.octn(BL.str_bytes(Ustar.octal(k, v, SNil{}))) == U32.to_nat(v) : Nat}:
  match k:
    case 0n:
      Equal.sym(Nat, U32.to_nat(v), 0n, Arr.AR.lt1.k(U32.to_nat(v), hv))
    case 1n+(+p):
      +q = (v / 8 : U32)
      +r = (v % 8 : U32)
      +dc = (48 + r : U32)
      +X = Ustar.octal(p, q, SNil{})
      +V = U32.to_nat(v)
      +Qn = U32.to_nat(q)
      +Rn = U32.to_nat(r)
      +ed = T2.d8.eq(v)
      +e8 = T2.mul8(Qn)
      +ed3 = Equal.trans(Nat, Nat.add(Nat.double(Nat.double(Nat.double(Qn))), Rn), Nat.add(Nat.mul(Qn, 8n), Rn), V, Equal.cong(Nat, Nat, z => Nat.add(z, Rn), Nat.double(Nat.double(Nat.double(Qn))), Nat.mul(Qn, 8n), Equal.sym(Nat, Nat.mul(Qn, 8n), Nat.double(Nat.double(Nat.double(Qn))), e8)), ed)
      +hq3 = Arr.V.Lt.mono(Nat.double(Nat.double(Nat.double(Qn))), Rn, Nat.double(Nat.double(Nat.double(T2.E8(p)))), Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.double(Nat.double(Nat.double(Qn))), Rn), Nat.double(Nat.double(Nat.double(T2.E8(p))))), Nat.is_lt(V, Nat.double(Nat.double(Nat.double(T2.E8(p))))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.double(Nat.double(Nat.double(T2.E8(p))))), Nat.add(Nat.double(Nat.double(Nat.double(Qn))), Rn), V, ed3), hv))
      +hq = Equal.trans(Bool, Nat.is_lt(Qn, T2.E8(p)), Nat.is_lt(Nat.double(Nat.double(Nat.double(Qn))), Nat.double(Nat.double(Nat.double(T2.E8(p))))), True{}, Equal.sym(Bool, Nat.is_lt(Nat.double(Nat.double(Nat.double(Qn))), Nat.double(Nat.double(Nat.double(T2.E8(p))))), Nat.is_lt(Qn, T2.E8(p)), T2.dbl3.lt(Qn, T2.E8(p))), hq3)
      +ih = ONV(p, q, hq)
      +eS = Equal.trans(List<&2, U32>, BL.str_bytes(Ustar.octal(p, q, SCon{Chr{dc}, SNil{}})), BL.str_bytes(String.append(X, SCon{Chr{dc}, SNil{}})), BL.app(BL.str_bytes(X), [dc]), Equal.cong(String, List<&2, U32>, s => BL.str_bytes(s), Ustar.octal(p, q, SCon{Chr{dc}, SNil{}}), String.append(X, SCon{Chr{dc}, SNil{}}), T2.OA(p, q, SCon{Chr{dc}, SNil{}})), Lk.sb.app(X, SCon{Chr{dc}, SNil{}}))
      +e1 = Equal.trans(Nat, U.octn.go(BL.str_bytes(Ustar.octal(p, q, SCon{Chr{dc}, SNil{}})), 0n), U.octn.go(BL.app(BL.str_bytes(X), [dc]), 0n), U.octn.go([dc], U.octn(BL.str_bytes(X))), Equal.cong(List<&2, U32>, Nat, l => U.octn.go(l, 0n), BL.str_bytes(Ustar.octal(p, q, SCon{Chr{dc}, SNil{}})), BL.app(BL.str_bytes(X), [dc]), eS), OGA(BL.str_bytes(X), [dc], 0n))
      +e2 = Equal.trans(Nat, Nat.add(Nat.mul(U.octn(BL.str_bytes(X)), 8n), U32.to_nat((dc - 48 : U32))), Nat.add(Nat.mul(Qn, 8n), U32.to_nat((dc - 48 : U32))), Nat.add(Nat.mul(Qn, 8n), Rn), Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(z, 8n), U32.to_nat((dc - 48 : U32))), U.octn(BL.str_bytes(X)), Qn, ih), Equal.cong(U32, Nat, z => Nat.add(Nat.mul(Qn, 8n), U32.to_nat(z)), (dc - 48 : U32), r, T2.dg.sub(v)))
      Equal.trans(Nat, U.octn.go(BL.str_bytes(Ustar.octal(p, q, SCon{Chr{dc}, SNil{}})), 0n), Nat.add(Nat.mul(Qn, 8n), Rn), V, Equal.trans(Nat, U.octn.go(BL.str_bytes(Ustar.octal(p, q, SCon{Chr{dc}, SNil{}})), 0n), U.octn.go([dc], U.octn(BL.str_bytes(X))), Nat.add(Nat.mul(Qn, 8n), Rn), e1, e2), ed)

# oct32 is the reader's digit loop (uall)
def OU(s: String, +acc: U32) -> {U.oct32.go(BL.str_bytes(s), acc) == T2.uall(s, acc) : U32}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      OU(t, (acc * 8 + (c - 48) : U32))
