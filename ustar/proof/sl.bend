# SPEC.bend's lists against byte-words' (lists.bend): Base's append,
# length, take, drop and get over BL.app; a header field past a prefix
# (FLA, FL0); a name's first NUL (NLS, CSN); sums of bytes as Nats (sumN:
# SUMV for SPEC's sum, SSV for ssum); octal digits written by octal and
# read by octn, oct32 and odigits (ONV, OU, ODO).
import Base
import ../SPEC.bend as U
import ../tar.bend as T
import ../ustar.bend as Ustar
import ../../byte-words/lists.bend as BL
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ./tar2.bend as T2
import ./tar3.bend as T3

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

def DRA(X: List<&2, U32>, +Y: List<&2, U32>, +i: Nat) -> {List.drop(&2, U32, BL.app(X, Y), Nat.add(Pk.lenn(X), i)) == List.drop(&2, U32, Y, i) : List<&2, U32>}:
  match X:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      DRA(t, Y, i)

def GTA(X: List<&2, U32>, +Y: List<&2, U32>, +i: Nat) -> {List.get(&2, U32, BL.app(X, Y), Nat.add(Pk.lenn(X), i)) == List.get(&2, U32, Y, i) : Maybe<&2, U32>}:
  match X:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      GTA(t, Y, i)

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

# a field past a prefix X
def FLA(+X: List<&2, U32>, +Y: List<&2, U32>, +i: Nat, +k: Nat) -> {U.field(BL.app(X, Y), Nat.add(Pk.lenn(X), i), k) == U.field(Y, i, k) : List<&2, U32>}:
  Equal.cong(List<&2, U32>, List<&2, U32>, z => List.take(&2, U32, z, k), List.drop(&2, U32, BL.app(X, Y), Nat.add(Pk.lenn(X), i)), List.drop(&2, U32, Y, i), DRA(X, Y, i))

# the same at a position given as a number: X has L bytes
def FLN(+X: List<&2, U32>, +Y: List<&2, U32>, +L: Nat, +hL: {Pk.lenn(X) == L : Nat}, +i: Nat, +k: Nat) -> {U.field(BL.app(X, Y), Nat.add(L, i), k) == U.field(Y, i, k) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, U.field(BL.app(X, Y), Nat.add(L, i), k), U.field(BL.app(X, Y), Nat.add(Pk.lenn(X), i), k), U.field(Y, i, k), Equal.cong(Nat, List<&2, U32>, z => U.field(BL.app(X, Y), Nat.add(z, i), k), L, Pk.lenn(X), Equal.sym(Nat, Pk.lenn(X), L, hL)), FLA(X, Y, i, k))

# the field that is X
def FL0(+X: List<&2, U32>, +Y: List<&2, U32>) -> {U.field(BL.app(X, Y), 0n, Pk.lenn(X)) == X : List<&2, U32>}:
  Equal.trans(List<&2, U32>, List.take(&2, U32, List.drop(&2, U32, BL.app(X, Y), 0n), Pk.lenn(X)), List.take(&2, U32, BL.app(X, Y), Pk.lenn(X)), X, Equal.cong(List<&2, U32>, List<&2, U32>, z => List.take(&2, U32, z, Pk.lenn(X)), List.drop(&2, U32, BL.app(X, Y), 0n), BL.app(X, Y), DR0(BL.app(X, Y))), TKX(X, Y))

def GTN(+X: List<&2, U32>, +Y: List<&2, U32>, +L: Nat, +hL: {Pk.lenn(X) == L : Nat}, +i: Nat) -> {List.get(&2, U32, BL.app(X, Y), Nat.add(L, i)) == List.get(&2, U32, Y, i) : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, List.get(&2, U32, BL.app(X, Y), Nat.add(L, i)), List.get(&2, U32, BL.app(X, Y), Nat.add(Pk.lenn(X), i)), List.get(&2, U32, Y, i), Equal.cong(Nat, Maybe<&2, U32>, z => List.get(&2, U32, BL.app(X, Y), Nat.add(z, i)), L, Pk.lenn(X), Equal.sym(Nat, Pk.lenn(X), L, hL)), GTA(X, Y, i))

def DRN(+X: List<&2, U32>, +Y: List<&2, U32>, +L: Nat, +hL: {Pk.lenn(X) == L : Nat}, +i: Nat) -> {List.drop(&2, U32, BL.app(X, Y), Nat.add(L, i)) == List.drop(&2, U32, Y, i) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, List.drop(&2, U32, BL.app(X, Y), Nat.add(L, i)), List.drop(&2, U32, BL.app(X, Y), Nat.add(Pk.lenn(X), i)), List.drop(&2, U32, Y, i), Equal.cong(Nat, List<&2, U32>, z => List.drop(&2, U32, BL.app(X, Y), Nat.add(z, i)), L, Pk.lenn(X), Equal.sym(Nat, Pk.lenn(X), L, hL)), DRA(X, Y, i))

def TKN(+X: List<&2, U32>, +Y: List<&2, U32>, +L: Nat, +hL: {Pk.lenn(X) == L : Nat}, +j: Nat) -> {List.take(&2, U32, BL.app(X, Y), Nat.add(L, j)) == BL.app(X, List.take(&2, U32, Y, j)) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, List.take(&2, U32, BL.app(X, Y), Nat.add(L, j)), List.take(&2, U32, BL.app(X, Y), Nat.add(Pk.lenn(X), j)), BL.app(X, List.take(&2, U32, Y, j)), Equal.cong(Nat, List<&2, U32>, z => List.take(&2, U32, BL.app(X, Y), Nat.add(z, j)), L, Pk.lenn(X), Equal.sym(Nat, Pk.lenn(X), L, hL)), TKA(X, Y, j))

# Names
# -----

# a name without NUL: its first NUL is past it
def NLS(s: String, +Z: List<&2, U32>, +h: {T.nchars_ok(s) == True{} : Bool}) -> {U.nul_at(BL.app(BL.str_bytes(s), Z)) == Nat.add(Pk.lenn(BL.str_bytes(s)), U.nul_at(Z)) : Nat}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      +A = Bool.and(U32.is_lt(0, c), U32.is_lt(c, 256))
      +ha = Arr.BP.and.l(A, T.nchars_ok(t), h)
      +ht = Arr.BP.and.r(A, T.nchars_ok(t), h)
      +hz = T3.ne0(c, Arr.BP.and.l(U32.is_lt(0, c), U32.is_lt(c, 256), ha))
      %Equal.sym(Bool, U32.is_eq(c, 0), False{}, hz) : {U.nul_at.if(_, U.nul_at(BL.app(BL.str_bytes(t), Z))) == 1n+Nat.add(Pk.lenn(BL.str_bytes(t)), U.nul_at(Z)) : Nat}
      %NLS(t, Z, ht) : {1n+U.nul_at(BL.app(BL.str_bytes(t), Z)) == 1n+_ : Nat}
      {==}

# NULs, then s whose first byte is a NUL (or nothing)
def NZF(k: Nat, +s: String, +h: {U.nul_at(BL.str_bytes(s)) == 0n : Nat}) -> {U.nul_at(BL.str_bytes(Ustar.sfill(k, 0, s))) == 0n : Nat}:
  match k:
    case 0n:
      h
    case 1n+(+p):
      NZF(p, SCon{Chr{0}, s}, {==})

# the cstr of X ++ Z with X NUL-free and Z starting with a NUL (or empty)
def CSA(+s: String, +Z: List<&2, U32>, +h: {T.nchars_ok(s) == True{} : Bool}, +hz: {U.nul_at(Z) == 0n : Nat}) -> {U.cstr(BL.app(BL.str_bytes(s), Z)) == BL.str_bytes(s) : List<&2, U32>}:
  +X = BL.str_bytes(s)
  +L = Pk.lenn(X)
  +en = Equal.trans(Nat, U.nul_at(BL.app(X, Z)), Nat.add(L, U.nul_at(Z)), Nat.add(L, 0n), NLS(s, Z, h), Equal.cong(Nat, Nat, z => Nat.add(L, z), U.nul_at(Z), 0n, hz))
  Equal.trans(List<&2, U32>, List.take(&2, U32, BL.app(X, Z), U.nul_at(BL.app(X, Z))), List.take(&2, U32, BL.app(X, Z), Nat.add(L, 0n)), X, Equal.cong(Nat, List<&2, U32>, z => List.take(&2, U32, BL.app(X, Z), z), U.nul_at(BL.app(X, Z)), Nat.add(L, 0n), en),
    Equal.trans(List<&2, U32>, List.take(&2, U32, BL.app(X, Z), Nat.add(L, 0n)), List.take(&2, U32, BL.app(X, Z), L), X, Equal.cong(Nat, List<&2, U32>, z => List.take(&2, U32, BL.app(X, Z), z), Nat.add(L, 0n), L, Arr.C4.Nat.add_zero(L)), TKX(X, Z)))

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

# a string of bytes sums to at most 255 a byte
def SNB(s: String, +h: {BL.chars_ok(s) == True{} : Bool}) -> {Nat.is_lt(sumN(BL.str_bytes(s)), 1n+Nat.mul(String.length(s), 255n)) == True{} : Bool}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      +hc = Nt.u.lt(c, 256, Arr.BP.and.l(U32.is_lt(c, 256), BL.chars_ok(t), h))
      Nt.add.le(U32.to_nat(c), sumN(BL.str_bytes(t)), 255n, Nat.mul(String.length(t), 255n), hc, SNB(t, Arr.BP.and.r(U32.is_lt(c, 256), BL.chars_ok(t), h)))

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

def OD.k(R: Nat, +r: U32, +hr: {U32.to_nat(r) == R : Nat}, hR: {Nat.is_lt(R, 8n) == True{} : Bool}) -> {U.is_odigit((48 + r : U32)) == True{} : Bool}:
  match R:
    case 0n:
      %Equal.sym(U32, r, 0, Nt.uinj(r, 0, hr)) : {U.is_odigit((48 + _ : U32)) == True{} : Bool}
      {==}
    case 1n+(+R1):
      match R1:
        case 0n:
          %Equal.sym(U32, r, 1, Nt.uinj(r, 1, hr)) : {U.is_odigit((48 + _ : U32)) == True{} : Bool}
          {==}
        case 1n+(+R2):
          match R2:
            case 0n:
              %Equal.sym(U32, r, 2, Nt.uinj(r, 2, hr)) : {U.is_odigit((48 + _ : U32)) == True{} : Bool}
              {==}
            case 1n+(+R3):
              match R3:
                case 0n:
                  %Equal.sym(U32, r, 3, Nt.uinj(r, 3, hr)) : {U.is_odigit((48 + _ : U32)) == True{} : Bool}
                  {==}
                case 1n+(+R4):
                  match R4:
                    case 0n:
                      %Equal.sym(U32, r, 4, Nt.uinj(r, 4, hr)) : {U.is_odigit((48 + _ : U32)) == True{} : Bool}
                      {==}
                    case 1n+(+R5):
                      match R5:
                        case 0n:
                          %Equal.sym(U32, r, 5, Nt.uinj(r, 5, hr)) : {U.is_odigit((48 + _ : U32)) == True{} : Bool}
                          {==}
                        case 1n+(+R6):
                          match R6:
                            case 0n:
                              %Equal.sym(U32, r, 6, Nt.uinj(r, 6, hr)) : {U.is_odigit((48 + _ : U32)) == True{} : Bool}
                              {==}
                            case 1n+(+R7):
                              match R7:
                                case 0n:
                                  %Equal.sym(U32, r, 7, Nt.uinj(r, 7, hr)) : {U.is_odigit((48 + _ : U32)) == True{} : Bool}
                                  {==}
                                case 1n+(+R8):
                                  Arr.C1.Bool.clash.ft({U.is_odigit((48 + r : U32)) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(R8, 0n), True{}, Equal.sym(Bool, Nat.is_lt(R8, 0n), False{}, Arr.V.Lt.no0(R8)), hR))

def OD(+v: U32) -> {U.is_odigit((48 + v % 8 : U32)) == True{} : Bool}:
  OD.k(U32.to_nat((v % 8 : U32)), (v % 8 : U32), {==}, T2.d8.lt(v))

# octal's digits are octal digits
def ODG(k: Nat, +v: U32, +s: String, +h: {U.odigits(BL.str_bytes(s)) == True{} : Bool}) -> {U.odigits(BL.str_bytes(Ustar.octal(k, v, s))) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n+(+p):
      +dc = (48 + v % 8 : U32)
      ODG(p, (v / 8 : U32), SCon{Chr{dc}, s}, Arr.BP.and.mk(U.is_odigit(dc), U.odigits(BL.str_bytes(s)), OD(v), h))
