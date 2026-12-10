# Sizes in decimal: undec (the reader's size= value, into a U64) reads
# decimal digits as decn does while the value stays below 2^64 (UDS): each
# step's 10 acc + d is 2, 4, 8, 10 acc, then + d (M10), each sum within
# 2^64, so no carry (CARF) and every add is the Nat sum (ADDF).
import Base
import ../ustar.bend as Ustar
import ../SPEC.bend as U
import ../../u64/u64.bend as U64
import ../../u64/PROOF.bend as UP
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ./px.bend as PX
import ./dg.bend as DG

# 10 a as undec builds it
# ----------------------

def DD(a: Nat) -> {Nat.add(Nat.double(Nat.double(Nat.double(a))), Nat.double(a)) == Nat.mul(a, 10n) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      +X = Nat.double(Nat.double(Nat.double(p)))
      +Y = Nat.double(p)
      +e2 = Equal.trans(Nat, Nat.add(X, 2n+Y), 1n+Nat.add(X, 1n+Y), 2n+Nat.add(X, Y), Arr.C4.Nat.add_succ(X, 1n+Y), Equal.cong(Nat, Nat, z => 1n+z, Nat.add(X, 1n+Y), 1n+Nat.add(X, Y), Arr.C4.Nat.add_succ(X, Y)))
      Equal.trans(Nat, 8n+Nat.add(X, 2n+Y), 10n+Nat.add(X, Y), 10n+Nat.mul(p, 10n), Equal.cong(Nat, Nat, z => 8n+z, Nat.add(X, 2n+Y), 2n+Nat.add(X, Y), e2), Equal.cong(Nat, Nat, z => 10n+z, Nat.add(X, Y), Nat.mul(p, 10n), DD(p)))

def s2(+a: Nat) -> Nat:
  Nat.add(a, a)

def s4(+a: Nat) -> Nat:
  Nat.add(s2(a), s2(a))

def s8(+a: Nat) -> Nat:
  Nat.add(s4(a), s4(a))

def s10(+a: Nat) -> Nat:
  Nat.add(s8(a), s2(a))

def M10(+a: Nat) -> {s10(a) == Nat.mul(a, 10n) : Nat}:
  +e2 = Equal.sym(Nat, Nat.double(a), Nat.add(a, a), Nt.dbl.add(a))
  +e4 = Equal.trans(Nat, s4(a), Nat.add(Nat.double(a), Nat.double(a)), Nat.double(Nat.double(a)), Equal.cong(Nat, Nat, z => Nat.add(z, z), s2(a), Nat.double(a), e2), Equal.sym(Nat, Nat.double(Nat.double(a)), Nat.add(Nat.double(a), Nat.double(a)), Nt.dbl.add(Nat.double(a))))
  +e8 = Equal.trans(Nat, s8(a), Nat.add(Nat.double(Nat.double(a)), Nat.double(Nat.double(a))), Nat.double(Nat.double(Nat.double(a))), Equal.cong(Nat, Nat, z => Nat.add(z, z), s4(a), Nat.double(Nat.double(a)), e4), Equal.sym(Nat, Nat.double(Nat.double(Nat.double(a))), Nat.add(Nat.double(Nat.double(a)), Nat.double(Nat.double(a))), Nt.dbl.add(Nat.double(Nat.double(a)))))
  Equal.trans(Nat, s10(a), Nat.add(Nat.double(Nat.double(Nat.double(a))), Nat.double(a)), Nat.mul(a, 10n),
    Equal.trans(Nat, Nat.add(s8(a), s2(a)), Nat.add(Nat.double(Nat.double(Nat.double(a))), s2(a)), Nat.add(Nat.double(Nat.double(Nat.double(a))), Nat.double(a)), Equal.cong(Nat, Nat, z => Nat.add(z, s2(a)), s8(a), Nat.double(Nat.double(Nat.double(a))), e8), Equal.cong(Nat, Nat, z => Nat.add(Nat.double(Nat.double(Nat.double(a))), z), s2(a), Nat.double(a), e2)),
    DD(a))

# U64 sums within 2^64
# -------------------

def RWR(+A: Nat, +x: Nat, +y: Nat, +c: Bool, +e: {x == y : Nat}, +h: {Nat.is_lt(A, y) == c : Bool}) -> {Nat.is_lt(A, x) == c : Bool}:
  Equal.trans(Bool, Nat.is_lt(A, x), Nat.is_lt(A, y), c, Equal.cong(Nat, Bool, v => Nat.is_lt(A, v), x, y, e), h)

# x < W, read at W's value (2^64 itself is never compared: a variable W)
def LTW(+x: Nat, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +h: {Nat.is_lt(x, W) == True{} : Bool}) -> {Nat.is_lt(x, U64.up(64n, 1n)) == True{} : Bool}:
  RWR(x, U64.up(64n, 1n), W, True{}, hW, h)

def ADDF(+x: U64.U64, +y: U64.U64, +X: Nat, +Y: Nat, +hx: {U64.to_nat(x) == X : Nat}, +hy: {U64.to_nat(y) == Y : Nat}, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +h: {Nat.is_lt(Nat.add(X, Y), W) == True{} : Bool}) -> {U64.to_nat(U64.add(x, y)) == Nat.add(X, Y) : Nat}:
  +eS = Equal.trans(Nat, Nat.add(U64.to_nat(x), U64.to_nat(y)), Nat.add(X, U64.to_nat(y)), Nat.add(X, Y), Equal.cong(Nat, Nat, z => Nat.add(z, U64.to_nat(y)), U64.to_nat(x), X, hx), Equal.cong(Nat, Nat, z => Nat.add(X, z), U64.to_nat(y), Y, hy))
  +hf = LTW(Nat.add(U64.to_nat(x), U64.to_nat(y)), W, hW, Nt.lt.sub(Nat.add(U64.to_nat(x), U64.to_nat(y)), Nat.add(X, Y), W, eS, h))
  Equal.trans(Nat, U64.to_nat(U64.add(x, y)), Nat.add(U64.to_nat(x), U64.to_nat(y)), Nat.add(X, Y), UP.ADDFIT(x, y, hf), eS)

def NOTT(+b: Bool, +h: {b == True{} : Bool}) -> {Bool.not(b) == False{} : Bool}:
  %Equal.sym(Bool, b, True{}, h) : {Bool.not(_) == False{} : Bool}
  {==}

def CARF(+x: U64.U64, +y: U64.U64, +X: Nat, +Y: Nat, +hx: {U64.to_nat(x) == X : Nat}, +hy: {U64.to_nat(y) == Y : Nat}, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +h: {Nat.is_lt(Nat.add(X, Y), W) == True{} : Bool}) -> {U64.carry(x, y) == False{} : Bool}:
  +eS = Equal.trans(Nat, Nat.add(U64.to_nat(x), U64.to_nat(y)), Nat.add(X, U64.to_nat(y)), Nat.add(X, Y), Equal.cong(Nat, Nat, z => Nat.add(z, U64.to_nat(y)), U64.to_nat(x), X, hx), Equal.cong(Nat, Nat, z => Nat.add(X, z), U64.to_nat(y), Y, hy))
  +hf = LTW(Nat.add(U64.to_nat(x), U64.to_nat(y)), W, hW, Nt.lt.sub(Nat.add(U64.to_nat(x), U64.to_nat(y)), Nat.add(X, Y), W, eS, h))
  Equal.trans(Bool, U64.carry(x, y), Bool.not(Nat.is_lt(Nat.add(U64.to_nat(x), U64.to_nat(y)), U64.up(64n, 1n))), False{}, UP.CARRY(x, y), NOTT(Nat.is_lt(Nat.add(U64.to_nat(x), U64.to_nat(y)), U64.up(64n, 1n)), hf))

# undec's step
# ------------

def u2(+x: U64.U64) -> U64.U64:
  U64.add(x, x)

def u4(+x: U64.U64) -> U64.U64:
  U64.add(u2(x), u2(x))

def u8(+x: U64.U64) -> U64.U64:
  U64.add(u4(x), u4(x))

def u10(+x: U64.U64) -> U64.U64:
  U64.add(u8(x), u2(x))

# the new acc and the overflow test, as undec writes them
def uacc(+x: U64.U64, +c: U32) -> U64.U64:
  U64.add(u10(x), U64.from_u32((c - 48 : U32)))

def uov(+x: U64.U64, +c: U32) -> Bool:
  False{} || U64.carry(x, x) || U64.carry(u2(x), u2(x)) || U64.carry(u4(x), u4(x)) || U64.carry(u8(x), u2(x)) || U64.carry(u10(x), U64.from_u32((c - 48 : U32)))

def OR5(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +ha: {a == False{} : Bool}, +hb: {b == False{} : Bool}, +hc: {c == False{} : Bool}, +hd: {d == False{} : Bool}, +he: {e == False{} : Bool}) -> {(False{} || a || b || c || d || e) == False{} : Bool}:
  %Equal.sym(Bool, a, False{}, ha) : {(False{} || _ || b || c || d || e) == False{} : Bool}
  %Equal.sym(Bool, b, False{}, hb) : {(False{} || False{} || _ || c || d || e) == False{} : Bool}
  %Equal.sym(Bool, c, False{}, hc) : {(False{} || False{} || False{} || _ || d || e) == False{} : Bool}
  %Equal.sym(Bool, d, False{}, hd) : {(False{} || False{} || False{} || False{} || _ || e) == False{} : Bool}
  %Equal.sym(Bool, e, False{}, he) : {(False{} || False{} || False{} || False{} || False{} || _) == False{} : Bool}
  {==}

# 10 A + d below 2^64: no overflow, and the acc is its value
def STV(+x: U64.U64, +A: Nat, +ha: {U64.to_nat(x) == A : Nat}, +c: U32, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +hb: {Nat.is_lt(Nat.add(Nat.mul(A, 10n), U32.to_nat((c - 48 : U32))), W) == True{} : Bool}) -> {U64.to_nat(uacc(x, c)) == Nat.add(Nat.mul(A, 10n), U32.to_nat((c - 48 : U32))) : Nat}:
  +D = U32.to_nat((c - 48 : U32))
  +h10 = Nt.lt.sub(Nat.add(s10(A), D), Nat.add(Nat.mul(A, 10n), D), W, Equal.cong(Nat, Nat, z => Nat.add(z, D), s10(A), Nat.mul(A, 10n), M10(A)), hb)
  +h8 = Arr.V.Lt.mono(s10(A), D, W, h10)
  +h4 = Arr.V.Lt.mono(s8(A), s2(A), W, h8)
  +h2 = Arr.V.Lt.mono(s4(A), s4(A), W, h4)
  +h1 = Arr.V.Lt.mono(s2(A), s2(A), W, h2)
  +e2 = ADDF(x, x, A, A, ha, ha, W, hW, h1)
  +e4 = ADDF(u2(x), u2(x), s2(A), s2(A), e2, e2, W, hW, h2)
  +e8 = ADDF(u4(x), u4(x), s4(A), s4(A), e4, e4, W, hW, h4)
  +e10 = ADDF(u8(x), u2(x), s8(A), s2(A), e8, e2, W, hW, h8)
  +e11 = ADDF(u10(x), U64.from_u32((c - 48 : U32)), s10(A), D, e10, {==}, W, hW, h10)
  Equal.trans(Nat, U64.to_nat(uacc(x, c)), Nat.add(s10(A), D), Nat.add(Nat.mul(A, 10n), D), e11, Equal.cong(Nat, Nat, z => Nat.add(z, D), s10(A), Nat.mul(A, 10n), M10(A)))

def STO(+x: U64.U64, +A: Nat, +ha: {U64.to_nat(x) == A : Nat}, +c: U32, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +hb: {Nat.is_lt(Nat.add(Nat.mul(A, 10n), U32.to_nat((c - 48 : U32))), W) == True{} : Bool}) -> {uov(x, c) == False{} : Bool}:
  +D = U32.to_nat((c - 48 : U32))
  +h10 = Nt.lt.sub(Nat.add(s10(A), D), Nat.add(Nat.mul(A, 10n), D), W, Equal.cong(Nat, Nat, z => Nat.add(z, D), s10(A), Nat.mul(A, 10n), M10(A)), hb)
  +h8 = Arr.V.Lt.mono(s10(A), D, W, h10)
  +h4 = Arr.V.Lt.mono(s8(A), s2(A), W, h8)
  +h2 = Arr.V.Lt.mono(s4(A), s4(A), W, h4)
  +h1 = Arr.V.Lt.mono(s2(A), s2(A), W, h2)
  +e2 = ADDF(x, x, A, A, ha, ha, W, hW, h1)
  +e4 = ADDF(u2(x), u2(x), s2(A), s2(A), e2, e2, W, hW, h2)
  +e8 = ADDF(u4(x), u4(x), s4(A), s4(A), e4, e4, W, hW, h4)
  +e10 = ADDF(u8(x), u2(x), s8(A), s2(A), e8, e2, W, hW, h8)
  OR5(U64.carry(x, x), U64.carry(u2(x), u2(x)), U64.carry(u4(x), u4(x)), U64.carry(u8(x), u2(x)), U64.carry(u10(x), U64.from_u32((c - 48 : U32))),
    CARF(x, x, A, A, ha, ha, W, hW, h1), CARF(u2(x), u2(x), s2(A), s2(A), e2, e2, W, hW, h2), CARF(u4(x), u4(x), s4(A), s4(A), e4, e4, W, hW, h4), CARF(u8(x), u2(x), s8(A), s2(A), e8, e2, W, hW, h8), CARF(u10(x), U64.from_u32((c - 48 : U32)), s10(A), D, e10, {==}, W, hW, h10))

# decn.go never goes below its acc
def DGM2(t: List<&2, U32>, +X: Nat) -> {Nat.is_lt(X, 1n+U.decn.go(t, X)) == True{} : Bool}:
  match t:
    case Nil{}:
      Nt.lt.self(X)
    case Con{+d, +u}:
      +X1v = Nat.add(Nat.mul(X, 10n), U32.to_nat((d - 48 : U32)))
      Nt.le.trans(X, X1v, U.decn.go(u, X1v), Nt.le.trans(X, Nat.mul(X, 10n), X1v, DG.le.m10(X), Nt.le.addr(Nat.mul(X, 10n), U32.to_nat((d - 48 : U32)))), DGM2(u, X1v))

# undec over decimal digits whose value stays below 2^64: decn's value,
# no overflow
def UDS(s: String, +x: U64.U64, +A: Nat, +ha: {U64.to_nat(x) == A : Nat}, +h: {PX.alld(s) == True{} : Bool}, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +hb: {Nat.is_lt(U.decn.go(BL.str_bytes(s), A), W) == True{} : Bool}) -> {Ustar.undec(s, x, False{}, Ustar.head_digit_dec(s)) == (U64.from_nat(U.decn.go(BL.str_bytes(s), A)), False{}) : U64.U64 & Bool}:
  match s:
    case SNil{}:
      Equal.cong(U64.U64, U64.U64 & Bool, z => (z, False{}), x, U64.from_nat(A), Equal.trans(U64.U64, x, U64.from_nat(U64.to_nat(x)), U64.from_nat(A), Equal.sym(U64.U64, U64.from_nat(U64.to_nat(x)), x, UP.FROMTO(x)), Equal.cong(Nat, U64.U64, z => U64.from_nat(z), U64.to_nat(x), A, ha)))
    case SCon{Chr{+c}, +t}:
      +h1 = Arr.BP.and.l(PX.dg(c), PX.alld(t), h)
      +h2 = Arr.BP.and.r(PX.dg(c), PX.alld(t), h)
      +A2 = Nat.add(Nat.mul(A, 10n), U32.to_nat((c - 48 : U32)))
      +hA = Nt.ltB(A2, U.decn.go(BL.str_bytes(t), A2), W, DGM2(BL.str_bytes(t), A2), hb)
      %Equal.sym(Bool, PX.dg(c), True{}, h1) : {Ustar.undec(SCon{Chr{c}, t}, x, False{}, _) == (U64.from_nat(U.decn.go(BL.str_bytes(t), A2)), False{}) : U64.U64 & Bool}
      %Equal.sym(Bool, uov(x, c), False{}, STO(x, A, ha, c, W, hW, hA)) : {Ustar.undec(t, uacc(x, c), _, Ustar.head_digit_dec(t)) == (U64.from_nat(U.decn.go(BL.str_bytes(t), A2)), False{}) : U64.U64 & Bool}
      UDS(t, uacc(x, c), A2, STV(x, A, ha, c, W, hW, hA), h2, W, hW, hb)
