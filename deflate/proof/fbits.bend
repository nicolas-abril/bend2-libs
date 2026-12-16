# The fast loop's bit buffer (fast.bend) as a list of bits: B64(lo, hi), the
# 64 bits of the two words. FUN: what fast.bend's fun leaves; TAKE: t bits
# taken off a buffer of X and zeros; LOW: the low bits read; RFL: a word put
# in after fewer than 32 bits.
import Base
import ./spec.bend as S
import ./rbits.bend as RB
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../fast.bend as F

def B64(+lo: U32, +hi: U32) -> List<&2, Bool>:
  S.app(S.bitsn(32n, lo), S.bitsn(32n, hi))

# Shifts
# ------

def shl.in(+v: U32, +m: Nat) -> {U32.shln(U32.shl(v), m) == U32.shl(U32.shln(v, m)) : U32}:
  match m:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(U32, U32, x => U32.shl(x), U32.shln(U32.shl(v), p), U32.shl(U32.shln(v, p)), shl.in(v, p))

def shr.in(+v: U32, +m: Nat) -> {U32.shrn(U32.shr(v), m) == U32.shr(U32.shrn(v, m)) : U32}:
  match m:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(U32, U32, x => U32.shr(x), U32.shrn(U32.shr(v), p), U32.shr(U32.shrn(v, p)), shr.in(v, p))

# the 32 bits of v >> T
def bits.shr(+v: U32, +T: Nat, +R: Nat, +e: {Nat.add(R, T) == 32n : Nat}) -> {S.bitsn(32n, U32.shrn(v, T)) == S.app(S.bitsn(R, U32.shrn(v, T)), S.zeros(T)) : List<&2, Bool>}:
  +z = Equal.trans(U32, U32.shrn(U32.shrn(v, T), R), U32.shrn(v, Nat.add(R, T)), 0, RB.shrn.add(v, T, R), Equal.trans(U32, U32.shrn(v, Nat.add(R, T)), U32.shrn(v, 32n), 0, Equal.cong(Nat, U32, n => U32.shrn(v, n), Nat.add(R, T), 32n, e), RB.shrn32(v)))
  Equal.trans(List<&2, Bool>, S.bitsn(32n, U32.shrn(v, T)), S.bitsn(Nat.add(R, T), U32.shrn(v, T)), S.app(S.bitsn(R, U32.shrn(v, T)), S.zeros(T)), Equal.cong(Nat, List<&2, Bool>, n => S.bitsn(n, U32.shrn(v, T)), 32n, Nat.add(R, T), Equal.sym(Nat, Nat.add(R, T), 32n, e)), RB.hi(R, T, U32.shrn(v, T), z))

# the 32 bits of v << T
def bits.shl(+v: U32, +T: Nat, +R: Nat, +e: {Nat.add(T, R) == 32n : Nat}) -> {S.bitsn(32n, U32.shln(v, T)) == S.app(S.zeros(T), S.bitsn(R, v)) : List<&2, Bool>}:
  +h = Equal.trans(Bool, Nat.is_lt(Nat.add(T, R), 33n), Nat.is_lt(32n, 33n), True{}, Equal.cong(Nat, Bool, n => Nat.is_lt(n, 33n), Nat.add(T, R), 32n, e), {==})
  Equal.trans(List<&2, Bool>, S.bitsn(32n, U32.shln(v, T)), S.bitsn(Nat.add(T, R), U32.shln(v, T)), S.app(S.zeros(T), S.bitsn(R, v)), Equal.cong(Nat, List<&2, Bool>, n => S.bitsn(n, U32.shln(v, T)), 32n, Nat.add(T, R), Equal.sym(Nat, Nat.add(T, R), 32n, e)), RB.shln.bits(T, R, v, h))

# x, then y: an OR of x's bits over y's, moved up
def or.cat(+a: U32, +b: U32, +xs: List<&2, Bool>, +ys: List<&2, Bool>, +R: Nat, +T: Nat, +hx: {S.blen(xs) == R : Nat}, +hy: {S.blen(ys) == T : Nat}, +ea: {S.bitsn(32n, a) == S.app(xs, S.zeros(T)) : List<&2, Bool>}, +eb: {S.bitsn(32n, b) == S.app(S.zeros(R), ys) : List<&2, Bool>}) -> {S.bitsn(32n, U32.or(a, b)) == S.app(xs, ys) : List<&2, Bool>}:
  Equal.trans(List<&2, Bool>, S.bitsn(32n, U32.or(a, b)), RB.zor(S.bitsn(32n, a), S.bitsn(32n, b)), S.app(xs, ys), RB.bits.or(32n, a, b), Equal.trans(List<&2, Bool>, RB.zor(S.bitsn(32n, a), S.bitsn(32n, b)), RB.zor(S.app(xs, S.zeros(T)), S.bitsn(32n, b)), S.app(xs, ys), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => RB.zor(y, S.bitsn(32n, b)), S.bitsn(32n, a), S.app(xs, S.zeros(T)), ea), Equal.trans(List<&2, Bool>, RB.zor(S.app(xs, S.zeros(T)), S.bitsn(32n, b)), RB.zor(S.app(xs, S.zeros(T)), S.app(S.zeros(R), ys)), S.app(xs, ys), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => RB.zor(S.app(xs, S.zeros(T)), y), S.bitsn(32n, b), S.app(S.zeros(R), ys), eb), Equal.trans(List<&2, Bool>, RB.zor(S.app(xs, S.zeros(T)), S.app(S.zeros(R), ys)), RB.zor(S.app(xs, S.zeros(S.blen(ys))), S.app(S.zeros(R), ys)), S.app(xs, ys), Equal.cong(Nat, List<&2, Bool>, y => RB.zor(S.app(xs, S.zeros(y)), S.app(S.zeros(R), ys)), T, S.blen(ys), Equal.sym(Nat, S.blen(ys), T, hy)), Equal.trans(List<&2, Bool>, RB.zor(S.app(xs, S.zeros(S.blen(ys))), S.app(S.zeros(R), ys)), RB.zor(S.app(xs, S.zeros(S.blen(ys))), S.app(S.zeros(S.blen(xs)), ys)), S.app(xs, ys), Equal.cong(Nat, List<&2, Bool>, y => RB.zor(S.app(xs, S.zeros(S.blen(ys))), S.app(S.zeros(y), ys)), R, S.blen(xs), Equal.sym(Nat, S.blen(xs), R, hx)), RB.zor.app(xs, ys))))))

def sub0(b: Nat) -> {Nat.sub(b, 0n) == b : Nat}:
  match b:
    case 0n:
      {==}
    case 1n+p:
      {==}

# (a + b) - a
def sub.add(a: Nat, +b: Nat) -> {Nat.sub(Nat.add(a, b), a) == b : Nat}:
  match a:
    case 0n:
      sub0(b)
    case 1n+p:
      sub.add(p, b)

# 31 - t
def s31(+t: U32, +T: Nat, +m: Nat, +ht: {U32.to_nat(t) == T : Nat}, +e: {Nat.add(T, m) == 31n : Nat}) -> {U32.to_nat((31 - t : U32)) == m : Nat}:
  +hl = Nt.lt.rw(U32.to_nat(t), T, 32n, ht, Nt.le.rwb(T, Nat.add(T, m), 31n, e, Nt.le.addr(T, m)))
  Equal.trans(Nat, U32.to_nat((31 - t : U32)), Nat.sub(U32.to_nat(31), U32.to_nat(t)), m, Arr.BP.U.sub(31, t, Nt.le.nlt(U32.to_nat(t), 31n, hl)),
    Equal.trans(Nat, Nat.sub(31n, U32.to_nat(t)), Nat.sub(31n, T), m, Equal.cong(Nat, Nat, z => Nat.sub(31n, z), U32.to_nat(t), T, ht),
      Equal.trans(Nat, Nat.sub(31n, T), Nat.sub(Nat.add(T, m), T), m, Equal.cong(Nat, Nat, z => Nat.sub(z, T), 31n, Nat.add(T, m), Equal.sym(Nat, Nat.add(T, m), 31n, e)), sub.add(T, m))))

def e32(+T: Nat, +m: Nat, +e: {Nat.add(T, m) == 31n : Nat}) -> {Nat.add(T, 1n+m) == 32n : Nat}:
  Equal.trans(Nat, Nat.add(T, 1n+m), 1n+Nat.add(T, m), 32n, Arr.C4.Nat.add_succ(T, m), Equal.cong(Nat, Nat, z => 1n+z, Nat.add(T, m), 31n, e))

def e32c(+T: Nat, +m: Nat, +e: {Nat.add(T, m) == 31n : Nat}) -> {Nat.add(1n+m, T) == 32n : Nat}:
  Equal.trans(Nat, Nat.add(1n+m, T), Nat.add(T, 1n+m), 32n, Nt.add.comm(1n+m, T), e32(T, m, e))

# Exported: fun's low word is the 32 bits after the first T
def FUN.lo(+lo: U32, +hi: U32, +t: U32, +T: Nat, +m: Nat, +ht: {U32.to_nat(t) == T : Nat}, +e: {Nat.add(T, m) == 31n : Nat}) -> {S.bitsn(32n, F.fun(lo, hi, t)) == S.app(S.bitsn(1n+m, U32.shrn(lo, T)), S.bitsn(T, hi)) : List<&2, Bool>}:
  +e1 = e32(T, m, e)
  +e2 = e32c(T, m, e)
  +c1 = Equal.cong(Nat, U32, z => U32.or(U32.shrn(lo, z), U32.shln(U32.shln(hi, 1n), U32.to_nat((31 - t : U32)))), U32.to_nat(t), T, ht)
  +c2 = Equal.cong(Nat, U32, z => U32.or(U32.shrn(lo, T), U32.shln(U32.shln(hi, 1n), z)), U32.to_nat((31 - t : U32)), m, s31(t, T, m, ht, e))
  +c3 = Equal.cong(U32, U32, z => U32.or(U32.shrn(lo, T), z), U32.shln(U32.shln(hi, 1n), m), U32.shln(hi, 1n+m), shl.in(hi, m))
  +cc = Equal.trans(U32, F.fun(lo, hi, t), U32.or(U32.shrn(lo, T), U32.shln(U32.shln(hi, 1n), U32.to_nat((31 - t : U32)))), U32.or(U32.shrn(lo, T), U32.shln(hi, 1n+m)), c1, Equal.trans(U32, U32.or(U32.shrn(lo, T), U32.shln(U32.shln(hi, 1n), U32.to_nat((31 - t : U32)))), U32.or(U32.shrn(lo, T), U32.shln(U32.shln(hi, 1n), m)), U32.or(U32.shrn(lo, T), U32.shln(hi, 1n+m)), c2, c3))
  Equal.trans(List<&2, Bool>, S.bitsn(32n, F.fun(lo, hi, t)), S.bitsn(32n, U32.or(U32.shrn(lo, T), U32.shln(hi, 1n+m))), S.app(S.bitsn(1n+m, U32.shrn(lo, T)), S.bitsn(T, hi)), Equal.cong(U32, List<&2, Bool>, z => S.bitsn(32n, z), F.fun(lo, hi, t), U32.or(U32.shrn(lo, T), U32.shln(hi, 1n+m)), cc),
    or.cat(U32.shrn(lo, T), U32.shln(hi, 1n+m), S.bitsn(1n+m, U32.shrn(lo, T)), S.bitsn(T, hi), 1n+m, T, RB.bits.len(1n+m, U32.shrn(lo, T)), RB.bits.len(T, hi), bits.shr(lo, T, 1n+m, e2), bits.shl(hi, 1n+m, T, e2)))

# v's first T bits and the bits of v >> T
def sp32(+v: U32, +T: Nat, +R: Nat, +e: {Nat.add(T, R) == 32n : Nat}) -> {S.bitsn(32n, v) == S.app(S.bitsn(T, v), S.bitsn(R, U32.shrn(v, T))) : List<&2, Bool>}:
  Equal.trans(List<&2, Bool>, S.bitsn(32n, v), S.bitsn(Nat.add(T, R), v), S.app(S.bitsn(T, v), S.bitsn(R, U32.shrn(v, T))), Equal.cong(Nat, List<&2, Bool>, n => S.bitsn(n, v), 32n, Nat.add(T, R), Equal.sym(Nat, Nat.add(T, R), 32n, e)), RB.split(T, R, v))

# Exported: the buffer is its first T bits and the buffer fun leaves
def FUN(+lo: U32, +hi: U32, +t: U32, +T: Nat, +m: Nat, +ht: {U32.to_nat(t) == T : Nat}, +e: {Nat.add(T, m) == 31n : Nat}) -> {S.app(S.bitsn(T, lo), B64(F.fun(lo, hi, t), U32.shrn(hi, T))) == S.app(B64(lo, hi), S.zeros(T)) : List<&2, Bool>}:
  +e1 = e32(T, m, e)
  +e2 = e32c(T, m, e)
  Equal.trans(List<&2, Bool>, S.app(S.bitsn(T, lo), B64(F.fun(lo, hi, t), U32.shrn(hi, T))), S.app(S.bitsn(T, lo), S.app(S.app(S.bitsn(1n+m, U32.shrn(lo, T)), S.bitsn(T, hi)), S.bitsn(32n, U32.shrn(hi, T)))), S.app(B64(lo, hi), S.zeros(T)), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(S.bitsn(T, lo), S.app(y, S.bitsn(32n, U32.shrn(hi, T)))), S.bitsn(32n, F.fun(lo, hi, t)), S.app(S.bitsn(1n+m, U32.shrn(lo, T)), S.bitsn(T, hi)), FUN.lo(lo, hi, t, T, m, ht, e)), Equal.trans(List<&2, Bool>, S.app(S.bitsn(T, lo), S.app(S.app(S.bitsn(1n+m, U32.shrn(lo, T)), S.bitsn(T, hi)), S.bitsn(32n, U32.shrn(hi, T)))), S.app(S.bitsn(T, lo), S.app(S.app(S.bitsn(1n+m, U32.shrn(lo, T)), S.bitsn(T, hi)), S.app(S.bitsn(1n+m, U32.shrn(hi, T)), S.zeros(T)))), S.app(B64(lo, hi), S.zeros(T)), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(S.bitsn(T, lo), S.app(S.app(S.bitsn(1n+m, U32.shrn(lo, T)), S.bitsn(T, hi)), y)), S.bitsn(32n, U32.shrn(hi, T)), S.app(S.bitsn(1n+m, U32.shrn(hi, T)), S.zeros(T)), bits.shr(hi, T, 1n+m, e2)), Equal.trans(List<&2, Bool>, S.app(S.bitsn(T, lo), S.app(S.app(S.bitsn(1n+m, U32.shrn(lo, T)), S.bitsn(T, hi)), S.app(S.bitsn(1n+m, U32.shrn(hi, T)), S.zeros(T)))), S.app(S.bitsn(T, lo), S.app(S.bitsn(1n+m, U32.shrn(lo, T)), S.app(S.bitsn(T, hi), S.app(S.bitsn(1n+m, U32.shrn(hi, T)), S.zeros(T))))), S.app(B64(lo, hi), S.zeros(T)), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(S.bitsn(T, lo), y), S.app(S.app(S.bitsn(1n+m, U32.shrn(lo, T)), S.bitsn(T, hi)), S.app(S.bitsn(1n+m, U32.shrn(hi, T)), S.zeros(T))), S.app(S.bitsn(1n+m, U32.shrn(lo, T)), S.app(S.bitsn(T, hi), S.app(S.bitsn(1n+m, U32.shrn(hi, T)), S.zeros(T)))), RB.app.assoc(S.bitsn(1n+m, U32.shrn(lo, T)), S.bitsn(T, hi), S.app(S.bitsn(1n+m, U32.shrn(hi, T)), S.zeros(T)))), Equal.trans(List<&2, Bool>, S.app(S.bitsn(T, lo), S.app(S.bitsn(1n+m, U32.shrn(lo, T)), S.app(S.bitsn(T, hi), S.app(S.bitsn(1n+m, U32.shrn(hi, T)), S.zeros(T))))), S.app(S.app(S.bitsn(T, lo), S.bitsn(1n+m, U32.shrn(lo, T))), S.app(S.bitsn(T, hi), S.app(S.bitsn(1n+m, U32.shrn(hi, T)), S.zeros(T)))), S.app(B64(lo, hi), S.zeros(T)), Equal.sym(List<&2, Bool>, S.app(S.app(S.bitsn(T, lo), S.bitsn(1n+m, U32.shrn(lo, T))), S.app(S.bitsn(T, hi), S.app(S.bitsn(1n+m, U32.shrn(hi, T)), S.zeros(T)))), S.app(S.bitsn(T, lo), S.app(S.bitsn(1n+m, U32.shrn(lo, T)), S.app(S.bitsn(T, hi), S.app(S.bitsn(1n+m, U32.shrn(hi, T)), S.zeros(T))))), RB.app.assoc(S.bitsn(T, lo), S.bitsn(1n+m, U32.shrn(lo, T)), S.app(S.bitsn(T, hi), S.app(S.bitsn(1n+m, U32.shrn(hi, T)), S.zeros(T))))), Equal.trans(List<&2, Bool>, S.app(S.app(S.bitsn(T, lo), S.bitsn(1n+m, U32.shrn(lo, T))), S.app(S.bitsn(T, hi), S.app(S.bitsn(1n+m, U32.shrn(hi, T)), S.zeros(T)))), S.app(S.app(S.bitsn(T, lo), S.bitsn(1n+m, U32.shrn(lo, T))), S.app(S.app(S.bitsn(T, hi), S.bitsn(1n+m, U32.shrn(hi, T))), S.zeros(T))), S.app(B64(lo, hi), S.zeros(T)), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(S.app(S.bitsn(T, lo), S.bitsn(1n+m, U32.shrn(lo, T))), y), S.app(S.bitsn(T, hi), S.app(S.bitsn(1n+m, U32.shrn(hi, T)), S.zeros(T))), S.app(S.app(S.bitsn(T, hi), S.bitsn(1n+m, U32.shrn(hi, T))), S.zeros(T)), Equal.sym(List<&2, Bool>, S.app(S.app(S.bitsn(T, hi), S.bitsn(1n+m, U32.shrn(hi, T))), S.zeros(T)), S.app(S.bitsn(T, hi), S.app(S.bitsn(1n+m, U32.shrn(hi, T)), S.zeros(T))), RB.app.assoc(S.bitsn(T, hi), S.bitsn(1n+m, U32.shrn(hi, T)), S.zeros(T)))), Equal.trans(List<&2, Bool>, S.app(S.app(S.bitsn(T, lo), S.bitsn(1n+m, U32.shrn(lo, T))), S.app(S.app(S.bitsn(T, hi), S.bitsn(1n+m, U32.shrn(hi, T))), S.zeros(T))), S.app(S.bitsn(32n, lo), S.app(S.app(S.bitsn(T, hi), S.bitsn(1n+m, U32.shrn(hi, T))), S.zeros(T))), S.app(B64(lo, hi), S.zeros(T)), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(y, S.app(S.app(S.bitsn(T, hi), S.bitsn(1n+m, U32.shrn(hi, T))), S.zeros(T))), S.app(S.bitsn(T, lo), S.bitsn(1n+m, U32.shrn(lo, T))), S.bitsn(32n, lo), Equal.sym(List<&2, Bool>, S.bitsn(32n, lo), S.app(S.bitsn(T, lo), S.bitsn(1n+m, U32.shrn(lo, T))), sp32(lo, T, 1n+m, e1))), Equal.trans(List<&2, Bool>, S.app(S.bitsn(32n, lo), S.app(S.app(S.bitsn(T, hi), S.bitsn(1n+m, U32.shrn(hi, T))), S.zeros(T))), S.app(S.bitsn(32n, lo), S.app(S.bitsn(32n, hi), S.zeros(T))), S.app(B64(lo, hi), S.zeros(T)), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(S.bitsn(32n, lo), S.app(y, S.zeros(T))), S.app(S.bitsn(T, hi), S.bitsn(1n+m, U32.shrn(hi, T))), S.bitsn(32n, hi), Equal.sym(List<&2, Bool>, S.bitsn(32n, hi), S.app(S.bitsn(T, hi), S.bitsn(1n+m, U32.shrn(hi, T))), sp32(hi, T, 1n+m, e1))), Equal.sym(List<&2, Bool>, S.app(B64(lo, hi), S.zeros(T)), S.app(S.bitsn(32n, lo), S.app(S.bitsn(32n, hi), S.zeros(T))), RB.app.assoc(S.bitsn(32n, lo), S.bitsn(32n, hi), S.zeros(T))))))))))

# Exported: the buffer's first T bits, when it holds a ++ Y and |a| = T <= 32
def LOW(+lo: U32, +hi: U32, +T: Nat, +R: Nat, +e: {Nat.add(T, R) == 32n : Nat}, +a: List<&2, Bool>, +Y: List<&2, Bool>, +ha: {S.blen(a) == T : Nat}, +h: {B64(lo, hi) == S.app(a, Y) : List<&2, Bool>}) -> {S.bitsn(T, lo) == a : List<&2, Bool>}:
  RB.cancel.l(S.bitsn(T, lo), S.app(S.bitsn(R, U32.shrn(lo, T)), S.bitsn(32n, hi)), a, Y, Equal.trans(Nat, S.blen(S.bitsn(T, lo)), T, S.blen(a), RB.bits.len(T, lo), Equal.sym(Nat, S.blen(a), T, ha)),
    Equal.trans(List<&2, Bool>, S.app(S.bitsn(T, lo), S.app(S.bitsn(R, U32.shrn(lo, T)), S.bitsn(32n, hi))), S.app(S.app(S.bitsn(T, lo), S.bitsn(R, U32.shrn(lo, T))), S.bitsn(32n, hi)), S.app(a, Y), Equal.sym(List<&2, Bool>, S.app(S.app(S.bitsn(T, lo), S.bitsn(R, U32.shrn(lo, T))), S.bitsn(32n, hi)), S.app(S.bitsn(T, lo), S.app(S.bitsn(R, U32.shrn(lo, T)), S.bitsn(32n, hi))), RB.app.assoc(S.bitsn(T, lo), S.bitsn(R, U32.shrn(lo, T)), S.bitsn(32n, hi))), Equal.trans(List<&2, Bool>, S.app(S.app(S.bitsn(T, lo), S.bitsn(R, U32.shrn(lo, T))), S.bitsn(32n, hi)), B64(lo, hi), S.app(a, Y), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(y, S.bitsn(32n, hi)), S.app(S.bitsn(T, lo), S.bitsn(R, U32.shrn(lo, T))), S.bitsn(32n, lo), Equal.sym(List<&2, Bool>, S.bitsn(32n, lo), S.app(S.bitsn(T, lo), S.bitsn(R, U32.shrn(lo, T))), sp32(lo, T, R, e))), h)))

# Exported: T <= 31 bits a taken off a buffer of a ++ X and z zeros
def TAKE(+lo: U32, +hi: U32, +t: U32, +T: Nat, +m: Nat, +ht: {U32.to_nat(t) == T : Nat}, +e: {Nat.add(T, m) == 31n : Nat}, +a: List<&2, Bool>, +X: List<&2, Bool>, +z: Nat, +ha: {S.blen(a) == T : Nat}, +h: {B64(lo, hi) == S.app(S.app(a, X), S.zeros(z)) : List<&2, Bool>}) -> {B64(F.fun(lo, hi, t), U32.shrn(hi, T)) == S.app(X, S.zeros(Nat.add(z, T))) : List<&2, Bool>}:
  RB.cancel.r(S.bitsn(T, lo), B64(F.fun(lo, hi, t), U32.shrn(hi, T)), a, S.app(X, S.zeros(Nat.add(z, T))), Equal.trans(Nat, S.blen(S.bitsn(T, lo)), T, S.blen(a), RB.bits.len(T, lo), Equal.sym(Nat, S.blen(a), T, ha)),
    Equal.trans(List<&2, Bool>, S.app(S.bitsn(T, lo), B64(F.fun(lo, hi, t), U32.shrn(hi, T))), S.app(B64(lo, hi), S.zeros(T)), S.app(a, S.app(X, S.zeros(Nat.add(z, T)))), FUN(lo, hi, t, T, m, ht, e), Equal.trans(List<&2, Bool>, S.app(B64(lo, hi), S.zeros(T)), S.app(S.app(S.app(a, X), S.zeros(z)), S.zeros(T)), S.app(a, S.app(X, S.zeros(Nat.add(z, T)))), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(y, S.zeros(T)), B64(lo, hi), S.app(S.app(a, X), S.zeros(z)), h), Equal.trans(List<&2, Bool>, S.app(S.app(S.app(a, X), S.zeros(z)), S.zeros(T)), S.app(S.app(a, X), S.app(S.zeros(z), S.zeros(T))), S.app(a, S.app(X, S.zeros(Nat.add(z, T)))), RB.app.assoc(S.app(a, X), S.zeros(z), S.zeros(T)), Equal.trans(List<&2, Bool>, S.app(S.app(a, X), S.app(S.zeros(z), S.zeros(T))), S.app(S.app(a, X), S.zeros(Nat.add(z, T))), S.app(a, S.app(X, S.zeros(Nat.add(z, T)))), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(S.app(a, X), y), S.app(S.zeros(z), S.zeros(T)), S.zeros(Nat.add(z, T)), RB.zeros.add(z, T)), RB.app.assoc(a, X, S.zeros(Nat.add(z, T))))))))

# Exported: 32 bits more: w put in after C < 32 bits X
def RFL(+lo: U32, +hi: U32, +w: U32, +C: Nat, +m: Nat, +e: {Nat.add(C, m) == 31n : Nat}, +X: List<&2, Bool>, +hX: {S.blen(X) == C : Nat}, +h: {B64(lo, hi) == S.app(X, S.zeros(Nat.add(1n+m, 32n))) : List<&2, Bool>}) -> {B64(U32.or(lo, U32.shln(w, C)), U32.shrn(U32.shr(w), m)) == S.app(S.app(X, S.bitsn(32n, w)), S.zeros(1n+m)) : List<&2, Bool>}:
  +e1 = e32(C, m, e)
  +e2 = e32c(C, m, e)
  +hlo = RB.cancel.l(S.bitsn(32n, lo), S.bitsn(32n, hi), S.app(X, S.zeros(1n+m)), S.zeros(32n), Equal.trans(Nat, S.blen(S.bitsn(32n, lo)), 32n, S.blen(S.app(X, S.zeros(1n+m))), RB.bits.len(32n, lo), Equal.trans(Nat, 32n, Nat.add(C, 1n+m), S.blen(S.app(X, S.zeros(1n+m))), Equal.sym(Nat, Nat.add(C, 1n+m), 32n, e1), Equal.trans(Nat, Nat.add(C, 1n+m), Nat.add(S.blen(X), 1n+m), S.blen(S.app(X, S.zeros(1n+m))), Equal.cong(Nat, Nat, y => Nat.add(y, 1n+m), C, S.blen(X), Equal.sym(Nat, S.blen(X), C, hX)), Equal.trans(Nat, Nat.add(S.blen(X), 1n+m), Nat.add(S.blen(X), S.blen(S.zeros(1n+m))), S.blen(S.app(X, S.zeros(1n+m))), Equal.cong(Nat, Nat, y => Nat.add(S.blen(X), y), 1n+m, S.blen(S.zeros(1n+m)), Equal.sym(Nat, S.blen(S.zeros(1n+m)), 1n+m, RB.zeros.len(1n+m))), Equal.sym(Nat, S.blen(S.app(X, S.zeros(1n+m))), Nat.add(S.blen(X), S.blen(S.zeros(1n+m))), RB.app.len(X, S.zeros(1n+m))))))), Equal.trans(List<&2, Bool>, B64(lo, hi), S.app(X, S.zeros(Nat.add(1n+m, 32n))), S.app(S.app(X, S.zeros(1n+m)), S.zeros(32n)), h, Equal.trans(List<&2, Bool>, S.app(X, S.zeros(Nat.add(1n+m, 32n))), S.app(X, S.app(S.zeros(1n+m), S.zeros(32n))), S.app(S.app(X, S.zeros(1n+m)), S.zeros(32n)), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(X, y), S.zeros(Nat.add(1n+m, 32n)), S.app(S.zeros(1n+m), S.zeros(32n)), Equal.sym(List<&2, Bool>, S.app(S.zeros(1n+m), S.zeros(32n)), S.zeros(Nat.add(1n+m, 32n)), RB.zeros.add(1n+m, 32n))), Equal.sym(List<&2, Bool>, S.app(S.app(X, S.zeros(1n+m)), S.zeros(32n)), S.app(X, S.app(S.zeros(1n+m), S.zeros(32n))), RB.app.assoc(X, S.zeros(1n+m), S.zeros(32n))))))
  +a1 = or.cat(lo, U32.shln(w, C), X, S.bitsn(1n+m, w), C, 1n+m, hX, RB.bits.len(1n+m, w), hlo, bits.shl(w, C, 1n+m, e1))
  +a2 = Equal.trans(List<&2, Bool>, S.bitsn(32n, U32.shrn(U32.shr(w), m)), S.bitsn(32n, U32.shrn(w, 1n+m)), S.app(S.bitsn(C, U32.shrn(w, 1n+m)), S.zeros(1n+m)), Equal.cong(U32, List<&2, Bool>, y => S.bitsn(32n, y), U32.shrn(U32.shr(w), m), U32.shrn(w, 1n+m), shr.in(w, m)), bits.shr(w, 1n+m, C, e1))
  Equal.trans(List<&2, Bool>, B64(U32.or(lo, U32.shln(w, C)), U32.shrn(U32.shr(w), m)), S.app(S.app(X, S.bitsn(1n+m, w)), S.bitsn(32n, U32.shrn(U32.shr(w), m))), S.app(S.app(X, S.bitsn(32n, w)), S.zeros(1n+m)), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(y, S.bitsn(32n, U32.shrn(U32.shr(w), m))), S.bitsn(32n, U32.or(lo, U32.shln(w, C))), S.app(X, S.bitsn(1n+m, w)), a1), Equal.trans(List<&2, Bool>, S.app(S.app(X, S.bitsn(1n+m, w)), S.bitsn(32n, U32.shrn(U32.shr(w), m))), S.app(S.app(X, S.bitsn(1n+m, w)), S.app(S.bitsn(C, U32.shrn(w, 1n+m)), S.zeros(1n+m))), S.app(S.app(X, S.bitsn(32n, w)), S.zeros(1n+m)), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(S.app(X, S.bitsn(1n+m, w)), y), S.bitsn(32n, U32.shrn(U32.shr(w), m)), S.app(S.bitsn(C, U32.shrn(w, 1n+m)), S.zeros(1n+m)), a2), Equal.trans(List<&2, Bool>, S.app(S.app(X, S.bitsn(1n+m, w)), S.app(S.bitsn(C, U32.shrn(w, 1n+m)), S.zeros(1n+m))), S.app(S.app(S.app(X, S.bitsn(1n+m, w)), S.bitsn(C, U32.shrn(w, 1n+m))), S.zeros(1n+m)), S.app(S.app(X, S.bitsn(32n, w)), S.zeros(1n+m)), Equal.sym(List<&2, Bool>, S.app(S.app(S.app(X, S.bitsn(1n+m, w)), S.bitsn(C, U32.shrn(w, 1n+m))), S.zeros(1n+m)), S.app(S.app(X, S.bitsn(1n+m, w)), S.app(S.bitsn(C, U32.shrn(w, 1n+m)), S.zeros(1n+m))), RB.app.assoc(S.app(X, S.bitsn(1n+m, w)), S.bitsn(C, U32.shrn(w, 1n+m)), S.zeros(1n+m))), Equal.trans(List<&2, Bool>, S.app(S.app(S.app(X, S.bitsn(1n+m, w)), S.bitsn(C, U32.shrn(w, 1n+m))), S.zeros(1n+m)), S.app(S.app(X, S.app(S.bitsn(1n+m, w), S.bitsn(C, U32.shrn(w, 1n+m)))), S.zeros(1n+m)), S.app(S.app(X, S.bitsn(32n, w)), S.zeros(1n+m)), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(y, S.zeros(1n+m)), S.app(S.app(X, S.bitsn(1n+m, w)), S.bitsn(C, U32.shrn(w, 1n+m))), S.app(X, S.app(S.bitsn(1n+m, w), S.bitsn(C, U32.shrn(w, 1n+m)))), RB.app.assoc(X, S.bitsn(1n+m, w), S.bitsn(C, U32.shrn(w, 1n+m)))), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(S.app(X, y), S.zeros(1n+m)), S.app(S.bitsn(1n+m, w), S.bitsn(C, U32.shrn(w, 1n+m))), S.bitsn(32n, w), Equal.sym(List<&2, Bool>, S.bitsn(32n, w), S.app(S.bitsn(1n+m, w), S.bitsn(C, U32.shrn(w, 1n+m))), sp32(w, 1n+m, C, e2)))))))
