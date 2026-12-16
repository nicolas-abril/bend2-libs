# Generates fbits.bend: python3 gen_fbits.py > fbits.bend (run from this
# directory)
from gen_lib import *
A = lambda a, b: f"S.app({a}, {b})"
Z = lambda n: f"S.zeros({n})"
bn = lambda k, v: f"S.bitsn({k}, {v})"
C = lambda f, a, b, p: cong(LB, LB, f, a, b, p)
asc = lambda a, b, c: f"RB.app.assoc({a}, {b}, {c})"
o = []
o.append('''# The fast loop's bit buffer (fast.bend) as a list of bits: B64(lo, hi), the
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
''')
zo = lambda a, b: f"RB.zor({a}, {b})"
o.append("  " + chain(LB, bn("32n", "U32.or(a, b)"),
  ("RB.bits.or(32n, a, b)", zo(bn("32n", "a"), bn("32n", "b"))),
  (C(f"y => {zo('y', bn('32n','b'))}", bn("32n", "a"), A("xs", Z("T")), "ea"), zo(A("xs", Z("T")), bn("32n", "b"))),
  (C(f"y => {zo(A('xs', Z('T')), 'y')}", bn("32n", "b"), A(Z("R"), "ys"), "eb"), zo(A("xs", Z("T")), A(Z("R"), "ys"))),
  (cong("Nat", LB, f"y => {zo(A('xs', Z('y')), A(Z('R'), 'ys'))}", "T", "S.blen(ys)", sym("Nat", "S.blen(ys)", "T", "hy")), zo(A("xs", Z("S.blen(ys)")), A(Z("R"), "ys"))),
  (cong("Nat", LB, f"y => {zo(A('xs', Z('S.blen(ys)')), A(Z('y'), 'ys'))}", "R", "S.blen(xs)", sym("Nat", "S.blen(xs)", "R", "hx")), zo(A("xs", Z("S.blen(ys)")), A(Z("S.blen(xs)"), "ys"))),
  ("RB.zor.app(xs, ys)", A("xs", "ys"))) + "\n")
FU = "F.fun(lo, hi, t)"
HS = "+t: U32, +T: Nat, +m: Nat, +ht: {U32.to_nat(t) == T : Nat}, +e: {Nat.add(T, m) == 31n : Nat}"
o.append(f'''
# 31 - t
def s31({HS}) -> {{U32.to_nat((31 - t : U32)) == m : Nat}}:
  +hl = Nt.lt.rw(U32.to_nat(t), T, 32n, ht, Nt.le.rwb(T, Nat.add(T, m), 31n, e, Nt.le.addr(T, m)))
  Equal.trans(Nat, U32.to_nat((31 - t : U32)), Nat.sub(U32.to_nat(31), U32.to_nat(t)), m, Arr.BP.U.sub(31, t, Nt.le.nlt(U32.to_nat(t), 31n, hl)),
    Equal.trans(Nat, Nat.sub(31n, U32.to_nat(t)), Nat.sub(31n, T), m, Equal.cong(Nat, Nat, z => Nat.sub(31n, z), U32.to_nat(t), T, ht),
      Equal.trans(Nat, Nat.sub(31n, T), Nat.sub(Nat.add(T, m), T), m, Equal.cong(Nat, Nat, z => Nat.sub(z, T), 31n, Nat.add(T, m), Equal.sym(Nat, Nat.add(T, m), 31n, e)), sub.add(T, m))))

def e32(+T: Nat, +m: Nat, +e: {{Nat.add(T, m) == 31n : Nat}}) -> {{Nat.add(T, 1n+m) == 32n : Nat}}:
  Equal.trans(Nat, Nat.add(T, 1n+m), 1n+Nat.add(T, m), 32n, Arr.C4.Nat.add_succ(T, m), Equal.cong(Nat, Nat, z => 1n+z, Nat.add(T, m), 31n, e))

def e32c(+T: Nat, +m: Nat, +e: {{Nat.add(T, m) == 31n : Nat}}) -> {{Nat.add(1n+m, T) == 32n : Nat}}:
  Equal.trans(Nat, Nat.add(1n+m, T), Nat.add(T, 1n+m), 32n, Nt.add.comm(1n+m, T), e32(T, m, e))

# Exported: fun's low word is the 32 bits after the first T
def FUN.lo(+lo: U32, +hi: U32, {HS}) -> {{S.bitsn(32n, {FU}) == S.app(S.bitsn(1n+m, U32.shrn(lo, T)), S.bitsn(T, hi)) : List<&2, Bool>}}:
  +e1 = e32(T, m, e)
  +e2 = e32c(T, m, e)
  +c1 = Equal.cong(Nat, U32, z => U32.or(U32.shrn(lo, z), U32.shln(U32.shln(hi, 1n), U32.to_nat((31 - t : U32)))), U32.to_nat(t), T, ht)
  +c2 = Equal.cong(Nat, U32, z => U32.or(U32.shrn(lo, T), U32.shln(U32.shln(hi, 1n), z)), U32.to_nat((31 - t : U32)), m, s31(t, T, m, ht, e))
  +c3 = Equal.cong(U32, U32, z => U32.or(U32.shrn(lo, T), z), U32.shln(U32.shln(hi, 1n), m), U32.shln(hi, 1n+m), shl.in(hi, m))
  +cc = Equal.trans(U32, {FU}, U32.or(U32.shrn(lo, T), U32.shln(U32.shln(hi, 1n), U32.to_nat((31 - t : U32)))), U32.or(U32.shrn(lo, T), U32.shln(hi, 1n+m)), c1, Equal.trans(U32, U32.or(U32.shrn(lo, T), U32.shln(U32.shln(hi, 1n), U32.to_nat((31 - t : U32)))), U32.or(U32.shrn(lo, T), U32.shln(U32.shln(hi, 1n), m)), U32.or(U32.shrn(lo, T), U32.shln(hi, 1n+m)), c2, c3))
  Equal.trans(List<&2, Bool>, S.bitsn(32n, {FU}), S.bitsn(32n, U32.or(U32.shrn(lo, T), U32.shln(hi, 1n+m))), S.app(S.bitsn(1n+m, U32.shrn(lo, T)), S.bitsn(T, hi)), Equal.cong(U32, List<&2, Bool>, z => S.bitsn(32n, z), {FU}, U32.or(U32.shrn(lo, T), U32.shln(hi, 1n+m)), cc),
    or.cat(U32.shrn(lo, T), U32.shln(hi, 1n+m), S.bitsn(1n+m, U32.shrn(lo, T)), S.bitsn(T, hi), 1n+m, T, RB.bits.len(1n+m, U32.shrn(lo, T)), RB.bits.len(T, hi), bits.shr(lo, T, 1n+m, e2), bits.shl(hi, 1n+m, T, e2)))

# v's first T bits and the bits of v >> T
def sp32(+v: U32, +T: Nat, +R: Nat, +e: {{Nat.add(T, R) == 32n : Nat}}) -> {{S.bitsn(32n, v) == S.app(S.bitsn(T, v), S.bitsn(R, U32.shrn(v, T))) : List<&2, Bool>}}:
  Equal.trans(List<&2, Bool>, S.bitsn(32n, v), S.bitsn(Nat.add(T, R), v), S.app(S.bitsn(T, v), S.bitsn(R, U32.shrn(v, T))), Equal.cong(Nat, List<&2, Bool>, n => S.bitsn(n, v), 32n, Nat.add(T, R), Equal.sym(Nat, Nat.add(T, R), 32n, e)), RB.split(T, R, v))
''')
P, Q, R, K = bn("T", "lo"), bn("1n+m", "U32.shrn(lo, T)"), bn("T", "hi"), bn("1n+m", "U32.shrn(hi, T)")
ZT = Z("T"); L2 = "U32.shrn(hi, T)"
o.append(f'''
# Exported: the buffer is its first T bits and the buffer fun leaves
def FUN(+lo: U32, +hi: U32, {HS}) -> {{S.app(S.bitsn(T, lo), B64({FU}, {L2})) == S.app(B64(lo, hi), S.zeros(T)) : List<&2, Bool>}}:
  +e1 = e32(T, m, e)
  +e2 = e32c(T, m, e)
''')
o.append("  " + chain(LB, A(P, f"B64({FU}, {L2})"),
  (C(f"y => {A(P, A('y', bn('32n', L2)))}", bn("32n", FU), A(Q, R), "FUN.lo(lo, hi, t, T, m, ht, e)"), A(P, A(A(Q, R), bn("32n", L2)))),
  (C(f"y => {A(P, A(A(Q, R), 'y'))}", bn("32n", L2), A(K, ZT), "bits.shr(hi, T, 1n+m, e2)"), A(P, A(A(Q, R), A(K, ZT)))),
  (C(f"y => {A(P, 'y')}", A(A(Q, R), A(K, ZT)), A(Q, A(R, A(K, ZT))), asc(Q, R, A(K, ZT))), A(P, A(Q, A(R, A(K, ZT))))),
  ("<" + asc(P, Q, A(R, A(K, ZT))), A(A(P, Q), A(R, A(K, ZT)))),
  (C(f"y => {A(A(P, Q), 'y')}", A(R, A(K, ZT)), A(A(R, K), ZT), sym(LB, A(A(R, K), ZT), A(R, A(K, ZT)), asc(R, K, ZT))), A(A(P, Q), A(A(R, K), ZT))),
  (C(f"y => {A('y', A(A(R, K), ZT))}", A(P, Q), bn("32n", "lo"), sym(LB, bn("32n", "lo"), A(P, Q), "sp32(lo, T, 1n+m, e1)")), A(bn("32n", "lo"), A(A(R, K), ZT))),
  (C(f"y => {A(bn('32n', 'lo'), A('y', ZT))}", A(R, K), bn("32n", "hi"), sym(LB, bn("32n", "hi"), A(R, K), "sp32(hi, T, 1n+m, e1)")), A(bn("32n", "lo"), A(bn("32n", "hi"), ZT))),
  ("<" + asc(bn("32n", "lo"), bn("32n", "hi"), ZT), A("B64(lo, hi)", ZT))) + "\n")
bb = "B64(lo, hi)"
o.append(f'''
# Exported: the buffer's first T bits, when it holds a ++ Y and |a| = T <= 32
def LOW(+lo: U32, +hi: U32, +T: Nat, +R: Nat, +e: {{Nat.add(T, R) == 32n : Nat}}, +a: List<&2, Bool>, +Y: List<&2, Bool>, +ha: {{S.blen(a) == T : Nat}}, +h: {{{bb} == S.app(a, Y) : List<&2, Bool>}}) -> {{S.bitsn(T, lo) == a : List<&2, Bool>}}:
  RB.cancel.l(S.bitsn(T, lo), S.app(S.bitsn(R, U32.shrn(lo, T)), S.bitsn(32n, hi)), a, Y, Equal.trans(Nat, S.blen(S.bitsn(T, lo)), T, S.blen(a), RB.bits.len(T, lo), Equal.sym(Nat, S.blen(a), T, ha)),
''')
W = bn("R", "U32.shrn(lo, T)"); H = bn("32n", "hi")
o.append("    " + chain(LB, A(P, A(W, H)), ("<" + asc(P, W, H), A(A(P, W), H)), (C(f"y => {A('y', H)}", A(P, W), bn("32n", "lo"), sym(LB, bn("32n", "lo"), A(P, W), "sp32(lo, T, R, e)")), bb), ("h", A("a", "Y"))) + ")\n")
NB = f"B64({FU}, {L2})"
o.append(f'''
# Exported: T <= 31 bits a taken off a buffer of a ++ X and z zeros
def TAKE(+lo: U32, +hi: U32, {HS}, +a: List<&2, Bool>, +X: List<&2, Bool>, +z: Nat, +ha: {{S.blen(a) == T : Nat}}, +h: {{{bb} == S.app(S.app(a, X), S.zeros(z)) : List<&2, Bool>}}) -> {{{NB} == S.app(X, S.zeros(Nat.add(z, T))) : List<&2, Bool>}}:
  RB.cancel.r(S.bitsn(T, lo), {NB}, a, S.app(X, S.zeros(Nat.add(z, T))), Equal.trans(Nat, S.blen(S.bitsn(T, lo)), T, S.blen(a), RB.bits.len(T, lo), Equal.sym(Nat, S.blen(a), T, ha)),
''')
Zz = Z("z")
o.append("    " + chain(LB, A(P, NB), ("FUN(lo, hi, t, T, m, ht, e)", A(bb, ZT)),
  (C(f"y => {A('y', ZT)}", bb, A(A("a", "X"), Zz), "h"), A(A(A("a", "X"), Zz), ZT)),
  (asc(A("a", "X"), Zz, ZT), A(A("a", "X"), A(Zz, ZT))),
  (C(f"y => {A(A('a', 'X'), 'y')}", A(Zz, ZT), Z("Nat.add(z, T)"), "RB.zeros.add(z, T)"), A(A("a", "X"), Z("Nat.add(z, T)"))),
  (asc("a", "X", Z("Nat.add(z, T)")), A("a", A("X", Z("Nat.add(z, T)"))))) + ")\n")
lo2 = "U32.or(lo, U32.shln(w, C))"; hi2 = "U32.shrn(U32.shr(w), m)"; w1, w2 = bn("1n+m", "w"), bn("C", "U32.shrn(w, 1n+m)")
Z1 = Z("1n+m")
o.append(f'''
# Exported: 32 bits more: w put in after C < 32 bits X
def RFL(+lo: U32, +hi: U32, +w: U32, +C: Nat, +m: Nat, +e: {{Nat.add(C, m) == 31n : Nat}}, +X: List<&2, Bool>, +hX: {{S.blen(X) == C : Nat}}, +h: {{{bb} == S.app(X, S.zeros(Nat.add(1n+m, 32n))) : List<&2, Bool>}}) -> {{B64({lo2}, {hi2}) == S.app(S.app(X, S.bitsn(32n, w)), S.zeros(1n+m)) : List<&2, Bool>}}:
  +e1 = e32(C, m, e)
  +e2 = e32c(C, m, e)
''')
ZZ = Z("Nat.add(1n+m, 32n)")
o.append("  +hlo = RB.cancel.l(S.bitsn(32n, lo), S.bitsn(32n, hi), S.app(X, S.zeros(1n+m)), S.zeros(32n), " +
  chain("Nat", "S.blen(S.bitsn(32n, lo))", ("RB.bits.len(32n, lo)", "32n"), ("<e1", "Nat.add(C, 1n+m)"),
    (cong("Nat", "Nat", "y => Nat.add(y, 1n+m)", "C", "S.blen(X)", sym("Nat", "S.blen(X)", "C", "hX")), "Nat.add(S.blen(X), 1n+m)"),
    (cong("Nat", "Nat", "y => Nat.add(S.blen(X), y)", "1n+m", f"S.blen({Z1})", sym("Nat", f"S.blen({Z1})", "1n+m", "RB.zeros.len(1n+m)")), f"Nat.add(S.blen(X), S.blen({Z1}))"),
    (f"<RB.app.len(X, {Z1})", f"S.blen(S.app(X, {Z1}))")) + ", " +
  chain(LB, bb, ("h", A("X", ZZ)), (C("y => S.app(X, y)", ZZ, A(Z1, Z("32n")), sym(LB, A(Z1, Z("32n")), ZZ, "RB.zeros.add(1n+m, 32n)")), A("X", A(Z1, Z("32n")))), ("<" + asc("X", Z1, Z("32n")), A(A("X", Z1), Z("32n")))) + ")\n")
o.append(f"  +a1 = or.cat(lo, U32.shln(w, C), X, {w1}, C, 1n+m, hX, RB.bits.len(1n+m, w), hlo, bits.shl(w, C, 1n+m, e1))\n")
o.append(f"  +a2 = {tr(LB, bn('32n', hi2), bn('32n', 'U32.shrn(w, 1n+m)'), A(w2, Z1), cong('U32', LB, 'y => S.bitsn(32n, y)', hi2, 'U32.shrn(w, 1n+m)', 'shr.in(w, m)'), 'bits.shr(w, 1n+m, C, e1)')}\n")
o.append("  " + chain(LB, f"B64({lo2}, {hi2})",
  (C(f"y => {A('y', bn('32n', hi2))}", bn("32n", lo2), A("X", w1), "a1"), A(A("X", w1), bn("32n", hi2))),
  (C(f"y => {A(A('X', w1), 'y')}", bn("32n", hi2), A(w2, Z1), "a2"), A(A("X", w1), A(w2, Z1))),
  ("<" + asc(A("X", w1), w2, Z1), A(A(A("X", w1), w2), Z1)),
  (C(f"y => {A('y', Z1)}", A(A("X", w1), w2), A("X", A(w1, w2)), asc("X", w1, w2)), A(A("X", A(w1, w2)), Z1)),
  (C(f"y => {A(A('X', 'y'), Z1)}", A(w1, w2), bn("32n", "w"), sym(LB, bn("32n", "w"), A(w1, w2), "sp32(w, 1n+m, C, e2)")), A(A("X", bn("32n", "w")), Z1))) + "\n")
s = "".join(o).replace("# 31 - t\n", '''def sub0(b: Nat) -> {Nat.sub(b, 0n) == b : Nat}:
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
''')
print(s, end="")
