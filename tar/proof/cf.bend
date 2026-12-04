# tar c's batch configuration, for every thread count th: the chunk budget
# is 4, 8, ..., 60, so the depth D is 19 to 22 and the payload P fits the
# batch with room to spare.
import Base
import ../../deflate/proof/array.bend as Arr
import ../../deflate/proof/link.bend as Lk
import ../../deflate/proof/packed.bend as Pk
import ../../deflate/proof/chunks.bend as Ch
import ../../deflate/proof/hft.bend as Hf
import ../core.bend as Tar
import ./pc.bend as PC

# The U32 facts, for a depth d and a payload p
# ---------------------------------------------

def f1(+d: U32, +p: U32) -> Bool:
  U32.is_lt(d, 29)

def f2(+d: U32, +p: U32) -> Bool:
  U32.is_le(p, 15237120)

def f3(+d: U32, +p: U32) -> Bool:
  U32.is_le(131072, p)

def f4(+d: U32, +p: U32) -> Bool:
  U32.is_lt((32768 + p : U32), Arr.AR.A.pow(24n))

def f5(+d: U32, +p: U32) -> Bool:
  U32.is_lt(((32768 + p : U32) + 16384 : U32), Arr.AR.A.pow(2n+U32.to_nat(d)))

def f6(+d: U32, +p: U32) -> Bool:
  U32.is_lt(p, Arr.AR.A.pow(24n))

def o5(+d: U32, +p: U32) -> Bool:
  Bool.and(f5(d, p), f6(d, p))

def o4(+d: U32, +p: U32) -> Bool:
  Bool.and(f4(d, p), o5(d, p))

def o3(+d: U32, +p: U32) -> Bool:
  Bool.and(f3(d, p), o4(d, p))

def o2(+d: U32, +p: U32) -> Bool:
  Bool.and(f2(d, p), o3(d, p))

def ok(+d: U32, +p: U32) -> Bool:
  Bool.and(f1(d, p), o2(d, p))

def g1(+d: U32, +p: U32, +h: {ok(d, p) == True{} : Bool}) -> {f1(d, p) == True{} : Bool}:
  Arr.BP.and.l(f1(d, p), o2(d, p), h)

def q2(+d: U32, +p: U32, +h: {ok(d, p) == True{} : Bool}) -> {o2(d, p) == True{} : Bool}:
  Arr.BP.and.r(f1(d, p), o2(d, p), h)

def g2(+d: U32, +p: U32, +h: {ok(d, p) == True{} : Bool}) -> {f2(d, p) == True{} : Bool}:
  Arr.BP.and.l(f2(d, p), o3(d, p), q2(d, p, h))

def q3(+d: U32, +p: U32, +h: {ok(d, p) == True{} : Bool}) -> {o3(d, p) == True{} : Bool}:
  Arr.BP.and.r(f2(d, p), o3(d, p), q2(d, p, h))

def g3(+d: U32, +p: U32, +h: {ok(d, p) == True{} : Bool}) -> {f3(d, p) == True{} : Bool}:
  Arr.BP.and.l(f3(d, p), o4(d, p), q3(d, p, h))

def q4(+d: U32, +p: U32, +h: {ok(d, p) == True{} : Bool}) -> {o4(d, p) == True{} : Bool}:
  Arr.BP.and.r(f3(d, p), o4(d, p), q3(d, p, h))

def g4(+d: U32, +p: U32, +h: {ok(d, p) == True{} : Bool}) -> {f4(d, p) == True{} : Bool}:
  Arr.BP.and.l(f4(d, p), o5(d, p), q4(d, p, h))

def q5(+d: U32, +p: U32, +h: {ok(d, p) == True{} : Bool}) -> {o5(d, p) == True{} : Bool}:
  Arr.BP.and.r(f4(d, p), o5(d, p), q4(d, p, h))

def g5(+d: U32, +p: U32, +h: {ok(d, p) == True{} : Bool}) -> {f5(d, p) == True{} : Bool}:
  Arr.BP.and.l(f5(d, p), f6(d, p), q5(d, p, h))

def g6(+d: U32, +p: U32, +h: {ok(d, p) == True{} : Bool}) -> {f6(d, p) == True{} : Bool}:
  Arr.BP.and.r(f5(d, p), f6(d, p), q5(d, p, h))

# The facts hold for every th
# ---------------------------

# th is a small literal k
def TK(+th: U32, +k: U32, +e: {U32.to_nat(th) == U32.to_nat(k) : Nat}, +hk: {ok(PC.dep(k), PC.pay(k)) == True{} : Bool}) -> {ok(PC.dep(th), PC.pay(th)) == True{} : Bool}:
  +ek = Hf.uinj(th, k, e)
  Equal.trans(Bool, ok(PC.dep(th), PC.pay(th)), ok(PC.dep(k), PC.pay(k)), True{}, Equal.cong(U32, Bool, t => ok(PC.dep(t), PC.pay(t)), th, k, ek), hk)

def LO(n: Nat, +th: U32, +e: {U32.to_nat(th) == n : Nat}, +h: {Nat.is_lt(n, 16n) == True{} : Bool}) -> {ok(PC.dep(th), PC.pay(th)) == True{} : Bool}:
  match n:
    case 0n:
      TK(th, 0, e, {==})
    case 1n:
      TK(th, 1, e, {==})
    case 2n:
      TK(th, 2, e, {==})
    case 3n:
      TK(th, 3, e, {==})
    case 4n:
      TK(th, 4, e, {==})
    case 5n:
      TK(th, 5, e, {==})
    case 6n:
      TK(th, 6, e, {==})
    case 7n:
      TK(th, 7, e, {==})
    case 8n:
      TK(th, 8, e, {==})
    case 9n:
      TK(th, 9, e, {==})
    case 10n:
      TK(th, 10, e, {==})
    case 11n:
      TK(th, 11, e, {==})
    case 12n:
      TK(th, 12, e, {==})
    case 13n:
      TK(th, 13, e, {==})
    case 14n:
      TK(th, 14, e, {==})
    case 15n:
      TK(th, 15, e, {==})
    case 16n+x:
      Arr.C1.Bool.clash.ft({ok(PC.dep(th), PC.pay(th)) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(x, 0n), True{}, Equal.sym(Bool, Nat.is_lt(x, 0n), False{}, Arr.V.Lt.no0(x)), h))

def ne0(n: Nat, h: {Nat.is_lt(n, 16n) == False{} : Bool}) -> {Cmp.is_eq(Nat.cmp(n, 0n)) == False{} : Bool}:
  match n:
    case 0n:
      Arr.C1.Bool.clash.tf({Cmp.is_eq(Nat.cmp(0n, 0n)) == False{} : Bool}, h)
    case 1n+p:
      {==}

# n >= 1 + m: n > m
def ge(n: Nat, m: Nat, h: {Nat.is_lt(n, 1n+m) == False{} : Bool}) -> {Cmp.is_gt(Nat.cmp(n, m)) == True{} : Bool}:
  match n m:
    case 0n m:
      Arr.C1.Bool.clash.tf({Cmp.is_gt(Nat.cmp(0n, m)) == True{} : Bool}, h)
    case 1n+a 0n:
      {==}
    case 1n+a 1n+b:
      ge(a, b, h)

# th >= 16: the budget is 60
def B60(+th: U32, +hb: {Nat.is_lt(U32.to_nat(th), 16n) == False{} : Bool}) -> {Tar.batch_chunk_budget(th) == 60 : U32}:
  +n = U32.to_nat(th)
  +h0 = Equal.trans(Bool, U32.is_eq(th, 0), Cmp.is_eq(Nat.cmp(n, 0n)), False{}, Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), U32.cmp(th, 0), Nat.cmp(n, U32.to_nat(0)), Equal.sym(Cmp, Nat.cmp(n, U32.to_nat(0)), U32.cmp(th, 0), Arr.BP.U.cmp(th, 0))), ne0(n, hb))
  +h15 = Equal.trans(Bool, U32.is_gt(th, 15), Cmp.is_gt(Nat.cmp(n, 15n)), True{}, Equal.cong(Cmp, Bool, c => Cmp.is_gt(c), U32.cmp(th, 15), Nat.cmp(n, U32.to_nat(15)), Equal.sym(Cmp, Nat.cmp(n, U32.to_nat(15)), U32.cmp(th, 15), Arr.BP.U.cmp(th, 15))), ge(n, 15n, hb))
  +e1 = Equal.cong(Bool, U32, b => Tar.pick(U32.is_gt(Tar.pick(b, 1, th), 15), 60, (Tar.pick(b, 1, th) * 4 : U32)), U32.is_eq(th, 0), False{}, h0)
  +e2 = Equal.cong(Bool, U32, b => Tar.pick(b, 60, (th * 4 : U32)), U32.is_gt(th, 15), True{}, h15)
  Equal.trans(U32, Tar.batch_chunk_budget(th), Tar.pick(U32.is_gt(th, 15), 60, (th * 4 : U32)), 60, e1, e2)

def HI(+th: U32, +hb: {Nat.is_lt(U32.to_nat(th), 16n) == False{} : Bool}) -> {ok(PC.dep(th), PC.pay(th)) == True{} : Bool}:
  +e = Equal.cong(U32, Bool, c => ok(Tar.batch_depth(c), (c * 253952 : U32)), Tar.batch_chunk_budget(th), 60, B60(th, hb))
  Equal.trans(Bool, ok(PC.dep(th), PC.pay(th)), ok(Tar.batch_depth(60), (60 * 253952 : U32)), True{}, e, {==})

def SP(b: Bool, +th: U32, +hb: {Nat.is_lt(U32.to_nat(th), 16n) == b : Bool}) -> {ok(PC.dep(th), PC.pay(th)) == True{} : Bool}:
  match b:
    case True{}:
      LO(U32.to_nat(th), th, {==}, hb)
    case False{}:
      HI(th, hb)

def OK(+th: U32) -> {ok(PC.dep(th), PC.pay(th)) == True{} : Bool}:
  SP(Nat.is_lt(U32.to_nat(th), 16n), th, {==})

# U32 to Nat
# ----------

def lts(n: Nat) -> {Nat.is_lt(n, 1n+n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      lts(p)

# x < k as Nats
def ULT(+x: U32, +k: U32, +K: Nat, +ek: {U32.to_nat(k) == K : Nat}, +h: {U32.is_lt(x, k) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(x), K) == True{} : Bool}:
  +h1 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(x), U32.to_nat(k)), U32.is_lt(x, k), True{}, Lk.u.lt(x, k), h)
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(x), K), Nat.is_lt(U32.to_nat(x), U32.to_nat(k)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(x), z), K, U32.to_nat(k), Equal.sym(Nat, U32.to_nat(k), K, ek)), h1)

# x < 2^e as Nats
def BLW(+x: U32, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h: {U32.is_lt(x, Arr.AR.A.pow(e)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(x), Arr.AR.P2(e)) == True{} : Bool}:
  ULT(x, Arr.AR.A.pow(e), Arr.AR.P2(e), Arr.AR.pow.val(e, he), h)

# a + b, both below 2^24, does not wrap
def ADD24(+a: U32, +b: U32, +A: Nat, +B: Nat, +ea: {U32.to_nat(a) == A : Nat}, +eb: {U32.to_nat(b) == B : Nat}, +ha: {U32.is_lt(a, Arr.AR.A.pow(24n)) == True{} : Bool}, +hb: {U32.is_lt(b, Arr.AR.A.pow(24n)) == True{} : Bool}) -> {U32.to_nat((a + b : U32)) == Nat.add(A, B) : Nat}:
  +hA = Equal.trans(Bool, Nat.is_lt(A, Arr.AR.P2(24n)), Nat.is_lt(U32.to_nat(a), Arr.AR.P2(24n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(24n)), A, U32.to_nat(a), Equal.sym(Nat, U32.to_nat(a), A, ea)), BLW(a, 24n, {==}, ha))
  +hB = Equal.trans(Bool, Nat.is_lt(B, Arr.AR.P2(24n)), Nat.is_lt(U32.to_nat(b), Arr.AR.P2(24n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(24n)), B, U32.to_nat(b), Equal.sym(Nat, U32.to_nat(b), B, eb)), BLW(b, 24n, {==}, hb))
  +hA1 = Arr.BP.lt.trans(A, Arr.AR.P2(24n), 1n+Arr.AR.P2(24n), hA, lts(Arr.AR.P2(24n)))
  +hs = Ch.addlt(A, B, Arr.AR.P2(24n), hA1, hB)
  +hu = Arr.BP.lt.trans(Nat.add(A, B), Arr.AR.P2(1n+24n), Arr.C4.Nat.up(32n, 1n), Ch.dbl.p2(24n, Nat.add(A, B), hs), Ch.p2up(1n+24n, 32n, {==}))
  +eAB = Equal.trans(Nat, Nat.add(U32.to_nat(a), U32.to_nat(b)), Nat.add(A, U32.to_nat(b)), Nat.add(A, B), Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(b)), U32.to_nat(a), A, ea), Equal.cong(Nat, Nat, z => Nat.add(A, z), U32.to_nat(b), B, eb))
  +hab = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(a), U32.to_nat(b)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(Nat.add(A, B), Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(U32.to_nat(a), U32.to_nat(b)), Nat.add(A, B), eAB), hu)
  Equal.trans(Nat, U32.to_nat((a + b : U32)), Nat.add(U32.to_nat(a), U32.to_nat(b)), Nat.add(A, B), Arr.BP.U.add(a, b, hab), eAB)

def s2(+d: Nat, h: {Nat.is_lt(d, 29n) == True{} : Bool}) -> {Nat.is_lt(2n+d, 31n) == True{} : Bool}:
  h

def bdp(+d: Nat) -> {Lk.Bd(d) == Arr.AR.P2(2n+d) : Nat}:
  {==}

# 32768 + p <= 2^24
def P24(+p: U32, +h4: {U32.is_lt((32768 + p : U32), Arr.AR.A.pow(24n)) == True{} : Bool}, +h6: {U32.is_lt(p, Arr.AR.A.pow(24n)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(32768n, U32.to_nat(p)), 1n+Arr.AR.P2(24n)) == True{} : Bool}:
  +Q = U32.to_nat(32768)
  +P = U32.to_nat(p)
  +eX = ADD24(32768, p, Q, P, {==}, {==}, {==}, h6)
  +hx = BLW((32768 + p : U32), 24n, {==}, h4)
  +hy = Equal.trans(Bool, Nat.is_lt(Nat.add(Q, P), Arr.AR.P2(24n)), Nat.is_lt(U32.to_nat((32768 + p : U32)), Arr.AR.P2(24n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(24n)), Nat.add(Q, P), U32.to_nat((32768 + p : U32)), Equal.sym(Nat, U32.to_nat((32768 + p : U32)), Nat.add(Q, P), eX)), hx)
  +hz = Arr.BP.lt.trans(Nat.add(Q, P), Arr.AR.P2(24n), 1n+Arr.AR.P2(24n), hy, lts(Arr.AR.P2(24n)))
  Equal.trans(Bool, Nat.is_lt(Nat.add(32768n, P), 1n+Arr.AR.P2(24n)), Nat.is_lt(Nat.add(Q, P), 1n+Arr.AR.P2(24n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, P), 1n+Arr.AR.P2(24n)), 32768n, Q, Pk.eq.true(32768n, Q, {==})), hz)

# 32768 + p + 16384 < 4 2^d
def ROOM(+p: U32, +d: Nat, +hq: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h4: {U32.is_lt((32768 + p : U32), Arr.AR.A.pow(24n)) == True{} : Bool}, +h5: {U32.is_lt(((32768 + p : U32) + 16384 : U32), Arr.AR.A.pow(2n+d)) == True{} : Bool}, +h6: {U32.is_lt(p, Arr.AR.A.pow(24n)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.add(32768n, U32.to_nat(p)), 16384n), Lk.Bd(d)) == True{} : Bool}:
  +Q = U32.to_nat(32768)
  +R = U32.to_nat(16384)
  +P = U32.to_nat(p)
  +Y = U32.to_nat(((32768 + p : U32) + 16384 : U32))
  +S = Nat.add(Nat.add(Q, P), R)
  +eX = ADD24(32768, p, Q, P, {==}, {==}, {==}, h6)
  +eY = ADD24((32768 + p : U32), 16384, Nat.add(Q, P), R, eX, {==}, h4, {==})
  +hy = BLW(((32768 + p : U32) + 16384 : U32), 2n+d, hq, h5)
  +h1 = Equal.trans(Bool, Nat.is_lt(S, Arr.AR.P2(2n+d)), Nat.is_lt(Y, Arr.AR.P2(2n+d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(2n+d)), S, Y, Equal.sym(Nat, Y, S, eY)), hy)
  +h2b = Equal.trans(Bool, Nat.is_lt(S, Lk.Bd(d)), Nat.is_lt(S, Arr.AR.P2(2n+d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(S, z), Lk.Bd(d), Arr.AR.P2(2n+d), bdp(d)), h1)
  +h3 = Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.add(32768n, P), R), Lk.Bd(d)), Nat.is_lt(S, Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(Nat.add(z, P), R), Lk.Bd(d)), 32768n, Q, Pk.eq.true(32768n, Q, {==})), h2b)
  Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.add(32768n, P), 16384n), Lk.Bd(d)), Nat.is_lt(Nat.add(Nat.add(32768n, P), R), Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(Nat.add(32768n, P), z), Lk.Bd(d)), 16384n, R, Pk.eq.true(16384n, R, {==})), h3)

# The exported facts
# ------------------

def d29(+th: U32) -> {Nat.is_lt(U32.to_nat(PC.dep(th)), 29n) == True{} : Bool}:
  ULT(PC.dep(th), 29, 29n, {==}, g1(PC.dep(th), PC.pay(th), OK(th)))

def d31(+th: U32) -> {Nat.is_lt(2n+U32.to_nat(PC.dep(th)), 31n) == True{} : Bool}:
  s2(U32.to_nat(PC.dep(th)), d29(th))

def hd(+th: U32) -> {Nat.is_lt(U32.to_nat(PC.dep(th)), 32n) == True{} : Bool}:
  Arr.BP.lt.trans(U32.to_nat(PC.dep(th)), 29n, 32n, d29(th), {==})

def h2(+th: U32) -> {Nat.is_lt(2n+U32.to_nat(PC.dep(th)), 32n) == True{} : Bool}:
  Arr.BP.lt.trans(2n+U32.to_nat(PC.dep(th)), 31n, 32n, d31(th), {==})

def room(+th: U32) -> {Nat.is_lt(Nat.add(Nat.add(32768n, U32.to_nat(PC.pay(th))), 16384n), Lk.Bd(U32.to_nat(PC.dep(th)))) == True{} : Bool}:
  ROOM(PC.pay(th), U32.to_nat(PC.dep(th)), h2(th), g4(PC.dep(th), PC.pay(th), OK(th)), g5(PC.dep(th), PC.pay(th), OK(th)), g6(PC.dep(th), PC.pay(th), OK(th)))

def pmax(+th: U32) -> {U32.is_le(PC.pay(th), 15237120) == True{} : Bool}:
  g2(PC.dep(th), PC.pay(th), OK(th))

def pmin(+th: U32) -> {U32.is_le(131072, PC.pay(th)) == True{} : Bool}:
  g3(PC.dep(th), PC.pay(th), OK(th))

def p24(+th: U32) -> {Nat.is_lt(Nat.add(32768n, U32.to_nat(PC.pay(th))), 1n+Arr.AR.P2(24n)) == True{} : Bool}:
  P24(PC.pay(th), g4(PC.dep(th), PC.pay(th), OK(th)), g6(PC.dep(th), PC.pay(th), OK(th)))
