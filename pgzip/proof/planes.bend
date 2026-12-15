# planes.bend's encoding (PL): for k below 32768 the planes differ and
# pidx gives k back.
import Base
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/divmod.bend as Dm
import ../../proof-kit/packed.bend as Pk
import ../planes.bend as Pl

# a below b: they differ
def NEQ(c: Bool, +a: U32, +b: U32, +ec: {U32.is_eq(a, b) == c : Bool}, +h: {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}) -> {U32.is_eq(a, b) == False{} : Bool}:
  match c:
    case False{}:
      ec
    case True{}:
      +e = Nt.ueq(a, b, ec)
      +h2 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(a)), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), True{}, Equal.cong(U32, Bool, y => Nat.is_lt(U32.to_nat(a), U32.to_nat(y)), a, b, e), h)
      Arr.C1.Bool.clash.ft({U32.is_eq(a, b) == False{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(U32.to_nat(a), U32.to_nat(a)), True{}, Equal.sym(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(a)), False{}, Pk.lt.irrefl(U32.to_nat(a))), h2))

# b below a: they differ
def NEQ2(c: Bool, +a: U32, +b: U32, +ec: {U32.is_eq(a, b) == c : Bool}, +h: {Nat.is_lt(U32.to_nat(b), U32.to_nat(a)) == True{} : Bool}) -> {U32.is_eq(a, b) == False{} : Bool}:
  match c:
    case False{}:
      ec
    case True{}:
      +e = Nt.ueq(a, b, ec)
      +h2 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(b), U32.to_nat(b)), Nat.is_lt(U32.to_nat(b), U32.to_nat(a)), True{}, Equal.cong(U32, Bool, y => Nat.is_lt(U32.to_nat(b), U32.to_nat(y)), b, a, Equal.sym(U32, a, b, e)), h)
      Arr.C1.Bool.clash.ft({U32.is_eq(a, b) == False{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(U32.to_nat(b), U32.to_nat(b)), True{}, Equal.sym(Bool, Nat.is_lt(U32.to_nat(b), U32.to_nat(b)), False{}, Pk.lt.irrefl(U32.to_nat(b))), h2))

# q below 128 when 256 q + r is below N = 128 * 256 (N a parameter, so
# that no check unfolds it)
def Q128(+q: Nat, +r: Nat, +K: Nat, +N: Nat, +hN: {Nat.mul(128n, 256n) == N : Nat}, +e: {Nat.add(Nat.mul(q, 256n), r) == K : Nat}, +hK: {Nat.is_lt(K, N) == True{} : Bool}, c: Bool, +ec: {Nat.is_lt(q, 128n) == c : Bool}) -> {Nat.is_lt(q, 128n) == True{} : Bool}:
  match c:
    case True{}:
      ec
    case False{}:
      +m = Arr.V.Mul.mono(128n, q, 256n, ec)
      +le0 = Nt.ge.lt(Nat.mul(q, 256n), Nat.mul(128n, 256n), m)
      +le = Equal.trans(Bool, Nat.is_lt(N, 1n+Nat.mul(q, 256n)), Nat.is_lt(Nat.mul(128n, 256n), 1n+Nat.mul(q, 256n)), True{}, Equal.cong(Nat, Bool, y => Nat.is_lt(y, 1n+Nat.mul(q, 256n)), N, Nat.mul(128n, 256n), Equal.sym(Nat, Nat.mul(128n, 256n), N, hN)), le0)
      +hq = Nt.lelt(Nat.mul(q, 256n), Nat.add(Nat.mul(q, 256n), r), N, Nt.le.addr(Nat.mul(q, 256n), r), Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.mul(q, 256n), r), N), Nat.is_lt(K, N), True{}, Equal.cong(Nat, Bool, y => Nat.is_lt(y, N), Nat.add(Nat.mul(q, 256n), r), K, e), hK))
      Arr.C1.Bool.clash.ft({Nat.is_lt(q, 128n) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(N, N), True{}, Equal.sym(Bool, Nat.is_lt(N, N), False{}, Pk.lt.irrefl(N)), Nt.lelt(N, Nat.mul(q, 256n), N, le, hq)))

# U32 facts at small values
def B256() -> {Nat.is_lt(Nat.add(128n, 128n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  Arr.BP.lt.trans(Nat.add(128n, 128n), Arr.AR.P2(9n), Arr.C4.Nat.up(32n, 1n), {==}, Nt.p2up(9n, 32n, {==}))

def T256() -> {U32.to_nat(256) == 256n : Nat}:
  {==}

# the index back, from 256 Q + R = K with the planes' values
def BACK(+k: U32, +x: U32, +b1: U32, +cc: U32, +hc: {U32.to_nat(cc) == 256n : Nat}, +Q: Nat, +K: Nat, +hx: {U32.to_nat(x) == Q : Nat}, +hq: {Nat.is_lt(Q, 128n) == True{} : Bool}, +hb: {Nat.add(Nat.mul(Q, 256n), U32.to_nat(b1)) == K : Nat}, +hk: {U32.to_nat(k) == K : Nat}) -> {((x * cc) + b1 : U32) == k : U32}:
  +m1 = Equal.trans(Nat, Nat.mul(U32.to_nat(x), U32.to_nat(cc)), Nat.mul(Q, U32.to_nat(cc)), Nat.mul(Q, 256n), Equal.cong(Nat, Nat, y => Nat.mul(y, U32.to_nat(cc)), U32.to_nat(x), Q, hx), Equal.cong(Nat, Nat, z => Nat.mul(Q, z), U32.to_nat(cc), 256n, hc))
  +hK = Equal.trans(Bool, Nat.is_lt(K, Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(U32.to_nat(k), Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, y => Nat.is_lt(y, Arr.C4.Nat.up(32n, 1n)), K, U32.to_nat(k), Equal.sym(Nat, U32.to_nat(k), K, hk)), Nt.u.val(k))
  +lK = Nt.lelt(Nat.mul(Q, 256n), K, Arr.C4.Nat.up(32n, 1n), Equal.trans(Bool, Nat.is_lt(Nat.mul(Q, 256n), 1n+K), Nat.is_lt(Nat.mul(Q, 256n), 1n+Nat.add(Nat.mul(Q, 256n), U32.to_nat(b1))), True{}, Equal.cong(Nat, Bool, y => Nat.is_lt(Nat.mul(Q, 256n), 1n+y), K, Nat.add(Nat.mul(Q, 256n), U32.to_nat(b1)), Equal.sym(Nat, Nat.add(Nat.mul(Q, 256n), U32.to_nat(b1)), K, hb)), Nt.le.addr(Nat.mul(Q, 256n), U32.to_nat(b1))), hK)
  +em = Nt.mulfit(x, cc, Equal.trans(Bool, Nat.is_lt(Nat.mul(U32.to_nat(x), U32.to_nat(cc)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(Nat.mul(Q, 256n), Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, y => Nat.is_lt(y, Arr.C4.Nat.up(32n, 1n)), Nat.mul(U32.to_nat(x), U32.to_nat(cc)), Nat.mul(Q, 256n), m1), lK))
  +es = Equal.trans(Nat, Nat.add(U32.to_nat((x * cc : U32)), U32.to_nat(b1)), Nat.add(Nat.mul(Q, 256n), U32.to_nat(b1)), K, Equal.cong(Nat, Nat, y => Nat.add(y, U32.to_nat(b1)), U32.to_nat((x * cc : U32)), Nat.mul(Q, 256n), Equal.trans(Nat, U32.to_nat((x * cc : U32)), Nat.mul(U32.to_nat(x), U32.to_nat(cc)), Nat.mul(Q, 256n), em, m1)), hb)
  +ea = Arr.BP.U.add((x * cc : U32), b1, Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat((x * cc : U32)), U32.to_nat(b1)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(K, Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, y => Nat.is_lt(y, Arr.C4.Nat.up(32n, 1n)), Nat.add(U32.to_nat((x * cc : U32)), U32.to_nat(b1)), K, es), hK))
  Nt.uinj(((x * cc) + b1 : U32), k, Equal.trans(Nat, U32.to_nat(((x * cc) + b1 : U32)), K, U32.to_nat(k), Equal.trans(Nat, U32.to_nat(((x * cc) + b1 : U32)), Nat.add(U32.to_nat((x * cc : U32)), U32.to_nat(b1)), K, ea, es), Equal.sym(Nat, U32.to_nat(k), K, hk)))

# by the case of r below 128 (c)
def PLc(c: Bool, +k: U32, +K: Nat, +hk: {U32.to_nat(k) == K : Nat}, +e: {Nat.add(Nat.mul(U32.to_nat(U32.div(k, 256)), 256n), U32.to_nat(U32.mod(k, 256))) == K : Nat}, +hq: {Nat.is_lt(U32.to_nat(U32.div(k, 256)), 128n) == True{} : Bool}, +ec: {U32.is_lt(U32.mod(k, 256), 128) == c : Bool})
    -> {U32.is_eq(Pl.pl1(k), Pl.pl2(k)) == False{} : Bool} & {Pl.pidx(Pl.pl1(k), Pl.pl2(k)) == k : U32}:
  match c:
    case True{}:
      +m = U32.mod(k, 256)
      +x = U32.div(k, 256)
      +Q = U32.to_nat(x)
      +R = U32.to_nat(m)
      +C = U32.to_nat(128)
      +e2 = Equal.cong(Bool, U32, c2 => Pl.pl2s(c2, x), U32.is_lt(m, 128), True{}, ec)
      +ei = Equal.cong(Bool, U32, c2 => ((Pl.pq(c2, Pl.pl2s(c2, x)) * 256) + m : U32), U32.is_lt(m, 128), True{}, ec)
      +er = Equal.trans(Bool, Nat.is_lt(R, C), U32.is_lt(m, 128), True{}, Lk.u.lt(m, 128), ec)
      +y = (128 + x : U32)
      +A = Nat.add(C, Q)
      +ey = Arr.BP.U.add(128, x, Nt.lelt(A, Nat.add(128n, 128n), Arr.C4.Nat.up(32n, 1n), Nt.lt.succ(Q, 128n, hq), B256()))
      +hy = Equal.trans(Bool, Nat.is_lt(U32.to_nat(y), C), Nat.is_lt(A, C), False{}, Equal.cong(Nat, Bool, v => Nat.is_lt(v, C), U32.to_nat(y), A, ey), Dm.nlt_add(C, Q))
      +ex = Equal.trans(Nat, U32.to_nat((y - 128 : U32)), Nat.sub(U32.to_nat(y), C), Q, Arr.BP.U.sub(y, 128, hy), Equal.trans(Nat, Nat.sub(U32.to_nat(y), C), Nat.sub(A, C), Q, Equal.cong(Nat, Nat, v => Nat.sub(v, C), U32.to_nat(y), A, ey), Arr.V.Sub.add(C, Q)))
      +ne = NEQ(U32.is_eq(m, y), m, y, {==}, Equal.trans(Bool, Nat.is_lt(R, U32.to_nat(y)), Nat.is_lt(R, A), True{}, Equal.cong(Nat, Bool, v => Nat.is_lt(R, v), U32.to_nat(y), A, ey), Nt.lt.le(C, R, A, er, Nt.le.addr(C, Q))))
      (Equal.trans(Bool, U32.is_eq(m, Pl.pl2(k)), U32.is_eq(m, y), False{}, Equal.cong(U32, Bool, v => U32.is_eq(m, v), Pl.pl2(k), y, e2), ne),
       Equal.trans(U32, Pl.pidx(m, Pl.pl2(k)), (((y - 128 : U32) * 256) + m : U32), k, ei, BACK(k, (y - 128 : U32), m, 256, T256(), Q, K, ex, hq, e, hk)))
    case False{}:
      +m = U32.mod(k, 256)
      +x = U32.div(k, 256)
      +Q = U32.to_nat(x)
      +R = U32.to_nat(m)
      +C = U32.to_nat(128)
      +e2 = Equal.cong(Bool, U32, c2 => Pl.pl2s(c2, x), U32.is_lt(m, 128), False{}, ec)
      +ei = Equal.cong(Bool, U32, c2 => ((Pl.pq(c2, Pl.pl2s(c2, x)) * 256) + m : U32), U32.is_lt(m, 128), False{}, ec)
      +er = Equal.trans(Bool, Nat.is_lt(R, C), U32.is_lt(m, 128), False{}, Lk.u.lt(m, 128), ec)
      +hqC = hq
      +ne = NEQ2(U32.is_eq(m, x), m, x, {==}, Nt.lt.le(C, Q, R, hqC, Nt.ge.lt(R, C, er)))
      (Equal.trans(Bool, U32.is_eq(m, Pl.pl2(k)), U32.is_eq(m, x), False{}, Equal.cong(U32, Bool, v => U32.is_eq(m, v), Pl.pl2(k), x, e2), ne),
       Equal.trans(U32, Pl.pidx(m, Pl.pl2(k)), ((x * 256) + m : U32), k, ei, BACK(k, x, m, 256, T256(), Q, K, {==}, hq, e, hk)))

# Exported: for k below N = 32768 the planes differ, and pidx gives k back
# (N a parameter: give 32768n and {==})
def PL(+k: U32, +N: Nat, +hN: {Nat.mul(128n, 256n) == N : Nat}, +hK: {Nat.is_lt(U32.to_nat(k), N) == True{} : Bool}) -> {U32.is_eq(Pl.pl1(k), Pl.pl2(k)) == False{} : Bool} & {Pl.pidx(Pl.pl1(k), Pl.pl2(k)) == k : U32}:
  +e = Nt.ud.eq(k, 256, Dm.div.ok(k, 256, {==}, {==}))
  +Q = U32.to_nat(U32.div(k, 256))
  +R = U32.to_nat(U32.mod(k, 256))
  +hq = Q128(Q, R, U32.to_nat(k), N, hN, e, hK, Nat.is_lt(Q, 128n), {==})
  PLc(U32.is_lt(U32.mod(k, 256), 128), k, U32.to_nat(k), {==}, e, hq, {==})
