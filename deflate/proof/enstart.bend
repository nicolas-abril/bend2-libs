# L7, encoder chunks, part 5: BKL at a chunk's start. The first state
# (fresh store at i0, the dictionary's tables M, done = stop = i0 >= n)
# satisfies zinv from B = i0; the closed facts of the level's speed
# (E = 15 lazy / 14 greedy, the token cap ku) and the pass's fuel bound
# hL hold; BKS is BKL there, leaving the run's end (hend) and df_1's
# effect per block (DFH). See PROOF-PLAN.md (Encoder chunks).
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ./lz77.bend as L
import ./lzc.bend as C
import ./lzt.bend as T
import ./lzp.bend as P
import ./lzs.bend as S
import ./lzl.bend as Z
import ./lzz.bend as Y
import ./writer.bend as Wr
import ./tables.bend as Tb
import ./enbk.bend as Eb
import ./enloop.bend as El
import ../deflate.bend as D
import ../../proof-kit/nat.bend as Nt

# Nat facts
# ---------

# I <= N gives N >= I
def nle(I: Nat, N: Nat, h: {Nat.is_lt(I, 1n+N) == True{} : Bool}) -> {Nat.is_lt(N, I) == False{} : Bool}:
  match I N:
    case 0n 0n:
      {==}
    case 0n 1n+(+b):
      {==}
    case 1n+(+a) 0n:
      Nt.lt0.no({Nat.is_lt(0n, 1n+a) == False{} : Bool}, a, h)
    case 1n+(+a) 1n+(+b):
      nle(a, b, h)

# (N - I) + 3 <= N + 3
def sub3(N: Nat, I: Nat) -> {Nat.is_lt(Nat.add(Nat.sub(N, I), 3n), 1n+Nat.add(N, 3n)) == True{} : Bool}:
  match N I:
    case 0n I2:
      {==}
    case 1n+(+a) 0n:
      Nt.lt.self2(Nat.add(1n+a, 3n))
    case 1n+(+a) 1n+(+b):
      L.lt.trans(Nat.add(Nat.sub(a, b), 3n), 1n+Nat.add(a, 3n), 2n+Nat.add(a, 3n), sub3(a, b), Nt.lt.self2(1n+Nat.add(a, 3n)))

def lt.a4(a: Nat, +I: Nat) -> {Nat.is_lt(a, Nat.add(Nat.add(a, 4n), I)) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+b:
      lt.a4(b, I)

# N < (N - I) + 4 + I for I <= N
def HL(N: Nat, I: Nat, h: {Nat.is_lt(I, 1n+N) == True{} : Bool}) -> {Nat.is_lt(N, Nat.add(Nat.add(Nat.sub(N, I), 4n), I)) == True{} : Bool}:
  match N I:
    case 0n I2:
      {==}
    case 1n+(+a) 0n:
      lt.a4(a, 0n)
    case 1n+(+a) 1n+(+b):
      Equal.trans(Bool, Nat.is_lt(1n+a, Nat.add(Nat.add(Nat.sub(a, b), 4n), 1n+b)), Nat.is_lt(1n+a, 1n+Nat.add(Nat.add(Nat.sub(a, b), 4n), b)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(1n+a, z), Nat.add(Nat.add(Nat.sub(a, b), 4n), 1n+b), 1n+Nat.add(Nat.add(Nat.sub(a, b), 4n), b), Arr.C4.Nat.add_succ(Nat.add(Nat.sub(a, b), 4n), b)),
        HL(a, b, h))

# K < P gives 2K + 1 < 2P
def dbl.lt(K: Nat, Pn: Nat, h: {Nat.is_lt(K, Pn) == True{} : Bool}) -> {Nat.is_lt(1n+Nat.double(K), Nat.double(Pn)) == True{} : Bool}:
  match K Pn:
    case 0n 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(1n, 0n) == True{} : Bool}, h)
    case 0n 1n+(+q):
      {==}
    case 1n+(+k) 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(1n+Nat.double(1n+k), 0n) == True{} : Bool}, h)
    case 1n+(+k) 1n+(+q):
      dbl.lt(k, q, h)

# U32 facts
# ---------

def ult.t(+a: U32, +b: U32, +h: {U32.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), U32.is_lt(a, b), True{}, Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), U32.cmp(a, b), Arr.BP.U.cmp(a, b)), h)

def e4() -> {U32.to_nat(4) == 4n : Nat}:
  {==}

# x + 4 for x + 3 below 2^d (d < 32)
def add4(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +x: U32, +X: Nat, +hx: {U32.to_nat(x) == X : Nat}, +h: {Nat.is_lt(Nat.add(X, 3n), Arr.AR.P2(d)) == True{} : Bool}) -> {U32.to_nat((x + 4 : U32)) == Nat.add(X, 4n) : Nat}:
  +e1 = Equal.trans(Nat, Nat.add(U32.to_nat(x), U32.to_nat(4)), Nat.add(X, U32.to_nat(4)), Nat.add(X, 4n), Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(4)), U32.to_nat(x), X, hx), Equal.cong(Nat, Nat, z => Nat.add(X, z), U32.to_nat(4), 4n, e4()))
  +h1 = Nt.le.lt(1n+Nat.add(X, 3n), Arr.AR.P2(d), Arr.C4.Nat.up(32n, 1n), h, L.p2u32(d, hd))
  +h4 = Equal.trans(Bool, Nat.is_lt(Nat.add(X, 4n), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(1n+Nat.add(X, 3n), Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(X, 4n), 1n+Nat.add(X, 3n), Arr.C4.Nat.add_succ(X, 3n)), h1)
  +hs = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(x), U32.to_nat(4)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(Nat.add(X, 4n), Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(U32.to_nat(x), U32.to_nat(4)), Nat.add(X, 4n), e1), h4)
  Equal.trans(Nat, U32.to_nat((x + 4 : U32)), Nat.add(U32.to_nat(x), U32.to_nat(4)), Nat.add(X, 4n), Arr.BP.U.add(x, 4, hs), e1)

# the pass's fuel lf = n - i0 + 4 is (N - I0) + 4
def LF(+n: U32, +i0: U32, +N: Nat, +Db: Nat, +hN: {U32.to_nat(n) == N : Nat}, +hI: {Nat.is_lt(U32.to_nat(i0), 1n+N) == True{} : Bool}, +hDb: {Nat.is_lt(Db, 32n) == True{} : Bool}, +hNb: {Nat.is_lt(Nat.add(N, 3n), Arr.AR.P2(Db)) == True{} : Bool})
    -> {U32.to_nat((n - i0 + 4 : U32)) == Nat.add(Nat.sub(N, U32.to_nat(i0)), 4n) : Nat}:
  +I0 = U32.to_nat(i0)
  +hf = Equal.trans(Bool, Nat.is_lt(U32.to_nat(n), I0), Nat.is_lt(N, I0), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, I0), U32.to_nat(n), N, hN), nle(I0, N, hI))
  +es = Equal.trans(Nat, U32.to_nat((n - i0 : U32)), Nat.sub(U32.to_nat(n), I0), Nat.sub(N, I0), Arr.BP.U.sub(n, i0, hf), Equal.cong(Nat, Nat, z => Nat.sub(z, I0), U32.to_nat(n), N, hN))
  add4(Db, hDb, (n - i0 : U32), Nat.sub(N, I0), es, Nt.le.lt(Nat.add(Nat.sub(N, I0), 3n), Nat.add(N, 3n), Arr.AR.P2(Db), sub3(N, I0), hNb))

# BKL's hL at the start: N < lf + I0
def HLS(+n: U32, +i0: U32, +N: Nat, +Db: Nat, +hN: {U32.to_nat(n) == N : Nat}, +hI: {Nat.is_lt(U32.to_nat(i0), 1n+N) == True{} : Bool}, +hDb: {Nat.is_lt(Db, 32n) == True{} : Bool}, +hNb: {Nat.is_lt(Nat.add(N, 3n), Arr.AR.P2(Db)) == True{} : Bool})
    -> {Nat.is_lt(N, Nat.add(U32.to_nat((n - i0 + 4 : U32)), U32.to_nat(i0))) == True{} : Bool}:
  +I0 = U32.to_nat(i0)
  Equal.trans(Bool, Nat.is_lt(N, Nat.add(U32.to_nat((n - i0 + 4 : U32)), I0)), Nat.is_lt(N, Nat.add(Nat.add(Nat.sub(N, I0), 4n), I0)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(N, Nat.add(z, I0)), U32.to_nat((n - i0 + 4 : U32)), Nat.add(Nat.sub(N, I0), 4n), LF(n, i0, N, Db, hN, hI, hDb, hNb)),
    HL(N, I0, hI))

# The level's closed facts
# ------------------------

# zinv's E: 15 at the lazy levels (16-bit token codes), 14 at the greedy ones
def kE(slow: Bool) -> Nat:
  match slow:
    case True{}:
      15n
    case False{}:
      14n

def HE(slow: Bool) -> {Nat.is_lt(kE(slow), 31n) == True{} : Bool}:
  match slow:
    case True{}:
      {==}
    case False{}:
      {==}

def EDK(slow: Bool) -> {U32.to_nat(D.pick(U32.is_eq(D.ts_mk(slow), 16383), 15, 16)) == 1n+kE(slow) : Nat}:
  match slow:
    case True{}:
      {==}
    case False{}:
      {==}

# the cap as KE (ku := kc(slow) at the top)
def KEC(slow: Bool) -> El.KE(slow, El.kc(slow)):
  match slow:
    case True{}:
      {==}
    case False{}:
      {==}

# ku < 2^E gives 2 ku + 1 < 2^(E+1)
def KD(+E: Nat, +hE: {Nat.is_lt(E, 32n) == True{} : Bool}, +ku: U32, +hu: {U32.is_lt(ku, Arr.AR.A.pow(E)) == True{} : Bool}) -> {Nat.is_lt(1n+Nat.double(U32.to_nat(ku)), Arr.AR.P2(1n+E)) == True{} : Bool}:
  +h1 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(ku), Arr.AR.P2(E)), Nat.is_lt(U32.to_nat(ku), U32.to_nat(Arr.AR.A.pow(E))), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(ku), z), Arr.AR.P2(E), U32.to_nat(Arr.AR.A.pow(E)), Equal.sym(Nat, U32.to_nat(Arr.AR.A.pow(E)), Arr.AR.P2(E), Arr.AR.pow.val(E, hE))),
    ult.t(ku, Arr.AR.A.pow(E), hu))
  dbl.lt(U32.to_nat(ku), Arr.AR.P2(E), h1)

def HKD(slow: Bool, +ku: U32, +heK: El.KE(slow, ku)) -> {Nat.is_lt(1n+Nat.double(U32.to_nat(ku)), Arr.AR.P2(1n+kE(slow))) == True{} : Bool}:
  match slow:
    case True{}:
      KD(kE(True{}), {==}, ku, Equal.trans(Bool, U32.is_lt(ku, Arr.AR.A.pow(15n)), U32.is_lt(32760, Arr.AR.A.pow(15n)), True{}, Equal.cong(U32, Bool, x => U32.is_lt(x, Arr.AR.A.pow(15n)), ku, 32760, Equal.sym(U32, 32760, ku, heK)), {==}))
    case False{}:
      KD(kE(False{}), {==}, ku, Equal.trans(Bool, U32.is_lt(ku, Arr.AR.A.pow(14n)), U32.is_lt(16383, Arr.AR.A.pow(14n)), True{}, Equal.cong(U32, Bool, x => U32.is_lt(x, Arr.AR.A.pow(14n)), ku, 16383, Equal.sym(U32, 16383, ku, heK)), {==}))

def HK0(slow: Bool, +ku: U32, +heK: El.KE(slow, ku)) -> {Nat.is_lt(U32.to_nat(0), U32.to_nat(ku)) == True{} : Bool}:
  match slow:
    case True{}:
      ult.t(0, ku, Equal.trans(Bool, U32.is_lt(0, ku), U32.is_lt(0, 32760), True{}, Equal.cong(U32, Bool, x => U32.is_lt(0, x), ku, 32760, Equal.sym(U32, 32760, ku, heK)), {==}))
    case False{}:
      ult.t(0, ku, Equal.trans(Bool, U32.is_lt(0, ku), U32.is_lt(0, 16383), True{}, Equal.cong(U32, Bool, x => U32.is_lt(0, x), ku, 16383, Equal.sym(U32, 16383, ku, heK)), {==}))

# The first state
# ---------------

# the tables of an empty dictionary hold zeros
def tle.zt(+I: Nat, d: Nat) -> {C.tle(I, Pk.Zt(d)) == True{} : Bool}:
  match d:
    case 0n:
      {==}
    case 1n+(+e):
      Equal.cong(Bool, Bool, z => Bool.and(z, z), C.tle(I, Pk.Zt(e)), True{}, tle.zt(I, e))

# the dictionary's insertions keep the tables perfect
def IPF(fuel: Nat, +d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +j: U32, +n: U32, +hth: {Arr.AR.perf(17n, th) == True{} : Bool}, +htp: {Arr.AR.perf(15n, tp) == True{} : Bool}) -> {P.mperf(T.iloop(fuel, d, t, th, tp, j, n)) == True{} : Bool}:
  match fuel:
    case 0n:
      Arr.BP.and.mk(Arr.AR.perf(17n, th), Arr.AR.perf(15n, tp), hth, htp)
    case 1n+(+p):
      +ok = U32.is_lt((j + 3 : U32), n)
      +R = T.mins(d, t, th, tp, j, ok)
      +pf = T.INSf(ok, d, t, th, tp, j, hth, htp)
      IPF(p, d, t, T.mth(R), T.mtp(R), (j + 1 : U32), n, Arr.BP.and.l(Arr.AR.perf(17n, T.mth(R)), Arr.AR.perf(15n, T.mtp(R)), pf), Arr.BP.and.r(Arr.AR.perf(17n, T.mth(R)), Arr.AR.perf(15n, T.mtp(R)), pf))

# Exported: the dictionary's tables (dd words of insertions from j0 =
# start - dd, J0 + dd <= K = to_nat start < 2^Db) hold entries <= K and
# are perfect
def MTI(+dd: U32, +d: Nat, +t: Arr.D.BT, +start: U32, +n: U32, +J0: Nat, +Db: Nat,
    +eJ: {U32.to_nat((start - dd : U32)) == J0 : Nat}, +hJ: {Nat.is_lt(Nat.add(J0, U32.to_nat(dd)), 1n+U32.to_nat(start)) == True{} : Bool},
    +hDb: {Nat.is_lt(Db, 32n) == True{} : Bool}, +hK: {Nat.is_lt(U32.to_nat(start), Arr.AR.P2(Db)) == True{} : Bool})
    -> {Bool.and(T.tle2(U32.to_nat(start), T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n)), P.mperf(T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n))) == True{} : Bool}:
  +M = T.iloop(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n)
  Arr.BP.and.mk(T.tle2(U32.to_nat(start), M), P.mperf(M),
    T.ILI(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n, 0n, U32.to_nat(start), J0, Db, tle.zt(0n, 17n), tle.zt(0n, 15n), {==}, eJ, hJ, hDb, hK),
    IPF(U32.to_nat(dd), d, t, Pk.Zt(17n), Pk.Zt(15n), (start - dd : U32), n, Pk.Zt.perf(17n), Pk.Zt.perf(15n)))

# the last conjunct: unless done, i0 < N and no tokens yet
def ZS8(c: Bool, +i0: U32, +n: U32, +N: Nat, +Kz: Nat, +hN: {U32.to_nat(n) == N : Nat}, +hK0: {Nat.is_lt(U32.to_nat(0), Kz) == True{} : Bool}, +ec: {U32.is_ge(i0, n) == c : Bool})
    -> {Bool.or(c, Bool.and(Nat.is_lt(U32.to_nat(i0), N), Nat.is_lt(U32.to_nat(S.mnt([])), Kz))) == True{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      +a = Equal.trans(Bool, Nat.is_lt(U32.to_nat(i0), N), Nat.is_lt(U32.to_nat(i0), U32.to_nat(n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(i0), z), N, U32.to_nat(n), Equal.sym(Nat, U32.to_nat(n), N, hN)), Y.uge.f(i0, n, ec))
      C.or.r(False{}, Bool.and(Nat.is_lt(U32.to_nat(i0), N), Nat.is_lt(U32.to_nat(S.mnt([])), Kz)), Arr.BP.and.mk(Nat.is_lt(U32.to_nat(i0), N), Nat.is_lt(U32.to_nat(S.mnt([])), Kz), a, hK0))

# Exported: zinv of the first state, from B = i0
def ZI0(+d: Nat, +t: Arr.D.BT, +N: Nat, +Kz: Nat, +n: U32, +i0: U32, +M: T.MT, +mk: U32, +hN: {U32.to_nat(n) == N : Nat},
    +hI: {Nat.is_lt(U32.to_nat(i0), 1n+N) == True{} : Bool}, +ht: {T.tle2(U32.to_nat(i0), M) == True{} : Bool}, +hp: {P.mperf(M) == True{} : Bool}, +hK0: {Nat.is_lt(U32.to_nat(0), Kz) == True{} : Bool})
    -> {Y.zinv(d, t, U32.to_nat(i0), N, Kz, Z.MZ{M, S.TS{[], Pk.Zt(4n), mk}, i0, 0, 0, 0, U32.is_ge(i0, n), U32.is_ge(i0, n)}) == True{} : Bool}:
  +I = U32.to_nat(i0)
  +c8 = Bool.or(U32.is_ge(i0, n), Bool.and(Nat.is_lt(I, N), Nat.is_lt(U32.to_nat(S.mnt([])), Kz)))
  +c7 = Bool.and(Y.mlok(0), c8)
  +c6 = Bool.and(Nat.is_lt(I, 1n+N), c7)
  +c5 = Bool.and(Arr.AR.perf(4n, Pk.Zt(4n)), c6)
  +c4 = Bool.and(P.mperf(M), c5)
  +c3 = Bool.and(T.tle2(I, M), c4)
  +c2 = Bool.and(S.kv(d, t, I, []), c3)
  Arr.BP.and.mk(Nat.is_eq(I, S.kend(I, [])), c2, P.eqn.refl(I),
    Arr.BP.and.mk(S.kv(d, t, I, []), c3, {==},
      Arr.BP.and.mk(T.tle2(I, M), c4, ht,
        Arr.BP.and.mk(P.mperf(M), c5, hp,
          Arr.BP.and.mk(Arr.AR.perf(4n, Pk.Zt(4n)), c6, Pk.Zt.perf(4n),
            Arr.BP.and.mk(Nat.is_lt(I, 1n+N), c7, hI,
              Arr.BP.and.mk(Y.mlok(0), c8, {==},
                ZS8(U32.is_ge(i0, n), i0, n, N, Kz, hN, hK0, {==}))))))))

# the greedy store's mask at the start
def MK0(slow: Bool, +M: T.MT, +i0: U32, +n: U32) -> {El.mkv(slow, Z.MZ{M, S.TS{[], Pk.Zt(4n), D.ts_mk(slow)}, i0, 0, 0, 0, U32.is_ge(i0, n), U32.is_ge(i0, n)}) == El.mkx(slow) : U32}:
  match slow:
    case True{}:
      {==}
    case False{}:
      {==}

# Exported: BKL from the chunk's first state (B = i0, the empty writer,
# fuel and lf as ck_go sets them): only the run's end (hend) and df_1's
# effect on each block (w) remain
def BKS(+slow: Bool, +d: Nat, +t: Arr.D.BT, +n: U32, +lazy: U32, +nice: U32, +ch: U32, +good: U32, +last: Bool, +N: Nat, +ku: U32, +Db: Nat,
    +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hN: {U32.to_nat(n) == N : Nat},
    +hDb: {Nat.is_lt(Db, 32n) == True{} : Bool}, +hNb: {Nat.is_lt(Nat.add(N, 3n), Arr.AR.P2(Db)) == True{} : Bool}, +hZ: {Nat.is_lt(1n+Pk.q4(4n+N), Arr.AR.P2(d)) == True{} : Bool},
    +heK: El.KE(slow, ku), +hD: {Tb.chk(Tb.KD{}, U32.to_nat(32768), 1) == True{} : Bool}, +dm: Nat, +hdm: {Nat.is_lt(dm, 16n) == False{} : Bool}, +Q: Nat,
    +i0: U32, +M: T.MT, +o: Nat, +hI: {Nat.is_lt(U32.to_nat(i0), 1n+N) == True{} : Bool}, +ht: {T.tle2(U32.to_nat(i0), M) == True{} : Bool}, +hp: {P.mperf(M) == True{} : Bool},
    +hend: {El.mend(U32.to_nat(((n - i0) / 256 + 4 : U32)), False{}, Eb.semit(El.mpass(slow, U32.to_nat((n - i0 + 4 : U32)), d, t, n, lazy, nice, ch, Z.MZ{M, S.TS{[], Pk.Zt(4n), D.ts_mk(slow)}, i0, 0, 0, 0, U32.is_ge(i0, n), U32.is_ge(i0, n)}), n), slow, U32.to_nat((n - i0 + 4 : U32)), d, t, n, lazy, nice, ch, Z.MZ{M, S.TS{[], Pk.Zt(4n), D.ts_mk(slow)}, i0, 0, 0, 0, U32.is_ge(i0, n), U32.is_ge(i0, n)}) == True{} : Bool},
    w: El.DFH(U32.to_nat(((n - i0) / 256 + 4 : U32)), False{}, Eb.semit(El.mpass(slow, U32.to_nat((n - i0 + 4 : U32)), d, t, n, lazy, nice, ch, Z.MZ{M, S.TS{[], Pk.Zt(4n), D.ts_mk(slow)}, i0, 0, 0, 0, U32.is_ge(i0, n), U32.is_ge(i0, n)}), n), slow, U32.to_nat((n - i0 + 4 : U32)), d, kE(slow), t, n, lazy, nice, ch, last, 16n, dm, Q, U32.to_nat(i0), Z.MZ{M, S.TS{[], Pk.Zt(4n), D.ts_mk(slow)}, i0, 0, 0, 0, U32.is_ge(i0, n), U32.is_ge(i0, n)}, Wr.AW{[], 65536, 0, 0, 0}, o))
    -> El.BR(U32.to_nat(((n - i0) / 256 + 4 : U32)), False{}, slow, (n - i0 + 4 : U32), d, kE(slow), t, n, lazy, nice, ch, good, last, N, 16n, dm, Q, U32.to_nat(i0), Z.MZ{M, S.TS{[], Pk.Zt(4n), D.ts_mk(slow)}, i0, 0, 0, 0, U32.is_ge(i0, n), U32.is_ge(i0, n)}, Wr.AW{[], 65536, 0, 0, 0}, o):
  +lf = (n - i0 + 4 : U32)
  +F0 = U32.to_nat(((n - i0) / 256 + 4 : U32))
  +hk0 = HK0(slow, ku, heK)
  +hz = ZI0(d, t, N, El.kK(slow, U32.to_nat(ku)), n, i0, M, D.ts_mk(slow), hN, hI, ht, hp, El.HK0(slow, ku, hk0))
  El.BKL(F0, False{}, Eb.semit(El.mpass(slow, U32.to_nat(lf), d, t, n, lazy, nice, ch, Z.MZ{M, S.TS{[], Pk.Zt(4n), D.ts_mk(slow)}, i0, 0, 0, 0, U32.is_ge(i0, n), U32.is_ge(i0, n)}), n), slow, lf, d, kE(slow), t, n, lazy, nice, ch, good, last, N, ku, Db,
    h, hd, h2, HE(slow), hN, hDb, hNb, hZ, heK, HKD(slow, ku, heK), hD, hk0, EDK(slow), 16n, dm, Q, U32.to_nat(i0), Z.MZ{M, S.TS{[], Pk.Zt(4n), D.ts_mk(slow)}, i0, 0, 0, 0, U32.is_ge(i0, n), U32.is_ge(i0, n)}, Wr.AW{[], 65536, 0, 0, 0}, o,
    hz, Eb.dok.r(U32.is_ge(i0, n)), MK0(slow, M, i0, n), {==}, Wr.INIT.wi(dm, hdm), HLS(n, i0, N, Db, hN, hI, hDb, hNb), {==}, hend, w)
