# L8, the encoder's block loop has enough fuel, part 2: the rounds. With
# Phi = 2 (N - B) - k (B the block's start, k its token count), a round
# that goes on with the block adds >= 512 tokens (a due check comes 512
# tokens after the last one, whose count ob[10] keeps) and one that emits a
# block not at the end holds >= 512 tokens (lazy: due, or the 32760 cap;
# greedy: a 16384th token), so each costs >= 512 of Phi, while each token
# advances i by >= 1 (B + k <= i <= N). Phi0 = 2 (N - I0) < 512 F0 for the
# fuel F0 = (N - I0) / 256 + 4 that ck_go gives bk_loop: the model run
# ends (El.mend) and BKS's hend holds. See PROOF-PLAN.md (Encoder fuel).
import Base
import ./array.bend as Arr
import ./packed.bend as Pk
import ./lz77.bend as L
import ./lzc.bend as C
import ./lzg.bend as G
import ./lzt.bend as T
import ./lzp.bend as P
import ./lzs.bend as S
import ./lzl.bend as Z
import ./lzf.bend as F
import ./lzz.bend as Y
import ./lzo.bend as O
import ./lzr.bend as R
import ./divmod.bend as DM
import ./tables.bend as Tb
import ./enck.bend as K
import ./enbk.bend as Eb
import ./enloop.bend as El
import ./enstart.bend as Es
import ./enfuel.bend as Fu
import ../deflate.bend as D

# Nat arithmetic
# --------------

def add0(b: Nat) -> {Nat.add(b, 0n) == b : Nat}:
  match b:
    case 0n:
      {==}
    case 1n+(+c):
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(c, 0n), c, add0(c))

def add1(a: Nat, +b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+c):
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(c, 1n+b), 1n+Nat.add(c, b), add1(c, b))

def addc(a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.add(b, 0n), b, add0(b))
    case 1n+(+c):
      Equal.trans(Nat, 1n+Nat.add(c, b), 1n+Nat.add(b, c), Nat.add(b, 1n+c), Equal.cong(Nat, Nat, x => 1n+x, Nat.add(c, b), Nat.add(b, c), addc(c, b)), Equal.sym(Nat, Nat.add(b, 1n+c), 1n+Nat.add(b, c), add1(b, c)))

def adds(+a: Nat, k: Nat, +b: Nat) -> {Nat.add(k, Nat.add(a, b)) == Nat.add(a, Nat.add(k, b)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+j):
      Equal.trans(Nat, 1n+Nat.add(j, Nat.add(a, b)), 1n+Nat.add(a, Nat.add(j, b)), Nat.add(a, 1n+Nat.add(j, b)), Equal.cong(Nat, Nat, x => 1n+x, Nat.add(j, Nat.add(a, b)), Nat.add(a, Nat.add(j, b)), adds(a, j, b)), Equal.sym(Nat, Nat.add(a, 1n+Nat.add(j, b)), 1n+Nat.add(a, Nat.add(j, b)), add1(a, Nat.add(j, b))))

# a <= b gives a + c <= b + c
def addm1(a: Nat, b: Nat, +c: Nat, h: {Nat.is_lt(a, 1n+b) == True{} : Bool}) -> {Nat.is_lt(Nat.add(a, c), 1n+Nat.add(b, c)) == True{} : Bool}:
  match a b:
    case 0n b2:
      L.le.addl(b2, c)
    case 1n+(+a2) 0n:
      L.lt0.no({Nat.is_lt(Nat.add(1n+a2, c), 1n+Nat.add(0n, c)) == True{} : Bool}, a2, h)
    case 1n+a2 1n+b2:
      addm1(a2, b2, c, h)

def addlt1(+a: Nat, +b: Nat, +c: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(Nat.add(a, c), Nat.add(b, c)) == True{} : Bool}:
  addm1(1n+a, b, c, h)

def ltle(+a: Nat, +b: Nat, +c: Nat, +h1: {Nat.is_lt(a, b) == True{} : Bool}, +h2: {Nat.is_lt(b, 1n+c) == True{} : Bool}) -> {Nat.is_lt(a, c) == True{} : Bool}:
  DM.lt.le(a, b, c, h1, h2)

def lele(+a: Nat, +b: Nat, +c: Nat, +h1: {Nat.is_lt(a, 1n+b) == True{} : Bool}, +h2: {Nat.is_lt(b, 1n+c) == True{} : Bool}) -> {Nat.is_lt(a, 1n+c) == True{} : Bool}:
  L.le.lt(a, b, 1n+c, h1, h2)

def dda(a: Nat, +b: Nat) -> {Nat.double(Nat.add(a, b)) == Nat.add(Nat.double(a), Nat.double(b)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+c):
      Equal.cong(Nat, Nat, x => 2n+x, Nat.double(Nat.add(c, b)), Nat.add(Nat.double(c), Nat.double(b)), dda(c, b))

def ddd(k: Nat) -> {Nat.double(k) == Nat.add(k, k) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+j):
      Equal.trans(Nat, 2n+Nat.double(j), 2n+Nat.add(j, j), 1n+Nat.add(j, 1n+j), Equal.cong(Nat, Nat, x => 2n+x, Nat.double(j), Nat.add(j, j), ddd(j)), Equal.cong(Nat, Nat, x => 1n+x, 1n+Nat.add(j, j), Nat.add(j, 1n+j), Equal.sym(Nat, Nat.add(j, 1n+j), 1n+Nat.add(j, j), add1(j, j))))

def kdbl(k: Nat) -> {Nat.is_lt(k, 1n+Nat.double(k)) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+(+j):
      L.lt.succ(j, 1n+Nat.double(j), kdbl(j))

# a <= X and 2 < l give a < X + l
def ltadd(+a: Nat, +X: Nat, Lv: Nat, +h1: {Nat.is_lt(a, 1n+X) == True{} : Bool}, +h2: {Nat.is_lt(2n, Lv) == True{} : Bool}) -> {Nat.is_lt(a, Nat.add(X, Lv)) == True{} : Bool}:
  match Lv:
    case 0n:
      L.clash.ft({Nat.is_lt(a, Nat.add(X, 0n)) == True{} : Bool}, h2)
    case 1n+(+v):
      Equal.trans(Bool, Nat.is_lt(a, Nat.add(X, 1n+v)), Nat.is_lt(a, 1n+Nat.add(X, v)), True{}, Equal.cong(Nat, Bool, w => Nat.is_lt(a, w), Nat.add(X, 1n+v), 1n+Nat.add(X, v), add1(X, v)), L.le.lt(a, X, 1n+Nat.add(X, v), h1, L.le.add(X, v)))

def mulge(A: Nat, +k: Nat) -> {Nat.is_lt(A, 1n+Nat.mul(A, 1n+k)) == True{} : Bool}:
  match A:
    case 0n:
      {==}
    case 1n+(+B2):
      lele(B2, Nat.mul(B2, 1n+k), Nat.add(k, Nat.mul(B2, 1n+k)), mulge(B2, k), L.le.addl(k, Nat.mul(B2, 1n+k)))

# The measure
# -----------

def q(f: Nat) -> Nat:
  match f:
    case 0n:
      0n
    case 1n+(+p):
      512n+q(p)

# 2 N < 512 f + k + 2 B
def ms(+f: Nat, +N: Nat, +Bv: Nat, +k: Nat) -> Bool:
  Nat.is_lt(Nat.double(N), Nat.add(q(f), Nat.add(k, Nat.double(Bv))))

# a round that goes on: 512 more tokens
def MSC(+Q: Nat, +X: Nat, +k0: Nat, +k1: Nat, +Dd: Nat, +h: {Nat.is_lt(X, Nat.add(512n+Q, Nat.add(k0, Dd))) == True{} : Bool}, +hk: {Nat.is_lt(Nat.add(512n, k0), 1n+k1) == True{} : Bool})
    -> {Nat.is_lt(X, Nat.add(Q, Nat.add(k1, Dd))) == True{} : Bool}:
  +h2 = Equal.trans(Bool, Nat.is_lt(X, Nat.add(Q, Nat.add(512n, Nat.add(k0, Dd)))), Nat.is_lt(X, Nat.add(512n, Nat.add(Q, Nat.add(k0, Dd)))), True{}, Equal.cong(Nat, Bool, w => Nat.is_lt(X, w), Nat.add(Q, Nat.add(512n, Nat.add(k0, Dd))), Nat.add(512n, Nat.add(Q, Nat.add(k0, Dd))), Equal.sym(Nat, Nat.add(512n, Nat.add(Q, Nat.add(k0, Dd))), Nat.add(Q, Nat.add(512n, Nat.add(k0, Dd))), adds(Q, 512n, Nat.add(k0, Dd)))), h)
  +m1 = addm1(Nat.add(512n, k0), k1, Dd, hk)
  +m2 = R.addl.le(Q, Nat.add(512n, Nat.add(k0, Dd)), Nat.add(k1, Dd), m1)
  ltle(X, Nat.add(Q, Nat.add(512n, Nat.add(k0, Dd))), Nat.add(Q, Nat.add(k1, Dd)), h2, m2)

# a round that emits a block of k1 >= 512 tokens (k0 <= k1) ending at I1 >= B + k1
def MSE(+Q: Nat, +X: Nat, +k0: Nat, +k1: Nat, +Bv: Nat, +I1: Nat, +h: {Nat.is_lt(X, Nat.add(512n+Q, Nat.add(k0, Nat.double(Bv)))) == True{} : Bool},
    +h1: {Nat.is_lt(511n, k1) == True{} : Bool}, +h2: {Nat.is_lt(k0, 1n+k1) == True{} : Bool}, +h3: {Nat.is_lt(Nat.add(k1, Bv), 1n+I1) == True{} : Bool})
    -> {Nat.is_lt(X, Nat.add(Q, Nat.double(I1))) == True{} : Bool}:
  +dB = Nat.double(Bv)
  +a1 = L.dbl.le(Nat.add(k1, Bv), I1, h3)
  +a2 = Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.double(k1), dB), 1n+Nat.double(I1)), Nat.is_lt(Nat.double(Nat.add(k1, Bv)), 1n+Nat.double(I1)), True{}, Equal.cong(Nat, Bool, w => Nat.is_lt(w, 1n+Nat.double(I1)), Nat.add(Nat.double(k1), dB), Nat.double(Nat.add(k1, Bv)), Equal.sym(Nat, Nat.double(Nat.add(k1, Bv)), Nat.add(Nat.double(k1), dB), dda(k1, Bv))), a1)
  +c0 = L.lt.add2(511n, k1, k0, k1, h1, h2)
  +c1 : {Nat.is_lt(512n+k0, 1n+Nat.double(k1)) == True{} : Bool} = Equal.trans(Bool, Nat.is_lt(Nat.add(511n, k0), Nat.double(k1)), Nat.is_lt(Nat.add(511n, k0), Nat.add(k1, k1)), True{}, Equal.cong(Nat, Bool, w => Nat.is_lt(Nat.add(511n, k0), w), Nat.double(k1), Nat.add(k1, k1), ddd(k1)), c0)
  +c2 = addm1(512n+k0, Nat.double(k1), dB, c1)
  +e = lele(Nat.add(512n+k0, dB), Nat.add(Nat.double(k1), dB), Nat.double(I1), c2, a2)
  +h4 = Equal.trans(Bool, Nat.is_lt(X, Nat.add(Q, Nat.add(512n, Nat.add(k0, dB)))), Nat.is_lt(X, Nat.add(512n, Nat.add(Q, Nat.add(k0, dB)))), True{}, Equal.cong(Nat, Bool, w => Nat.is_lt(X, w), Nat.add(Q, Nat.add(512n, Nat.add(k0, dB))), Nat.add(512n, Nat.add(Q, Nat.add(k0, dB))), Equal.sym(Nat, Nat.add(512n, Nat.add(Q, Nat.add(k0, dB))), Nat.add(Q, Nat.add(512n, Nat.add(k0, dB))), adds(Q, 512n, Nat.add(k0, dB)))), h)
  ltle(X, Nat.add(Q, Nat.add(512n, Nat.add(k0, dB))), Nat.add(Q, Nat.double(I1)), h4, R.addl.le(Q, Nat.add(512n+k0, dB), Nat.double(I1), e))

# no fuel left while B + k <= N: the measure fails
def NOF(+Nn: Nat, +Bv: Nat, +k: Nat, +h1: {Nat.is_lt(Nat.add(k, Bv), 1n+Nn) == True{} : Bool}, +h2: {Nat.is_lt(Nat.double(Nn), Nat.add(k, Nat.double(Bv))) == True{} : Bool}) -> {False{} == True{} : Bool}:
  +dB = Nat.double(Bv)
  +a = addm1(k, Nat.double(k), dB, kdbl(k))
  +b = Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.double(k), dB), 1n+Nat.double(Nn)), Nat.is_lt(Nat.double(Nat.add(k, Bv)), 1n+Nat.double(Nn)), True{}, Equal.cong(Nat, Bool, w => Nat.is_lt(w, 1n+Nat.double(Nn)), Nat.add(Nat.double(k), dB), Nat.double(Nat.add(k, Bv)), Equal.sym(Nat, Nat.double(Nat.add(k, Bv)), Nat.add(Nat.double(k), dB), dda(k, Bv))), L.dbl.le(Nat.add(k, Bv), Nn, h1))
  O.ltirr(Nat.double(Nn), ltle(Nat.double(Nn), Nat.add(k, dB), Nat.double(Nn), h2, lele(Nat.add(k, dB), Nat.add(Nat.double(k), dB), Nat.double(Nn), a, b)))

# The state's facts
# -----------------

# the tokens advance by at least one each: B + k <= kend
def KLE(ks: List<&2, P.TkM>, +d: Nat, +t: Arr.D.BT, +Bv: Nat, +hv: {S.kv(d, t, Bv, ks) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Fu.kl(ks), Bv), 1n+S.kend(Bv, ks)) == True{} : Bool}:
  match ks:
    case Nil{}:
      L.lt.self(Bv)
    case Con{+k, +r}:
      match k:
        case P.TML{+b}:
          KLE(r, d, t, Bv, Arr.BP.and.l(S.kv(d, t, Bv, r), S.kt(d, t, S.kend(Bv, r), P.TML{b}), hv))
        case P.TMC{+l, +dd}:
          +X = S.kend(Bv, r)
          +ih = KLE(r, d, t, Bv, Arr.BP.and.l(S.kv(d, t, Bv, r), S.kt(d, t, X, P.TMC{l, dd}), hv))
          ltadd(Nat.add(Fu.kl(r), Bv), X, U32.to_nat(l), ih, Arr.BP.and.l(Nat.is_lt(2n, U32.to_nat(l)), C.valid(d, t, X, 258n, l, dd), Arr.BP.and.r(S.kv(d, t, Bv, r), S.kt(d, t, X, P.TMC{l, dd}), hv)))

# zinv's sixth conjunct: i <= N
def ZIN(z: Z.MZ, +d: Nat, +t: Arr.D.BT, +Bv: Nat, +N: Nat, +Kz: Nat, +hz: {Y.zinv(d, t, Bv, N, Kz, z) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(Y.zi(z)), 1n+N) == True{} : Bool}:
  match z:
    case Z.MZ{+tb, s, +i, +ml, rc, bg, done, +stop}:
      match s:
        case S.TS{+ks, +ob, mk}:
          +I = U32.to_nat(i)
          +a = Nat.is_eq(I, S.kend(Bv, ks))
          +b = S.kv(d, t, Bv, ks)
          +c = T.tle2(I, tb)
          +d2 = P.mperf(tb)
          +e = Arr.AR.perf(4n, ob)
          +f = Nat.is_lt(I, 1n+N)
          +g = Y.mlok(ml)
          +h = Bool.or(stop, Bool.and(Nat.is_lt(I, N), Nat.is_lt(U32.to_nat(S.mnt(ks)), Kz)))
          +H4 = Arr.BP.and.r(d2, Bool.and(e, Bool.and(f, Bool.and(g, h))), Arr.BP.and.r(c, Bool.and(d2, Bool.and(e, Bool.and(f, Bool.and(g, h)))), Arr.BP.and.r(b, Bool.and(c, Bool.and(d2, Bool.and(e, Bool.and(f, Bool.and(g, h))))), Arr.BP.and.r(a, Bool.and(b, Bool.and(c, Bool.and(d2, Bool.and(e, Bool.and(f, Bool.and(g, h)))))), hz))))
          Arr.BP.and.l(f, Bool.and(g, h), Arr.BP.and.r(e, Bool.and(f, Bool.and(g, h)), H4))

# B + k <= i
def ZKL(+z: Z.MZ, +d: Nat, +t: Arr.D.BT, +Bv: Nat, +N: Nat, +Kz: Nat, +hz: {Y.zinv(d, t, Bv, N, Kz, z) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Fu.zkl(z), Bv), 1n+U32.to_nat(Y.zi(z))) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Nat.add(Fu.zkl(z), Bv), 1n+U32.to_nat(Y.zi(z))), Nat.is_lt(Nat.add(Fu.zkl(z), Bv), 1n+S.kend(Bv, Eb.zks(z))), True{},
    Equal.cong(Nat, Bool, w => Nat.is_lt(Nat.add(Fu.zkl(z), Bv), 1n+w), U32.to_nat(Y.zi(z)), S.kend(Bv, Eb.zks(z)), Equal.sym(Nat, S.kend(Bv, Eb.zks(z)), U32.to_nat(Y.zi(z)), El.ZKE(z, d, t, Bv, N, Kz, hz))),
    KLE(Eb.zks(z), d, t, Bv, El.ZKV(z, d, t, Bv, N, Kz, hz)))

# the count fits in 2^Db
def ZKP(+z: Z.MZ, +d: Nat, +t: Arr.D.BT, +Bv: Nat, +N: Nat, +Kz: Nat, +Db: Nat, +hz: {Y.zinv(d, t, Bv, N, Kz, z) == True{} : Bool}, +hNb: {Nat.is_lt(Nat.add(N, 3n), Arr.AR.P2(Db)) == True{} : Bool}) -> {Nat.is_lt(Fu.zkl(z), Arr.AR.P2(Db)) == True{} : Bool}:
  +k = Fu.zkl(z)
  +b = lele(Nat.add(k, Bv), U32.to_nat(Y.zi(z)), N, ZKL(z, d, t, Bv, N, Kz, hz), ZIN(z, d, t, Bv, N, Kz, hz))
  +c = lele(k, Nat.add(k, Bv), N, L.le.add(k, Bv), b)
  L.le.lt(k, N, Arr.AR.P2(Db), c, L.le.lt(N, Nat.add(N, 3n), Arr.AR.P2(Db), L.le.add(N, 3n), hNb))

# at a round's start ob[10] is the count, as a Nat
def ZO(+z: Z.MZ, +d: Nat, +t: Arr.D.BT, +Bv: Nat, +N: Nat, +Kz: Nat, +Db: Nat, +hDb: {Nat.is_lt(Db, 32n) == True{} : Bool}, +hNb: {Nat.is_lt(Nat.add(N, 3n), Arr.AR.P2(Db)) == True{} : Bool}, +hz: {Y.zinv(d, t, Bv, N, Kz, z) == True{} : Bool}, +hsc: {Fu.zsc(z) == True{} : Bool})
    -> {U32.to_nat(Fu.zo10(z)) == Fu.zkl(z) : Nat}:
  +e = L.ueq(Fu.zo10(z), S.mnt(Eb.zks(z)), Arr.BP.and.r(Fu.zsd0(z), U32.is_eq(Fu.zo10(z), S.mnt(Eb.zks(z))), hsc))
  Equal.trans(Nat, U32.to_nat(Fu.zo10(z)), U32.to_nat(S.mnt(Eb.zks(z))), Fu.kl(Eb.zks(z)), Equal.cong(U32, Nat, w => U32.to_nat(w), Fu.zo10(z), S.mnt(Eb.zks(z)), e), Fu.MNTK(Eb.zks(z), Db, hDb, ZKP(z, d, t, Bv, N, Kz, Db, hz, hNb)))

def ZKC(z: Z.MZ, +n: U32) -> {Fu.zkl(Eb.zcont(z, n)) == Fu.zkl(z) : Nat}:
  match z:
    case Z.MZ{tb, s, i, ml, rc, bg, done, stop}:
      match s:
        case S.TS{ks, ob, mk}:
          match done:
            case True{}:
              {==}
            case False{}:
              {==}

def ZKN(z: Z.MZ, +mk: U32) -> {Fu.zkl(Eb.znew(z, mk)) == 0n : Nat}:
  match z:
    case Z.MZ{tb, s, i, ml, rc, bg, done, stop}:
      {==}

def ZT10() -> {U32.is_eq(Arr.AR.A.at(4n, Pk.Zt(4n), U32.to_nat(10)), 0) == True{} : Bool}:
  Equal.trans(Bool, U32.is_eq(Arr.AR.A.at(4n, Pk.Zt(4n), U32.to_nat(10)), 0), U32.is_eq(0, 0), True{}, Equal.cong(U32, Bool, w => U32.is_eq(w, 0), Arr.AR.A.at(4n, Pk.Zt(4n), U32.to_nat(10)), 0, Pk.Zt.at(4n, U32.to_nat(10))), {==})

# a new block starts a round
def ZSN(z: Z.MZ, +mk: U32) -> {Fu.zsc(Eb.znew(z, mk)) == True{} : Bool}:
  match z:
    case Z.MZ{tb, s, i, ml, rc, bg, +done, stop}:
      Arr.BP.and.mk(Bool.or(Bool.not(done), done), U32.is_eq(Arr.AR.A.at(4n, Pk.Zt(4n), U32.to_nat(10)), 0), Fu.ORN(done), ZT10())

# The split check keeps ob[10] = nt
# ---------------------------------

def PUTX(+T2: Arr.D.BT, +nt: U32, +hT: {Arr.AR.perf(4n, T2) == True{} : Bool}) -> {U32.is_eq(Arr.AR.A.at(4n, Arr.AR.A.put(4n, T2, U32.to_nat(10), nt), U32.to_nat(10)), nt) == True{} : Bool}:
  Equal.trans(Bool, U32.is_eq(Arr.AR.A.at(4n, Arr.AR.A.put(4n, T2, U32.to_nat(10), nt), U32.to_nat(10)), nt), U32.is_eq(nt, nt), True{},
    Equal.cong(U32, Bool, w => U32.is_eq(w, nt), Arr.AR.A.at(4n, Arr.AR.A.put(4n, T2, U32.to_nat(10), nt), U32.to_nat(10)), nt, Arr.AR.at.put.same(4n, T2, U32.to_nat(10), nt, hT)), G.ueq.refl(nt))

def BDX(end: Bool, +O2: Arr.D.BT, +T2: Arr.D.BT, +hT: {Arr.AR.perf(4n, T2) == True{} : Bool}, +nt: U32, +h: {K.spst(K.bdec(end, O2, T2, nt)) == False{} : Bool})
    -> {U32.is_eq(Arr.AR.A.at(4n, K.spob(K.bdec(end, O2, T2, nt)), U32.to_nat(10)), nt) == True{} : Bool}:
  match end:
    case True{}:
      C.clash.tf({U32.is_eq(Arr.AR.A.at(4n, O2, U32.to_nat(10)), nt) == True{} : Bool}, h)
    case False{}:
      PUTX(T2, nt, hT)

def BGX(go: Bool, +O2: Arr.D.BT, +T2: Arr.D.BT, +hT: {Arr.AR.perf(4n, T2) == True{} : Bool}, +no: U32, +nn: U32, +cov: U32, +nt: U32, +h: {K.spst(K.bgo(go, O2, T2, no, nn, cov, nt)) == False{} : Bool})
    -> {U32.is_eq(Arr.AR.A.at(4n, K.spob(K.bgo(go, O2, T2, no, nn, cov, nt)), U32.to_nat(10)), nt) == True{} : Bool}:
  match go:
    case True{}:
      BDX(U32.is_ge((K.msx(10n, O2, T2, 0, no, nn, 0) + (cov / 4096) * no : U32), ((nn * 200 / 512) * no : U32)), O2, T2, hT, nt, h)
    case False{}:
      PUTX(T2, nt, hT)

def MDX(+F2: Arr.D.BT, +O2: Arr.D.BT, +nt: U32, +cov: U32, +left: U32, +h: {K.spst(K.mdue(F2, O2, nt, cov, left)) == False{} : Bool})
    -> {U32.is_eq(Arr.AR.A.at(4n, K.spob(K.mdue(F2, O2, nt, cov, left)), U32.to_nat(10)), nt) == True{} : Bool}:
  +sn = Arr.AR.A.at(4n, O2, U32.to_nat(10))
  BGX(K.bgc(cov, left, sn), O2, K.mkc(286n, F2, Pk.Zt(4n), 0), K.KCP(286n, F2, Pk.Zt(4n), Pk.Zt.perf(4n), 0), sn, (nt - sn : U32), cov, nt, h)

def MCX(cap: Bool, +ks: List<&2, P.TkM>, +ob: Arr.D.BT, +left: U32, +h: {K.spst(K.mcap(cap, ks, ob, left)) == False{} : Bool})
    -> {U32.is_eq(Arr.AR.A.at(4n, K.spob(K.mcap(cap, ks, ob, left)), U32.to_nat(10)), S.mnt(ks)) == True{} : Bool}:
  match cap:
    case True{}:
      C.clash.tf({U32.is_eq(Arr.AR.A.at(4n, ob, U32.to_nat(10)), S.mnt(ks)) == True{} : Bool}, h)
    case False{}:
      MDX(S.flt(ks), ob, S.mnt(ks), S.mcov(ks), left, h)

def MGX(split: Bool, +ks: List<&2, P.TkM>, +ob: Arr.D.BT, +left: U32, +h: {K.spst(K.mgo(split, ks, ob, left)) == False{} : Bool})
    -> {U32.is_eq(Arr.AR.A.at(4n, K.spob(K.mgo(split, ks, ob, left)), U32.to_nat(10)), S.mnt(ks)) == True{} : Bool}:
  match split:
    case True{}:
      MCX(U32.is_ge(S.mnt(ks), 32760), ks, ob, left, h)
    case False{}:
      C.clash.tf({U32.is_eq(Arr.AR.A.at(4n, ob, U32.to_nat(10)), S.mnt(ks)) == True{} : Bool}, h)

# a check that lets the block go on sets ob[10] to the count
def MSP(+ks: List<&2, P.TkM>, +ob: Arr.D.BT, +mk: U32, +left: U32, +h: {K.spst(K.msplit(ks, ob, mk, left)) == False{} : Bool})
    -> {U32.is_eq(Arr.AR.A.at(4n, K.spob(K.msplit(ks, ob, mk, left)), U32.to_nat(10)), S.mnt(ks)) == True{} : Bool}:
  MGX(U32.is_eq(mk, 4294967295), ks, ob, left, h)

# U32 comparisons
# ---------------

def GET(+a: U32, +b: U32, +c: U32, +h1: {U32.is_ge(a, b) == True{} : Bool}, +h2: {U32.is_ge(b, c) == True{} : Bool}) -> {U32.is_ge(a, c) == True{} : Bool}:
  +A = U32.to_nat(a)
  +B2 = U32.to_nat(b)
  +C2 = U32.to_nat(c)
  +ba = R.nlt.le(A, B2, Eb.notT(Nat.is_lt(A, B2), Equal.trans(Bool, Bool.not(Nat.is_lt(A, B2)), U32.is_ge(a, b), True{}, Equal.sym(Bool, U32.is_ge(a, b), Bool.not(Nat.is_lt(A, B2)), DM.u.ge(a, b)), h1)))
  +cb = R.nlt.le(B2, C2, Eb.notT(Nat.is_lt(B2, C2), Equal.trans(Bool, Bool.not(Nat.is_lt(B2, C2)), U32.is_ge(b, c), True{}, Equal.sym(Bool, U32.is_ge(b, c), Bool.not(Nat.is_lt(B2, C2)), DM.u.ge(b, c)), h2)))
  Equal.trans(Bool, U32.is_ge(a, c), Bool.not(Nat.is_lt(A, C2)), True{}, DM.u.ge(a, c),
    Equal.trans(Bool, Bool.not(Nat.is_lt(A, C2)), Bool.not(False{}), True{}, Equal.cong(Bool, Bool, x => Bool.not(x), Nat.is_lt(A, C2), False{}, Es.nle(C2, A, lele(C2, B2, A, cb, ba))), {==}))

def ULT(+a: U32, +b: U32, +h: {U32.is_ge(a, b) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == False{} : Bool}:
  Eb.notT(Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), Equal.trans(Bool, Bool.not(Nat.is_lt(U32.to_nat(a), U32.to_nat(b))), U32.is_ge(a, b), True{}, Equal.sym(Bool, U32.is_ge(a, b), Bool.not(Nat.is_lt(U32.to_nat(a), U32.to_nat(b))), DM.u.ge(a, b)), h))

def GE512(+m: U32, +M: Nat, +hm: {U32.to_nat(m) == M : Nat}, +h: {U32.is_ge(m, 512) == True{} : Bool}) -> {Nat.is_lt(511n, M) == True{} : Bool}:
  +a = ULT(m, 512, h)
  +b = Equal.trans(Bool, Nat.is_lt(M, 512n), Nat.is_lt(U32.to_nat(m), 512n), False{}, Equal.cong(Nat, Bool, w => Nat.is_lt(w, 512n), M, U32.to_nat(m), Equal.sym(Nat, U32.to_nat(m), M, hm)),
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(m), 512n), Nat.is_lt(U32.to_nat(m), U32.to_nat(512)), False{}, Equal.cong(Nat, Bool, w => Nat.is_lt(U32.to_nat(m), w), 512n, U32.to_nat(512), {==}), a))
  R.nlt.le(M, 512n, b)
