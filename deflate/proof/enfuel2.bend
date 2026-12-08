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
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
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
import ../../proof-kit/divmod.bend as DM
import ./tables.bend as Tb
import ./enck.bend as K
import ./enbk.bend as Eb
import ./enloop.bend as El
import ./enstart.bend as Es
import ./enfuel.bend as Fu
import ./writer.bend as Wr
import ../deflate.bend as D
import ../../proof-kit/nat.bend as Nt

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
      Nt.le.addl2(b2, c)
    case 1n+(+a2) 0n:
      Nt.lt0.no({Nat.is_lt(Nat.add(1n+a2, c), 1n+Nat.add(0n, c)) == True{} : Bool}, a2, h)
    case 1n+a2 1n+b2:
      addm1(a2, b2, c, h)

def addlt1(+a: Nat, +b: Nat, +c: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(Nat.add(a, c), Nat.add(b, c)) == True{} : Bool}:
  addm1(1n+a, b, c, h)

def ltle(+a: Nat, +b: Nat, +c: Nat, +h1: {Nat.is_lt(a, b) == True{} : Bool}, +h2: {Nat.is_lt(b, 1n+c) == True{} : Bool}) -> {Nat.is_lt(a, c) == True{} : Bool}:
  DM.lt.le(a, b, c, h1, h2)

def lele(+a: Nat, +b: Nat, +c: Nat, +h1: {Nat.is_lt(a, 1n+b) == True{} : Bool}, +h2: {Nat.is_lt(b, 1n+c) == True{} : Bool}) -> {Nat.is_lt(a, 1n+c) == True{} : Bool}:
  Nt.le.lt(a, b, 1n+c, h1, h2)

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
      Nt.lt.succ(j, 1n+Nat.double(j), kdbl(j))

# a <= X and 2 < l give a < X + l
def ltadd(+a: Nat, +X: Nat, Lv: Nat, +h1: {Nat.is_lt(a, 1n+X) == True{} : Bool}, +h2: {Nat.is_lt(2n, Lv) == True{} : Bool}) -> {Nat.is_lt(a, Nat.add(X, Lv)) == True{} : Bool}:
  match Lv:
    case 0n:
      Nt.clash.ft({Nat.is_lt(a, Nat.add(X, 0n)) == True{} : Bool}, h2)
    case 1n+(+v):
      Equal.trans(Bool, Nat.is_lt(a, Nat.add(X, 1n+v)), Nat.is_lt(a, 1n+Nat.add(X, v)), True{}, Equal.cong(Nat, Bool, w => Nat.is_lt(a, w), Nat.add(X, 1n+v), 1n+Nat.add(X, v), add1(X, v)), Nt.le.lt(a, X, 1n+Nat.add(X, v), h1, L.le.add(X, v)))

def mulge(A: Nat, +k: Nat) -> {Nat.is_lt(A, 1n+Nat.mul(A, 1n+k)) == True{} : Bool}:
  match A:
    case 0n:
      {==}
    case 1n+(+B2):
      lele(B2, Nat.mul(B2, 1n+k), Nat.add(k, Nat.mul(B2, 1n+k)), mulge(B2, k), Nt.le.addl2(k, Nat.mul(B2, 1n+k)))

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
  +c0 = Nt.lt.add2(511n, k1, k0, k1, h1, h2)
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
      Nt.lt.self2(Bv)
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
  Nt.le.lt(k, N, Arr.AR.P2(Db), c, Nt.le.lt(N, Nat.add(N, 3n), Arr.AR.P2(Db), L.le.add(N, 3n), hNb))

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

# m - o >= 512 with o <= m gives 512 + X0 <= M
def SUB512(+m: U32, +o: U32, +M: Nat, +X0: Nat, +hm: {U32.to_nat(m) == M : Nat}, +ho: {U32.to_nat(o) == X0 : Nat}, +hle: {Nat.is_lt(X0, 1n+M) == True{} : Bool}, +hg: {U32.is_ge((m - o : U32), 512) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(512n, X0), 1n+M) == True{} : Bool}:
  +nl0 = Es.nle(X0, M, hle)
  +nl = Equal.trans(Bool, Nat.is_lt(U32.to_nat(m), U32.to_nat(o)), Nat.is_lt(M, U32.to_nat(o)), False{}, Equal.cong(Nat, Bool, w => Nat.is_lt(w, U32.to_nat(o)), U32.to_nat(m), M, hm),
    Equal.trans(Bool, Nat.is_lt(M, U32.to_nat(o)), Nat.is_lt(M, X0), False{}, Equal.cong(Nat, Bool, w => Nat.is_lt(M, w), U32.to_nat(o), X0, ho), nl0))
  +es = Equal.trans(Nat, U32.to_nat((m - o : U32)), Nat.sub(U32.to_nat(m), U32.to_nat(o)), Nat.sub(M, X0), Arr.BP.U.sub(m, o, nl),
    Equal.trans(Nat, Nat.sub(U32.to_nat(m), U32.to_nat(o)), Nat.sub(M, U32.to_nat(o)), Nat.sub(M, X0), Equal.cong(Nat, Nat, w => Nat.sub(w, U32.to_nat(o)), U32.to_nat(m), M, hm), Equal.cong(Nat, Nat, w => Nat.sub(M, w), U32.to_nat(o), X0, ho)))
  +g1 : {Nat.is_lt(512n, 1n+Nat.sub(M, X0)) == True{} : Bool} = GE512((m - o : U32), Nat.sub(M, X0), es, hg)
  +g3 = R.addl.le(X0, 512n, Nat.sub(M, X0), g1)
  +ea = R.addsub(X0, M, hle)
  Equal.trans(Bool, Nat.is_lt(Nat.add(512n, X0), 1n+M), Nat.is_lt(Nat.add(X0, 512n), 1n+M), True{}, Equal.cong(Nat, Bool, w => Nat.is_lt(w, 1n+M), Nat.add(512n, X0), Nat.add(X0, 512n), addc(512n, X0)),
    Equal.trans(Bool, Nat.is_lt(Nat.add(X0, 512n), 1n+M), Nat.is_lt(Nat.add(X0, 512n), 1n+Nat.add(X0, Nat.sub(M, X0))), True{}, Equal.cong(Nat, Bool, w => Nat.is_lt(Nat.add(X0, 512n), 1n+w), M, Nat.add(X0, Nat.sub(M, X0)), Equal.sym(Nat, Nat.add(X0, Nat.sub(M, X0)), M, ea)), g3))

# ts_due's flag gives at least 512 tokens: the cap (32760), or 512 since o
def LEC(c: Bool, +m: U32, +A: U32, +o: U32, +M: Nat, +X0: Nat, +hm: {U32.to_nat(m) == M : Nat}, +ho: {U32.to_nat(o) == X0 : Nat}, +hle: {Nat.is_lt(X0, 1n+M) == True{} : Bool}, +eA: {A == o : U32},
    +ec: {U32.is_ge(m, 32760) == c : Bool}, +sd: {Bool.or(c, U32.is_ge((m - A : U32), 512)) == True{} : Bool}) -> {Nat.is_lt(511n, M) == True{} : Bool}:
  match c:
    case True{}:
      GE512(m, M, hm, GET(m, 32760, 512, ec, {==}))
    case False{}:
      +g = Equal.trans(Bool, U32.is_ge((m - o : U32), 512), U32.is_ge((m - A : U32), 512), True{}, Equal.cong(U32, Bool, w => U32.is_ge((m - w : U32), 512), o, A, Equal.sym(U32, A, o, eA)), sd)
      +s5 : {Nat.is_lt(Nat.add(511n, X0), M) == True{} : Bool} = SUB512(m, o, M, X0, hm, ho, hle, g)
      Nt.le.lt(511n, Nat.add(511n, X0), M, L.le.add(511n, X0), s5)

# Rounds
# ------

# lazy: a pass that stops before the end holds at least 512 tokens
def LEM(z1: Z.MZ, +X0: Nat, +o: U32, +Db: Nat, +hDb: {Nat.is_lt(Db, 32n) == True{} : Bool}, +hk1: {Nat.is_lt(Fu.zkl(z1), Arr.AR.P2(Db)) == True{} : Bool}, +ho: {U32.to_nat(o) == X0 : Nat},
    +hst: {Y.zstop(z1) == True{} : Bool}, +hpk: {Fu.zpk(X0, o, z1) == True{} : Bool}, +hdn: {Eb.zdone(z1) == False{} : Bool})
    -> {Bool.and(Nat.is_lt(511n, Fu.zkl(z1)), Nat.is_lt(X0, 1n+Fu.zkl(z1))) == True{} : Bool}:
  match z1:
    case Z.MZ{tb, s, i, ml, rc, bg, done, stop}:
      match s:
        case S.TS{+ks, +ob, +mk}:
          match done:
            case True{}:
              C.clash.tf({Bool.and(Nat.is_lt(511n, Fu.kl(ks)), Nat.is_lt(X0, 1n+Fu.kl(ks))) == True{} : Bool}, hdn)
            case False{}:
              match stop:
                case True{}:
                  +A = Arr.AR.A.at(4n, ob, U32.to_nat(10))
                  +SP = Bool.and(Nat.is_lt(X0, 1n+Fu.kl(ks)), U32.is_eq(A, o))
                  +SD = Bool.or(U32.is_ge(S.mnt(ks), 32760), U32.is_ge((S.mnt(ks) - A : U32), 512))
                  +sp = Arr.BP.and.l(SP, SD, hpk)
                  +sd = Arr.BP.and.r(SP, SD, hpk)
                  +hle = Arr.BP.and.l(Nat.is_lt(X0, 1n+Fu.kl(ks)), U32.is_eq(A, o), sp)
                  +eA = L.ueq(A, o, Arr.BP.and.r(Nat.is_lt(X0, 1n+Fu.kl(ks)), U32.is_eq(A, o), sp))
                  +em = Fu.MNTK(ks, Db, hDb, hk1)
                  Arr.BP.and.mk(Nat.is_lt(511n, Fu.kl(ks)), Nat.is_lt(X0, 1n+Fu.kl(ks)), LEC(U32.is_ge(S.mnt(ks), 32760), S.mnt(ks), A, o, Fu.kl(ks), X0, em, ho, hle, eA, {==}, sd), hle)
                case False{}:
                  Nt.clash.ft({Bool.and(Nat.is_lt(511n, Fu.kl(ks)), Nat.is_lt(X0, 1n+Fu.kl(ks))) == True{} : Bool}, hst)

# lazy: a pass whose block goes on added at least 512 tokens, and the
# check set ob[10] to the count
def LCO(z1: Z.MZ, +X0: Nat, +o: U32, +n: U32, +Db: Nat, +hDb: {Nat.is_lt(Db, 32n) == True{} : Bool}, +hk1: {Nat.is_lt(Fu.zkl(z1), Arr.AR.P2(Db)) == True{} : Bool}, +ho: {U32.to_nat(o) == X0 : Nat},
    +hst: {Y.zstop(z1) == True{} : Bool}, +hpk: {Fu.zpk(X0, o, z1) == True{} : Bool}, +hc: {Eb.semit(z1, n) == False{} : Bool})
    -> {Bool.and(Nat.is_lt(Nat.add(512n, X0), 1n+Fu.zkl(z1)), Fu.zsc(Eb.zcont(z1, n))) == True{} : Bool}:
  match z1:
    case Z.MZ{+tb, s, +i, +ml, +rc, +bg, done, stop}:
      match s:
        case S.TS{+ks, +ob, +mk}:
          match done:
            case True{}:
              C.clash.tf({Bool.and(Nat.is_lt(Nat.add(512n, X0), 1n+Fu.kl(ks)), Fu.zsc(Eb.zcont(Z.MZ{tb, S.TS{ks, ob, mk}, i, ml, rc, bg, True{}, stop}, n))) == True{} : Bool}, hc)
            case False{}:
              match stop:
                case True{}:
                  +A = Arr.AR.A.at(4n, ob, U32.to_nat(10))
                  +SP = Bool.and(Nat.is_lt(X0, 1n+Fu.kl(ks)), U32.is_eq(A, o))
                  +C32 = U32.is_ge(S.mnt(ks), 32760)
                  +GG = U32.is_ge((S.mnt(ks) - A : U32), 512)
                  +sp = Arr.BP.and.l(SP, Bool.or(C32, GG), hpk)
                  +sd = Arr.BP.and.r(SP, Bool.or(C32, GG), hpk)
                  +hle = Arr.BP.and.l(Nat.is_lt(X0, 1n+Fu.kl(ks)), U32.is_eq(A, o), sp)
                  +eA = L.ueq(A, o, Arr.BP.and.r(Nat.is_lt(X0, 1n+Fu.kl(ks)), U32.is_eq(A, o), sp))
                  +em = Fu.MNTK(ks, Db, hDb, hk1)
                  +c32 = Eb.SPS(ks, ob, mk, (n - i : U32), hc)
                  +g0 = Equal.trans(Bool, Bool.or(False{}, GG), Bool.or(C32, GG), True{}, Equal.cong(Bool, Bool, x => Bool.or(x, GG), False{}, C32, Equal.sym(Bool, C32, False{}, c32)), sd)
                  +g = Equal.trans(Bool, U32.is_ge((S.mnt(ks) - o : U32), 512), GG, True{}, Equal.cong(U32, Bool, w => U32.is_ge((S.mnt(ks) - w : U32), 512), o, A, Equal.sym(U32, A, o, eA)), g0)
                  Arr.BP.and.mk(Nat.is_lt(Nat.add(512n, X0), 1n+Fu.kl(ks)), Fu.zsc(Eb.zcont(Z.MZ{tb, S.TS{ks, ob, mk}, i, ml, rc, bg, False{}, True{}}, n)),
                    SUB512(S.mnt(ks), o, Fu.kl(ks), X0, em, ho, hle, g), MSP(ks, ob, mk, (n - i : U32), hc))
                case False{}:
                  Nt.clash.ft({Bool.and(Nat.is_lt(Nat.add(512n, X0), 1n+Fu.kl(ks)), Fu.zsc(Eb.zcont(Z.MZ{tb, S.TS{ks, ob, mk}, i, ml, rc, bg, False{}, False{}}, n))) == True{} : Bool}, hst)

# greedy: a pass that stops before the end holds at least 512 tokens
def GEM(z1: Z.MZ, +X0: Nat, +o: U32, +hst: {Y.zstop(z1) == True{} : Bool}, +hpk: {Fu.gpk(X0, o, z1) == True{} : Bool}, +hdn: {Eb.zdone(z1) == False{} : Bool})
    -> {Bool.and(Nat.is_lt(511n, Fu.zkl(z1)), Nat.is_lt(X0, 1n+Fu.zkl(z1))) == True{} : Bool}:
  match z1:
    case Z.MZ{tb, s, i, ml, rc, bg, done, stop}:
      match s:
        case S.TS{+ks, +ob, mk}:
          match done:
            case True{}:
              C.clash.tf({Bool.and(Nat.is_lt(511n, Fu.kl(ks)), Nat.is_lt(X0, 1n+Fu.kl(ks))) == True{} : Bool}, hdn)
            case False{}:
              match stop:
                case True{}:
                  +A = Arr.AR.A.at(4n, ob, U32.to_nat(10))
                  +SP = Bool.and(Nat.is_lt(X0, 1n+Fu.kl(ks)), U32.is_eq(A, o))
                  +GD = Nat.is_lt(511n, Fu.kl(ks))
                  Arr.BP.and.mk(GD, Nat.is_lt(X0, 1n+Fu.kl(ks)), Arr.BP.and.r(SP, GD, hpk), Arr.BP.and.l(Nat.is_lt(X0, 1n+Fu.kl(ks)), U32.is_eq(A, o), Arr.BP.and.l(SP, GD, hpk)))
                case False{}:
                  Nt.clash.ft({Bool.and(Nat.is_lt(511n, Fu.kl(ks)), Nat.is_lt(X0, 1n+Fu.kl(ks))) == True{} : Bool}, hst)

def REM(slow: Bool, +z1: Z.MZ, +X0: Nat, +o: U32, +Db: Nat, +hDb: {Nat.is_lt(Db, 32n) == True{} : Bool}, +hk1: {Nat.is_lt(Fu.zkl(z1), Arr.AR.P2(Db)) == True{} : Bool}, +ho: {U32.to_nat(o) == X0 : Nat},
    +hst: {Y.zstop(z1) == True{} : Bool}, +hpk: {Fu.xpk(slow, X0, o, z1) == True{} : Bool}, +hdn: {Eb.zdone(z1) == False{} : Bool})
    -> {Bool.and(Nat.is_lt(511n, Fu.zkl(z1)), Nat.is_lt(X0, 1n+Fu.zkl(z1))) == True{} : Bool}:
  match slow:
    case True{}:
      LEM(z1, X0, o, Db, hDb, hk1, ho, hst, hpk, hdn)
    case False{}:
      GEM(z1, X0, o, hst, hpk, hdn)

def RCO(slow: Bool, +z1: Z.MZ, +X0: Nat, +o: U32, +n: U32, +Db: Nat, +hDb: {Nat.is_lt(Db, 32n) == True{} : Bool}, +hk1: {Nat.is_lt(Fu.zkl(z1), Arr.AR.P2(Db)) == True{} : Bool}, +ho: {U32.to_nat(o) == X0 : Nat},
    +hst: {Y.zstop(z1) == True{} : Bool}, +hpk: {Fu.xpk(slow, X0, o, z1) == True{} : Bool}, +hm1: {El.mkv(slow, z1) == El.mkx(slow) : U32}, +hc: {Eb.semit(z1, n) == False{} : Bool})
    -> {Bool.and(Nat.is_lt(Nat.add(512n, X0), 1n+Fu.zkl(z1)), Fu.zsc(Eb.zcont(z1, n))) == True{} : Bool}:
  match slow:
    case True{}:
      LCO(z1, X0, o, n, Db, hDb, hk1, ho, hst, hpk, hc)
    case False{}:
      Arr.C1.Bool.clash.ft({Bool.and(Nat.is_lt(Nat.add(512n, X0), 1n+Fu.zkl(z1)), Fu.zsc(Eb.zcont(z1, n))) == True{} : Bool}, Equal.trans(Bool, False{}, Eb.semit(z1, n), True{}, Equal.sym(Bool, Eb.semit(z1, n), False{}, hc), El.SEMG(z1, n, hm1)))

# an emitting round: the run ends, or the measure holds for the new block
def EF(c: Bool, +slow: Bool, +z1: Z.MZ, +mk: U32, +p: Nat, +N: Nat, +Bv: Nat, +X0: Nat, +o: U32, +Db: Nat, +hDb: {Nat.is_lt(Db, 32n) == True{} : Bool}, +hk1: {Nat.is_lt(Fu.zkl(z1), Arr.AR.P2(Db)) == True{} : Bool}, +ho: {U32.to_nat(o) == X0 : Nat},
    +hst: {Y.zstop(z1) == True{} : Bool}, +hpk: {Fu.xpk(slow, X0, o, z1) == True{} : Bool}, +h3: {Nat.is_lt(Nat.add(Fu.zkl(z1), Bv), 1n+U32.to_nat(Y.zi(z1))) == True{} : Bool},
    +hF: {Nat.is_lt(Nat.double(N), Nat.add(512n+q(p), Nat.add(X0, Nat.double(Bv)))) == True{} : Bool}, +ec: {Eb.zdone(z1) == c : Bool})
    -> {Bool.or(Eb.zdone(z1), ms(p, N, U32.to_nat(Y.zi(z1)), Fu.zkl(Eb.znew(z1, mk)))) == True{} : Bool}:
  match c:
    case True{}:
      Equal.trans(Bool, Bool.or(Eb.zdone(z1), ms(p, N, U32.to_nat(Y.zi(z1)), Fu.zkl(Eb.znew(z1, mk)))), Bool.or(True{}, ms(p, N, U32.to_nat(Y.zi(z1)), Fu.zkl(Eb.znew(z1, mk)))), True{},
        Equal.cong(Bool, Bool, x => Bool.or(x, ms(p, N, U32.to_nat(Y.zi(z1)), Fu.zkl(Eb.znew(z1, mk)))), Eb.zdone(z1), True{}, ec), {==})
    case False{}:
      +k1 = Fu.zkl(z1)
      +I1 = U32.to_nat(Y.zi(z1))
      +r = REM(slow, z1, X0, o, Db, hDb, hk1, ho, hst, hpk, ec)
      +me = MSE(q(p), Nat.double(N), X0, k1, Bv, I1, hF, Arr.BP.and.l(Nat.is_lt(511n, k1), Nat.is_lt(X0, 1n+k1), r), Arr.BP.and.r(Nat.is_lt(511n, k1), Nat.is_lt(X0, 1n+k1), r), h3)
      +m2 = Equal.trans(Bool, Nat.is_lt(Nat.double(N), Nat.add(q(p), Nat.add(Fu.zkl(Eb.znew(z1, mk)), Nat.double(I1)))), Nat.is_lt(Nat.double(N), Nat.add(q(p), Nat.add(0n, Nat.double(I1)))), True{},
        Equal.cong(Nat, Bool, w => Nat.is_lt(Nat.double(N), Nat.add(q(p), Nat.add(w, Nat.double(I1)))), Fu.zkl(Eb.znew(z1, mk)), 0n, ZKN(z1, mk)), me)
      Equal.trans(Bool, Bool.or(Eb.zdone(z1), ms(p, N, I1, Fu.zkl(Eb.znew(z1, mk)))), Bool.or(False{}, ms(p, N, I1, Fu.zkl(Eb.znew(z1, mk)))), True{},
        Equal.cong(Bool, Bool, x => Bool.or(x, ms(p, N, I1, Fu.zkl(Eb.znew(z1, mk)))), Eb.zdone(z1), False{}, ec), m2)

# The model run ends
# ------------------

# Exported: from a round's start z (block start B, zinv, done tracked,
# the greedy mask, ob[10] the count, the pass's fuel past the end) with
# 2 N < 512 fuel + k + 2 B, the model run ends
def MEND(fuel: Nat, fin: Bool, e: Bool, +slow: Bool, +Lp: Nat, +d: Nat, +E: Nat, +t: Arr.D.BT, +n: U32, +lazy: U32, +nice: U32, +ch: U32, +N: Nat, +ku: U32, +Db: Nat,
    +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hE: {Nat.is_lt(E, 31n) == True{} : Bool}, +hN: {U32.to_nat(n) == N : Nat},
    +hDb: {Nat.is_lt(Db, 32n) == True{} : Bool}, +hNb: {Nat.is_lt(Nat.add(N, 3n), Arr.AR.P2(Db)) == True{} : Bool}, +hZ: {Nat.is_lt(1n+Pk.q4(4n+N), Arr.AR.P2(d)) == True{} : Bool},
    +heK: El.KE(slow, ku), +hKD: {Nat.is_lt(1n+Nat.double(U32.to_nat(ku)), Arr.AR.P2(1n+E)) == True{} : Bool}, +hD: {Tb.chk(Tb.KD{}, U32.to_nat(32768), 1) == True{} : Bool}, +hK0: {Nat.is_lt(U32.to_nat(0), U32.to_nat(ku)) == True{} : Bool},
    +Bv: Nat, +z: Z.MZ, +hz: {Y.zinv(d, t, Bv, N, El.kK(slow, U32.to_nat(ku)), z) == True{} : Bool}, +hdn: {Eb.zdn(z, n) == True{} : Bool}, +hm: {El.mkv(slow, z) == El.mkx(slow) : U32}, +hsc: {Fu.zsc(z) == True{} : Bool},
    +hL: {Nat.is_lt(N, Nat.add(Lp, Bv)) == True{} : Bool}, +he: {Eb.semit(El.mpass(slow, Lp, d, t, n, lazy, nice, ch, z), n) == e : Bool}, +hF: {Bool.or(fin, ms(fuel, N, Bv, Fu.zkl(z))) == True{} : Bool})
    -> {El.mend(fuel, fin, e, slow, Lp, d, t, n, lazy, nice, ch, z) == True{} : Bool}:
  match fuel, fin, e:
    case 0n, True{}, e2:
      {==}
    case 0n, False{}, e2:
      +Kk = El.kK(slow, U32.to_nat(ku))
      NOF(N, Bv, Fu.zkl(z), lele(Nat.add(Fu.zkl(z), Bv), U32.to_nat(Y.zi(z)), N, ZKL(z, d, t, Bv, N, Kk, hz), ZIN(z, d, t, Bv, N, Kk, hz)), hF)
    case 1n+(+p), True{}, e2:
      {==}
    case 1n+(+p), False{}, False{}:
      +Kk = El.kK(slow, U32.to_nat(ku))
      +hf = El.lt.mono(Lp, N, Bv, U32.to_nat(Y.zi(z)), hL, El.ZGE(z, d, t, Bv, N, Kk, hz))
      +pv = El.PV(slow, Lp, d, E, t, n, lazy, nice, ch, Bv, N, ku, Db, h, hd, h2, hE, hN, hDb, hNb, hZ, heK, hKD, hD, z, hz, hm, hf)
      +hz1 = Arr.BP.and.l(Y.zinv(d, t, Bv, N, Kk, El.mpass(slow, Lp, d, t, n, lazy, nice, ch, z)), Y.zstop(El.mpass(slow, Lp, d, t, n, lazy, nice, ch, z)), pv)
      +hst = Arr.BP.and.r(Y.zinv(d, t, Bv, N, Kk, El.mpass(slow, Lp, d, t, n, lazy, nice, ch, z)), Y.zstop(El.mpass(slow, Lp, d, t, n, lazy, nice, ch, z)), pv)
      +hdn1 = El.PDN(slow, Lp, d, t, n, lazy, nice, ch, z, hdn)
      +hm1 = El.PMK(slow, Lp, d, t, n, lazy, nice, ch, z, hm)
      +hpk = Fu.PX(slow, Lp, d, t, n, lazy, nice, ch, z, Fu.zkl(z), Fu.zo10(z), Fu.XS(slow, z, hsc), hm)
      +ho = ZO(z, d, t, Bv, N, Kk, Db, hDb, hNb, hz, hsc)
      +hk1 = ZKP(El.mpass(slow, Lp, d, t, n, lazy, nice, ch, z), d, t, Bv, N, Kk, Db, hz1, hNb)
      +rc = RCO(slow, El.mpass(slow, Lp, d, t, n, lazy, nice, ch, z), Fu.zkl(z), Fu.zo10(z), n, Db, hDb, hk1, ho, hst, hpk, hm1, he)
      +hF2 = MSC(q(p), Nat.double(N), Fu.zkl(z), Fu.zkl(El.mpass(slow, Lp, d, t, n, lazy, nice, ch, z)), Nat.double(Bv), hF, Arr.BP.and.l(Nat.is_lt(Nat.add(512n, Fu.zkl(z)), 1n+Fu.zkl(El.mpass(slow, Lp, d, t, n, lazy, nice, ch, z))), Fu.zsc(Eb.zcont(El.mpass(slow, Lp, d, t, n, lazy, nice, ch, z), n)), rc))
      +hF3 = Equal.trans(Bool, ms(p, N, Bv, Fu.zkl(Eb.zcont(El.mpass(slow, Lp, d, t, n, lazy, nice, ch, z), n))), Nat.is_lt(Nat.double(N), Nat.add(q(p), Nat.add(Fu.zkl(El.mpass(slow, Lp, d, t, n, lazy, nice, ch, z)), Nat.double(Bv)))), True{},
        Equal.cong(Nat, Bool, w => Nat.is_lt(Nat.double(N), Nat.add(q(p), Nat.add(w, Nat.double(Bv)))), Fu.zkl(Eb.zcont(El.mpass(slow, Lp, d, t, n, lazy, nice, ch, z), n)), Fu.zkl(El.mpass(slow, Lp, d, t, n, lazy, nice, ch, z)), ZKC(El.mpass(slow, Lp, d, t, n, lazy, nice, ch, z), n)), hF2)
      MEND(p, False{}, Eb.semit(El.mpass(slow, Lp, d, t, n, lazy, nice, ch, Eb.zcont(El.mpass(slow, Lp, d, t, n, lazy, nice, ch, z), n)), n), slow, Lp, d, E, t, n, lazy, nice, ch, N, ku, Db, h, hd, h2, hE, hN, hDb, hNb, hZ, heK, hKD, hD, hK0,
        Bv, Eb.zcont(El.mpass(slow, Lp, d, t, n, lazy, nice, ch, z), n), El.CINVS(slow, El.mpass(slow, Lp, d, t, n, lazy, nice, ch, z), d, t, Bv, N, ku, n, hN, heK, hz1, hdn1, hm1, he), El.ZCDN(El.mpass(slow, Lp, d, t, n, lazy, nice, ch, z), n, hdn1), El.MKC(slow, El.mpass(slow, Lp, d, t, n, lazy, nice, ch, z), n, hm1, he),
        Arr.BP.and.r(Nat.is_lt(Nat.add(512n, Fu.zkl(z)), 1n+Fu.zkl(El.mpass(slow, Lp, d, t, n, lazy, nice, ch, z))), Fu.zsc(Eb.zcont(El.mpass(slow, Lp, d, t, n, lazy, nice, ch, z), n)), rc), hL, {==}, hF3)
    case 1n+(+p), False{}, True{}:
      +Kk = El.kK(slow, U32.to_nat(ku))
      +hf = El.lt.mono(Lp, N, Bv, U32.to_nat(Y.zi(z)), hL, El.ZGE(z, d, t, Bv, N, Kk, hz))
      +pv = El.PV(slow, Lp, d, E, t, n, lazy, nice, ch, Bv, N, ku, Db, h, hd, h2, hE, hN, hDb, hNb, hZ, heK, hKD, hD, z, hz, hm, hf)
      +hz1 = Arr.BP.and.l(Y.zinv(d, t, Bv, N, Kk, El.mpass(slow, Lp, d, t, n, lazy, nice, ch, z)), Y.zstop(El.mpass(slow, Lp, d, t, n, lazy, nice, ch, z)), pv)
      +hst = Arr.BP.and.r(Y.zinv(d, t, Bv, N, Kk, El.mpass(slow, Lp, d, t, n, lazy, nice, ch, z)), Y.zstop(El.mpass(slow, Lp, d, t, n, lazy, nice, ch, z)), pv)
      +hdn1 = El.PDN(slow, Lp, d, t, n, lazy, nice, ch, z, hdn)
      +hpk = Fu.PX(slow, Lp, d, t, n, lazy, nice, ch, z, Fu.zkl(z), Fu.zo10(z), Fu.XS(slow, z, hsc), hm)
      +ho = ZO(z, d, t, Bv, N, Kk, Db, hDb, hNb, hz, hsc)
      +hk1 = ZKP(El.mpass(slow, Lp, d, t, n, lazy, nice, ch, z), d, t, Bv, N, Kk, Db, hz1, hNb)
      +I1 = U32.to_nat(Y.zi(El.mpass(slow, Lp, d, t, n, lazy, nice, ch, z)))
      +hF2 = EF(Eb.zdone(El.mpass(slow, Lp, d, t, n, lazy, nice, ch, z)), slow, El.mpass(slow, Lp, d, t, n, lazy, nice, ch, z), D.ts_mk(slow), p, N, Bv, Fu.zkl(z), Fu.zo10(z), Db, hDb, hk1, ho, hst, hpk, ZKL(El.mpass(slow, Lp, d, t, n, lazy, nice, ch, z), d, t, Bv, N, Kk, hz1), hF, {==})
      MEND(p, Eb.zdone(El.mpass(slow, Lp, d, t, n, lazy, nice, ch, z)), Eb.semit(El.mpass(slow, Lp, d, t, n, lazy, nice, ch, Eb.znew(El.mpass(slow, Lp, d, t, n, lazy, nice, ch, z), D.ts_mk(slow))), n), slow, Lp, d, E, t, n, lazy, nice, ch, N, ku, Db, h, hd, h2, hE, hN, hDb, hNb, hZ, heK, hKD, hD, hK0,
        I1, Eb.znew(El.mpass(slow, Lp, d, t, n, lazy, nice, ch, z), D.ts_mk(slow)), Eb.NINV(El.mpass(slow, Lp, d, t, n, lazy, nice, ch, z), d, t, Bv, N, Kk, n, D.ts_mk(slow), hN, El.HK0(slow, ku, hK0), hz1, hdn1), El.ZNDN(El.mpass(slow, Lp, d, t, n, lazy, nice, ch, z), n, D.ts_mk(slow), hdn1), El.MKN(slow, El.mpass(slow, Lp, d, t, n, lazy, nice, ch, z)), ZSN(El.mpass(slow, Lp, d, t, n, lazy, nice, ch, z), D.ts_mk(slow)),
        El.lt.mono(Lp, N, Bv, I1, hL, El.ZGE(El.mpass(slow, Lp, d, t, n, lazy, nice, ch, z), d, t, Bv, N, Kk, hz1)), {==}, hF2)

# The chunk's start
# -----------------

def p2le(+e: Nat, +X: Nat, h: {Nat.is_lt(X, Arr.AR.P2(e)) == True{} : Bool}) -> {Nat.is_lt(X, 1n+Arr.C4.Nat.up(e, 1n)) == True{} : Bool}:
  Arr.V.Lt.succ(X, Arr.AR.P2(e), h)

def C256() -> {Nat.is_lt(U32.to_nat(256), 1n+Arr.C4.Nat.up(31n, 1n)) == True{} : Bool}:
  +h = Equal.trans(Bool, Nat.is_lt(U32.to_nat(256), U32.to_nat(Arr.AR.A.pow(31n))), U32.is_lt(256, Arr.AR.A.pow(31n)), True{}, L.u.lt(256, Arr.AR.A.pow(31n)), {==})
  p2le(31n, U32.to_nat(256), Equal.trans(Bool, Nat.is_lt(U32.to_nat(256), Arr.AR.P2(31n)), Nat.is_lt(U32.to_nat(256), U32.to_nat(Arr.AR.A.pow(31n))), True{}, Equal.cong(Nat, Bool, w => Nat.is_lt(U32.to_nat(256), w), Arr.AR.P2(31n), U32.to_nat(Arr.AR.A.pow(31n)), Equal.sym(Nat, U32.to_nat(Arr.AR.A.pow(31n)), Arr.AR.P2(31n), Arr.AR.pow.val(31n, {==}))), h))

# 2 (256 A + r) < 512 (A + 4) for r < 256
def QF(A: Nat, +r: Nat, +hr: {Nat.is_lt(r, 256n) == True{} : Bool}) -> {Nat.is_lt(Nat.double(Nat.add(Nat.mul(A, 256n), r)), q(Nat.add(A, 4n))) == True{} : Bool}:
  match A:
    case 0n:
      L.lt.trans(Nat.double(r), 511n, q(4n), L.dbl.le(r, 255n, hr), {==})
    case 1n+(+B2):
      QF(B2, r, hr)

def FUELD(+x: U32, dv: DM.UD(x, 256), +X: Nat, +es: {U32.to_nat(x) == X : Nat}, +N: Nat, +I0: Nat, +eN: {Nat.add(I0, X) == N : Nat}, +Db: Nat, +hDb: {Nat.is_lt(Db, 32n) == True{} : Bool}, +hNb: {Nat.is_lt(Nat.add(N, 3n), Arr.AR.P2(Db)) == True{} : Bool})
    -> {Nat.is_lt(Nat.double(N), Nat.add(q(U32.to_nat((x / 256 + 4 : U32))), Nat.double(I0))) == True{} : Bool}:
  match dv:
    case (e, l):
      +A = U32.to_nat((x / 256 : U32))
      +r = U32.to_nat((x % 256 : U32))
      +MA = Nat.mul(A, 256n)
      +e256 : {U32.to_nat(256) == 256n : Nat} = {==}
      +eA = Equal.trans(Nat, Nat.add(MA, r), Nat.add(Nat.mul(A, U32.to_nat(256)), r), X, Equal.cong(Nat, Nat, w => Nat.add(Nat.mul(A, w), r), 256n, U32.to_nat(256), Equal.sym(Nat, U32.to_nat(256), 256n, e256)), Equal.trans(Nat, Nat.add(Nat.mul(A, U32.to_nat(256)), r), U32.to_nat(x), X, e, es))
      +hr = Equal.trans(Bool, Nat.is_lt(r, 256n), Nat.is_lt(r, U32.to_nat(256)), True{}, Equal.cong(Nat, Bool, w => Nat.is_lt(r, w), 256n, U32.to_nat(256), Equal.sym(Nat, U32.to_nat(256), 256n, e256)), l)
      +m1 : {Nat.is_lt(A, 1n+MA) == True{} : Bool} = mulge(A, 255n)
      +m2 = Equal.trans(Bool, Nat.is_lt(MA, 1n+X), Nat.is_lt(MA, 1n+Nat.add(MA, r)), True{}, Equal.cong(Nat, Bool, w => Nat.is_lt(MA, 1n+w), X, Nat.add(MA, r), Equal.sym(Nat, Nat.add(MA, r), X, eA)), L.le.add(MA, r))
      +hXN = Equal.trans(Bool, Nat.is_lt(X, 1n+N), Nat.is_lt(X, 1n+Nat.add(I0, X)), True{}, Equal.cong(Nat, Bool, w => Nat.is_lt(X, 1n+w), N, Nat.add(I0, X), Equal.sym(Nat, Nat.add(I0, X), N, eN)), Nt.le.addl2(I0, X))
      +hAN = lele(A, X, N, lele(A, MA, X, m1, m2), hXN)
      +hA3 = Nt.le.lt(Nat.add(A, 3n), Nat.add(N, 3n), Arr.AR.P2(Db), addm1(A, N, 3n, hAN), hNb)
      +eF = Es.add4(Db, hDb, (x / 256 : U32), A, {==}, hA3)
      +QQ = q(U32.to_nat((x / 256 + 4 : U32)))
      +qX = Equal.trans(Bool, Nat.is_lt(Nat.double(X), q(Nat.add(A, 4n))), Nat.is_lt(Nat.double(Nat.add(MA, r)), q(Nat.add(A, 4n))), True{}, Equal.cong(Nat, Bool, w => Nat.is_lt(Nat.double(w), q(Nat.add(A, 4n))), X, Nat.add(MA, r), Equal.sym(Nat, Nat.add(MA, r), X, eA)), QF(A, r, hr))
      +qF = Equal.trans(Bool, Nat.is_lt(Nat.double(X), QQ), Nat.is_lt(Nat.double(X), q(Nat.add(A, 4n))), True{}, Equal.cong(Nat, Bool, w => Nat.is_lt(Nat.double(X), q(w)), U32.to_nat((x / 256 + 4 : U32)), Nat.add(A, 4n), eF), qX)
      +eD = Equal.trans(Nat, Nat.double(N), Nat.double(Nat.add(I0, X)), Nat.add(Nat.double(X), Nat.double(I0)), Equal.cong(Nat, Nat, w => Nat.double(w), N, Nat.add(I0, X), Equal.sym(Nat, Nat.add(I0, X), N, eN)),
        Equal.trans(Nat, Nat.double(Nat.add(I0, X)), Nat.add(Nat.double(I0), Nat.double(X)), Nat.add(Nat.double(X), Nat.double(I0)), dda(I0, X), addc(Nat.double(I0), Nat.double(X))))
      Equal.trans(Bool, Nat.is_lt(Nat.double(N), Nat.add(QQ, Nat.double(I0))), Nat.is_lt(Nat.add(Nat.double(X), Nat.double(I0)), Nat.add(QQ, Nat.double(I0))), True{}, Equal.cong(Nat, Bool, w => Nat.is_lt(w, Nat.add(QQ, Nat.double(I0))), Nat.double(N), Nat.add(Nat.double(X), Nat.double(I0)), eD), addlt1(Nat.double(X), QQ, Nat.double(I0), qF))

# Exported: the fuel at the chunk's start, 2 N < 512 F0 + 2 I0
def FUEL0(+n: U32, +i0: U32, +N: Nat, +Db: Nat, +hN: {U32.to_nat(n) == N : Nat}, +hI: {Nat.is_lt(U32.to_nat(i0), 1n+N) == True{} : Bool}, +hDb: {Nat.is_lt(Db, 32n) == True{} : Bool}, +hNb: {Nat.is_lt(Nat.add(N, 3n), Arr.AR.P2(Db)) == True{} : Bool})
    -> {Nat.is_lt(Nat.double(N), Nat.add(q(U32.to_nat(((n - i0) / 256 + 4 : U32))), Nat.double(U32.to_nat(i0)))) == True{} : Bool}:
  +I0 = U32.to_nat(i0)
  +hf = Equal.trans(Bool, Nat.is_lt(U32.to_nat(n), I0), Nat.is_lt(N, I0), False{}, Equal.cong(Nat, Bool, w => Nat.is_lt(w, I0), U32.to_nat(n), N, hN), Es.nle(I0, N, hI))
  +es = Equal.trans(Nat, U32.to_nat((n - i0 : U32)), Nat.sub(U32.to_nat(n), I0), Nat.sub(N, I0), Arr.BP.U.sub(n, i0, hf), Equal.cong(Nat, Nat, w => Nat.sub(w, I0), U32.to_nat(n), N, hN))
  FUELD((n - i0 : U32), DM.div.ok((n - i0 : U32), 256, {==}, C256()), Nat.sub(N, I0), es, N, I0, R.addsub(I0, N, hI), Db, hDb, hNb)

def ZS0(+M: T.MT, +mk: U32, +i0: U32, +n: U32) -> {Fu.zsc(Z.MZ{M, S.TS{[], Pk.Zt(4n), mk}, i0, 0, 0, 0, U32.is_ge(i0, n), U32.is_ge(i0, n)}) == True{} : Bool}:
  Arr.BP.and.mk(Bool.or(Bool.not(U32.is_ge(i0, n)), U32.is_ge(i0, n)), U32.is_eq(Arr.AR.A.at(4n, Pk.Zt(4n), U32.to_nat(10)), 0), Fu.ORN(U32.is_ge(i0, n)), ZT10())

# Exported: BKS's hend, the model run from the chunk's first state ends
# within ck_go's fuel (n - i0) / 256 + 4
def HEND(+slow: Bool, +d: Nat, +t: Arr.D.BT, +n: U32, +lazy: U32, +nice: U32, +ch: U32, +N: Nat, +ku: U32, +Db: Nat,
    +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hN: {U32.to_nat(n) == N : Nat},
    +hDb: {Nat.is_lt(Db, 32n) == True{} : Bool}, +hNb: {Nat.is_lt(Nat.add(N, 3n), Arr.AR.P2(Db)) == True{} : Bool}, +hZ: {Nat.is_lt(1n+Pk.q4(4n+N), Arr.AR.P2(d)) == True{} : Bool},
    +heK: El.KE(slow, ku), +hD: {Tb.chk(Tb.KD{}, U32.to_nat(32768), 1) == True{} : Bool},
    +i0: U32, +M: T.MT, +hI: {Nat.is_lt(U32.to_nat(i0), 1n+N) == True{} : Bool}, +ht: {T.tle2(U32.to_nat(i0), M) == True{} : Bool}, +hp: {P.mperf(M) == True{} : Bool})
    -> {El.mend(U32.to_nat(((n - i0) / 256 + 4 : U32)), False{}, Eb.semit(El.mpass(slow, U32.to_nat((n - i0 + 4 : U32)), d, t, n, lazy, nice, ch, Z.MZ{M, S.TS{[], Pk.Zt(4n), D.ts_mk(slow)}, i0, 0, 0, 0, U32.is_ge(i0, n), U32.is_ge(i0, n)}), n), slow, U32.to_nat((n - i0 + 4 : U32)), d, t, n, lazy, nice, ch, Z.MZ{M, S.TS{[], Pk.Zt(4n), D.ts_mk(slow)}, i0, 0, 0, 0, U32.is_ge(i0, n), U32.is_ge(i0, n)}) == True{} : Bool}:
  +hk0 = Es.HK0(slow, ku, heK)
  +hz = Es.ZI0(d, t, N, El.kK(slow, U32.to_nat(ku)), n, i0, M, D.ts_mk(slow), hN, hI, ht, hp, El.HK0(slow, ku, hk0))
  MEND(U32.to_nat(((n - i0) / 256 + 4 : U32)), False{}, Eb.semit(El.mpass(slow, U32.to_nat((n - i0 + 4 : U32)), d, t, n, lazy, nice, ch, Z.MZ{M, S.TS{[], Pk.Zt(4n), D.ts_mk(slow)}, i0, 0, 0, 0, U32.is_ge(i0, n), U32.is_ge(i0, n)}), n), slow, U32.to_nat((n - i0 + 4 : U32)), d, Es.kE(slow), t, n, lazy, nice, ch, N, ku, Db,
    h, hd, h2, Es.HE(slow), hN, hDb, hNb, hZ, heK, Es.HKD(slow, ku, heK), hD, hk0, U32.to_nat(i0), Z.MZ{M, S.TS{[], Pk.Zt(4n), D.ts_mk(slow)}, i0, 0, 0, 0, U32.is_ge(i0, n), U32.is_ge(i0, n)}, hz, Eb.dok.r(U32.is_ge(i0, n)), Es.MK0(slow, M, i0, n), ZS0(M, D.ts_mk(slow), i0, n),
    Es.HLS(n, i0, N, Db, hN, hI, hDb, hNb), {==}, FUEL0(n, i0, N, Db, hN, hI, hDb, hNb))

# Exported: BKS with hend discharged (only df_1's effect per block, w, remains)
def BKF(+slow: Bool, +d: Nat, +t: Arr.D.BT, +n: U32, +lazy: U32, +nice: U32, +ch: U32, +good: U32, +last: Bool, +N: Nat, +ku: U32, +Db: Nat,
    +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hN: {U32.to_nat(n) == N : Nat},
    +hDb: {Nat.is_lt(Db, 32n) == True{} : Bool}, +hNb: {Nat.is_lt(Nat.add(N, 3n), Arr.AR.P2(Db)) == True{} : Bool}, +hZ: {Nat.is_lt(1n+Pk.q4(4n+N), Arr.AR.P2(d)) == True{} : Bool},
    +heK: El.KE(slow, ku), +hD: {Tb.chk(Tb.KD{}, U32.to_nat(32768), 1) == True{} : Bool}, +dm: Nat, +hdm: {Nat.is_lt(dm, 16n) == False{} : Bool}, +Q: Nat,
    +i0: U32, +M: T.MT, +o: Nat, +hI: {Nat.is_lt(U32.to_nat(i0), 1n+N) == True{} : Bool}, +ht: {T.tle2(U32.to_nat(i0), M) == True{} : Bool}, +hp: {P.mperf(M) == True{} : Bool},
    w: El.DFH(U32.to_nat(((n - i0) / 256 + 4 : U32)), False{}, Eb.semit(El.mpass(slow, U32.to_nat((n - i0 + 4 : U32)), d, t, n, lazy, nice, ch, Z.MZ{M, S.TS{[], Pk.Zt(4n), D.ts_mk(slow)}, i0, 0, 0, 0, U32.is_ge(i0, n), U32.is_ge(i0, n)}), n), slow, U32.to_nat((n - i0 + 4 : U32)), d, Es.kE(slow), t, n, lazy, nice, ch, last, 16n, dm, Q, U32.to_nat(i0), Z.MZ{M, S.TS{[], Pk.Zt(4n), D.ts_mk(slow)}, i0, 0, 0, 0, U32.is_ge(i0, n), U32.is_ge(i0, n)}, Wr.AW{[], 65536, 0, 0, 0}, o))
    -> El.BR(U32.to_nat(((n - i0) / 256 + 4 : U32)), False{}, slow, (n - i0 + 4 : U32), d, Es.kE(slow), t, n, lazy, nice, ch, good, last, N, 16n, dm, Q, U32.to_nat(i0), Z.MZ{M, S.TS{[], Pk.Zt(4n), D.ts_mk(slow)}, i0, 0, 0, 0, U32.is_ge(i0, n), U32.is_ge(i0, n)}, Wr.AW{[], 65536, 0, 0, 0}, o):
  Es.BKS(slow, d, t, n, lazy, nice, ch, good, last, N, ku, Db, h, hd, h2, hN, hDb, hNb, hZ, heK, hD, dm, hdm, Q, i0, M, o, hI, ht, hp,
    HEND(slow, d, t, n, lazy, nice, ch, N, ku, Db, h, hd, h2, hN, hDb, hNb, hZ, heK, hD, i0, M, hI, ht, hp), w)
