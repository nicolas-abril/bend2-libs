# L8, the encoder's block loop has enough fuel, part 1: what a pass does to
# the token store. A pass (lazy O.zloop, greedy O.gloop) only prepends
# tokens and keeps the split-check totals ob, so its token count never
# shrinks and ob[10] stays; when it stops without reaching the end, the
# lazy pass saw ts_due's flag (Z.sdue) and the greedy one a 16384th token
# (so at least 512 tokens). See PROOF-PLAN.md (Encoder fuel).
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
import ./enck.bend as K
import ./enbk.bend as Eb
import ./enloop.bend as El
import ../deflate.bend as D
import ../../proof-kit/nat.bend as Nt

# Measures
# --------

# the number of tokens
def kl(ks: List<&2, P.TkM>) -> Nat:
  match ks:
    case Nil{}:
      0n
    case Con{k, r}:
      1n+kl(r)

def zkl(+z: Z.MZ) -> Nat:
  kl(Eb.zks(z))

# ob[10], the token count at the last split check
def zo10(z: Z.MZ) -> U32:
  match z:
    case Z.MZ{tb, s, i, ml, rc, bg, done, stop}:
      match s:
        case S.TS{ks, ob, mk}:
          Arr.AR.A.at(4n, ob, U32.to_nat(10))

def zst(z: Z.MZ) -> S.TS:
  match z:
    case Z.MZ{tb, s, i, ml, rc, bg, done, stop}:
      s

# the store holds at least X0 tokens and ob[10] == o
def spk(+X0: Nat, +o: U32, s: S.TS) -> Bool:
  match s:
    case S.TS{ks, ob, mk}:
      Bool.and(Nat.is_lt(X0, 1n+kl(ks)), U32.is_eq(Arr.AR.A.at(4n, ob, U32.to_nat(10)), o))

# lazy: a stopped state is at the end or due
def zsd(z: Z.MZ) -> Bool:
  match z:
    case Z.MZ{tb, s, i, ml, rc, bg, done, stop}:
      Bool.or(Bool.not(stop), Bool.or(done, Z.sdue(s)))

def zpk(+X0: Nat, +o: U32, +z: Z.MZ) -> Bool:
  Bool.and(spk(X0, o, zst(z)), zsd(z))

# greedy: a stopped state is at the end or holds at least 512 tokens
def gsd(z: Z.MZ) -> Bool:
  match z:
    case Z.MZ{tb, s, i, ml, rc, bg, done, stop}:
      match s:
        case S.TS{ks, ob, mk}:
          Bool.or(Bool.not(stop), Bool.or(done, Nat.is_lt(511n, kl(ks))))

def gpk(+X0: Nat, +o: U32, +z: Z.MZ) -> Bool:
  Bool.and(spk(X0, o, zst(z)), gsd(z))

def xpk(slow: Bool, +X0: Nat, +o: U32, +z: Z.MZ) -> Bool:
  match slow:
    case True{}:
      zpk(X0, o, z)
    case False{}:
      gpk(X0, o, z)

# a round's start: stopped only at the end, and ob[10] is the count
def zsd0(z: Z.MZ) -> Bool:
  match z:
    case Z.MZ{tb, s, i, ml, rc, bg, done, stop}:
      Bool.or(Bool.not(stop), done)

def zsc(+z: Z.MZ) -> Bool:
  Bool.and(zsd0(z), U32.is_eq(zo10(z), S.mnt(Eb.zks(z))))

# Small facts
# -----------

def ORN(x: Bool) -> {Bool.or(Bool.not(x), x) == True{} : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

def ORW(a: Bool, b: Bool, +x: Bool, +h: {Bool.or(a, b) == True{} : Bool}) -> {Bool.or(a, Bool.or(b, x)) == True{} : Bool}:
  match a b:
    case True{} b2:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      Nt.clash.ft({Bool.or(False{}, Bool.or(False{}, x)) == True{} : Bool}, h)

# one more token
def SC1(+k: P.TkM, +ks: List<&2, P.TkM>, +ob: Arr.D.BT, +mk: U32, +X0: Nat, +o: U32, +hs: {spk(X0, o, S.TS{ks, ob, mk}) == True{} : Bool})
    -> {spk(X0, o, S.TS{Con{k, ks}, ob, mk}) == True{} : Bool}:
  +a = Nat.is_lt(X0, 1n+kl(ks))
  +c = U32.is_eq(Arr.AR.A.at(4n, ob, U32.to_nat(10)), o)
  Arr.BP.and.mk(Nat.is_lt(X0, 2n+kl(ks)), c, Nt.lt.succ(X0, 1n+kl(ks), Arr.BP.and.l(a, c, hs)), Arr.BP.and.r(a, c, hs))

def SL(s: S.TS, +X0: Nat, +o: U32, +b: U32, +hs: {spk(X0, o, s) == True{} : Bool}) -> {spk(X0, o, Z.slit(s, b)) == True{} : Bool}:
  match s:
    case S.TS{+ks, +ob, +mk}:
      SC1(P.TML{b}, ks, ob, mk, X0, o, hs)

def SM(s: S.TS, +X0: Nat, +o: U32, +l: U32, +dd: U32, +hs: {spk(X0, o, s) == True{} : Bool}) -> {spk(X0, o, Z.smat(s, l, dd)) == True{} : Bool}:
  match s:
    case S.TS{+ks, +ob, +mk}:
      SC1(P.TMC{l, dd}, ks, ob, mk, X0, o, hs)

# The lazy step
# -------------

def FINX(+X0: Nat, +o: U32, +n: U32, +tb: T.MT, +s: S.TS, +i: U32, +ml: U32, +rc: U32, +bg: U32, +hs: {spk(X0, o, s) == True{} : Bool})
    -> {zpk(X0, o, Z.mfin(n, tb, s, i, ml, rc, bg)) == True{} : Bool}:
  Arr.BP.and.mk(spk(X0, o, s), Bool.or(Bool.not(Bool.or(U32.is_ge(i, n), Z.sdue(s))), Bool.or(U32.is_ge(i, n), Z.sdue(s))), hs, ORN(Bool.or(U32.is_ge(i, n), Z.sdue(s))))

def cpk(+X0: Nat, +o: U32, r: Z.MC) -> Bool:
  match r:
    case Z.MC{tb, s, i, bl, bd, left, fin}:
      spk(X0, o, s)

def BTX(better: Bool, +d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +s: S.TS, +i: U32, +n: U32, +bl: U32, +bd: U32, +nl: U32, +nd: U32, +left: U32, +X0: Nat, +o: U32, +hs: {spk(X0, o, s) == True{} : Bool})
    -> {cpk(X0, o, Z.lbt(d, t, th, tp, s, i, n, bl, bd, nl, nd, left, better)) == True{} : Bool}:
  match better:
    case True{}:
      SL(s, X0, o, Pk.M.byte(d, t, U32.to_nat((i - 2 : U32))), hs)
    case False{}:
      hs

def CMX(r: C.ChR, +d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +s: S.TS, +i: U32, +n: U32, +bl: U32, +bd: U32, +left: U32, +X0: Nat, +o: U32, +hs: {spk(X0, o, s) == True{} : Bool})
    -> {cpk(X0, o, Z.lcm(d, t, th, tp, s, i, n, bl, bd, left, r)) == True{} : Bool}:
  match r:
    case C.ChR{+nl, +nd, tail, cand, more}:
      BTX(Z.lbet(Z.snt(s), left, bl, bd, nl, nd), d, t, th, tp, s, i, n, bl, bd, nl, nd, left, X0, o, hs)

def NXX(ok: Bool, +d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +s: S.TS, +i: U32, +n: U32, +bl: U32, +bd: U32, +left: U32, +ch: U32, +nice: U32, +X0: Nat, +o: U32, +hs: {spk(X0, o, s) == True{} : Bool})
    -> {cpk(X0, o, Z.lnx(d, t, th, tp, s, i, n, bl, bd, left, ch, nice, ok)) == True{} : Bool}:
  match ok:
    case True{}:
      CMX(Z.wR(d, t, th, tp, i, n, nice, (ch >> 1n : U32), (bl - 1 : U32)), d, t, T.mth(T.mix(d, t, th, tp, i)), T.mtp(T.mix(d, t, th, tp, i)), s, (i + 1 : U32), n, bl, bd, left, X0, o, hs)
    case False{}:
      CMX(C.ChR{(bl - 1 : U32), 0, 0, 0, False{}}, d, t, th, tp, s, (i + 1 : U32), n, bl, bd, left, X0, o, hs)

def NIX(take: Bool, +d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +s: S.TS, +i: U32, +n: U32, +bl: U32, +bd: U32, +left: U32, +ch: U32, +nice: U32, +X0: Nat, +o: U32, +hs: {spk(X0, o, s) == True{} : Bool})
    -> {cpk(X0, o, Z.lnice(d, t, th, tp, s, i, n, bl, bd, left, ch, nice, take)) == True{} : Bool}:
  match take:
    case True{}:
      hs
    case False{}:
      NXX(U32.is_lt((i + 3 : U32), n), d, t, th, tp, s, i, n, bl, bd, left, ch, nice, X0, o, hs)

def STX(r: Z.MC, +d: Nat, +t: Arr.D.BT, +n: U32, +ch: U32, +nice: U32, +X0: Nat, +o: U32, +hr: {cpk(X0, o, r) == True{} : Bool})
    -> {cpk(X0, o, Z.lstep(d, t, n, ch, nice, r)) == True{} : Bool}:
  match r:
    case Z.MC{tb, +s, +i, +bl, +bd, +left, fin}:
      match tb:
        case T.MT{+th, +tp}:
          NIX(U32.is_ge(bl, nice), d, t, th, tp, s, i, n, bl, bd, left, ch, nice, X0, o, hr)

def MLCX(fuel: Nat, +d: Nat, +t: Arr.D.BT, +n: U32, +ch: U32, +nice: U32, r: Z.MC, +X0: Nat, +o: U32, +hr: {cpk(X0, o, r) == True{} : Bool})
    -> {cpk(X0, o, Z.mlc(fuel, d, t, n, ch, nice, r)) == True{} : Bool}:
  match fuel:
    case 0n:
      hr
    case 1n+(+p):
      match r:
        case Z.MC{+tb, +s, +i, +bl, +bd, +left, fin}:
          match fin:
            case True{}:
              hr
            case False{}:
              MLCX(p, d, t, n, ch, nice, Z.lstep(d, t, n, ch, nice, Z.MC{tb, s, i, bl, bd, left, False{}}), X0, o, STX(Z.MC{tb, s, i, bl, bd, left, False{}}, d, t, n, ch, nice, X0, o, hr))

def EMX(r: Z.MC, +n: U32, +ml: U32, +rc: U32, +bg: U32, +X0: Nat, +o: U32, +hr: {cpk(X0, o, r) == True{} : Bool})
    -> {zpk(X0, o, Z.memit(n, ml, rc, bg, r)) == True{} : Bool}:
  match r:
    case Z.MC{+tb, +s, +i, +bl, +bd, left, fin}:
      FINX(X0, o, n, tb, Z.smat(s, bl, bd), i, ml, rc, bg, SM(s, X0, o, bl, bd, hr))

def PKX(lit: Bool, +d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +s: S.TS, +i: U32, +n: U32, +ml: U32, +rc: U32, +bg: U32, +ch: U32, +nice: U32, +bl: U32, +bd: U32, +X0: Nat, +o: U32, +hs: {spk(X0, o, s) == True{} : Bool})
    -> {zpk(X0, o, Z.mpick(d, t, th, tp, s, i, n, ml, rc, bg, ch, nice, bl, bd, lit)) == True{} : Bool}:
  match lit:
    case True{}:
      FINX(X0, o, n, T.MT{th, tp}, Z.slit(s, Pk.M.byte(d, t, U32.to_nat(i))), (i + 1 : U32), ml, rc, bg, SL(s, X0, o, Pk.M.byte(d, t, U32.to_nat(i)), hs))
    case False{}:
      EMX(Z.mlc(1025n, d, t, n, ch, nice, Z.MC{T.MT{th, tp}, s, (i + 1 : U32), bl, bd, 1024, False{}}), n, ml, rc, bg, X0, o, MLCX(1025n, d, t, n, ch, nice, Z.MC{T.MT{th, tp}, s, (i + 1 : U32), bl, bd, 1024, False{}}, X0, o, hs))

def FDX(r: C.ChR, +d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +s: S.TS, +i: U32, +n: U32, +ml: U32, +rc: U32, +bg: U32, +ch: U32, +nice: U32, +X0: Nat, +o: U32, +hs: {spk(X0, o, s) == True{} : Bool})
    -> {zpk(X0, o, Z.mfound(d, t, th, tp, s, i, n, ml, rc, bg, ch, nice, r)) == True{} : Bool}:
  match r:
    case C.ChR{+bl, +bd, tail, cand, more}:
      PKX(U32.is_lt(bl, ml) || (U32.is_eq(bl, 3) && U32.is_gt(bd, 8192)), d, t, th, tp, s, i, n, ml, rc, bg, ch, nice, bl, bd, X0, o, hs)

def SRX(ok: Bool, +d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +s: S.TS, +i: U32, +n: U32, +ml: U32, +rc: U32, +bg: U32, +ch: U32, +nice: U32, +X0: Nat, +o: U32, +hs: {spk(X0, o, s) == True{} : Bool})
    -> {zpk(X0, o, Z.msearch(d, t, th, tp, s, i, n, ml, rc, bg, ch, nice, ok)) == True{} : Bool}:
  match ok:
    case True{}:
      FDX(Z.wR(d, t, th, tp, i, n, nice, ch, (ml - 1 : U32)), d, t, T.mth(T.mix(d, t, th, tp, i)), T.mtp(T.mix(d, t, th, tp, i)), s, i, n, ml, rc, bg, ch, nice, X0, o, hs)
    case False{}:
      FDX(C.ChR{(ml - 1 : U32), 0, 0, 0, False{}}, d, t, th, tp, s, i, n, ml, rc, bg, ch, nice, X0, o, hs)

def RCX(due: Bool, +d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +s: S.TS, +i: U32, +n: U32, +ml: U32, +rc: U32, +bg: U32, +ch: U32, +nice: U32, +X0: Nat, +o: U32, +hs: {spk(X0, o, s) == True{} : Bool})
    -> {zpk(X0, o, Z.mrc(d, t, th, tp, s, i, n, ml, rc, bg, ch, nice, due)) == True{} : Bool}:
  match due:
    case False{}:
      SRX(U32.is_lt((i + 3 : U32), n), d, t, th, tp, s, i, n, ml, rc, bg, ch, nice, X0, o, hs)
    case True{}:
      SRX(U32.is_lt((i + 3 : U32), n), d, t, th, tp, s, i, n, Z.sml(s, ch), (rc + D.pick(U32.is_lt((n - rc : U32), (i - bg : U32)), (n - rc : U32), (i - bg : U32)) : U32), bg, ch, nice, X0, o, hs)

def FRX(fresh: Bool, +d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +s: S.TS, +i: U32, +n: U32, +ml: U32, +rc: U32, +bg: U32, +ch: U32, +nice: U32, +X0: Nat, +o: U32, +hs: {spk(X0, o, s) == True{} : Bool})
    -> {zpk(X0, o, Z.mfresh(d, t, th, tp, s, i, n, ml, rc, bg, ch, nice, fresh)) == True{} : Bool}:
  match fresh:
    case True{}:
      RCX(False{}, d, t, th, tp, s, i, n, S.mscan(d, t, i, n, ch, U32.is_ge((n - i : U32), 512)), (i + D.pick(U32.is_lt((n - i : U32), 10000), (n - i : U32), 10000) : U32), i, ch, nice, X0, o, hs)
    case False{}:
      RCX(U32.is_ge(i, rc), d, t, th, tp, s, i, n, ml, rc, bg, ch, nice, X0, o, hs)

def LZX(z: Z.MZ, +d: Nat, +t: Arr.D.BT, +n: U32, +ch: U32, +nice: U32, +X0: Nat, +o: U32, +hs: {spk(X0, o, zst(z)) == True{} : Bool})
    -> {zpk(X0, o, Z.lzst(d, t, n, ch, nice, z)) == True{} : Bool}:
  match z:
    case Z.MZ{tb, +s, +i, +ml, +rc, +bg, done, stop}:
      match tb:
        case T.MT{+th, +tp}:
          FRX(U32.is_eq(ml, 0), d, t, th, tp, s, i, n, ml, rc, bg, ch, nice, X0, o, hs)

# Exported: the lazy pass keeps the measure, and stops only at the end or due
def ZLX(fuel: Nat, +d: Nat, +t: Arr.D.BT, +n: U32, +ch: U32, +nice: U32, z: Z.MZ, +X0: Nat, +o: U32, +hz: {zpk(X0, o, z) == True{} : Bool})
    -> {zpk(X0, o, O.zloop(fuel, d, t, n, ch, nice, z)) == True{} : Bool}:
  match fuel:
    case 0n:
      hz
    case 1n+(+p):
      match z:
        case Z.MZ{+tb, +s, +i, +ml, +rc, +bg, +done, stop}:
          match stop:
            case True{}:
              hz
            case False{}:
              ZLX(p, d, t, n, ch, nice, Z.lzst(d, t, n, ch, nice, Z.MZ{tb, s, i, ml, rc, bg, done, False{}}), X0, o,
                LZX(Z.MZ{tb, s, i, ml, rc, bg, done, False{}}, d, t, n, ch, nice, X0, o, Arr.BP.and.l(spk(X0, o, s), Bool.or(Bool.not(False{}), Bool.or(done, Z.sdue(s))), hz)))

# The greedy step
# ---------------

# the count as a Nat, when the tokens fit in 2^Db
def MNTK(ks: List<&2, P.TkM>, +Db: Nat, +hDb: {Nat.is_lt(Db, 32n) == True{} : Bool}, +hk: {Nat.is_lt(kl(ks), Arr.AR.P2(Db)) == True{} : Bool})
    -> {U32.to_nat(S.mnt(ks)) == kl(ks) : Nat}:
  match ks:
    case Nil{}:
      {==}
    case Con{k, +r}:
      L.inc.ok(Db, hDb, S.mnt(r), kl(r), MNTK(r, Db, hDb, L.lt.pred(kl(r), Arr.AR.P2(Db), hk)), hk)

# x & (2^d - 1) is not 0 for 0 < x < 2^d
def MSKG(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +x: U32, +X: Nat, +hx: {U32.to_nat(x) == 1n+X : Nat}, +hX: {Nat.is_lt(1n+X, Arr.AR.P2(d)) == True{} : Bool})
    -> {U32.is_eq(U32.and(x, U32.sub(Arr.AR.A.pow(d), 1)), 0) == False{} : Bool}:
  +m = U32.sub(Arr.AR.A.pow(d), 1)
  +hi = Equal.trans(Bool, Nat.is_lt(U32.to_nat(x), Arr.AR.P2(d)), Nat.is_lt(1n+X, Arr.AR.P2(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(d)), U32.to_nat(x), 1n+X, hx), hX)
  +hj = Arr.AR.u32.mask(x, m, d, Arr.AR.msub(d, Arr.AR.A.pow(d), Arr.AR.pow.val(d, hd)), hi)
  Equal.trans(Bool, U32.is_eq(U32.and(x, m), 0), Nat.is_eq(U32.to_nat(U32.and(x, m)), U32.to_nat(0)), False{}, Equal.sym(Bool, Nat.is_eq(U32.to_nat(U32.and(x, m)), U32.to_nat(0)), U32.is_eq(U32.and(x, m), 0), L.u.eq(U32.and(x, m), 0)),
    Equal.trans(Bool, Nat.is_eq(U32.to_nat(U32.and(x, m)), U32.to_nat(0)), Nat.is_eq(1n+X, U32.to_nat(0)), False{},
      Equal.cong(Nat, Bool, z => Nat.is_eq(z, U32.to_nat(0)), U32.to_nat(U32.and(x, m)), 1n+X, Equal.trans(Nat, U32.to_nat(U32.and(x, m)), U32.to_nat(x), 1n+X, hj, hx)), {==}))

# fewer than 511 tokens: the 16384th-token flag is not set after one more
def MSK(+ks: List<&2, P.TkM>, +h: {Nat.is_lt(511n, 1n+kl(ks)) == False{} : Bool}) -> {U32.is_eq(((S.mnt(ks) + 1) .&. 16383 : U32), 0) == False{} : Bool}:
  +K = kl(ks)
  +h1 = R.nlt.le(511n, 1n+K, h)
  +h9 : {Nat.is_lt(1n+K, Arr.AR.P2(9n)) == True{} : Bool} = h1
  +em = MNTK(ks, 9n, {==}, L.lt.pred(K, Arr.AR.P2(9n), h9))
  +ex = L.inc.ok(9n, {==}, S.mnt(ks), K, em, h9)
  +h14 = L.lt.trans(1n+K, Arr.AR.P2(9n), Arr.AR.P2(14n), h9, Arr.AR.p2.lt(9n, 14n, {==}))
  +x = (S.mnt(ks) + 1 : U32)
  Equal.trans(Bool, U32.is_eq(U32.and(x, 16383), 0), U32.is_eq(U32.and(x, U32.sub(Arr.AR.A.pow(14n), 1)), 0), False{},
    Equal.cong(U32, Bool, w => U32.is_eq(U32.and(x, w), 0), 16383, U32.sub(Arr.AR.A.pow(14n), 1), {==}),
    MSKG(14n, {==}, x, K, ex, h14))

def MSKC(c: Bool, +ks: List<&2, P.TkM>, +ec: {Nat.is_lt(511n, 1n+kl(ks)) == c : Bool}) -> {Bool.or(c, Bool.not(U32.is_eq(((S.mnt(ks) + 1) .&. 16383 : U32), 0))) == True{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      Equal.trans(Bool, Bool.not(U32.is_eq(((S.mnt(ks) + 1) .&. 16383 : U32), 0)), Bool.not(False{}), True{}, Equal.cong(Bool, Bool, x => Bool.not(x), U32.is_eq(((S.mnt(ks) + 1) .&. 16383 : U32), 0), False{}, MSK(ks, ec)), {==})

def GSH(c1: Bool, c2: Bool, +E: Bool, +hE: {Bool.or(c2, Bool.not(E)) == True{} : Bool}) -> {Bool.or(Bool.not(Bool.or(c1, E)), Bool.or(c1, c2)) == True{} : Bool}:
  match c1 c2:
    case True{} c3:
      {==}
    case False{} True{}:
      C.or.r(Bool.not(E), True{}, {==})
    case False{} False{}:
      Equal.trans(Bool, Bool.or(Bool.not(E), False{}), Bool.or(Bool.not(False{}), False{}), True{}, Equal.cong(Bool, Bool, x => Bool.or(Bool.not(x), False{}), E, False{}, Eb.notT(E, hE)), {==})

def GOX(+k: P.TkM, +ks: List<&2, P.TkM>, +ob: Arr.D.BT, +mk: U32, +n: U32, +tb: T.MT, +j: U32, +X0: Nat, +o: U32, +hs: {spk(X0, o, S.TS{ks, ob, mk}) == True{} : Bool}, +hmk: {mk == 16383 : U32})
    -> {gpk(X0, o, F.gof(n, tb, S.TS{Con{k, ks}, ob, mk}, j)) == True{} : Bool}:
  +G = U32.is_ge(j, n)
  +c2 = Nat.is_lt(511n, 1n+kl(ks))
  Arr.BP.and.mk(spk(X0, o, S.TS{Con{k, ks}, ob, mk}), Bool.or(Bool.not(Bool.or(G, U32.is_eq(((S.mnt(ks) + 1) .&. mk : U32), 0))), Bool.or(G, c2)), SC1(k, ks, ob, mk, X0, o, hs),
    Equal.trans(Bool, Bool.or(Bool.not(Bool.or(G, U32.is_eq(((S.mnt(ks) + 1) .&. mk : U32), 0))), Bool.or(G, c2)), Bool.or(Bool.not(Bool.or(G, U32.is_eq(((S.mnt(ks) + 1) .&. 16383 : U32), 0))), Bool.or(G, c2)), True{},
      Equal.cong(U32, Bool, w => Bool.or(Bool.not(Bool.or(G, U32.is_eq(((S.mnt(ks) + 1) .&. w : U32), 0))), Bool.or(G, c2)), mk, 16383, hmk),
      GSH(G, c2, U32.is_eq(((S.mnt(ks) + 1) .&. 16383 : U32), 0), MSKC(c2, ks, {==}))))

def smk(s: S.TS) -> U32:
  match s:
    case S.TS{ks, ob, mk}:
      mk

def GUX(s: S.TS, r: P.FT, +n: U32, +X0: Nat, +o: U32, +hs: {spk(X0, o, s) == True{} : Bool}, +hmk: {smk(s) == 16383 : U32})
    -> {gpk(X0, o, F.gout(n, s, r)) == True{} : Bool}:
  match s:
    case S.TS{+ks, +ob, +mk}:
      match r:
        case P.FT{k, +tb, +j}:
          match k:
            case P.TML{+b}:
              GOX(P.TML{b}, ks, ob, mk, n, tb, j, X0, o, hs, hmk)
            case P.TMC{+l, +dd}:
              GOX(P.TMC{l, dd}, ks, ob, mk, n, tb, j, X0, o, hs, hmk)

def GSX(z: Z.MZ, +d: Nat, +t: Arr.D.BT, +n: U32, +lazy: U32, +nice: U32, +chn: U32, +X0: Nat, +o: U32, +hz: {spk(X0, o, zst(z)) == True{} : Bool}, +hmk: {F.zmk(z) == 16383 : U32})
    -> {gpk(X0, o, F.gst(d, t, n, lazy, nice, chn, z)) == True{} : Bool}:
  match z:
    case Z.MZ{tb, s, +i, ml, rc, bg, done, stop}:
      match tb:
        case T.MT{+th, +tp}:
          match s:
            case S.TS{+ks, +ob, +mk}:
              GUX(S.TS{ks, ob, mk}, P.fstep(d, t, th, tp, i, n, lazy, nice, chn), n, X0, o, hz, hmk)

# Exported: the greedy pass keeps the measure, and stops only at the end or
# with at least 512 tokens
def GLX(fuel: Nat, +d: Nat, +t: Arr.D.BT, +n: U32, +lazy: U32, +nice: U32, +chn: U32, z: Z.MZ, +X0: Nat, +o: U32, +hz: {gpk(X0, o, z) == True{} : Bool}, +hmk: {F.zmk(z) == 16383 : U32})
    -> {gpk(X0, o, O.gloop(fuel, d, t, n, lazy, nice, chn, z)) == True{} : Bool}:
  match fuel:
    case 0n:
      hz
    case 1n+(+p):
      match z:
        case Z.MZ{tb, s, +i, +ml, +rc, +bg, +done, stop}:
          match tb:
            case T.MT{+th, +tp}:
              match s:
                case S.TS{+ks, +ob, +mk2}:
                  match stop:
                    case True{}:
                      hz
                    case False{}:
                      GLX(p, d, t, n, lazy, nice, chn, F.gst(d, t, n, lazy, nice, chn, Z.MZ{T.MT{th, tp}, S.TS{ks, ob, mk2}, i, ml, rc, bg, done, False{}}), X0, o,
                        GSX(Z.MZ{T.MT{th, tp}, S.TS{ks, ob, mk2}, i, ml, rc, bg, done, False{}}, d, t, n, lazy, nice, chn, X0, o, Arr.BP.and.l(spk(X0, o, S.TS{ks, ob, mk2}), gsd(Z.MZ{T.MT{th, tp}, S.TS{ks, ob, mk2}, i, ml, rc, bg, done, False{}}), hz), hmk),
                        Equal.trans(U32, F.zmk(F.gout(n, S.TS{ks, ob, mk2}, P.fstep(d, t, th, tp, i, n, lazy, nice, chn))), mk2, 16383, O.GMK(P.fstep(d, t, th, tp, i, n, lazy, nice, chn), n, ks, ob, mk2), hmk))

# Either speed
# ------------

def PX(slow: Bool, +Lp: Nat, +d: Nat, +t: Arr.D.BT, +n: U32, +lazy: U32, +nice: U32, +ch: U32, +z: Z.MZ, +X0: Nat, +o: U32, +hz: {xpk(slow, X0, o, z) == True{} : Bool}, +hm: {El.mkv(slow, z) == El.mkx(slow) : U32})
    -> {xpk(slow, X0, o, El.mpass(slow, Lp, d, t, n, lazy, nice, ch, z)) == True{} : Bool}:
  match slow:
    case True{}:
      ZLX(Lp, d, t, n, ch, nice, z, X0, o, hz)
    case False{}:
      GLX(Lp, d, t, n, lazy, nice, ch, z, X0, o, hz, hm)

# a round's start gives the measure with X0 = its count, o = its ob[10]
def XS(slow: Bool, z: Z.MZ, +hsc: {zsc(z) == True{} : Bool}) -> {xpk(slow, zkl(z), zo10(z), z) == True{} : Bool}:
  match slow:
    case True{}:
      match z:
        case Z.MZ{tb, s, i, ml, rc, bg, +done, +stop}:
          match s:
            case S.TS{+ks, +ob, +mk}:
              +A = Arr.AR.A.at(4n, ob, U32.to_nat(10))
              Arr.BP.and.mk(Bool.and(Nat.is_lt(kl(ks), 1n+kl(ks)), U32.is_eq(A, A)), Bool.or(Bool.not(stop), Bool.or(done, Z.sdue(S.TS{ks, ob, mk}))),
                Arr.BP.and.mk(Nat.is_lt(kl(ks), 1n+kl(ks)), U32.is_eq(A, A), Nt.lt.self2(kl(ks)), G.ueq.refl(A)),
                ORW(Bool.not(stop), done, Z.sdue(S.TS{ks, ob, mk}), Arr.BP.and.l(Bool.or(Bool.not(stop), done), U32.is_eq(A, S.mnt(ks)), hsc)))
    case False{}:
      match z:
        case Z.MZ{tb, s, i, ml, rc, bg, +done, +stop}:
          match s:
            case S.TS{+ks, +ob, +mk}:
              +A = Arr.AR.A.at(4n, ob, U32.to_nat(10))
              Arr.BP.and.mk(Bool.and(Nat.is_lt(kl(ks), 1n+kl(ks)), U32.is_eq(A, A)), Bool.or(Bool.not(stop), Bool.or(done, Nat.is_lt(511n, kl(ks)))),
                Arr.BP.and.mk(Nat.is_lt(kl(ks), 1n+kl(ks)), U32.is_eq(A, A), Nt.lt.self2(kl(ks)), G.ueq.refl(A)),
                ORW(Bool.not(stop), done, Nat.is_lt(511n, kl(ks)), Arr.BP.and.l(Bool.or(Bool.not(stop), done), U32.is_eq(A, S.mnt(ks)), hsc)))
