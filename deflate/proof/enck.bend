# L7, encoder chunks, part 1: the split check (ts_split, bq_due, kc_loop,
# sx_loop) on the token store's mirror. The check reads the block's
# literal/length counts and the totals of the last check; it keeps the
# tokens and returns a perfect ob' and some Bool. See PROOF-PLAN.md
# (Encoder chunks).
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ./lzp.bend as P
import ./lzs.bend as S
import ../deflate.bend as D

# Class totals (kc_loop)
# ----------------------

# kc_loop's reads in bounds: the count at b, the class of b
def kcb(n: Nat, +b: U32) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+p:
      Bool.and(Nat.is_lt(U32.to_nat(b), Arr.AR.P2(9n)), Bool.and(Nat.is_lt(U32.to_nat(D.kc_cls(b)), Arr.AR.P2(4n)), kcb(p, (b + 1 : U32))))

def kcb286() -> {kcb(286n, 0) == True{} : Bool}:
  {==}

def mkc(n: Nat, +F: Arr.D.BT, +T: Arr.D.BT, +b: U32) -> Arr.D.BT:
  match n:
    case 0n:
      T
    case 1n+p:
      +c = D.kc_cls(b)
      mkc(p, F, Arr.AR.A.put(4n, T, U32.to_nat(c), (Arr.AR.A.at(4n, T, U32.to_nat(c)) + Arr.AR.A.at(9n, F, U32.to_nat(b)) : U32)), (b + 1 : U32))

def KCP(n: Nat, +F: Arr.D.BT, +T: Arr.D.BT, +hT: {Arr.AR.perf(4n, T) == True{} : Bool}, +b: U32) -> {Arr.AR.perf(4n, mkc(n, F, T, b)) == True{} : Bool}:
  match n:
    case 0n:
      hT
    case 1n+(+p):
      +c = D.kc_cls(b)
      +v = (Arr.AR.A.at(4n, T, U32.to_nat(c)) + Arr.AR.A.at(9n, F, U32.to_nat(b)) : U32)
      KCP(p, F, Arr.AR.A.put(4n, T, U32.to_nat(c), v), Arr.AR.perf.put(4n, T, U32.to_nat(c), v, hT), (b + 1 : U32))

def KC(n: Nat, +F: Arr.D.BT, +hF: {Arr.AR.perf(9n, F) == True{} : Bool}, +T: Arr.D.BT, +hT: {Arr.AR.perf(4n, T) == True{} : Bool}, +b: U32, +hb: {kcb(n, b) == True{} : Bool})
    -> {D.kc_loop(n, D.Kc{Arr.AR.toArr(F), Arr.AR.toArr(T)}, b) == D.Kc{Arr.AR.toArr(F), Arr.AR.toArr(mkc(n, F, T, b))} : D.Kc}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +c = D.kc_cls(b)
      +fv = Arr.AR.A.at(9n, F, U32.to_nat(b))
      +tv = Arr.AR.A.at(4n, T, U32.to_nat(c))
      +T1 = Arr.AR.A.put(4n, T, U32.to_nat(c), (tv + fv : U32))
      +b1 = (b + 1 : U32)
      +hb0 = Arr.BP.and.l(Nat.is_lt(U32.to_nat(b), Arr.AR.P2(9n)), Bool.and(Nat.is_lt(U32.to_nat(c), Arr.AR.P2(4n)), kcb(p, b1)), hb)
      +hb1 = Arr.BP.and.r(Nat.is_lt(U32.to_nat(b), Arr.AR.P2(9n)), Bool.and(Nat.is_lt(U32.to_nat(c), Arr.AR.P2(4n)), kcb(p, b1)), hb)
      +hc = Arr.BP.and.l(Nat.is_lt(U32.to_nat(c), Arr.AR.P2(4n)), kcb(p, b1), hb1)
      +hr = Arr.BP.and.r(Nat.is_lt(U32.to_nat(c), Arr.AR.P2(4n)), kcb(p, b1), hb1)
      Equal.trans(D.Kc, D.kc_loop(p, D.kc_at(Array.get(U32, Arr.AR.toArr(F), b), Arr.AR.toArr(T), c), b1), D.kc_loop(p, D.kc_at((Arr.AR.toArr(F), fv), Arr.AR.toArr(T), c), b1), D.Kc{Arr.AR.toArr(F), Arr.AR.toArr(mkc(1n+p, F, T, b))},
        Equal.cong(Array<U32> & U32, D.Kc, r => D.kc_loop(p, D.kc_at(r, Arr.AR.toArr(T), c), b1), Array.get(U32, Arr.AR.toArr(F), b), (Arr.AR.toArr(F), fv), Arr.AR.get.ok(9n, Arr.AR.toArr(F), F, {==}, hF, {==}, b, hb0)),
        Equal.trans(D.Kc, D.kc_loop(p, D.kc_add(Array.get(U32, Arr.AR.toArr(T), c), Arr.AR.toArr(F), c, fv), b1), D.kc_loop(p, D.kc_add((Arr.AR.toArr(T), tv), Arr.AR.toArr(F), c, fv), b1), D.Kc{Arr.AR.toArr(F), Arr.AR.toArr(mkc(1n+p, F, T, b))},
          Equal.cong(Array<U32> & U32, D.Kc, r => D.kc_loop(p, D.kc_add(r, Arr.AR.toArr(F), c, fv), b1), Array.get(U32, Arr.AR.toArr(T), c), (Arr.AR.toArr(T), tv), Arr.AR.get.ok(4n, Arr.AR.toArr(T), T, {==}, hT, {==}, c, hc)),
          Equal.trans(D.Kc, D.kc_loop(p, D.Kc{Arr.AR.toArr(F), Array.set(U32, Arr.AR.toArr(T), c, (tv + fv : U32))}, b1), D.kc_loop(p, D.Kc{Arr.AR.toArr(F), Arr.AR.toArr(T1)}, b1), D.Kc{Arr.AR.toArr(F), Arr.AR.toArr(mkc(1n+p, F, T, b))},
            Equal.cong(Array<U32>, D.Kc, x => D.kc_loop(p, D.Kc{Arr.AR.toArr(F), x}, b1), Array.set(U32, Arr.AR.toArr(T), c, (tv + fv : U32)), Arr.AR.toArr(T1), Arr.AR.set.ok(4n, Arr.AR.toArr(T), T, {==}, hT, {==}, c, (tv + fv : U32), hc)),
            KC(p, F, hF, T1, Arr.AR.perf.put(4n, T, U32.to_nat(c), (tv + fv : U32), hT), b1, hr))))

# The shift (sx_loop)
# -------------------

def msx(n: Nat, +O: Arr.D.BT, +T: Arr.D.BT, +k: U32, +no: U32, +nn: U32, +acc: U32) -> U32:
  match n:
    case 0n:
      acc
    case 1n+p:
      +o = Arr.AR.A.at(4n, O, U32.to_nat(k))
      +v = Arr.AR.A.at(4n, T, U32.to_nat(k))
      +e = (o * nn : U32)
      +a = ((v - o) * no : U32)
      msx(p, O, T, (k + 1 : U32), no, nn, (acc + D.pick(U32.is_gt(e, a), (e - a : U32), (a - e : U32)) : U32))

def SX(n: Nat, +O: Arr.D.BT, +hO: {Arr.AR.perf(4n, O) == True{} : Bool}, +T: Arr.D.BT, +hT: {Arr.AR.perf(4n, T) == True{} : Bool}, +k: U32, +no: U32, +nn: U32, +acc: U32, +hb: {S.sb(n, 4n, k) == True{} : Bool})
    -> {D.sx_loop(n, D.Sx{Arr.AR.toArr(O), Arr.AR.toArr(T), acc}, k, no, nn) == D.Sx{Arr.AR.toArr(O), Arr.AR.toArr(T), msx(n, O, T, k, no, nn, acc)} : D.Sx}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +o = Arr.AR.A.at(4n, O, U32.to_nat(k))
      +v = Arr.AR.A.at(4n, T, U32.to_nat(k))
      +e = (o * nn : U32)
      +a = ((v - o) * no : U32)
      +acc2 = (acc + D.pick(U32.is_gt(e, a), (e - a : U32), (a - e : U32)) : U32)
      +k1 = (k + 1 : U32)
      +hk = Arr.BP.and.l(Nat.is_lt(U32.to_nat(k), Arr.AR.P2(4n)), S.sb(p, 4n, k1), hb)
      +hr = Arr.BP.and.r(Nat.is_lt(U32.to_nat(k), Arr.AR.P2(4n)), S.sb(p, 4n, k1), hb)
      Equal.trans(D.Sx, D.sx_loop(p, D.sx_at(Array.get(U32, Arr.AR.toArr(O), k), Arr.AR.toArr(T), k, no, nn, acc), k1, no, nn), D.sx_loop(p, D.sx_at((Arr.AR.toArr(O), o), Arr.AR.toArr(T), k, no, nn, acc), k1, no, nn), D.Sx{Arr.AR.toArr(O), Arr.AR.toArr(T), msx(1n+p, O, T, k, no, nn, acc)},
        Equal.cong(Array<U32> & U32, D.Sx, r => D.sx_loop(p, D.sx_at(r, Arr.AR.toArr(T), k, no, nn, acc), k1, no, nn), Array.get(U32, Arr.AR.toArr(O), k), (Arr.AR.toArr(O), o), Arr.AR.get.ok(4n, Arr.AR.toArr(O), O, {==}, hO, {==}, k, hk)),
        Equal.trans(D.Sx, D.sx_loop(p, D.sx_new(Array.get(U32, Arr.AR.toArr(T), k), Arr.AR.toArr(O), o, no, nn, acc), k1, no, nn), D.sx_loop(p, D.sx_new((Arr.AR.toArr(T), v), Arr.AR.toArr(O), o, no, nn, acc), k1, no, nn), D.Sx{Arr.AR.toArr(O), Arr.AR.toArr(T), msx(1n+p, O, T, k, no, nn, acc)},
          Equal.cong(Array<U32> & U32, D.Sx, r => D.sx_loop(p, D.sx_new(r, Arr.AR.toArr(O), o, no, nn, acc), k1, no, nn), Array.get(U32, Arr.AR.toArr(T), k), (Arr.AR.toArr(T), v), Arr.AR.get.ok(4n, Arr.AR.toArr(T), T, {==}, hT, {==}, k, hk)),
          SX(p, O, hO, T, hT, k1, no, nn, acc2, hr)))

# The decision (bq_*)
# -------------------

# the totals after the check, and whether the block ends
type SP is Data:
  SP{ob: Arr.D.BT, stop: Bool}

def spob(r: SP) -> Arr.D.BT:
  match r:
    case SP{ob, stop}:
      ob

def spst(r: SP) -> Bool:
  match r:
    case SP{ob, stop}:
      stop

def bqr(+F: Arr.D.BT, r: SP) -> D.Bq:
  match r:
    case SP{ob, stop}:
      D.Bq{Arr.AR.toArr(F), Arr.AR.toArr(ob), stop}

def bdec(end: Bool, +O: Arr.D.BT, +T: Arr.D.BT, +nt: U32) -> SP:
  match end:
    case True{}:
      SP{O, True{}}
    case False{}:
      SP{Arr.AR.A.put(4n, T, U32.to_nat(10), nt), False{}}

def bgo(go: Bool, +O: Arr.D.BT, +T: Arr.D.BT, +no: U32, +nn: U32, +cov: U32, +nt: U32) -> SP:
  match go:
    case True{}:
      bdec(U32.is_ge((msx(10n, O, T, 0, no, nn, 0) + (cov / 4096) * no : U32), ((nn * 200 / 512) * no : U32)), O, T, nt)
    case False{}:
      SP{Arr.AR.A.put(4n, T, U32.to_nat(10), nt), False{}}

def bgc(+cov: U32, +left: U32, +no: U32) -> Bool:
  U32.is_ge(cov, 10000) && U32.is_ge(left, 10000) && U32.is_gt(no, 0)

# bq_due on counts F and totals O
def mdue(+F: Arr.D.BT, +O: Arr.D.BT, +nt: U32, +cov: U32, +left: U32) -> SP:
  +sn = Arr.AR.A.at(4n, O, U32.to_nat(10))
  bgo(bgc(cov, left, sn), O, mkc(286n, F, Pk.Zt(4n), 0), sn, (nt - sn : U32), cov, nt)

def BDEC(end: Bool, +F: Arr.D.BT, +O: Arr.D.BT, +T: Arr.D.BT, +hT: {Arr.AR.perf(4n, T) == True{} : Bool}, +nt: U32)
    -> {D.bq_dec(Arr.AR.toArr(F), Arr.AR.toArr(O), Arr.AR.toArr(T), nt, end) == bqr(F, bdec(end, O, T, nt)) : D.Bq}:
  match end:
    case True{}:
      {==}
    case False{}:
      Equal.cong(Array<U32>, D.Bq, x => D.Bq{Arr.AR.toArr(F), x, False{}}, Array.set(U32, Arr.AR.toArr(T), 10, nt), Arr.AR.toArr(Arr.AR.A.put(4n, T, U32.to_nat(10), nt)), Arr.AR.set.ok(4n, Arr.AR.toArr(T), T, {==}, hT, {==}, 10, nt, {==}))

def BGO(go: Bool, +F: Arr.D.BT, +O: Arr.D.BT, +hO: {Arr.AR.perf(4n, O) == True{} : Bool}, +T: Arr.D.BT, +hT: {Arr.AR.perf(4n, T) == True{} : Bool}, +no: U32, +nn: U32, +cov: U32, +nt: U32)
    -> {D.bq_go(Arr.AR.toArr(F), Arr.AR.toArr(O), Arr.AR.toArr(T), no, nn, cov, nt, go) == bqr(F, bgo(go, O, T, no, nn, cov, nt)) : D.Bq}:
  match go:
    case True{}:
      +X = msx(10n, O, T, 0, no, nn, 0)
      +end = U32.is_ge((X + (cov / 4096) * no : U32), ((nn * 200 / 512) * no : U32))
      Equal.trans(D.Bq, D.bq_sx(D.sx_loop(10n, D.Sx{Arr.AR.toArr(O), Arr.AR.toArr(T), 0}, 0, no, nn), Arr.AR.toArr(F), no, nn, cov, nt), D.bq_sx(D.Sx{Arr.AR.toArr(O), Arr.AR.toArr(T), X}, Arr.AR.toArr(F), no, nn, cov, nt), bqr(F, bdec(end, O, T, nt)),
        Equal.cong(D.Sx, D.Bq, s => D.bq_sx(s, Arr.AR.toArr(F), no, nn, cov, nt), D.sx_loop(10n, D.Sx{Arr.AR.toArr(O), Arr.AR.toArr(T), 0}, 0, no, nn), D.Sx{Arr.AR.toArr(O), Arr.AR.toArr(T), X}, SX(10n, O, hO, T, hT, 0, no, nn, 0, {==})),
        BDEC(end, F, O, T, hT, nt))
    case False{}:
      BDEC(False{}, F, O, T, hT, nt)

# the steps of bq_due, over variables (rigid)
def BQD(-fl: Array<U32>, -ob: Array<U32>, +nt: U32, +cov: U32, +left: U32) -> {D.bq_due(fl, ob, nt, cov, left) == D.bq_sn(Array.get(U32, ob, 10), fl, nt, cov, left) : D.Bq}:
  {==}

def BQS(-fl: Array<U32>, -ob: Array<U32>, +s: U32, +nt: U32, +cov: U32, +left: U32) -> {D.bq_sn((ob, s), fl, nt, cov, left) == D.bq_kc(D.kc_loop(286n, D.Kc{fl, Array.new(U32, 4n, 0)}, 0), ob, s, (nt - s : U32), cov, left, nt) : D.Bq}:
  {==}

def BQK(-fl: Array<U32>, -t: Array<U32>, -ob: Array<U32>, +no: U32, +nn: U32, +cov: U32, +left: U32, +nt: U32) -> {D.bq_kc(D.Kc{fl, t}, ob, no, nn, cov, left, nt) == D.bq_go(fl, ob, t, no, nn, cov, nt, bgc(cov, left, no)) : D.Bq}:
  {==}

def MDU(+F: Arr.D.BT, +O: Arr.D.BT, +nt: U32, +cov: U32, +left: U32) -> {mdue(F, O, nt, cov, left) == bgo(bgc(cov, left, Arr.AR.A.at(4n, O, U32.to_nat(10))), O, mkc(286n, F, Pk.Zt(4n), 0), Arr.AR.A.at(4n, O, U32.to_nat(10)), (nt - Arr.AR.A.at(4n, O, U32.to_nat(10)) : U32), cov, nt) : SP}:
  {==}

def DUEQ(+F: Arr.D.BT, +hF: {Arr.AR.perf(9n, F) == True{} : Bool}, +O: Arr.D.BT, +hO: {Arr.AR.perf(4n, O) == True{} : Bool}, +nt: U32, +cov: U32, +left: U32)
    -> {D.bq_due(Arr.AR.toArr(F), Arr.AR.toArr(O), nt, cov, left) == bqr(F, mdue(F, O, nt, cov, left)) : D.Bq}:
  +sn = Arr.AR.A.at(4n, O, U32.to_nat(10))
  +MK = mkc(286n, F, Pk.Zt(4n), 0)
  Equal.trans(D.Bq, D.bq_due(Arr.AR.toArr(F), Arr.AR.toArr(O), nt, cov, left), D.bq_sn(Array.get(U32, Arr.AR.toArr(O), 10), Arr.AR.toArr(F), nt, cov, left), bqr(F, mdue(F, O, nt, cov, left)),
    BQD(Arr.AR.toArr(F), Arr.AR.toArr(O), nt, cov, left),
    Equal.trans(D.Bq, D.bq_sn(Array.get(U32, Arr.AR.toArr(O), 10), Arr.AR.toArr(F), nt, cov, left), D.bq_sn((Arr.AR.toArr(O), sn), Arr.AR.toArr(F), nt, cov, left), bqr(F, mdue(F, O, nt, cov, left)),
    Equal.cong(Array<U32> & U32, D.Bq, r => D.bq_sn(r, Arr.AR.toArr(F), nt, cov, left), Array.get(U32, Arr.AR.toArr(O), 10), (Arr.AR.toArr(O), sn), Arr.AR.get.ok(4n, Arr.AR.toArr(O), O, {==}, hO, {==}, 10, {==})),
    Equal.trans(D.Bq, D.bq_sn((Arr.AR.toArr(O), sn), Arr.AR.toArr(F), nt, cov, left), D.bq_kc(D.kc_loop(286n, D.Kc{Arr.AR.toArr(F), Array.new(U32, 4n, 0)}, 0), Arr.AR.toArr(O), sn, (nt - sn : U32), cov, left, nt), bqr(F, mdue(F, O, nt, cov, left)),
    BQS(Arr.AR.toArr(F), Arr.AR.toArr(O), sn, nt, cov, left),
    Equal.trans(D.Bq, D.bq_kc(D.kc_loop(286n, D.Kc{Arr.AR.toArr(F), Array.new(U32, 4n, 0)}, 0), Arr.AR.toArr(O), sn, (nt - sn : U32), cov, left, nt), D.bq_kc(D.kc_loop(286n, D.Kc{Arr.AR.toArr(F), Arr.AR.toArr(Pk.Zt(4n))}, 0), Arr.AR.toArr(O), sn, (nt - sn : U32), cov, left, nt), bqr(F, mdue(F, O, nt, cov, left)),
    Equal.cong(Array<U32>, D.Bq, x => D.bq_kc(D.kc_loop(286n, D.Kc{Arr.AR.toArr(F), x}, 0), Arr.AR.toArr(O), sn, (nt - sn : U32), cov, left, nt), Array.new(U32, 4n, 0), Arr.AR.toArr(Pk.Zt(4n)), Pk.Zt.new(4n)),
    Equal.trans(D.Bq, D.bq_kc(D.kc_loop(286n, D.Kc{Arr.AR.toArr(F), Arr.AR.toArr(Pk.Zt(4n))}, 0), Arr.AR.toArr(O), sn, (nt - sn : U32), cov, left, nt), D.bq_kc(D.Kc{Arr.AR.toArr(F), Arr.AR.toArr(MK)}, Arr.AR.toArr(O), sn, (nt - sn : U32), cov, left, nt), bqr(F, mdue(F, O, nt, cov, left)),
    Equal.cong(D.Kc, D.Bq, k => D.bq_kc(k, Arr.AR.toArr(O), sn, (nt - sn : U32), cov, left, nt), D.kc_loop(286n, D.Kc{Arr.AR.toArr(F), Arr.AR.toArr(Pk.Zt(4n))}, 0), D.Kc{Arr.AR.toArr(F), Arr.AR.toArr(MK)}, KC(286n, F, hF, Pk.Zt(4n), Pk.Zt.perf(4n), 0, kcb286())),
    Equal.trans(D.Bq, D.bq_kc(D.Kc{Arr.AR.toArr(F), Arr.AR.toArr(MK)}, Arr.AR.toArr(O), sn, (nt - sn : U32), cov, left, nt), D.bq_go(Arr.AR.toArr(F), Arr.AR.toArr(O), Arr.AR.toArr(MK), sn, (nt - sn : U32), cov, nt, bgc(cov, left, sn)), bqr(F, mdue(F, O, nt, cov, left)),
    BQK(Arr.AR.toArr(F), Arr.AR.toArr(MK), Arr.AR.toArr(O), sn, (nt - sn : U32), cov, left, nt),
    Equal.trans(D.Bq, D.bq_go(Arr.AR.toArr(F), Arr.AR.toArr(O), Arr.AR.toArr(MK), sn, (nt - sn : U32), cov, nt, bgc(cov, left, sn)), bqr(F, bgo(bgc(cov, left, sn), O, MK, sn, (nt - sn : U32), cov, nt)), bqr(F, mdue(F, O, nt, cov, left)),
    BGO(bgc(cov, left, sn), F, O, hO, MK, KCP(286n, F, Pk.Zt(4n), Pk.Zt.perf(4n), 0), sn, (nt - sn : U32), cov, nt),
    Equal.cong(SP, D.Bq, r => bqr(F, r), bgo(bgc(cov, left, sn), O, MK, sn, (nt - sn : U32), cov, nt), mdue(F, O, nt, cov, left), Equal.sym(SP, mdue(F, O, nt, cov, left), bgo(bgc(cov, left, sn), O, MK, sn, (nt - sn : U32), cov, nt), MDU(F, O, nt, cov, left))))))))))

# ob' stays perfect
def BDP(end: Bool, +O: Arr.D.BT, +hO: {Arr.AR.perf(4n, O) == True{} : Bool}, +T: Arr.D.BT, +hT: {Arr.AR.perf(4n, T) == True{} : Bool}, +nt: U32) -> {Arr.AR.perf(4n, spob(bdec(end, O, T, nt))) == True{} : Bool}:
  match end:
    case True{}:
      hO
    case False{}:
      Arr.AR.perf.put(4n, T, U32.to_nat(10), nt, hT)

def BGP(go: Bool, +O: Arr.D.BT, +hO: {Arr.AR.perf(4n, O) == True{} : Bool}, +T: Arr.D.BT, +hT: {Arr.AR.perf(4n, T) == True{} : Bool}, +no: U32, +nn: U32, +cov: U32, +nt: U32) -> {Arr.AR.perf(4n, spob(bgo(go, O, T, no, nn, cov, nt))) == True{} : Bool}:
  match go:
    case True{}:
      BDP(U32.is_ge((msx(10n, O, T, 0, no, nn, 0) + (cov / 4096) * no : U32), ((nn * 200 / 512) * no : U32)), O, hO, T, hT, nt)
    case False{}:
      Arr.AR.perf.put(4n, T, U32.to_nat(10), nt, hT)

def DUEP(+F: Arr.D.BT, +O: Arr.D.BT, +hO: {Arr.AR.perf(4n, O) == True{} : Bool}, +nt: U32, +cov: U32, +left: U32) -> {Arr.AR.perf(4n, spob(mdue(F, O, nt, cov, left))) == True{} : Bool}:
  +sn = Arr.AR.A.at(4n, O, U32.to_nat(10))
  BGP(bgc(cov, left, sn), O, hO, mkc(286n, F, Pk.Zt(4n), 0), KCP(286n, F, Pk.Zt(4n), Pk.Zt.perf(4n), 0), sn, (nt - sn : U32), cov, nt)

# The split (ts_split)
# --------------------

def mcap(cap: Bool, +ks: List<&2, P.TkM>, +ob: Arr.D.BT, +left: U32) -> SP:
  match cap:
    case True{}:
      SP{ob, True{}}
    case False{}:
      mdue(S.flt(ks), ob, S.mnt(ks), S.mcov(ks), left)

def mgo(split: Bool, +ks: List<&2, P.TkM>, +ob: Arr.D.BT, +left: U32) -> SP:
  match split:
    case True{}:
      mcap(U32.is_ge(S.mnt(ks), 32760), ks, ob, left)
    case False{}:
      SP{ob, True{}}

# ts_split on the store holding ks: the totals ob' and the flag
def msplit(+ks: List<&2, P.TkM>, +ob: Arr.D.BT, +mk: U32, +left: U32) -> SP:
  mgo(U32.is_eq(mk, 4294967295), ks, ob, left)

def spr(+Dk: Nat, +ks: List<&2, P.TkM>, +mk: U32, r: SP) -> D.Ts & Bool:
  match r:
    case SP{ob, stop}:
      (S.tsr(Dk, S.TS{ks, ob, mk}), stop)

def FIN(+Dk: Nat, +ks: List<&2, P.TkM>, +mk: U32, r: SP)
    -> {D.ts_fin(bqr(S.flt(ks), r), Arr.AR.toArr(S.tkt(Dk, ks)), S.mnt(ks), Arr.AR.toArr(S.fdt(ks)), S.mcov(ks), mk) == spr(Dk, ks, mk, r) : D.Ts & Bool}:
  match r:
    case SP{ob, stop}:
      {==}

def CAP(cap: Bool, +Dk: Nat, +ks: List<&2, P.TkM>, +ob: Arr.D.BT, +hob: {Arr.AR.perf(4n, ob) == True{} : Bool}, +mk: U32, +left: U32)
    -> {D.ts_cap(Arr.AR.toArr(S.tkt(Dk, ks)), S.mnt(ks), Arr.AR.toArr(S.flt(ks)), Arr.AR.toArr(S.fdt(ks)), S.mcov(ks), Arr.AR.toArr(ob), mk, left, cap) == spr(Dk, ks, mk, mcap(cap, ks, ob, left)) : D.Ts & Bool}:
  match cap:
    case True{}:
      {==}
    case False{}:
      +R = mdue(S.flt(ks), ob, S.mnt(ks), S.mcov(ks), left)
      Equal.trans(D.Ts & Bool, D.ts_fin(D.bq_due(Arr.AR.toArr(S.flt(ks)), Arr.AR.toArr(ob), S.mnt(ks), S.mcov(ks), left), Arr.AR.toArr(S.tkt(Dk, ks)), S.mnt(ks), Arr.AR.toArr(S.fdt(ks)), S.mcov(ks), mk), D.ts_fin(bqr(S.flt(ks), R), Arr.AR.toArr(S.tkt(Dk, ks)), S.mnt(ks), Arr.AR.toArr(S.fdt(ks)), S.mcov(ks), mk), spr(Dk, ks, mk, R),
        Equal.cong(D.Bq, D.Ts & Bool, q => D.ts_fin(q, Arr.AR.toArr(S.tkt(Dk, ks)), S.mnt(ks), Arr.AR.toArr(S.fdt(ks)), S.mcov(ks), mk), D.bq_due(Arr.AR.toArr(S.flt(ks)), Arr.AR.toArr(ob), S.mnt(ks), S.mcov(ks), left), bqr(S.flt(ks), R), DUEQ(S.flt(ks), S.FLP(ks), ob, hob, S.mnt(ks), S.mcov(ks), left)),
        FIN(Dk, ks, mk, R))

def GO(split: Bool, +Dk: Nat, +ks: List<&2, P.TkM>, +ob: Arr.D.BT, +hob: {Arr.AR.perf(4n, ob) == True{} : Bool}, +mk: U32, +left: U32)
    -> {D.ts_go(Arr.AR.toArr(S.tkt(Dk, ks)), S.mnt(ks), Arr.AR.toArr(S.flt(ks)), Arr.AR.toArr(S.fdt(ks)), S.mcov(ks), Arr.AR.toArr(ob), mk, left, split) == spr(Dk, ks, mk, mgo(split, ks, ob, left)) : D.Ts & Bool}:
  match split:
    case True{}:
      CAP(U32.is_ge(S.mnt(ks), 32760), Dk, ks, ob, hob, mk, left)
    case False{}:
      {==}

# Exported: ts_split keeps the tokens; the totals and flag are msplit's
def SPL(+Dk: Nat, +ks: List<&2, P.TkM>, +ob: Arr.D.BT, +hob: {Arr.AR.perf(4n, ob) == True{} : Bool}, +mk: U32, +left: U32)
    -> {D.ts_split(S.tsr(Dk, S.TS{ks, ob, mk}), left) == spr(Dk, ks, mk, msplit(ks, ob, mk, left)) : D.Ts & Bool}:
  GO(U32.is_eq(mk, 4294967295), Dk, ks, ob, hob, mk, left)

def CAPP(cap: Bool, +ks: List<&2, P.TkM>, +ob: Arr.D.BT, +hob: {Arr.AR.perf(4n, ob) == True{} : Bool}, +left: U32) -> {Arr.AR.perf(4n, spob(mcap(cap, ks, ob, left))) == True{} : Bool}:
  match cap:
    case True{}:
      hob
    case False{}:
      DUEP(S.flt(ks), ob, hob, S.mnt(ks), S.mcov(ks), left)

def GOP(split: Bool, +ks: List<&2, P.TkM>, +ob: Arr.D.BT, +hob: {Arr.AR.perf(4n, ob) == True{} : Bool}, +left: U32) -> {Arr.AR.perf(4n, spob(mgo(split, ks, ob, left))) == True{} : Bool}:
  match split:
    case True{}:
      CAPP(U32.is_ge(S.mnt(ks), 32760), ks, ob, hob, left)
    case False{}:
      hob

# Exported: the new totals are perfect
def SPP(+ks: List<&2, P.TkM>, +ob: Arr.D.BT, +hob: {Arr.AR.perf(4n, ob) == True{} : Bool}, +mk: U32, +left: U32) -> {Arr.AR.perf(4n, spob(msplit(ks, ob, mk, left))) == True{} : Bool}:
  GOP(U32.is_eq(mk, 4294967295), ks, ob, hob, left)
