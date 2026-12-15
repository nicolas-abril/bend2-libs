# Rich literal/length table: huf_rich's rf_loop maps the fast table's
# entries by rf_ent, and huf_rdec on the rich table decodes what
# huf_decode does on the plain one, its symbol mapped by rich.
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt
import ./hcnt.bend as K
import ./spec.bend as S
import ./hbits.bend as B
import ./hdec.bend as W
import ./hft.bend as Ft
import ./rbits.bend as RB
import ./wbits.bend as Wb
import ./reader.bend as Rd
import ./hdcd.bend as Hc
import ./hmath.bend as H
import ./henc.bend as E
import ./htab.bend as T
import ../deflate.bend as D

# Nat facts
# ---------

# Nat.add counts down its first argument
def add.s(+k: Nat, +p: Nat) -> {Nat.add(k, 1n+p) == 1n+Nat.add(k, p) : Nat}:
  Arr.C4.Nat.add_succ(k, p)

# k + 1 + p < 1 + B: k < B
def add.lt(+k: Nat, +p: Nat, +B: Nat, +h: {Nat.is_lt(Nat.add(k, 1n+p), 1n+B) == True{} : Bool}) -> {Nat.is_lt(k, B) == True{} : Bool}:
  Arr.V.Lt.mono(k, p, B, Equal.trans(Bool, Nat.is_lt(1n+Nat.add(k, p), 1n+B), Nat.is_lt(Nat.add(k, 1n+p), 1n+B), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+B), 1n+Nat.add(k, p), Nat.add(k, 1n+p), Equal.sym(Nat, Nat.add(k, 1n+p), 1n+Nat.add(k, p), add.s(k, p))), h))

# k + 1 + p == (1 + k) + p, in a bound
def add.mv(+k: Nat, +p: Nat, +B: Nat, +h: {Nat.is_lt(Nat.add(k, 1n+p), B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(1n+k, p), B) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(1n+Nat.add(k, p), B), Nat.is_lt(Nat.add(k, 1n+p), B), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, B), 1n+Nat.add(k, p), Nat.add(k, 1n+p), Equal.sym(Nat, Nat.add(k, 1n+p), 1n+Nat.add(k, p), add.s(k, p))), h)

# j < k + 1 + p: j < (1 + k) + p
def add.mvr(+j: Nat, +k: Nat, +p: Nat, +h: {Nat.is_lt(j, Nat.add(k, 1n+p)) == True{} : Bool}) -> {Nat.is_lt(j, Nat.add(1n+k, p)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(j, 1n+Nat.add(k, p)), Nat.is_lt(j, Nat.add(k, 1n+p)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(j, z), 1n+Nat.add(k, p), Nat.add(k, 1n+p), Equal.sym(Nat, Nat.add(k, 1n+p), 1n+Nat.add(k, p), add.s(k, p))), h)

# j >= k and j != k: j >= 1 + k
def ge.ne(j: Nat, k: Nat, +h1: {Nat.is_lt(j, k) == False{} : Bool}, +h2: {Nat.is_eq(j, k) == False{} : Bool}) -> {Nat.is_lt(j, 1n+k) == False{} : Bool}:
  match j k:
    case 0n 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(0n, 1n) == False{} : Bool}, h2)
    case 0n 1n+(+q):
      Arr.C1.Bool.clash.tf({Nat.is_lt(0n, 2n+q) == False{} : Bool}, h1)
    case 1n+(+i) 0n:
      Arr.V.Lt.no0(i)
    case 1n+(+i) 1n+(+q):
      ge.ne(i, q, h1, h2)

# rf_loop on a perfect tree
# ------------------------

# rf_loop's puts, on the tree
def RFT(n: Nat, +t: Arr.D.BT, +dist: Bool, +i: U32) -> Arr.D.BT:
  match n:
    case 0n:
      t
    case 1n+p:
      RFT(p, Arr.AR.A.put(9n, t, U32.to_nat(i), D.rf_ent(dist, Arr.AR.A.at(9n, t, U32.to_nat(i)))), dist, (i + 1 : U32))

def RF.loop(n: Nat, +t: Arr.D.BT, +dist: Bool, +i: U32, +k: Nat, +hk: {U32.to_nat(i) == k : Nat}, +hp: {Arr.AR.perf(9n, t) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(k, n), 1n+Arr.AR.P2(9n)) == True{} : Bool}) -> {D.rf_loop(n, D.Rf{Arr.AR.toArr(t)}, dist, i) == Arr.AR.toArr(RFT(n, t, dist, i)) : Array<U32>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +hik = add.lt(k, p, Arr.AR.P2(9n), hb)
      +hi = Equal.trans(Bool, Nat.is_lt(U32.to_nat(i), Arr.AR.P2(9n)), Nat.is_lt(k, Arr.AR.P2(9n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(9n)), U32.to_nat(i), k, hk), hik)
      +V = Arr.AR.A.at(9n, t, U32.to_nat(i))
      +t2 = Arr.AR.A.put(9n, t, U32.to_nat(i), D.rf_ent(dist, V))
      +g = Arr.AR.get.ok(9n, Arr.AR.toArr(t), t, {==}, hp, {==}, i, hi)
      +s = Arr.AR.set.ok(9n, Arr.AR.toArr(t), t, {==}, hp, {==}, i, D.rf_ent(dist, V), hi)
      +ih = RF.loop(p, t2, dist, (i + 1 : U32), 1n+k, K.inc(9n, {==}, i, k, hk, hik), Arr.AR.perf.put(9n, t, U32.to_nat(i), D.rf_ent(dist, V), hp), add.mv(k, p, 1n+Arr.AR.P2(9n), hb))
      Equal.trans(Array<U32>, D.rf_loop(p, D.rf_put(Array.get(U32, Arr.AR.toArr(t), i), dist, i), dist, (i + 1 : U32)), D.rf_loop(p, D.rf_put((Arr.AR.toArr(t), V), dist, i), dist, (i + 1 : U32)), Arr.AR.toArr(RFT(p, t2, dist, (i + 1 : U32))),
        Equal.cong(Array<U32> & U32, Array<U32>, r => D.rf_loop(p, D.rf_put(r, dist, i), dist, (i + 1 : U32)), Array.get(U32, Arr.AR.toArr(t), i), (Arr.AR.toArr(t), V), g),
        Equal.trans(Array<U32>, D.rf_loop(p, D.Rf{Array.set(U32, Arr.AR.toArr(t), i, D.rf_ent(dist, V))}, dist, (i + 1 : U32)), D.rf_loop(p, D.Rf{Arr.AR.toArr(t2)}, dist, (i + 1 : U32)), Arr.AR.toArr(RFT(p, t2, dist, (i + 1 : U32))),
          Equal.cong(Array<U32>, Array<U32>, a => D.rf_loop(p, D.Rf{a}, dist, (i + 1 : U32)), Array.set(U32, Arr.AR.toArr(t), i, D.rf_ent(dist, V)), Arr.AR.toArr(t2), s),
          ih))

# below the loop's start the leaves stay
def RF.below(n: Nat, +t: Arr.D.BT, +dist: Bool, +i: U32, +k: Nat, +hk: {U32.to_nat(i) == k : Nat}, +hp: {Arr.AR.perf(9n, t) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(k, n), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +j: Nat, +hj: {Nat.is_lt(j, k) == True{} : Bool}) -> {Arr.AR.A.at(9n, RFT(n, t, dist, i), j) == Arr.AR.A.at(9n, t, j) : U32}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +hik = add.lt(k, p, Arr.AR.P2(9n), hb)
      +V = Arr.AR.A.at(9n, t, U32.to_nat(i))
      +t2 = Arr.AR.A.put(9n, t, U32.to_nat(i), D.rf_ent(dist, V))
      +hkP = Equal.trans(Bool, Nat.is_lt(U32.to_nat(i), Arr.AR.P2(9n)), Nat.is_lt(k, Arr.AR.P2(9n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(9n)), U32.to_nat(i), k, hk), hik)
      +hjP = Arr.BP.lt.trans(j, k, Arr.AR.P2(9n), hj, hik)
      +ne = Equal.trans(Bool, Nat.is_eq(j, U32.to_nat(i)), Nat.is_eq(j, k), False{}, Equal.cong(Nat, Bool, z => Nat.is_eq(j, z), U32.to_nat(i), k, hk), Lk.lt.ne(j, k, hj))
      +ih = RF.below(p, t2, dist, (i + 1 : U32), 1n+k, K.inc(9n, {==}, i, k, hk, hik), Arr.AR.perf.put(9n, t, U32.to_nat(i), D.rf_ent(dist, V), hp), add.mv(k, p, 1n+Arr.AR.P2(9n), hb), j, Arr.V.Lt.succ(j, k, hj))
      Equal.trans(U32, Arr.AR.A.at(9n, RFT(p, t2, dist, (i + 1 : U32)), j), Arr.AR.A.at(9n, t2, j), Arr.AR.A.at(9n, t, j), ih,
        Arr.AR.at.put.other(9n, t, U32.to_nat(i), j, D.rf_ent(dist, V), hp, hkP, hjP, ne))

# from the loop's start on, each leaf is mapped by rf_ent (c: is j the
# loop's next index)
def RF.at(n: Nat, +t: Arr.D.BT, +dist: Bool, +i: U32, +k: Nat, +hk: {U32.to_nat(i) == k : Nat}, +hp: {Arr.AR.perf(9n, t) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(k, n), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +j: Nat, +hj1: {Nat.is_lt(j, k) == False{} : Bool}, +hj2: {Nat.is_lt(j, Nat.add(k, n)) == True{} : Bool}, c: Bool, +hc: {Nat.is_eq(j, k) == c : Bool}) -> {Arr.AR.A.at(9n, RFT(n, t, dist, i), j) == D.rf_ent(dist, Arr.AR.A.at(9n, t, j)) : U32}:
  match n c:
    case 0n c:
      Arr.C1.Bool.clash.tf({Arr.AR.A.at(9n, t, j) == D.rf_ent(dist, Arr.AR.A.at(9n, t, j)) : U32}, Equal.trans(Bool, True{}, Nat.is_lt(j, k), False{}, Equal.sym(Bool, Nat.is_lt(j, k), True{}, Equal.trans(Bool, Nat.is_lt(j, k), Nat.is_lt(j, Nat.add(k, 0n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(j, z), k, Nat.add(k, 0n), Equal.sym(Nat, Nat.add(k, 0n), k, Arr.C4.Nat.add_zero(k))), hj2)), hj1))
    case 1n+(+p) True{}:
      +hik = add.lt(k, p, Arr.AR.P2(9n), hb)
      +V = Arr.AR.A.at(9n, t, U32.to_nat(i))
      +t2 = Arr.AR.A.put(9n, t, U32.to_nat(i), D.rf_ent(dist, V))
      +hk1 = K.inc(9n, {==}, i, k, hk, hik)
      +hpp = Arr.AR.perf.put(9n, t, U32.to_nat(i), D.rf_ent(dist, V), hp)
      +hb2 = add.mv(k, p, 1n+Arr.AR.P2(9n), hb)
      +ejk = Pk.eq.true(j, k, hc)
      +eji = Equal.trans(Nat, j, k, U32.to_nat(i), ejk, Equal.sym(Nat, U32.to_nat(i), k, hk))
      +b = RF.below(p, t2, dist, (i + 1 : U32), 1n+k, hk1, hpp, hb2, U32.to_nat(i), Equal.trans(Bool, Nat.is_lt(U32.to_nat(i), 1n+k), Nat.is_lt(k, 1n+k), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+k), U32.to_nat(i), k, hk), Lk.lt.self(k)))
      Equal.trans(U32, Arr.AR.A.at(9n, RFT(p, t2, dist, (i + 1 : U32)), j), Arr.AR.A.at(9n, RFT(p, t2, dist, (i + 1 : U32)), U32.to_nat(i)), D.rf_ent(dist, Arr.AR.A.at(9n, t, j)),
        Equal.cong(Nat, U32, z => Arr.AR.A.at(9n, RFT(p, t2, dist, (i + 1 : U32)), z), j, U32.to_nat(i), eji),
        Equal.trans(U32, Arr.AR.A.at(9n, RFT(p, t2, dist, (i + 1 : U32)), U32.to_nat(i)), Arr.AR.A.at(9n, t2, U32.to_nat(i)), D.rf_ent(dist, Arr.AR.A.at(9n, t, j)), b,
          Equal.trans(U32, Arr.AR.A.at(9n, t2, U32.to_nat(i)), D.rf_ent(dist, V), D.rf_ent(dist, Arr.AR.A.at(9n, t, j)), Arr.AR.at.put.same(9n, t, U32.to_nat(i), D.rf_ent(dist, V), hp),
            Equal.cong(Nat, U32, z => D.rf_ent(dist, Arr.AR.A.at(9n, t, z)), U32.to_nat(i), j, Equal.sym(Nat, j, U32.to_nat(i), eji)))))
    case 1n+(+p) False{}:
      +hik = add.lt(k, p, Arr.AR.P2(9n), hb)
      +V = Arr.AR.A.at(9n, t, U32.to_nat(i))
      +t2 = Arr.AR.A.put(9n, t, U32.to_nat(i), D.rf_ent(dist, V))
      +hkP = Equal.trans(Bool, Nat.is_lt(U32.to_nat(i), Arr.AR.P2(9n)), Nat.is_lt(k, Arr.AR.P2(9n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(9n)), U32.to_nat(i), k, hk), hik)
      +hk1 = K.inc(9n, {==}, i, k, hk, hik)
      +hpp = Arr.AR.perf.put(9n, t, U32.to_nat(i), D.rf_ent(dist, V), hp)
      +hb2 = add.mv(k, p, 1n+Arr.AR.P2(9n), hb)
      +hjP = Nt.lt.le(Nat.add(k, 1n+p), j, Arr.AR.P2(9n), hj2, hb)
      +ne = Equal.trans(Bool, Nat.is_eq(j, U32.to_nat(i)), Nat.is_eq(j, k), False{}, Equal.cong(Nat, Bool, z => Nat.is_eq(j, z), U32.to_nat(i), k, hk), hc)
      +ih = RF.at(p, t2, dist, (i + 1 : U32), 1n+k, hk1, hpp, hb2, j, ge.ne(j, k, hj1, hc), add.mvr(j, k, p, hj2), Nat.is_eq(j, 1n+k), {==})
      Equal.trans(U32, Arr.AR.A.at(9n, RFT(p, t2, dist, (i + 1 : U32)), j), D.rf_ent(dist, Arr.AR.A.at(9n, t2, j)), D.rf_ent(dist, Arr.AR.A.at(9n, t, j)), ih,
        Equal.cong(U32, U32, u => D.rf_ent(dist, u), Arr.AR.A.at(9n, t2, j), Arr.AR.A.at(9n, t, j), Arr.AR.at.put.other(9n, t, U32.to_nat(i), j, D.rf_ent(dist, V), hp, hkP, hjP, ne)))

# the whole table: rf_loop(512, t) is RFT's tree, each leaf mapped
def RF.all(+t: Arr.D.BT, +dist: Bool, +hp: {Arr.AR.perf(9n, t) == True{} : Bool}, +j: Nat, +hj: {Nat.is_lt(j, Arr.AR.P2(9n)) == True{} : Bool}) -> {Arr.AR.A.at(9n, RFT(512n, t, dist, 0), j) == D.rf_ent(dist, Arr.AR.A.at(9n, t, j)) : U32}:
  RF.at(512n, t, dist, 0, 0n, {==}, hp, {==}, j, Arr.V.Lt.no0(j), hj, Nat.is_eq(j, 0n), {==})

# Unpacking a rich entry
# ----------------------
# a fast entry is R << 4 | lU, with R a payload (under 2^26) and lU the
# code's length (under 2^4)

def w.and.le(+n: Nat, +w: Word(n), +m: Word(n)) -> {Nat.is_lt(Word.to_nat(n, Word.and(n, w, m)), 1n+Word.to_nat(n, m)) == True{} : Bool}:
  match n w m:
    case 0n WNil{} WNil{}:
      {==}
    case 1n+(+p) WCon{False{}, +s} WCon{False{}, +t}:
      Nt.DM(Word.to_nat(p, Word.and(p, s, t)), Word.to_nat(p, t), w.and.le(p, s, t))
    case 1n+(+p) WCon{False{}, +s} WCon{True{}, +t}:
      Nt.lt.succ(Nat.double(Word.to_nat(p, Word.and(p, s, t))), 1n+Nat.double(Word.to_nat(p, t)), Nt.DM(Word.to_nat(p, Word.and(p, s, t)), Word.to_nat(p, t), w.and.le(p, s, t)))
    case 1n+(+p) WCon{True{}, +s} WCon{False{}, +t}:
      Nt.DM(Word.to_nat(p, Word.and(p, s, t)), Word.to_nat(p, t), w.and.le(p, s, t))
    case 1n+(+p) WCon{True{}, +s} WCon{True{}, +t}:
      Nt.DM(Word.to_nat(p, Word.and(p, s, t)), Word.to_nat(p, t), w.and.le(p, s, t))

def u.and.le(+x: U32, +m: U32) -> {Nat.is_lt(U32.to_nat(U32.and(x, m)), 1n+U32.to_nat(m)) == True{} : Bool}:
  match x m:
    case U32{+w} U32{+v}:
      w.and.le(32n, w, v)

# a payload is under 2^26
def and.lt(+x: U32, +m: U32, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hm: {m == U32.sub(Arr.AR.A.pow(d), 1) : U32}) -> {Nat.is_lt(U32.to_nat(U32.and(x, m)), Arr.AR.P2(d)) == True{} : Bool}:
  +em = Equal.trans(Nat, U32.to_nat(m), U32.to_nat(U32.sub(Arr.AR.A.pow(d), 1)), Arr.AR.M(d), Equal.cong(U32, Nat, z => U32.to_nat(z), m, U32.sub(Arr.AR.A.pow(d), 1), hm), Arr.AR.msub(d, Arr.AR.A.pow(d), Arr.AR.pow.val(d, hd)))
  +h1 = u.and.le(x, m)
  +h2 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32.and(x, m)), 1n+Arr.AR.M(d)), Nat.is_lt(U32.to_nat(U32.and(x, m)), 1n+U32.to_nat(m)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(U32.and(x, m)), 1n+z), Arr.AR.M(d), U32.to_nat(m), Equal.sym(Nat, U32.to_nat(m), Arr.AR.M(d), em)), h1)
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32.and(x, m)), Arr.AR.P2(d)), Nat.is_lt(U32.to_nat(U32.and(x, m)), 1n+Arr.AR.M(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(U32.and(x, m)), z), Arr.AR.P2(d), 1n+Arr.AR.M(d), Arr.AR.p2m(d)), h2)

# (stated over y == x & mask: unfolding rich here sends the checker down
# every branch of rich_of)
def and.lt26(+x: U32, +y: U32, +e: {y == U32.and(x, 67108863) : U32}) -> {Nat.is_lt(U32.to_nat(y), S.p2(26n)) == True{} : Bool}:
  +h = Equal.trans(Bool, Nat.is_lt(U32.to_nat(y), Arr.AR.P2(26n)), Nat.is_lt(U32.to_nat(U32.and(x, 67108863)), Arr.AR.P2(26n)), True{}, Equal.cong(U32, Bool, z => Nat.is_lt(U32.to_nat(z), Arr.AR.P2(26n)), y, U32.and(x, 67108863), e), and.lt(x, 67108863, 26n, {==}, {==}))
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(y), S.p2(26n)), Nat.is_lt(U32.to_nat(y), Arr.AR.P2(26n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(y), z), S.p2(26n), Arr.AR.P2(26n), B.p2.P2(26n)), h)

def R.lt(+dist: Bool, +i: U32) -> {Nat.is_lt(U32.to_nat(D.rich(dist, i)), S.p2(26n)) == True{} : Bool}:
  and.lt26(D.rich_of(dist, i), D.rich(dist, i), {==})

# (R << 4 | lU) >> 4 is R
def ent.pay(+R: U32, +lU: U32, +hR: {Nat.is_lt(U32.to_nat(R), S.p2(26n)) == True{} : Bool}, +hl: {Nat.is_lt(U32.to_nat(lU), S.p2(4n)) == True{} : Bool}) -> {U32.shrn(U32.or(U32.shln(R, 4n), lU), 4n) == R : U32}:
  +a = U32.shln(R, 4n)
  +e2 = Nt.uinj(U32.shrn(a, 4n), R, Equal.trans(Nat, U32.to_nat(U32.shrn(a, 4n)), W.hj(4n, U32.to_nat(a)), U32.to_nat(R), W.shrn.hj(a, 4n),
    Equal.trans(Nat, W.hj(4n, U32.to_nat(a)), W.hj(4n, W.U(4n, U32.to_nat(R))), U32.to_nat(R), Equal.cong(Nat, Nat, z => W.hj(4n, z), U32.to_nat(a), W.U(4n, U32.to_nat(R)), Hc.SHLV(4n, R, 26n, hR, {==})), Hc.HJU(4n, U32.to_nat(R)))))
  +e3 = Nt.uinj(U32.shrn(lU, 4n), 0, Equal.trans(Nat, U32.to_nat(U32.shrn(lU, 4n)), W.hj(4n, U32.to_nat(lU)), 0n, W.shrn.hj(lU, 4n), Hc.HJZ(4n, U32.to_nat(lU), 4n, hl, {==})))
  Equal.trans(U32, U32.shrn(U32.or(a, lU), 4n), U32.or(U32.shrn(a, 4n), U32.shrn(lU, 4n)), R, Wb.shrn.or(a, lU, 4n),
    Equal.trans(U32, U32.or(U32.shrn(a, 4n), U32.shrn(lU, 4n)), U32.or(R, 0), R,
      Equal.trans(U32, U32.or(U32.shrn(a, 4n), U32.shrn(lU, 4n)), U32.or(R, U32.shrn(lU, 4n)), U32.or(R, 0), Equal.cong(U32, U32, u => U32.or(u, U32.shrn(lU, 4n)), U32.shrn(a, 4n), R, e2), Equal.cong(U32, U32, u => U32.or(R, u), U32.shrn(lU, 4n), 0, e3)),
      Wb.or0r(R)))

def m4() -> {15 == Rd.mask(4n) : U32}:
  {==}

# (R << 4 | lU) & 15 is lU
def ent.len(+R: U32, +lU: U32, +hl: {Nat.is_lt(U32.to_nat(lU), S.p2(4n)) == True{} : Bool}) -> {U32.and(U32.or(U32.shln(R, 4n), lU), 15) == lU : U32}:
  +a = U32.shln(R, 4n)
  +M = Rd.mask(4n)
  +z1 = Equal.trans(Nat, U32.to_nat(U32.and(a, M)), S.val(S.bitsn(4n, a)), 0n, Rd.tk.val(4n, a, {==}),
    Equal.trans(Nat, S.val(S.bitsn(4n, a)), S.val(S.app(S.zeros(4n), S.bitsn(0n, R))), 0n, Equal.cong(List<&2, Bool>, Nat, z => S.val(z), S.bitsn(4n, a), S.app(S.zeros(4n), S.bitsn(0n, R)), RB.shln.bits(4n, 0n, R, {==})), {==}))
  +e2 = Nt.uinj(U32.and(a, M), 0, z1)
  +s1 = Equal.trans(Nat, U32.to_nat(U32.and(lU, M)), S.val(S.bitsn(4n, lU)), U32.to_nat(lU), Rd.tk.val(4n, lU, {==}),
    Equal.trans(Nat, S.val(S.bitsn(4n, lU)), S.val(B.lsb(4n, U32.to_nat(lU))), U32.to_nat(lU), Equal.cong(List<&2, Bool>, Nat, z => S.val(z), S.bitsn(4n, lU), B.lsb(4n, U32.to_nat(lU)), B.bitsn.lsb(4n, lU)), Ft.VL(4n, U32.to_nat(lU), hl)))
  +e3 = Nt.uinj(U32.and(lU, M), lU, s1)
  Equal.trans(U32, U32.and(U32.or(a, lU), 15), U32.and(U32.or(a, lU), M), lU, Equal.cong(U32, U32, m => U32.and(U32.or(a, lU), m), 15, M, m4()),
    Equal.trans(U32, U32.and(U32.or(a, lU), M), U32.or(U32.and(a, M), U32.and(lU, M)), lU, Wb.and.or(a, lU, M),
      Equal.trans(U32, U32.or(U32.and(a, M), U32.and(lU, M)), U32.or(0, lU), lU,
        Equal.trans(U32, U32.or(U32.and(a, M), U32.and(lU, M)), U32.or(0, U32.and(lU, M)), U32.or(0, lU), Equal.cong(U32, U32, u => U32.or(u, U32.and(lU, M)), U32.and(a, M), 0, e2), Equal.cong(U32, U32, u => U32.or(0, u), U32.and(lU, M), lU, e3)),
        Wb.or0l(lU))))

# a nonzero length makes a nonzero entry
def ent.ne(hN: Nat, +v: U32, +K: Nat, +ev: {U32.to_nat(v) == hN : Nat}, +hl: {U32.to_nat(U32.and(v, 15)) == 1n+K : Nat}) -> {U32.is_ne(v, 0) == True{} : Bool}:
  match hN:
    case 0n:
      +e0 = Nt.uinj(v, 0, ev)
      +z = Equal.trans(Nat, 0n, U32.to_nat(U32.and(v, 15)), 1n+K, Equal.cong(U32, Nat, u => U32.to_nat(U32.and(u, 15)), 0, v, Equal.sym(U32, v, 0, e0)), hl)
      Nt.clash0({U32.is_ne(v, 0) == True{} : Bool}, K, z)
    case 1n+(+m):
      Equal.trans(Bool, U32.is_ne(v, 0), Bool.not(Cmp.is_eq(Nat.cmp(1n+m, 0n))), True{}, E.une(v, 1n+m, ev), {==})

def not.t(b: Bool, +h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Arr.C1.Bool.clash.tf({True{} == False{} : Bool}, Equal.sym(Bool, False{}, True{}, h))
    case False{}:
      {==}

# the rich fast path: an entry R << 4 | lU takes lU bits and gives R
def RFAST(-F: Array<U32>, -a: Array<U32>, +pos: U32, +n: U32, +buf: U32, +cnt: U32, -cs: Array<U32>, -sy: Array<U32>, +dist: Bool, +R: U32, +lU: U32, +K: Nat, +hR: {Nat.is_lt(U32.to_nat(R), S.p2(26n)) == True{} : Bool}, +hl4: {Nat.is_lt(U32.to_nat(lU), S.p2(4n)) == True{} : Bool}, +hl: {U32.to_nat(lU) == 1n+K : Nat}) -> {D.hr_run(F, D.Br{a, pos, n, buf, cnt}, cs, sy, dist, U32.or(U32.shln(R, 4n), lU), U32.is_ne(U32.or(U32.shln(R, 4n), lU), 0)) == D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - lU : U32)}, D.Huf{cs, sy, F}, R} : D.Hd}:
  +Ep = U32.or(U32.shln(R, 4n), lU)
  +el = ent.len(R, lU, hl4)
  +ep = ent.pay(R, lU, hR, hl4)
  +ne = ent.ne(U32.to_nat(Ep), Ep, K, {==}, Equal.trans(Nat, U32.to_nat(U32.and(Ep, 15)), U32.to_nat(lU), 1n+K, Equal.cong(U32, Nat, u => U32.to_nat(u), U32.and(Ep, 15), lU, el), hl))
  Equal.trans(D.Hd, D.hr_run(F, D.Br{a, pos, n, buf, cnt}, cs, sy, dist, Ep, U32.is_ne(Ep, 0)), D.hr_run(F, D.Br{a, pos, n, buf, cnt}, cs, sy, dist, Ep, True{}), D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - lU : U32)}, D.Huf{cs, sy, F}, R},
    Equal.cong(Bool, D.Hd, b => D.hr_run(F, D.Br{a, pos, n, buf, cnt}, cs, sy, dist, Ep, b), U32.is_ne(Ep, 0), True{}, ne),
    Equal.trans(D.Hd, D.Hd{D.Br{a, pos, n, U32.shrn(buf, U32.to_nat(U32.and(Ep, 15))), (cnt - U32.and(Ep, 15) : U32)}, D.Huf{cs, sy, F}, U32.shrn(Ep, 4n)}, D.Hd{D.Br{a, pos, n, U32.shrn(buf, U32.to_nat(lU)), (cnt - lU : U32)}, D.Huf{cs, sy, F}, U32.shrn(Ep, 4n)}, D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - lU : U32)}, D.Huf{cs, sy, F}, R},
      Equal.cong(U32, D.Hd, u => D.Hd{D.Br{a, pos, n, U32.shrn(buf, U32.to_nat(u)), (cnt - u : U32)}, D.Huf{cs, sy, F}, U32.shrn(Ep, 4n)}, U32.and(Ep, 15), lU, el),
      Equal.trans(D.Hd, D.Hd{D.Br{a, pos, n, U32.shrn(buf, U32.to_nat(lU)), (cnt - lU : U32)}, D.Huf{cs, sy, F}, U32.shrn(Ep, 4n)}, D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - lU : U32)}, D.Huf{cs, sy, F}, U32.shrn(Ep, 4n)}, D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - lU : U32)}, D.Huf{cs, sy, F}, R},
        Equal.cong(Nat, D.Hd, z => D.Hd{D.Br{a, pos, n, U32.shrn(buf, z), (cnt - lU : U32)}, D.Huf{cs, sy, F}, U32.shrn(Ep, 4n)}, U32.to_nat(lU), 1n+K, hl),
        Equal.cong(U32, D.Hd, u => D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - lU : U32)}, D.Huf{cs, sy, F}, u}, U32.shrn(Ep, 4n), R, ep))))

# Decoding on the rich table
# --------------------------
# the rich version of Hc.hdf.b: RT is the rich table of Ft.FTt
def rhdf.b(c: Bool, +dl: Nat, +hd: {Nat.is_lt(dl, 32n) == True{} : Bool}, +Lt: Arr.D.BT, +hp: {Arr.AR.perf(dl, Lt) == True{} : Bool}, +l: List<&2, Nat>, +hm: {K.mirr(dl, Lt, l, 0n) == True{} : Bool}, +hdl: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)) == True{} : Bool}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +s: Nat, +hs: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, +K: Nat, +hL: {S.nth(l, s) == 1n+K : Nat}, +buf: U32, +rest: List<&2, Bool>, +hb: {S.bitsn(15n, buf) == S.app(S.hbits(l, s), rest) : List<&2, Bool>}, -a: Array<U32>, +pos: U32, +n: U32, +cnt: U32, +dist: Bool, +RT: Arr.D.BT, +ec: {Arr.AR.A.at(9n, RT, U32.to_nat(U32.and(buf, 511))) == D.rf_ent(dist, Bool.pick(U32, c, Ft.fv(Arr.AR.A.at(dl, Lt, s), Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))), 0)) : U32}, +hc: {c == Ft.lv9(1n+K) : Bool}) -> {D.hr_run(Arr.AR.toArr(RT), D.Br{a, pos, n, buf, cnt}, Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), dist, Arr.AR.A.at(9n, RT, U32.to_nat(U32.and(buf, 511))), U32.is_ne(Arr.AR.A.at(9n, RT, U32.to_nat(U32.and(buf, 511))), 0)) == D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - Arr.AR.A.at(dl, Lt, s) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(RT)}, D.rich(dist, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))))} : D.Hd}:
  match c:
    case True{}:
      +hlU = Equal.trans(Nat, U32.to_nat(Arr.AR.A.at(dl, Lt, s)), S.nth(l, s), 1n+K, K.mirr.at(dl, Lt, l, hm, s, hs), hL)
      +hK10 = Equal.trans(Bool, Nat.is_lt(K, 9n), Ft.lv9(1n+K), True{}, Equal.sym(Bool, Ft.lv9(1n+K), Nat.is_lt(K, 9n), Ft.LV1(K)), Equal.sym(Bool, True{}, Ft.lv9(1n+K), hc))
      +hl4 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(Arr.AR.A.at(dl, Lt, s)), S.p2(4n)), Nat.is_lt(1n+K, 16n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 16n), U32.to_nat(Arr.AR.A.at(dl, Lt, s)), 1n+K, hlU), Arr.BP.lt.trans(1n+K, 10n, 16n, hK10, {==}))
      +hsU = T.HW.sym(l, H.hv.le15(l, P, hv), h9, s, hs, K, hL)
      +hs9 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))), S.p2(9n)), Nat.is_lt(s, Arr.AR.P2(9n)), True{},
        Equal.trans(Bool, Nat.is_lt(U32.to_nat(Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))), S.p2(9n)), Nat.is_lt(s, S.p2(9n)), Nat.is_lt(s, Arr.AR.P2(9n)), Equal.cong(Nat, Bool, z => Nat.is_lt(z, S.p2(9n)), U32.to_nat(Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))), s, hsU), Equal.cong(Nat, Bool, z => Nat.is_lt(s, z), S.p2(9n), Arr.AR.P2(9n), B.p2.P2(9n))),
        E.lt.le1(s, S.lenl(l), Arr.AR.P2(9n), hs, h9))
      +fl = Hc.FV.len(Arr.AR.A.at(dl, Lt, s), Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))), hl4, hs9)
      +fs = Hc.FV.sym(Arr.AR.A.at(dl, Lt, s), Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))), hs9)
      +ne = Hc.fvne(U32.to_nat(Ft.fv(Arr.AR.A.at(dl, Lt, s), Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))))), Ft.fv(Arr.AR.A.at(dl, Lt, s), Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))), K, {==}, Equal.trans(Nat, U32.to_nat(U32.shrn(Ft.fv(Arr.AR.A.at(dl, Lt, s), Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))), 16n)), U32.to_nat(Arr.AR.A.at(dl, Lt, s)), 1n+K, Equal.cong(U32, Nat, u => U32.to_nat(u), U32.shrn(Ft.fv(Arr.AR.A.at(dl, Lt, s), Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))), 16n), Arr.AR.A.at(dl, Lt, s), fl), hlU))
      +nz = not.t(Cmp.is_eq(U32.cmp(Ft.fv(Arr.AR.A.at(dl, Lt, s), Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))), 0)), ne)
      +e1 = Equal.trans(U32, D.rf_ent(dist, Ft.fv(Arr.AR.A.at(dl, Lt, s), Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))))), U32.or(U32.shln(D.rich(dist, U32.and(Ft.fv(Arr.AR.A.at(dl, Lt, s), Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))), 65535)), 4n), U32.shrn(Ft.fv(Arr.AR.A.at(dl, Lt, s), Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))), 16n)), U32.or(U32.shln(D.rich(dist, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))), 4n), Arr.AR.A.at(dl, Lt, s)),
        Equal.cong(Bool, U32, b => D.pick(b, 0, U32.or(U32.shln(D.rich(dist, U32.and(Ft.fv(Arr.AR.A.at(dl, Lt, s), Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))), 65535)), 4n), U32.shrn(Ft.fv(Arr.AR.A.at(dl, Lt, s), Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))), 16n))), Cmp.is_eq(U32.cmp(Ft.fv(Arr.AR.A.at(dl, Lt, s), Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))), 0)), False{}, nz),
        Equal.trans(U32, U32.or(U32.shln(D.rich(dist, U32.and(Ft.fv(Arr.AR.A.at(dl, Lt, s), Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))), 65535)), 4n), U32.shrn(Ft.fv(Arr.AR.A.at(dl, Lt, s), Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))), 16n)), U32.or(U32.shln(D.rich(dist, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))), 4n), U32.shrn(Ft.fv(Arr.AR.A.at(dl, Lt, s), Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))), 16n)), U32.or(U32.shln(D.rich(dist, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))), 4n), Arr.AR.A.at(dl, Lt, s)), Equal.cong(U32, U32, u => U32.or(U32.shln(D.rich(dist, u), 4n), U32.shrn(Ft.fv(Arr.AR.A.at(dl, Lt, s), Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))), 16n)), U32.and(Ft.fv(Arr.AR.A.at(dl, Lt, s), Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))), 65535), Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))), fs),
          Equal.cong(U32, U32, u => U32.or(U32.shln(D.rich(dist, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))), 4n), u), U32.shrn(Ft.fv(Arr.AR.A.at(dl, Lt, s), Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))), 16n), Arr.AR.A.at(dl, Lt, s), fl)))
      +r = RFAST(Arr.AR.toArr(RT), a, pos, n, buf, cnt, Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), dist, D.rich(dist, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))), Arr.AR.A.at(dl, Lt, s), K, R.lt(dist, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))), hl4, hlU)
      Equal.trans(D.Hd, D.hr_run(Arr.AR.toArr(RT), D.Br{a, pos, n, buf, cnt}, Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), dist, Arr.AR.A.at(9n, RT, U32.to_nat(U32.and(buf, 511))), U32.is_ne(Arr.AR.A.at(9n, RT, U32.to_nat(U32.and(buf, 511))), 0)), D.hr_run(Arr.AR.toArr(RT), D.Br{a, pos, n, buf, cnt}, Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), dist, D.rf_ent(dist, Ft.fv(Arr.AR.A.at(dl, Lt, s), Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))))), U32.is_ne(D.rf_ent(dist, Ft.fv(Arr.AR.A.at(dl, Lt, s), Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))))), 0)), D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - Arr.AR.A.at(dl, Lt, s) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(RT)}, D.rich(dist, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))))},
        Equal.cong(U32, D.Hd, u => D.hr_run(Arr.AR.toArr(RT), D.Br{a, pos, n, buf, cnt}, Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), dist, u, U32.is_ne(u, 0)), Arr.AR.A.at(9n, RT, U32.to_nat(U32.and(buf, 511))), D.rf_ent(dist, Ft.fv(Arr.AR.A.at(dl, Lt, s), Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))))), ec),
        Equal.trans(D.Hd, D.hr_run(Arr.AR.toArr(RT), D.Br{a, pos, n, buf, cnt}, Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), dist, D.rf_ent(dist, Ft.fv(Arr.AR.A.at(dl, Lt, s), Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))))), U32.is_ne(D.rf_ent(dist, Ft.fv(Arr.AR.A.at(dl, Lt, s), Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))))), 0)), D.hr_run(Arr.AR.toArr(RT), D.Br{a, pos, n, buf, cnt}, Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), dist, U32.or(U32.shln(D.rich(dist, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))), 4n), Arr.AR.A.at(dl, Lt, s)), U32.is_ne(U32.or(U32.shln(D.rich(dist, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))), 4n), Arr.AR.A.at(dl, Lt, s)), 0)), D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - Arr.AR.A.at(dl, Lt, s) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(RT)}, D.rich(dist, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))))},
          Equal.cong(U32, D.Hd, u => D.hr_run(Arr.AR.toArr(RT), D.Br{a, pos, n, buf, cnt}, Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), dist, u, U32.is_ne(u, 0)), D.rf_ent(dist, Ft.fv(Arr.AR.A.at(dl, Lt, s), Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))))), U32.or(U32.shln(D.rich(dist, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))), 4n), Arr.AR.A.at(dl, Lt, s)), e1),
          r))
    case False{}:
      +hlU = Equal.trans(Nat, U32.to_nat(Arr.AR.A.at(dl, Lt, s)), S.nth(l, s), 1n+K, K.mirr.at(dl, Lt, l, hm, s, hs), hL)
      +hw = T.HW(l, P, hP, hv, h9, s, hs, K, hL, buf, rest, hb, a, pos, n, cnt, Arr.AR.toArr(RT))
      +wl = Nt.uinj(T.wlen(T.WF(l, 15n, buf)), Arr.AR.A.at(dl, Lt, s), Equal.trans(Nat, U32.to_nat(T.wlen(T.WF(l, 15n, buf))), 1n+K, U32.to_nat(Arr.AR.A.at(dl, Lt, s)), T.WLEN.ok(l, P, hP, hv, h9, s, hs, K, hL, buf, rest, hb), Equal.sym(Nat, U32.to_nat(Arr.AR.A.at(dl, Lt, s)), 1n+K, hlU)))
      Equal.trans(D.Hd, D.hr_run(Arr.AR.toArr(RT), D.Br{a, pos, n, buf, cnt}, Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), dist, Arr.AR.A.at(9n, RT, U32.to_nat(U32.and(buf, 511))), U32.is_ne(Arr.AR.A.at(9n, RT, U32.to_nat(U32.and(buf, 511))), 0)), D.hr_walk(D.huf_walk(D.Br{a, pos, n, buf, cnt}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(RT)}), dist), D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - Arr.AR.A.at(dl, Lt, s) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(RT)}, D.rich(dist, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))))},
        Equal.cong(U32, D.Hd, u => D.hr_run(Arr.AR.toArr(RT), D.Br{a, pos, n, buf, cnt}, Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), dist, u, U32.is_ne(u, 0)), Arr.AR.A.at(9n, RT, U32.to_nat(U32.and(buf, 511))), 0, ec),
        Equal.trans(D.Hd, D.hr_walk(D.huf_walk(D.Br{a, pos, n, buf, cnt}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(RT)}), dist), D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - T.wlen(T.WF(l, 15n, buf)) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(RT)}, D.rich(dist, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))))}, D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - Arr.AR.A.at(dl, Lt, s) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(RT)}, D.rich(dist, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))))},
          Equal.cong(D.Hd, D.Hd, h => D.hr_walk(h, dist), D.huf_walk(D.Br{a, pos, n, buf, cnt}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(RT)}), D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - T.wlen(T.WF(l, 15n, buf)) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(RT)}, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))}, hw),
          Equal.cong(U32, D.Hd, u => D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - u : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(RT)}, D.rich(dist, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))))}, T.wlen(T.WF(l, 15n, buf)), Arr.AR.A.at(dl, Lt, s), wl)))

# the rich table is perfect
def RF.perf(n: Nat, +t: Arr.D.BT, +dist: Bool, +i: U32, +hp: {Arr.AR.perf(9n, t) == True{} : Bool}) -> {Arr.AR.perf(9n, RFT(n, t, dist, i)) == True{} : Bool}:
  match n:
    case 0n:
      hp
    case 1n+(+p):
      RF.perf(p, Arr.AR.A.put(9n, t, U32.to_nat(i), D.rf_ent(dist, Arr.AR.A.at(9n, t, U32.to_nat(i)))), dist, (i + 1 : U32), Arr.AR.perf.put(9n, t, U32.to_nat(i), D.rf_ent(dist, Arr.AR.A.at(9n, t, U32.to_nat(i))), hp))

# rich Hc.HDF over any table RT whose entry at the index is rf_ent of the
# plain one: the conversions meet RT, not RFT's 512 turns
def RHDF.g(+dl: Nat, +hd: {Nat.is_lt(dl, 32n) == True{} : Bool}, +Lt: Arr.D.BT, +hp: {Arr.AR.perf(dl, Lt) == True{} : Bool}, +l: List<&2, Nat>, +hm: {K.mirr(dl, Lt, l, 0n) == True{} : Bool}, +hdl: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)) == True{} : Bool}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +s: Nat, +hs: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, +K: Nat, +hL: {S.nth(l, s) == 1n+K : Nat}, +buf: U32, +rest: List<&2, Bool>, +hb: {S.bitsn(15n, buf) == S.app(S.hbits(l, s), rest) : List<&2, Bool>}, -a: Array<U32>, +pos: U32, +n: U32, +cnt: U32, +dist: Bool, +RT: Arr.D.BT, +hpR: {Arr.AR.perf(9n, RT) == True{} : Bool}, +ra: {Arr.AR.A.at(9n, RT, U32.to_nat(U32.and(buf, 511))) == D.rf_ent(dist, Arr.AR.A.at(9n, Ft.FTt(l, dl, Lt), U32.to_nat(U32.and(buf, 511)))) : U32}) -> {D.hr_at(D.Br{a, pos, n, buf, cnt}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(RT)}, dist) == D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - Arr.AR.A.at(dl, Lt, s) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(RT)}, D.rich(dist, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))))} : D.Hd}:
  +X = U32.to_nat(buf)
  +idx = U32.to_nat(U32.and(buf, 511))
  +hl15 = H.hv.le15(l, P, hv)
  +hK15 = Equal.trans(Bool, Nat.is_lt(1n+K, 16n), Nat.is_lt(S.nth(l, s), 16n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 16n), 1n+K, S.nth(l, s), Equal.sym(Nat, S.nth(l, s), 1n+K, hL)), K.le15.nth(l, hl15, s))
  +X9 = W.WALK.bits(l, P, hP, hv, s, hs, K, Nat.sub(14n, K), hL, hK15, T.g15(K, hK15), buf, rest, hb)
  +hsU = T.HW.sym(l, hl15, h9, s, hs, K, hL)
  +fe = Ft.FAST(l, P, hP, hv, dl, Lt, s, hs, K, hL, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))), hsU, X, X9, idx, Hc.IDX.lt(buf), Equal.trans(List<&2, Bool>, B.lsb(9n, idx), B.lsb(9n, X), B.lsb(9n, X), Hc.IDX.lsb(buf), {==}), h9)
  +ec = Equal.trans(U32, Arr.AR.A.at(9n, RT, idx), D.rf_ent(dist, Arr.AR.A.at(9n, Ft.FTt(l, dl, Lt), idx)), D.rf_ent(dist, Bool.pick(U32, Ft.lv9(1n+K), Ft.fv(Arr.AR.A.at(dl, Lt, s), Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))), 0)), ra, Equal.cong(U32, U32, u => D.rf_ent(dist, u), Arr.AR.A.at(9n, Ft.FTt(l, dl, Lt), idx), Bool.pick(U32, Ft.lv9(1n+K), Ft.fv(Arr.AR.A.at(dl, Lt, s), Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))), 0), fe))
  +g = Arr.AR.get.ok(9n, Arr.AR.toArr(RT), RT, {==}, hpR, {==}, U32.and(buf, 511), Hc.IDX.lt(buf))
  +r = rhdf.b(Ft.lv9(1n+K), dl, hd, Lt, hp, l, hm, hdl, h9, P, hP, hv, s, hs, K, hL, buf, rest, hb, a, pos, n, cnt, dist, RT, ec, {==})
  Equal.trans(D.Hd, D.hr_pick(Array.get(U32, Arr.AR.toArr(RT), U32.and(buf, 511)), D.Br{a, pos, n, buf, cnt}, Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), dist), D.hr_pick((Arr.AR.toArr(RT), Arr.AR.A.at(9n, RT, idx)), D.Br{a, pos, n, buf, cnt}, Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), dist), D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - Arr.AR.A.at(dl, Lt, s) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(RT)}, D.rich(dist, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))))},
    Equal.cong(Array<U32> & U32, D.Hd, x => D.hr_pick(x, D.Br{a, pos, n, buf, cnt}, Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), dist), Array.get(U32, Arr.AR.toArr(RT), U32.and(buf, 511)), (Arr.AR.toArr(RT), Arr.AR.A.at(9n, RT, idx)), g),
    r)

# RHDF.g at huf_rich's table, RFT's tree
def RHDF(+dl: Nat, +hd: {Nat.is_lt(dl, 32n) == True{} : Bool}, +Lt: Arr.D.BT, +hp: {Arr.AR.perf(dl, Lt) == True{} : Bool}, +l: List<&2, Nat>, +hm: {K.mirr(dl, Lt, l, 0n) == True{} : Bool}, +hdl: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)) == True{} : Bool}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +s: Nat, +hs: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, +K: Nat, +hL: {S.nth(l, s) == 1n+K : Nat}, +buf: U32, +rest: List<&2, Bool>, +hb: {S.bitsn(15n, buf) == S.app(S.hbits(l, s), rest) : List<&2, Bool>}, -a: Array<U32>, +pos: U32, +n: U32, +cnt: U32, +dist: Bool) -> {D.hr_at(D.Br{a, pos, n, buf, cnt}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(RFT(512n, Ft.FTt(l, dl, Lt), dist, 0))}, dist) == D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - Arr.AR.A.at(dl, Lt, s) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(RFT(512n, Ft.FTt(l, dl, Lt), dist, 0))}, D.rich(dist, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))))} : D.Hd}:
  RHDF.g(dl, hd, Lt, hp, l, hm, hdl, h9, P, hP, hv, s, hs, K, hL, buf, rest, hb, a, pos, n, cnt, dist, RFT(512n, Ft.FTt(l, dl, Lt), dist, 0), RF.perf(512n, Ft.FTt(l, dl, Lt), dist, 0, Hc.flF.perf(S.lenl(l), 0n, l, dl, Lt, E.NXT(l), Pk.Zt(9n), 0, Pk.Zt.perf(9n))), RF.all(Ft.FTt(l, dl, Lt), dist, Hc.flF.perf(S.lenl(l), 0n, l, dl, Lt, E.NXT(l), Pk.Zt(9n), 0, Pk.Zt.perf(9n)), U32.to_nat(U32.and(buf, 511)), Hc.IDX.lt(buf)))

# with the table as huf_rich makes it
def RHDH(+dl: Nat, +hd: {Nat.is_lt(dl, 32n) == True{} : Bool}, +Lt: Arr.D.BT, +hp: {Arr.AR.perf(dl, Lt) == True{} : Bool}, +l: List<&2, Nat>, +hm: {K.mirr(dl, Lt, l, 0n) == True{} : Bool}, +hdl: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)) == True{} : Bool}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +nU: U32, +hnU: {U32.to_nat(nU) == S.lenl(l) : Nat}, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +s: Nat, +hs: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, +K: Nat, +hL: {S.nth(l, s) == 1n+K : Nat}, +buf: U32, +rest: List<&2, Bool>, +hb: {S.bitsn(15n, buf) == S.app(S.hbits(l, s), rest) : List<&2, Bool>}, -a: Array<U32>, +pos: U32, +n: U32, +cnt: U32, +dist: Bool) -> {D.hr_at(D.Br{a, pos, n, buf, cnt}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.rf_loop(512n, D.Rf{D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU)}, dist, 0)}, dist) == D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - Arr.AR.A.at(dl, Lt, s) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.rf_loop(512n, D.Rf{D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU)}, dist, 0)}, D.rich(dist, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))))} : D.Hd}:
  +e0 = Ft.FT.eq(dl, hd, Lt, hp, l, hm, hdl, nU, hnU)
  +perfF = Hc.flF.perf(S.lenl(l), 0n, l, dl, Lt, E.NXT(l), Pk.Zt(9n), 0, Pk.Zt.perf(9n))
  +e = Equal.trans(Array<U32>, D.rf_loop(512n, D.Rf{D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU)}, dist, 0), D.rf_loop(512n, D.Rf{Arr.AR.toArr(Ft.FTt(l, dl, Lt))}, dist, 0), Arr.AR.toArr(RFT(512n, Ft.FTt(l, dl, Lt), dist, 0)), Equal.cong(Array<U32>, Array<U32>, x => D.rf_loop(512n, D.Rf{x}, dist, 0), D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU), Arr.AR.toArr(Ft.FTt(l, dl, Lt)), e0), RF.loop(512n, Ft.FTt(l, dl, Lt), dist, 0, 0n, {==}, perfF, {==}))
  +r = RHDF(dl, hd, Lt, hp, l, hm, hdl, h9, P, hP, hv, s, hs, K, hL, buf, rest, hb, a, pos, n, cnt, dist)
  Equal.trans(D.Hd, D.hr_at(D.Br{a, pos, n, buf, cnt}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.rf_loop(512n, D.Rf{D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU)}, dist, 0)}, dist), D.hr_at(D.Br{a, pos, n, buf, cnt}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(RFT(512n, Ft.FTt(l, dl, Lt), dist, 0))}, dist), D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - Arr.AR.A.at(dl, Lt, s) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.rf_loop(512n, D.Rf{D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU)}, dist, 0)}, D.rich(dist, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))))},
    Equal.cong(Array<U32>, D.Hd, x => D.hr_at(D.Br{a, pos, n, buf, cnt}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), x}, dist), D.rf_loop(512n, D.Rf{D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU)}, dist, 0), Arr.AR.toArr(RFT(512n, Ft.FTt(l, dl, Lt), dist, 0)), e),
    Equal.trans(D.Hd, D.hr_at(D.Br{a, pos, n, buf, cnt}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(RFT(512n, Ft.FTt(l, dl, Lt), dist, 0))}, dist), D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - Arr.AR.A.at(dl, Lt, s) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(RFT(512n, Ft.FTt(l, dl, Lt), dist, 0))}, D.rich(dist, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))))}, D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - Arr.AR.A.at(dl, Lt, s) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.rf_loop(512n, D.Rf{D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU)}, dist, 0)}, D.rich(dist, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))))}, r,
      Equal.cong(Array<U32>, D.Hd, x => D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - Arr.AR.A.at(dl, Lt, s) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), x}, D.rich(dist, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))))}, Arr.AR.toArr(RFT(512n, Ft.FTt(l, dl, Lt), dist, 0)), D.rf_loop(512n, D.Rf{D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU)}, dist, 0), Equal.sym(Array<U32>, D.rf_loop(512n, D.Rf{D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU)}, dist, 0), Arr.AR.toArr(RFT(512n, Ft.FTt(l, dl, Lt), dist, 0)), e))))

# rich Hc.HD: huf_rdec on the reader
def RHD(+dl: Nat, +hd: {Nat.is_lt(dl, 32n) == True{} : Bool}, +Lt: Arr.D.BT, +hp: {Arr.AR.perf(dl, Lt) == True{} : Bool}, +l: List<&2, Nat>, +hm: {K.mirr(dl, Lt, l, 0n) == True{} : Bool}, +hdl: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)) == True{} : Bool}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +nU: U32, +hnU: {U32.to_nat(nU) == S.lenl(l) : Nat}, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +s: Nat, +hs: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, +K: Nat, +hL: {S.nth(l, s) == 1n+K : Nat}, +d: Nat, +hdd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hrl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +pos: U32, +buf: U32, +cnt: U32, +Pp: Nat, +Cc: Nat, +hPp: {U32.to_nat(pos) == Pp : Nat}, +hCc: {U32.to_nat(cnt) == Cc : Nat}, +hC33: {Nat.is_lt(Cc, 33n) == True{} : Bool}, +hz: {U32.shrn(buf, Cc) == 0 : U32}, +Eb: Nat, +hE: {Nat.is_lt(Nat.add(4n, Pp), 1n+Eb) == True{} : Bool}, +hbd: {Nat.is_lt(Nat.add(4n, Pp), Lk.Bd(d)) == True{} : Bool}, +R: List<&2, Bool>, +hV: {Rd.VW(rs, Eb, Pp, Cc, buf) == S.app(S.hbits(l, s), R) : List<&2, Bool>}, +dist: Bool) -> {D.huf_rdec(D.Br{Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.rf_loop(512n, D.Rf{D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU)}, dist, 0)}, dist) == D.Hd{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), n, U32.shrn(Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), 1n+K), (Rd.mcnt(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)) - Arr.AR.A.at(dl, Lt, s) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.rf_loop(512n, D.Rf{D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU)}, dist, 0)}, D.rich(dist, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))))} : D.Hd}:
  +r0 = Rd.ready.ok(d, hdd, h2, rs, hrl, n, hn, pos, buf, cnt, 15, Pp, Cc, 15n, hPp, hCc, {==}, {==}, hbd)
  +r1 = Rd.MBr.flat(d, rs, n, Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc))
  +hb = Hc.HD.bits(dl, hd, Lt, hp, l, hm, hdl, h9, nU, hnU, P, hP, hv, s, hs, K, hL, d, hdd, h2, rs, hrl, n, hn, pos, buf, cnt, Pp, Cc, hPp, hCc, hC33, hz, Eb, hE, hbd, R, hV)
  +h = RHDH(dl, hd, Lt, hp, l, hm, hdl, h9, nU, hnU, P, hP, hv, s, hs, K, hL, Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), B.lsb(Nat.sub(14n, K), W.hj(1n+K, U32.to_nat(Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc))))), hb, Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), n, Rd.mcnt(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), dist)
  Equal.trans(D.Hd, D.hr_at(D.br_ready(D.Br{Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt}, 15), D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.rf_loop(512n, D.Rf{D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU)}, dist, 0)}, dist), D.hr_at(D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), n, Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), Rd.mcnt(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc))}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.rf_loop(512n, D.Rf{D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU)}, dist, 0)}, dist), D.Hd{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), n, U32.shrn(Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), 1n+K), (Rd.mcnt(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)) - Arr.AR.A.at(dl, Lt, s) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.rf_loop(512n, D.Rf{D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU)}, dist, 0)}, D.rich(dist, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))))},
    Equal.cong(D.Br, D.Hd, b => D.hr_at(b, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.rf_loop(512n, D.Rf{D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU)}, dist, 0)}, dist), D.br_ready(D.Br{Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt}, 15), D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), n, Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), Rd.mcnt(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc))}, Equal.trans(D.Br, D.br_ready(D.Br{Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt}, 15), Rd.MBr(d, rs, n, Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), n, Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), Rd.mcnt(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc))}, r0, r1)),
    h)

# a literal or the end of block is its own payload
def rich.lit(+b: U32, +h: {Nat.is_lt(U32.to_nat(b), 257n) == True{} : Bool}) -> {D.rich(False{}, b) == b : U32}:
  +M = U32.sub(Arr.AR.A.pow(26n), 1)
  +hu = Equal.trans(Bool, U32.is_lt(b, 257), Nat.is_lt(U32.to_nat(b), 257n), True{}, Arr.AR.u32.lt(b, 257), h)
  +hm = Equal.trans(Nat, U32.to_nat(M), U32.to_nat(U32.sub(Arr.AR.A.pow(26n), 1)), Arr.AR.M(26n), {==}, Arr.AR.msub(26n, Arr.AR.A.pow(26n), Arr.AR.pow.val(26n, {==})))
  +hi = B.toP2(U32.to_nat(b), 9n, 26n, Arr.BP.lt.trans(U32.to_nat(b), 257n, S.p2(9n), h, {==}), {==})
  +em = Nt.uinj(U32.and(b, M), b, Arr.AR.u32.mask(b, M, 26n, hm, hi))
  Equal.trans(U32, U32.and(D.pick(U32.is_lt(b, 257), b, (4096 .|. (D.len_extra((b - 257 : U32)) << 9n) .|. D.len_base((b - 257 : U32)) : U32)), 67108863), U32.and(b, 67108863), b,
    Equal.cong(Bool, U32, c => U32.and(D.pick(c, b, (4096 .|. (D.len_extra((b - 257 : U32)) << 9n) .|. D.len_base((b - 257 : U32)) : U32)), 67108863), U32.is_lt(b, 257), True{}, hu),
    Equal.trans(U32, U32.and(b, 67108863), U32.and(b, M), b, {==}, em))
