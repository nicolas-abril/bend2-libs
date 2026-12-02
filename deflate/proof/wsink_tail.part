
# four bytes more: the word's history
def W4(+v: U32, +H: List<&2, Sk.SEv>) -> List<&2, Sk.SEv>:
  Con{Sk.EvB{By.byte3(v)}, Con{Sk.EvB{By.byte2(v)}, Con{Sk.EvB{By.byte1(v)}, Con{Sk.EvB{By.byte0(v)}, H}}}}

def WTH(+d0: Nat, +H: List<&2, Sk.SEv>, +v: U32, +hw: {Sk.wf(d0, H) == True{} : Bool}, +hq: {Nat.is_lt(Pk.q4(Sk.hn(H)), Arr.AR.P2(Sk.dep(d0, H))) == True{} : Bool}, +hq1: {Nat.is_lt(1n+Pk.q4(Sk.hn(H)), Arr.AR.P2(Sk.dep(d0, H))) == True{} : Bool}) -> {Wt.RW(Sk.dep(d0, H), Sk.tree(d0, H), Pk.q4(Sk.hn(H)), Pk.r4(Sk.hn(H)), v) == Sk.tree(d0, W4(v, H)) : Arr.D.BT}:
  Equal.sym(Arr.D.BT, Wt.Mw(Sk.dep(d0, H), Sk.tree(d0, H), Sk.hn(H), v), Wt.RW(Sk.dep(d0, H), Sk.tree(d0, H), Pk.q4(Sk.hn(H)), Pk.r4(Sk.hn(H)), v), WTR(d0, H, v, hw, hq, hq1, Pk.r4(Sk.hn(H)), {==}))

# p + 4, for p below 2^32 - 16
def add4(+p: U32, +n: Nat, +hp: {U32.to_nat(p) == n : Nat}, +U: Nat, +eU: {U == Arr.C4.Nat.up(32n, 1n) : Nat}, +hU: {Nat.is_lt(Nat.add(16n, n), U) == True{} : Bool}) -> {U32.to_nat((p + 4 : U32)) == 4n+n : Nat}:
  +e1 = Equal.trans(Nat, Nat.add(U32.to_nat(p), U32.to_nat(4)), Nat.add(n, 4n), 4n+n, Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(4)), U32.to_nat(p), n, hp), Arr.C4.Nat.add_comm(n, 4n))
  +hb = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(p), U32.to_nat(4)), U), Nat.is_lt(4n+n, U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U), Nat.add(U32.to_nat(p), U32.to_nat(4)), 4n+n, e1), Sk.lt.k(12n, 4n+n, U, hU))
  Equal.trans(Nat, U32.to_nat((p + 4 : U32)), Nat.add(U32.to_nat(p), U32.to_nat(4)), 4n+n, Arr.BP.U.add(p, 4, Sk.to32(Nat.add(U32.to_nat(p), U32.to_nat(4)), U, eU, hb)), e1)

# the room reserve(4) asks for, in words: 4 + q4 (4 + n)
def need4(+p: U32, +n: Nat, +hp: {U32.to_nat(p) == n : Nat}, +U: Nat, +eU: {U == Arr.C4.Nat.up(32n, 1n) : Nat}, +hU: {Nat.is_lt(Nat.add(16n, n), U) == True{} : Bool}) -> {U32.to_nat(Sk.room.N((p + 4 : U32))) == 4n+Pk.q4(4n+n) : Nat}:
  +hp4 = add4(p, n, hp, U, eU, hU)
  +S = U32.shrn((p + 4 : U32), 2n)
  +s1 = Equal.trans(Nat, U32.to_nat(S), Pk.q4(U32.to_nat((p + 4 : U32))), Pk.q4(4n+n), Pk.idx.q((p + 4 : U32)), Equal.cong(Nat, Nat, z => Pk.q4(z), U32.to_nat((p + 4 : U32)), 4n+n, hp4))
  +s2 = Equal.trans(Nat, Nat.add(U32.to_nat(S), U32.to_nat(4)), Nat.add(Pk.q4(4n+n), 4n), 4n+Pk.q4(4n+n), Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(4)), U32.to_nat(S), Pk.q4(4n+n), s1), Arr.C4.Nat.add_comm(Pk.q4(4n+n), 4n))
  +b2 = Arr.BP.lt.trans(5n+Pk.q4(n), 6n+n, U, Sk.q4.le(n), Sk.lt.k(10n, 6n+n, U, hU))
  +hb = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(S), U32.to_nat(4)), U), Nat.is_lt(4n+Pk.q4(4n+n), U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U), Nat.add(U32.to_nat(S), U32.to_nat(4)), 4n+Pk.q4(4n+n), s2), b2)
  Equal.trans(Nat, U32.to_nat((S + 4 : U32)), Nat.add(U32.to_nat(S), U32.to_nat(4)), 4n+Pk.q4(4n+n), Arr.BP.U.add(S, 4, Sk.to32(Nat.add(U32.to_nat(S), U32.to_nat(4)), U, eU, hb)), s2)

def need4.fit(+p: U32, +n: Nat, +hp: {U32.to_nat(p) == n : Nat}, +dm: Nat, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(16n, n), Lk.Bd(dm)) == True{} : Bool}) -> {Nat.is_lt(Arr.AR.P2(dm), U32.to_nat(Sk.room.N((p + 4 : U32)))) == False{} : Bool}:
  +nq = need4(p, n, hp, Arr.C4.Nat.up(32n, 1n), {==}, Sk.up32.bd(dm, n, hdm30, hB))
  +f = Sk.le.nlt(5n+Pk.q4(n), Arr.AR.P2(dm), Pk.q4.lt(Nat.add(16n, n), Arr.AR.P2(dm), hB))
  Equal.trans(Bool, Nat.is_lt(Arr.AR.P2(dm), U32.to_nat(Sk.room.N((p + 4 : U32)))), Nat.is_lt(Arr.AR.P2(dm), 5n+Pk.q4(n)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Arr.AR.P2(dm), z), U32.to_nat(Sk.room.N((p + 4 : U32))), 4n+Pk.q4(4n+n), nq), f)

def put4.G(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +dm: Nat, +hi: {Sk.inv(d0, h, C, p, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(16n, Sk.hn(h)), Lk.Bd(dm)) == True{} : Bool}) -> {Nat.is_lt(Arr.AR.P2(Sk.dep(d0, Sk.rmH(d0, h, C, (p + 4 : U32)))), 5n+Pk.q4(Sk.hn(h))) == False{} : Bool}:
  +n = Sk.hn(h)
  +hp = Sk.inv.p(d0, h, C, p, dm, hi)
  +d2 = Sk.dep(d0, Sk.rmH(d0, h, C, (p + 4 : U32)))
  +nq = need4(p, n, hp, Arr.C4.Nat.up(32n, 1n), {==}, Sk.up32.bd(dm, n, hdm30, hB))
  +G = Sk.RM.room(d0, h, C, p, (p + 4 : U32), dm, hi, Sk.lt.k(2n, dm, 32n, hdm30), need4.fit(p, n, hp, dm, hdm30, hB))
  Equal.trans(Bool, Nat.is_lt(Arr.AR.P2(d2), 5n+Pk.q4(n)), Nat.is_lt(Arr.AR.P2(d2), U32.to_nat(Sk.room.N((p + 4 : U32)))), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Arr.AR.P2(d2), z), 5n+Pk.q4(n), U32.to_nat(Sk.room.N((p + 4 : U32))), Equal.sym(Nat, U32.to_nat(Sk.room.N((p + 4 : U32))), 4n+Pk.q4(4n+n), nq)), G)

# bw_word's write: reserve four bytes, then the word as four bytes
def put_word.ok(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +dm: Nat, +v: U32, +hi: {Sk.inv(d0, h, C, p, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(16n, Sk.hn(h)), Lk.Bd(dm)) == True{} : Bool}) -> {Words.put_word_at(Words.reserve(Words.Sink{Arr.AR.toArr(Sk.tree(d0, h)), C, p}, 4), v) == Words.Sink{Arr.AR.toArr(Sk.tree(d0, W4(v, Sk.rmH(d0, h, C, (p + 4 : U32))))), Sk.rmC(C, (p + 4 : U32)), (p + 4 : U32)} : Words.Sink}:
  +n = Sk.hn(h)
  +hp = Sk.inv.p(d0, h, C, p, dm, hi)
  +hdm32 = Sk.lt.k(2n, dm, 32n, hdm30)
  +hneed = need4.fit(p, n, hp, dm, hdm30, hB)
  +H2 = Sk.rmH(d0, h, C, (p + 4 : U32))
  +C2 = Sk.rmC(C, (p + 4 : U32))
  +d2 = Sk.dep(d0, H2)
  +hi2 = Sk.RM.inv(d0, h, C, p, (p + 4 : U32), dm, hi, hdm32, hneed)
  +G = put4.G(d0, h, C, p, dm, hi, hdm30, hB)
  +eb = Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), Sk.hrs(H2), Sk.hrs(h), Sk.rm.bytes(d0, h, C, (p + 4 : U32)))
  +hq0 = Sk.lt.ge(Pk.q4(n), 5n+Pk.q4(n), Arr.AR.P2(d2), Sk.lt.addk(4n, Pk.q4(n)), G)
  +hq10 = Sk.lt.ge(1n+Pk.q4(n), 5n+Pk.q4(n), Arr.AR.P2(d2), Sk.lt.addk(3n, 1n+Pk.q4(n)), G)
  +hq = Equal.trans(Bool, Nat.is_lt(Pk.q4(Sk.hn(H2)), Arr.AR.P2(d2)), Nat.is_lt(Pk.q4(n), Arr.AR.P2(d2)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Pk.q4(z), Arr.AR.P2(d2)), Sk.hn(H2), n, eb), hq0)
  +hq1 = Equal.trans(Bool, Nat.is_lt(1n+Pk.q4(Sk.hn(H2)), Arr.AR.P2(d2)), Nat.is_lt(1n+Pk.q4(n), Arr.AR.P2(d2)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(1n+Pk.q4(z), Arr.AR.P2(d2)), Sk.hn(H2), n, eb), hq10)
  +hd2 = Sk.le.lt(d2, dm, 32n, Sk.inv.d(d0, H2, C2, p, dm, hi2), hdm32)
  +eR = Sk.RM(d0, h, C, p, (p + 4 : U32), dm, hi, hdm32, hneed)
  +pw = Wt.PW(d2, Sk.tree(d0, H2), Sk.tree.perf(d0, H2), hd2, C2, p, Sk.hn(H2), Sk.inv.p(d0, H2, C2, p, dm, hi2), v, hq, hq1)
  +wt = WTH(d0, H2, v, Sk.inv.w(d0, H2, C2, p, dm, hi2), hq, hq1)
  Equal.trans(Words.Sink, Words.put_word_at(Words.ob_room(Arr.AR.toArr(Sk.tree(d0, h)), C, p, (p + 4 : U32)), v), Words.put_word_at(Words.Sink{Arr.AR.toArr(Sk.tree(d0, H2)), C2, p}, v), Words.Sink{Arr.AR.toArr(Sk.tree(d0, W4(v, H2))), C2, (p + 4 : U32)},
    Equal.cong(Words.Sink, Words.Sink, s => Words.put_word_at(s, v), Words.ob_room(Arr.AR.toArr(Sk.tree(d0, h)), C, p, (p + 4 : U32)), Words.Sink{Arr.AR.toArr(Sk.tree(d0, H2)), C2, p}, eR),
    Equal.trans(Words.Sink, Words.put_word_at(Words.Sink{Arr.AR.toArr(Sk.tree(d0, H2)), C2, p}, v), Words.Sink{Arr.AR.toArr(Wt.RW(d2, Sk.tree(d0, H2), Pk.q4(Sk.hn(H2)), Pk.r4(Sk.hn(H2)), v)), C2, (p + 4 : U32)}, Words.Sink{Arr.AR.toArr(Sk.tree(d0, W4(v, H2))), C2, (p + 4 : U32)}, pw,
      Equal.cong(Arr.D.BT, Words.Sink, t => Words.Sink{Arr.AR.toArr(t), C2, (p + 4 : U32)}, Wt.RW(d2, Sk.tree(d0, H2), Pk.q4(Sk.hn(H2)), Pk.r4(Sk.hn(H2)), v), Sk.tree(d0, W4(v, H2)), wt)))

def put_word.inv(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +dm: Nat, +v: U32, +hi: {Sk.inv(d0, h, C, p, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(16n, Sk.hn(h)), Lk.Bd(dm)) == True{} : Bool}) -> {Sk.inv(d0, W4(v, Sk.rmH(d0, h, C, (p + 4 : U32))), Sk.rmC(C, (p + 4 : U32)), (p + 4 : U32), dm) == True{} : Bool}:
  +n = Sk.hn(h)
  +hp = Sk.inv.p(d0, h, C, p, dm, hi)
  +hdm32 = Sk.lt.k(2n, dm, 32n, hdm30)
  +hneed = need4.fit(p, n, hp, dm, hdm30, hB)
  +H2 = Sk.rmH(d0, h, C, (p + 4 : U32))
  +C2 = Sk.rmC(C, (p + 4 : U32))
  +d2 = Sk.dep(d0, H2)
  +hi2 = Sk.RM.inv(d0, h, C, p, (p + 4 : U32), dm, hi, hdm32, hneed)
  +G = put4.G(d0, h, C, p, dm, hi, hdm30, hB)
  +eb = Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), Sk.hrs(h), Sk.hrs(H2), Equal.sym(List<&2, U32>, Sk.hrs(H2), Sk.hrs(h), Sk.rm.bytes(d0, h, C, (p + 4 : U32))))
  +hp4 = Equal.trans(Nat, U32.to_nat((p + 4 : U32)), 4n+n, 4n+Sk.hn(H2), add4(p, n, hp, Arr.C4.Nat.up(32n, 1n), {==}, Sk.up32.bd(dm, n, hdm30, hB)), Equal.cong(Nat, Nat, z => 4n+z, n, Sk.hn(H2), eb))
  +Q : Nat = 1n+Pk.q4(4n+n)
  +g1 = Sk.gel2(Arr.AR.P2(d2), 3n, Q, G)
  +hdd = Equal.trans(Bool, Nat.is_lt(Nat.double(Nat.double(Arr.AR.P2(d2))), Nat.double(Nat.double(Q))), Nat.is_lt(Nat.double(Arr.AR.P2(d2)), Nat.double(Q)), False{}, Arr.BP.dbl.lt(Nat.double(Arr.AR.P2(d2)), Nat.double(Q)),
    Equal.trans(Bool, Nat.is_lt(Nat.double(Arr.AR.P2(d2)), Nat.double(Q)), Nat.is_lt(Arr.AR.P2(d2), Q), False{}, Arr.BP.dbl.lt(Arr.AR.P2(d2), Q), g1))
  +hw4 = Sk.lt.ge(4n+n, Nat.double(Nat.double(Q)), Lk.Bd(d2), Sk.q4.up(4n+n), hdd)
  +hw4b = Equal.trans(Bool, Nat.is_lt(4n+Sk.hn(H2), Lk.Bd(d2)), Nat.is_lt(4n+n, Lk.Bd(d2)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(4n+z, Lk.Bd(d2)), Sk.hn(H2), n, Equal.sym(Nat, n, Sk.hn(H2), eb)), hw4)
  +hw3 = Pk.lt.pred(3n+Sk.hn(H2), Lk.Bd(d2), hw4b)
  +hw2 = Pk.lt.pred(2n+Sk.hn(H2), Lk.Bd(d2), hw3)
  +hw1 = Pk.lt.pred(1n+Sk.hn(H2), Lk.Bd(d2), hw2)
  +wH = Sk.inv.w(d0, H2, C2, p, dm, hi2)
  +w1 = Arr.BP.and.mk(Nat.is_lt(1n+Sk.hn(H2), Lk.Bd(d2)), Sk.wf(d0, H2), hw1, wH)
  +w2 = Arr.BP.and.mk(Nat.is_lt(2n+Sk.hn(H2), Lk.Bd(d2)), Sk.wf(d0, Con{Sk.EvB{By.byte0(v)}, H2}), hw2, w1)
  +w3 = Arr.BP.and.mk(Nat.is_lt(3n+Sk.hn(H2), Lk.Bd(d2)), Sk.wf(d0, Con{Sk.EvB{By.byte1(v)}, Con{Sk.EvB{By.byte0(v)}, H2}}), hw3, w2)
  +w4 = Arr.BP.and.mk(Nat.is_lt(4n+Sk.hn(H2), Lk.Bd(d2)), Sk.wf(d0, Con{Sk.EvB{By.byte2(v)}, Con{Sk.EvB{By.byte1(v)}, Con{Sk.EvB{By.byte0(v)}, H2}}}), hw4b, w3)
  Sk.inv.mk(d0, W4(v, H2), C2, (p + 4 : U32), dm, Sk.inv.C(d0, H2, C2, p, dm, hi2), hp4, Sk.inv.d(d0, H2, C2, p, dm, hi2), w4)
