# compress reads only the bytes it is given, part 1: the words of a packed
# list do not depend on the tree's depth (W.at), so a chunk copy of them
# (chunks.bend's cpT) and the batch's chunk records (chunks.bend's blD) are
# the same at any two depths that hold the copied words.
import Base
import ../../deflate/proof/array.bend as Arr
import ../../deflate/proof/packed.bend as Pk
import ../../deflate/proof/link.bend as Lk
import ../../deflate/proof/chunks.bend as C
import ../../deflate/deflate.bend as D

# Words of a packed list
# ----------------------

# a put at i read at q, at two depths: the same when the written words are
# and the old words at q are
def W.c(c: Bool, +q: Nat, +i: Nat, +ec: {Nat.is_eq(q, i) == c : Bool}, +D1: Nat, +D2: Nat, +t1: Arr.D.BT, +t2: Arr.D.BT, +v1: U32, +v2: U32, +p1: {Arr.AR.perf(D1, t1) == True{} : Bool}, +p2: {Arr.AR.perf(D2, t2) == True{} : Bool}, +hq1: {Nat.is_lt(q, Arr.AR.P2(D1)) == True{} : Bool}, +hq2: {Nat.is_lt(q, Arr.AR.P2(D2)) == True{} : Bool}, +hi1: {Nat.is_lt(i, Arr.AR.P2(D1)) == True{} : Bool}, +hi2: {Nat.is_lt(i, Arr.AR.P2(D2)) == True{} : Bool}, +ev: {v1 == v2 : U32}, +eo: {Arr.AR.A.at(D1, t1, q) == Arr.AR.A.at(D2, t2, q) : U32}) -> {Arr.AR.A.at(D1, Arr.AR.A.put(D1, t1, i, v1), q) == Arr.AR.A.at(D2, Arr.AR.A.put(D2, t2, i, v2), q) : U32}:
  match c:
    case True{}:
      +e = Pk.eq.true(q, i, ec)
      +a1 = Equal.trans(U32, Arr.AR.A.at(D1, Arr.AR.A.put(D1, t1, i, v1), q), Arr.AR.A.at(D1, Arr.AR.A.put(D1, t1, i, v1), i), v1, Equal.cong(Nat, U32, z => Arr.AR.A.at(D1, Arr.AR.A.put(D1, t1, i, v1), z), q, i, e), Arr.AR.at.put.same(D1, t1, i, v1, p1))
      +a2 = Equal.trans(U32, Arr.AR.A.at(D2, Arr.AR.A.put(D2, t2, i, v2), q), Arr.AR.A.at(D2, Arr.AR.A.put(D2, t2, i, v2), i), v2, Equal.cong(Nat, U32, z => Arr.AR.A.at(D2, Arr.AR.A.put(D2, t2, i, v2), z), q, i, e), Arr.AR.at.put.same(D2, t2, i, v2, p2))
      Equal.trans(U32, Arr.AR.A.at(D1, Arr.AR.A.put(D1, t1, i, v1), q), v2, Arr.AR.A.at(D2, Arr.AR.A.put(D2, t2, i, v2), q), Equal.trans(U32, Arr.AR.A.at(D1, Arr.AR.A.put(D1, t1, i, v1), q), v1, v2, a1, ev), Equal.sym(U32, Arr.AR.A.at(D2, Arr.AR.A.put(D2, t2, i, v2), q), v2, a2))
    case False{}:
      +o1 = Arr.AR.at.put.other(D1, t1, i, q, v1, p1, hi1, hq1, ec)
      +o2 = Arr.AR.at.put.other(D2, t2, i, q, v2, p2, hi2, hq2, ec)
      Equal.trans(U32, Arr.AR.A.at(D1, Arr.AR.A.put(D1, t1, i, v1), q), Arr.AR.A.at(D2, t2, q), Arr.AR.A.at(D2, Arr.AR.A.put(D2, t2, i, v2), q), Equal.trans(U32, Arr.AR.A.at(D1, Arr.AR.A.put(D1, t1, i, v1), q), Arr.AR.A.at(D1, t1, q), Arr.AR.A.at(D2, t2, q), o1, eo), Equal.sym(U32, Arr.AR.A.at(D2, Arr.AR.A.put(D2, t2, i, v2), q), Arr.AR.A.at(D2, t2, q), o2))

# Exported: word q of a packed list is the same at two depths whose trees
# hold the list and the word
def W.at(rs: List<&2, U32>, +D1: Nat, +D2: Nat, +q: Nat, +hq1: {Nat.is_lt(q, Arr.AR.P2(D1)) == True{} : Bool}, +hq2: {Nat.is_lt(q, Arr.AR.P2(D2)) == True{} : Bool}, +hl1: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(D1)) == True{} : Bool}, +hl2: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(D2)) == True{} : Bool}) -> {Arr.AR.A.at(D1, Pk.packr(D1, rs), q) == Arr.AR.A.at(D2, Pk.packr(D2, rs), q) : U32}:
  match rs:
    case Nil{}:
      Equal.trans(U32, Arr.AR.A.at(D1, Pk.Zt(D1), q), 0, Arr.AR.A.at(D2, Pk.Zt(D2), q), Pk.Zt.at(D1, q), Equal.sym(U32, Arr.AR.A.at(D2, Pk.Zt(D2), q), 0, Pk.Zt.at(D2, q)))
    case Con{+b, +r}:
      +n = Pk.lenn(r)
      +i = Pk.q4(n)
      +hr1 = Pk.lt.pred(n, Lk.Bd(D1), hl1)
      +hr2 = Pk.lt.pred(n, Lk.Bd(D2), hl2)
      +hi1 = Pk.q4.lt(n, Arr.AR.P2(D1), hr1)
      +hi2 = Pk.q4.lt(n, Arr.AR.P2(D2), hr2)
      +sh = U32.shln(U32.and(b, 255), U32.to_nat(U32.shln(Pk.c4(Pk.r4(n)), 3n)))
      +ev = Equal.cong(U32, U32, z => U32.or(z, sh), Arr.AR.A.at(D1, Pk.packr(D1, r), i), Arr.AR.A.at(D2, Pk.packr(D2, r), i), W.at(r, D1, D2, i, hi1, hi2, hr1, hr2))
      W.c(Nat.is_eq(q, i), q, i, {==}, D1, D2, Pk.packr(D1, r), Pk.packr(D2, r), U32.or(Arr.AR.A.at(D1, Pk.packr(D1, r), i), sh), U32.or(Arr.AR.A.at(D2, Pk.packr(D2, r), i), sh), Pk.packr.perf(D1, r), Pk.packr.perf(D2, r), hq1, hq2, hi1, hi2, ev, W.at(r, D1, D2, q, hq1, hq2, hr1, hr2))

# Copies
# ------

# i + (1 + p) <= P: (1 + i) + p <= P
def sh1(+i: Nat, +p: Nat, +P: Nat, h: {Nat.is_lt(Nat.add(i, 1n+p), 1n+P) == True{} : Bool}) -> {Nat.is_lt(Nat.add(1n+i, p), 1n+P) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(1n+Nat.add(i, p), 1n+P), Nat.is_lt(Nat.add(i, 1n+p), 1n+P), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+P), 1n+Nat.add(i, p), Nat.add(i, 1n+p), Equal.sym(Nat, Nat.add(i, 1n+p), 1n+Nat.add(i, p), Arr.C4.Nat.add_succ(i, p))), h)

# Exported: n words copied from word i of a packed list are the same at two
# depths holding the list and the words
def cpT.eq(n: Nat, +D1: Nat, +D2: Nat, +rs: List<&2, U32>, +hl1: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(D1)) == True{} : Bool}, +hl2: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(D2)) == True{} : Bool}, +dd: Nat, +Dt: Arr.D.BT, +i: Nat, +j: Nat, +h1: {Nat.is_lt(Nat.add(i, n), 1n+Arr.AR.P2(D1)) == True{} : Bool}, +h2: {Nat.is_lt(Nat.add(i, n), 1n+Arr.AR.P2(D2)) == True{} : Bool}) -> {C.cpT(n, D1, Pk.packr(D1, rs), dd, Dt, i, j) == C.cpT(n, D2, Pk.packr(D2, rs), dd, Dt, i, j) : Arr.D.BT}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +S1 = Pk.packr(D1, rs)
      +S2 = Pk.packr(D2, rs)
      +ea = W.at(rs, D1, D2, i, C.lt.of.add(i, p, Arr.AR.P2(D1), h1), C.lt.of.add(i, p, Arr.AR.P2(D2), h2), hl1, hl2)
      +e1 = Equal.cong(U32, Arr.D.BT, z => C.cpT(p, D1, S1, dd, Arr.AR.A.put(dd, Dt, j, z), 1n+i, 1n+j), Arr.AR.A.at(D1, S1, i), Arr.AR.A.at(D2, S2, i), ea)
      +e2 = cpT.eq(p, D1, D2, rs, hl1, hl2, dd, Arr.AR.A.put(dd, Dt, j, Arr.AR.A.at(D2, S2, i)), 1n+i, 1n+j, sh1(i, p, Arr.AR.P2(D1), h1), sh1(i, p, Arr.AR.P2(D2), h2))
      Equal.trans(Arr.D.BT, C.cpT(p, D1, S1, dd, Arr.AR.A.put(dd, Dt, j, Arr.AR.A.at(D1, S1, i)), 1n+i, 1n+j), C.cpT(p, D1, S1, dd, Arr.AR.A.put(dd, Dt, j, Arr.AR.A.at(D2, S2, i)), 1n+i, 1n+j), C.cpT(p, D2, S2, dd, Arr.AR.A.put(dd, Dt, j, Arr.AR.A.at(D2, S2, i)), 1n+i, 1n+j), e1, e2)

# Exported: the batch's chunk records are the same at two depths when both
# hold every chunk's copy (okD)
def blD.eq(m: Nat, +acc: List<&2, C.CqD>, +k: U32, +count: U32, +dict: U32, +n: U32, +final: Bool, +D1: Nat, +D2: Nat, +rs: List<&2, U32>, +hl1: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(D1)) == True{} : Bool}, +hl2: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(D2)) == True{} : Bool}, +Q: Nat, +ok1: {C.okD(m, k, dict, n, D1, Q) == True{} : Bool}, +ok2: {C.okD(m, k, dict, n, D2, Q) == True{} : Bool}) -> {C.blD(m, acc, k, count, dict, n, final, D1, Pk.packr(D1, rs)) == C.blD(m, acc, k, count, dict, n, final, D2, Pk.packr(D2, rs)) : List<&2, C.CqD>}:
  match m:
    case 0n:
      {==}
    case 1n+(+p):
      +NW = U32.to_nat((((C.ce(dict, n, k) - C.cb(dict, k) + 3) >> 2n) + 3 : U32))
      +I = U32.to_nat((C.cb(dict, k) >> 2n : U32))
      +B = Nat.is_lt(Nat.add(U32.to_nat(0), NW), 1n+Q)
      +a1 = Arr.BP.and.l(Nat.is_lt(Nat.add(I, NW), 1n+Arr.AR.P2(D1)), B, Arr.BP.and.l(Bool.and(Nat.is_lt(Nat.add(I, NW), 1n+Arr.AR.P2(D1)), B), C.okD(p, (k - 1 : U32), dict, n, D1, Q), ok1))
      +a2 = Arr.BP.and.l(Nat.is_lt(Nat.add(I, NW), 1n+Arr.AR.P2(D2)), B, Arr.BP.and.l(Bool.and(Nat.is_lt(Nat.add(I, NW), 1n+Arr.AR.P2(D2)), B), C.okD(p, (k - 1 : U32), dict, n, D2, Q), ok2))
      +r1 = Arr.BP.and.r(Bool.and(Nat.is_lt(Nat.add(I, NW), 1n+Arr.AR.P2(D1)), B), C.okD(p, (k - 1 : U32), dict, n, D1, Q), ok1)
      +r2 = Arr.BP.and.r(Bool.and(Nat.is_lt(Nat.add(I, NW), 1n+Arr.AR.P2(D2)), B), C.okD(p, (k - 1 : U32), dict, n, D2, Q), ok2)
      +T1 = C.cpT(NW, D1, Pk.packr(D1, rs), 17n, Pk.Zt(17n), I, U32.to_nat(0))
      +T2 = C.cpT(NW, D2, Pk.packr(D2, rs), 17n, Pk.Zt(17n), I, U32.to_nat(0))
      +ec = cpT.eq(NW, D1, D2, rs, hl1, hl2, 17n, Pk.Zt(17n), I, U32.to_nat(0), a1, a2)
      +e1 = Equal.cong(Arr.D.BT, List<&2, C.CqD>, z => C.blD(p, Con{C.CLeafD{C.CkD{z, (C.cs(dict, k) - C.cb(dict, k) : U32), (C.ce(dict, n, k) - C.cb(dict, k) : U32), C.cd(dict, k), final && U32.is_eq((k + 1 : U32), count)}}, acc}, (k - 1 : U32), count, dict, n, final, D1, Pk.packr(D1, rs)), T1, T2, ec)
      +e2 = blD.eq(p, Con{C.CLeafD{C.CkD{T2, (C.cs(dict, k) - C.cb(dict, k) : U32), (C.ce(dict, n, k) - C.cb(dict, k) : U32), C.cd(dict, k), final && U32.is_eq((k + 1 : U32), count)}}, acc}, (k - 1 : U32), count, dict, n, final, D1, D2, rs, hl1, hl2, Q, r1, r2)
      Equal.trans(List<&2, C.CqD>, C.blD(p, Con{C.CLeafD{C.CkD{T1, (C.cs(dict, k) - C.cb(dict, k) : U32), (C.ce(dict, n, k) - C.cb(dict, k) : U32), C.cd(dict, k), final && U32.is_eq((k + 1 : U32), count)}}, acc}, (k - 1 : U32), count, dict, n, final, D1, Pk.packr(D1, rs)), C.blD(p, Con{C.CLeafD{C.CkD{T2, (C.cs(dict, k) - C.cb(dict, k) : U32), (C.ce(dict, n, k) - C.cb(dict, k) : U32), C.cd(dict, k), final && U32.is_eq((k + 1 : U32), count)}}, acc}, (k - 1 : U32), count, dict, n, final, D1, Pk.packr(D1, rs)), C.blD(p, Con{C.CLeafD{C.CkD{T2, (C.cs(dict, k) - C.cb(dict, k) : U32), (C.ce(dict, n, k) - C.cb(dict, k) : U32), C.cd(dict, k), final && U32.is_eq((k + 1 : U32), count)}}, acc}, (k - 1 : U32), count, dict, n, final, D2, Pk.packr(D2, rs)), e1, e2)
