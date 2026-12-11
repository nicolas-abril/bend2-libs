# The input window grown (window.bend's grow_in; gzip-frame's reader grows
# its input window when a member's header does not fit it): the bytes rs
# (most recent first) packed at depth d, their q4(|rs| + 3) words copied
# into a fresh array of 2^(1+d) words, are rs packed at depth 1 + d
# (GROW). Through Sk.pre (a tree's first k leaves, then zeros): CPL (the
# copy loop puts the first k leaves into the first half), PL/PZ (the
# leaves of pre), PREK (a packed list's words past its end are zero, so
# its first q4(|rs| + 3) leaves are all of it) and PK2 (packing at depth
# 1 + d is packing at depth d, then zeros).
import Base
import ../window.bend as W
import ../deflate.bend as D
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ./sink.bend as Sk
import ./wout.bend as Wo

# Nat facts
# ---------

# P at most N: N - S at least P - S
def SUBM(P: Nat, N: Nat, S: Nat, +h: {Nat.is_lt(N, P) == False{} : Bool}) -> {Nat.is_lt(Nat.sub(N, S), Nat.sub(P, S)) == False{} : Bool}:
  match P N S:
    case 0n m t:
      Nt.lt0(Nat.sub(m, t))
    case 1n+(+p) 0n t:
      Arr.C1.Bool.clash.tf({Nat.is_lt(Nat.sub(0n, t), Nat.sub(1n+p, t)) == False{} : Bool}, h)
    case 1n+(+p) 1n+(+m) 0n:
      h
    case 1n+(+p) 1n+(+m) 1n+(+t):
      SUBM(p, m, t, h)

# P at most j below k: j - P below k - P
def SLT(j: Nat, k: Nat, P: Nat, +hP: {Nat.is_lt(j, P) == False{} : Bool}, +h: {Nat.is_lt(j, k) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(j, P), Nat.sub(k, P)) == True{} : Bool}:
  match j k P:
    case 0n 0n P:
      Arr.C1.Bool.clash.ft({Nat.is_lt(Nat.sub(0n, P), Nat.sub(0n, P)) == True{} : Bool}, h)
    case 0n 1n+(+q) 0n:
      {==}
    case 0n 1n+(+q) 1n+(+p):
      Arr.C1.Bool.clash.tf({Nat.is_lt(Nat.sub(0n, 1n+p), Nat.sub(1n+q, 1n+p)) == True{} : Bool}, hP)
    case 1n+(+i) 0n P:
      Arr.C1.Bool.clash.ft({Nat.is_lt(Nat.sub(1n+i, P), Nat.sub(0n, P)) == True{} : Bool}, h)
    case 1n+(+i) 1n+(+q) 0n:
      h
    case 1n+(+i) 1n+(+q) 1n+(+p):
      SLT(i, q, p, hP, h)

# The leaves of pre
# -----------------

# Exported: past k, pre's leaves are zero
def PZ(+d: Nat, +t: Arr.D.BT, +k: Nat, +j: Nat, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hj: {Nat.is_lt(j, Arr.AR.P2(d)) == True{} : Bool}, +hk: {Nat.is_lt(j, k) == False{} : Bool}, c: Bool, +ec: {Nat.is_lt(j, Arr.AR.H(d)) == c : Bool}) -> {Arr.AR.A.at(d, Sk.pre(d, t, k), j) == 0 : U32}:
  match d t:
    case 0n Arr.BTL{+x}:
      match j:
        case 0n:
          Equal.cong(Bool, U32, b => Bool.pick(U32, b, x, 0), Nat.is_lt(0n, k), False{}, hk)
        case 1n+(+i):
          Nt.clash.lt0({Arr.AR.A.at(0n, Sk.pre(0n, Arr.BTL{x}, k), 1n+i) == 0 : U32}, i, hj)
    case 0n Arr.BTN{+l, +r}:
      Arr.C1.Bool.clash.ft({Arr.AR.A.at(0n, Sk.pre(0n, Arr.BTN{l, r}, k), j) == 0 : U32}, h)
    case 1n+(+e) Arr.BTL{+x}:
      Arr.C1.Bool.clash.ft({Arr.AR.A.at(1n+e, Sk.pre(1n+e, Arr.BTL{x}, k), j) == 0 : U32}, h)
    case 1n+(+e) Arr.BTN{+l, +r}:
      match c:
        case True{}:
          +P = Arr.AR.P2(e)
          +hl = Arr.BP.and.l(Arr.AR.perf(e, l), Arr.AR.perf(e, r), h)
          +hr = Arr.BP.and.r(Arr.AR.perf(e, l), Arr.AR.perf(e, r), h)
          Equal.trans(U32, Bool.pick(U32, Nat.is_lt(j, P), Arr.AR.A.at(e, Sk.pre(e, l, k), j), Arr.AR.A.at(e, Sk.pre(e, r, Nat.sub(k, P)), Nat.sub(j, P))), Arr.AR.A.at(e, Sk.pre(e, l, k), j), 0,
            Equal.cong(Bool, U32, z => Bool.pick(U32, z, Arr.AR.A.at(e, Sk.pre(e, l, k), j), Arr.AR.A.at(e, Sk.pre(e, r, Nat.sub(k, P)), Nat.sub(j, P))), Nat.is_lt(j, P), True{}, ec),
            PZ(e, l, k, j, hl, ec, hk, Nat.is_lt(j, Arr.AR.H(e)), {==}))
        case False{}:
          +P = Arr.AR.P2(e)
          +hl = Arr.BP.and.l(Arr.AR.perf(e, l), Arr.AR.perf(e, r), h)
          +hr = Arr.BP.and.r(Arr.AR.perf(e, l), Arr.AR.perf(e, r), h)
          +hj2 = Equal.trans(Bool, Nat.is_lt(j, Nat.add(P, P)), Nat.is_lt(j, Nat.double(P)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(j, z), Nat.add(P, P), Nat.double(P), Equal.sym(Nat, Nat.double(P), Nat.add(P, P), Sk.dbl.add(P))), hj)
          Equal.trans(U32, Bool.pick(U32, Nat.is_lt(j, P), Arr.AR.A.at(e, Sk.pre(e, l, k), j), Arr.AR.A.at(e, Sk.pre(e, r, Nat.sub(k, P)), Nat.sub(j, P))), Arr.AR.A.at(e, Sk.pre(e, r, Nat.sub(k, P)), Nat.sub(j, P)), 0,
            Equal.cong(Bool, U32, z => Bool.pick(U32, z, Arr.AR.A.at(e, Sk.pre(e, l, k), j), Arr.AR.A.at(e, Sk.pre(e, r, Nat.sub(k, P)), Nat.sub(j, P))), Nat.is_lt(j, P), False{}, ec),
            PZ(e, r, Nat.sub(k, P), Nat.sub(j, P), hr, Sk.sublt(j, P, P, ec, hj2), SUBM(k, j, P, hk), Nat.is_lt(Nat.sub(j, P), Arr.AR.H(e)), {==}))

# Exported: below k, pre's leaves are the tree's
def PL(+d: Nat, +t: Arr.D.BT, +k: Nat, +j: Nat, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hj: {Nat.is_lt(j, Arr.AR.P2(d)) == True{} : Bool}, +hk: {Nat.is_lt(j, k) == True{} : Bool}, c: Bool, +ec: {Nat.is_lt(j, Arr.AR.H(d)) == c : Bool}) -> {Arr.AR.A.at(d, Sk.pre(d, t, k), j) == Arr.AR.A.at(d, t, j) : U32}:
  match d t:
    case 0n Arr.BTL{+x}:
      match j:
        case 0n:
          Equal.cong(Bool, U32, b => Bool.pick(U32, b, x, 0), Nat.is_lt(0n, k), True{}, hk)
        case 1n+(+i):
          Nt.clash.lt0({Arr.AR.A.at(0n, Sk.pre(0n, Arr.BTL{x}, k), 1n+i) == Arr.AR.A.at(0n, Arr.BTL{x}, 1n+i) : U32}, i, hj)
    case 0n Arr.BTN{+l, +r}:
      Arr.C1.Bool.clash.ft({Arr.AR.A.at(0n, Sk.pre(0n, Arr.BTN{l, r}, k), j) == Arr.AR.A.at(0n, Arr.BTN{l, r}, j) : U32}, h)
    case 1n+(+e) Arr.BTL{+x}:
      Arr.C1.Bool.clash.ft({Arr.AR.A.at(1n+e, Sk.pre(1n+e, Arr.BTL{x}, k), j) == Arr.AR.A.at(1n+e, Arr.BTL{x}, j) : U32}, h)
    case 1n+(+e) Arr.BTN{+l, +r}:
      match c:
        case True{}:
          +P = Arr.AR.P2(e)
          +hl = Arr.BP.and.l(Arr.AR.perf(e, l), Arr.AR.perf(e, r), h)
          +hr = Arr.BP.and.r(Arr.AR.perf(e, l), Arr.AR.perf(e, r), h)
          Equal.trans(U32, Bool.pick(U32, Nat.is_lt(j, P), Arr.AR.A.at(e, Sk.pre(e, l, k), j), Arr.AR.A.at(e, Sk.pre(e, r, Nat.sub(k, P)), Nat.sub(j, P))), Arr.AR.A.at(e, Sk.pre(e, l, k), j), Bool.pick(U32, Nat.is_lt(j, P), Arr.AR.A.at(e, l, j), Arr.AR.A.at(e, r, Nat.sub(j, P))),
            Equal.cong(Bool, U32, z => Bool.pick(U32, z, Arr.AR.A.at(e, Sk.pre(e, l, k), j), Arr.AR.A.at(e, Sk.pre(e, r, Nat.sub(k, P)), Nat.sub(j, P))), Nat.is_lt(j, P), True{}, ec),
            Equal.trans(U32, Arr.AR.A.at(e, Sk.pre(e, l, k), j), Arr.AR.A.at(e, l, j), Bool.pick(U32, Nat.is_lt(j, P), Arr.AR.A.at(e, l, j), Arr.AR.A.at(e, r, Nat.sub(j, P))),
              PL(e, l, k, j, hl, ec, hk, Nat.is_lt(j, Arr.AR.H(e)), {==}),
              Equal.sym(U32, Bool.pick(U32, Nat.is_lt(j, P), Arr.AR.A.at(e, l, j), Arr.AR.A.at(e, r, Nat.sub(j, P))), Arr.AR.A.at(e, l, j),
                Equal.cong(Bool, U32, z => Bool.pick(U32, z, Arr.AR.A.at(e, l, j), Arr.AR.A.at(e, r, Nat.sub(j, P))), Nat.is_lt(j, P), True{}, ec))))
        case False{}:
          +P = Arr.AR.P2(e)
          +hl = Arr.BP.and.l(Arr.AR.perf(e, l), Arr.AR.perf(e, r), h)
          +hr = Arr.BP.and.r(Arr.AR.perf(e, l), Arr.AR.perf(e, r), h)
          +hj2 = Equal.trans(Bool, Nat.is_lt(j, Nat.add(P, P)), Nat.is_lt(j, Nat.double(P)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(j, z), Nat.add(P, P), Nat.double(P), Equal.sym(Nat, Nat.double(P), Nat.add(P, P), Sk.dbl.add(P))), hj)
          Equal.trans(U32, Bool.pick(U32, Nat.is_lt(j, P), Arr.AR.A.at(e, Sk.pre(e, l, k), j), Arr.AR.A.at(e, Sk.pre(e, r, Nat.sub(k, P)), Nat.sub(j, P))), Arr.AR.A.at(e, Sk.pre(e, r, Nat.sub(k, P)), Nat.sub(j, P)), Bool.pick(U32, Nat.is_lt(j, P), Arr.AR.A.at(e, l, j), Arr.AR.A.at(e, r, Nat.sub(j, P))),
            Equal.cong(Bool, U32, z => Bool.pick(U32, z, Arr.AR.A.at(e, Sk.pre(e, l, k), j), Arr.AR.A.at(e, Sk.pre(e, r, Nat.sub(k, P)), Nat.sub(j, P))), Nat.is_lt(j, P), False{}, ec),
            Equal.trans(U32, Arr.AR.A.at(e, Sk.pre(e, r, Nat.sub(k, P)), Nat.sub(j, P)), Arr.AR.A.at(e, r, Nat.sub(j, P)), Bool.pick(U32, Nat.is_lt(j, P), Arr.AR.A.at(e, l, j), Arr.AR.A.at(e, r, Nat.sub(j, P))),
              PL(e, r, Nat.sub(k, P), Nat.sub(j, P), hr, Sk.sublt(j, P, P, ec, hj2), SLT(j, k, P, ec, hk), Nat.is_lt(Nat.sub(j, P), Arr.AR.H(e)), {==}),
              Equal.sym(U32, Bool.pick(U32, Nat.is_lt(j, P), Arr.AR.A.at(e, l, j), Arr.AR.A.at(e, r, Nat.sub(j, P))), Arr.AR.A.at(e, r, Nat.sub(j, P)),
                Equal.cong(Bool, U32, z => Bool.pick(U32, z, Arr.AR.A.at(e, l, j), Arr.AR.A.at(e, r, Nat.sub(j, P))), Nat.is_lt(j, P), False{}, ec))))

# The packed list's first K words
# -------------------------------

# leaf j of pre(T, K) and of T = packr(d, rs) agree: below K by PL, at or
# past K both zero (4K >= |rs|)
def LF(c: Bool, +d: Nat, +rs: List<&2, U32>, +K: Nat, +hl: {Nat.is_lt(Pk.lenn(rs), Nat.double(Nat.double(Arr.AR.P2(d)))) == True{} : Bool}, +hK: {Nat.is_lt(Nat.double(Nat.double(K)), Pk.lenn(rs)) == False{} : Bool}, +j: Nat, +hj: {Nat.is_lt(j, Arr.AR.P2(d)) == True{} : Bool}, +ec: {Nat.is_lt(j, K) == c : Bool}) -> {Arr.AR.A.at(d, Sk.pre(d, Pk.packr(d, rs), K), j) == Arr.AR.A.at(d, Pk.packr(d, rs), j) : U32}:
  match c:
    case True{}:
      PL(d, Pk.packr(d, rs), K, j, Pk.packr.perf(d, rs), hj, ec, Nat.is_lt(j, Arr.AR.H(d)), {==})
    case False{}:
      +hg = Lk.ge.trans(Nat.double(Nat.double(j)), Nat.double(Nat.double(K)), Pk.lenn(rs), Lk.dd.le(j, K, ec), hK)
      Equal.trans(U32, Arr.AR.A.at(d, Sk.pre(d, Pk.packr(d, rs), K), j), 0, Arr.AR.A.at(d, Pk.packr(d, rs), j),
        PZ(d, Pk.packr(d, rs), K, j, Pk.packr.perf(d, rs), hj, ec, Nat.is_lt(j, Arr.AR.H(d)), {==}),
        Equal.sym(U32, Arr.AR.A.at(d, Pk.packr(d, rs), j), 0, Wo.pk.hi(d, rs, j, hl, hj, hg)))

def PRE.k(k: Nat, +d: Nat, +rs: List<&2, U32>, +K: Nat, +hl: {Nat.is_lt(Pk.lenn(rs), Nat.double(Nat.double(Arr.AR.P2(d)))) == True{} : Bool}, +hK: {Nat.is_lt(Nat.double(Nat.double(K)), Pk.lenn(rs)) == False{} : Bool}, +hk: {Nat.is_lt(k, 1n+Arr.AR.P2(d)) == True{} : Bool}) -> {Sk.pre(d, Sk.pre(d, Pk.packr(d, rs), K), k) == Sk.pre(d, Pk.packr(d, rs), k) : Arr.D.BT}:
  match k:
    case 0n:
      +T1 = Sk.pre(d, Pk.packr(d, rs), K)
      +h1 = Sk.pre.perf(d, Pk.packr(d, rs), K, Pk.packr.perf(d, rs))
      Equal.trans(Arr.D.BT, Sk.pre(d, T1, 0n), Pk.Zt(d), Sk.pre(d, Pk.packr(d, rs), 0n), Sk.pre.zero(d, T1, h1),
        Equal.sym(Arr.D.BT, Sk.pre(d, Pk.packr(d, rs), 0n), Pk.Zt(d), Sk.pre.zero(d, Pk.packr(d, rs), Pk.packr.perf(d, rs))))
    case 1n+(+p):
      +T1 = Sk.pre(d, Pk.packr(d, rs), K)
      +h1 = Sk.pre.perf(d, Pk.packr(d, rs), K, Pk.packr.perf(d, rs))
      Wo.pre.eq(d, T1, Pk.packr(d, rs), h1, Pk.packr.perf(d, rs), p, hk,
        PRE.k(p, d, rs, K, hl, hK, Nt.lt.le1(p, Arr.AR.P2(d), hk)),
        LF(Nat.is_lt(p, K), d, rs, K, hl, hK, p, hk, {==}))

# Exported: a packed list's first K leaves, 4K >= |rs|, are all of it
def PREK(+d: Nat, +rs: List<&2, U32>, +K: Nat, +hl: {Nat.is_lt(Pk.lenn(rs), Nat.double(Nat.double(Arr.AR.P2(d)))) == True{} : Bool}, +hK: {Nat.is_lt(Nat.double(Nat.double(K)), Pk.lenn(rs)) == False{} : Bool}) -> {Sk.pre(d, Pk.packr(d, rs), K) == Pk.packr(d, rs) : Arr.D.BT}:
  Wo.pre.all(d, Sk.pre(d, Pk.packr(d, rs), K), Pk.packr(d, rs), Sk.pre.perf(d, Pk.packr(d, rs), K, Pk.packr.perf(d, rs)), Pk.packr.perf(d, rs),
    PRE.k(Arr.AR.P2(d), d, rs, K, hl, hK, Nt.lt.self(Arr.AR.P2(d))))

# Exported: packing at depth 1 + d is packing at depth d, then zeros
def PK2(+d: Nat, rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Nat.double(Nat.double(Arr.AR.P2(d)))) == True{} : Bool}) -> {Pk.packr(1n+d, rs) == Arr.BTN{Pk.packr(d, rs), Pk.Zt(d)} : Arr.D.BT}:
  match rs:
    case Nil{}:
      {==}
    case Con{+b, +r}:
      +P = Arr.AR.P2(d)
      +L = Pk.lenn(r)
      +T = Pk.packr(d, r)
      +q = Pk.q4(L)
      +wv = U32.shln(U32.and(b, 255), U32.to_nat(U32.shln(Pk.c4(Pk.r4(L)), 3n)))
      +hl2 = Pk.lt.pred(L, Nat.double(Nat.double(P)), hl)
      +hq = Pk.q4.lt(L, P, hl2)
      +s1 = Equal.cong(Arr.D.BT, Arr.D.BT, z => Arr.AR.A.put(1n+d, z, q, U32.or(Arr.AR.A.at(1n+d, z, q), wv)), Pk.packr(1n+d, r), Arr.BTN{T, Pk.Zt(d)}, PK2(d, r, hl2))
      +s2 = Equal.cong(Bool, Arr.D.BT, c => Bool.pick(Arr.D.BT, c, Arr.BTN{Arr.AR.A.put(d, T, q, U32.or(Bool.pick(U32, c, Arr.AR.A.at(d, T, q), Arr.AR.A.at(d, Pk.Zt(d), Nat.sub(q, P))), wv)), Pk.Zt(d)}, Arr.BTN{T, Arr.AR.A.put(d, Pk.Zt(d), Nat.sub(q, P), U32.or(Bool.pick(U32, c, Arr.AR.A.at(d, T, q), Arr.AR.A.at(d, Pk.Zt(d), Nat.sub(q, P))), wv))}), Nat.is_lt(q, P), True{}, hq)
      Equal.trans(Arr.D.BT, Arr.AR.A.put(1n+d, Pk.packr(1n+d, r), q, U32.or(Arr.AR.A.at(1n+d, Pk.packr(1n+d, r), q), wv)), Arr.AR.A.put(1n+d, Arr.BTN{T, Pk.Zt(d)}, q, U32.or(Arr.AR.A.at(1n+d, Arr.BTN{T, Pk.Zt(d)}, q), wv)), Arr.BTN{Pk.packr(d, Con{b, r}), Pk.Zt(d)}, s1, s2)

# The copy loop
# -------------

# Exported: cp_loop's m steps from word k (i) put the tree's first k + m
# leaves into the first half of a 2^(1+d)-word array
def CPL(m: Nat, +d: Nat, +hd1: {Nat.is_lt(1n+d, 32n) == True{} : Bool}, +T: Arr.D.BT, +hT: {Arr.AR.perf(d, T) == True{} : Bool}, +k: Nat, +i: U32, +hi: {U32.to_nat(i) == k : Nat}, +hb: {Nat.is_lt(Nat.add(m, k), 1n+Arr.AR.P2(d)) == True{} : Bool}) -> {W.cp_loop(m, W.Cw{Arr.AR.toArr(T), Arr.AR.toArr(Arr.BTN{Sk.pre(d, T, k), Pk.Zt(d)})}, i) == W.Mv{Arr.AR.toArr(Arr.BTN{Sk.pre(d, T, Nat.add(m, k)), Pk.Zt(d)})} : W.Mv}:
  match m:
    case 0n:
      {==}
    case 1n+(+p):
      +P = Arr.AR.P2(d)
      +hd = Pk.lt.pred(d, 32n, hd1)
      +hk = Nt.le.lt(k, Nat.add(p, k), P, Nt.le.addl(p, k), hb)
      +hiP = Equal.trans(Bool, Nat.is_lt(U32.to_nat(i), P), Nat.is_lt(k, P), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, P), U32.to_nat(i), k, hi), hk)
      +hiP1 = Nt.lt.s.dbl(U32.to_nat(i), P, Arr.V.Lt.succ(U32.to_nat(i), P, hiP), Arr.AR.p2.pos(d))
      +pD1 = Arr.BP.and.mk(Arr.AR.perf(d, Sk.pre(d, T, k)), Arr.AR.perf(d, Pk.Zt(d)), Sk.pre.perf(d, T, k, hT), Pk.Zt.perf(d))
      +v = Arr.AR.A.at(d, T, U32.to_nat(i))
      +w = Arr.AR.A.at(d, T, k)
      +g = Arr.AR.get.ok(d, Arr.AR.toArr(T), T, {==}, hT, hd, i, hiP)
      +st = Arr.AR.set.ok(1n+d, Arr.AR.toArr(Arr.BTN{Sk.pre(d, T, k), Pk.Zt(d)}), Arr.BTN{Sk.pre(d, T, k), Pk.Zt(d)}, {==}, pD1, hd1, i, v, hiP1)
      +e1 = Equal.cong(Array<U32> & U32, W.Cw, r => W.cw_put(r, Arr.AR.toArr(Arr.BTN{Sk.pre(d, T, k), Pk.Zt(d)}), i), Array.get(U32, Arr.AR.toArr(T), i), (Arr.AR.toArr(T), v), g)
      +e2 = Equal.cong(Array<U32>, W.Cw, a => W.Cw{Arr.AR.toArr(T), a}, Array.set(U32, Arr.AR.toArr(Arr.BTN{Sk.pre(d, T, k), Pk.Zt(d)}), i, v), Arr.AR.toArr(Arr.AR.A.put(1n+d, Arr.BTN{Sk.pre(d, T, k), Pk.Zt(d)}, U32.to_nat(i), v)), st)
      +e3a = Equal.cong(Nat, Arr.D.BT, z => Arr.AR.A.put(1n+d, Arr.BTN{Sk.pre(d, T, k), Pk.Zt(d)}, z, Arr.AR.A.at(d, T, z)), U32.to_nat(i), k, hi)
      +e3b = Equal.cong(Bool, Arr.D.BT, c => Bool.pick(Arr.D.BT, c, Arr.BTN{Arr.AR.A.put(d, Sk.pre(d, T, k), k, w), Pk.Zt(d)}, Arr.BTN{Sk.pre(d, T, k), Arr.AR.A.put(d, Pk.Zt(d), Nat.sub(k, P), w)}), Nat.is_lt(k, P), True{}, hk)
      +e3c = Equal.cong(Arr.D.BT, Arr.D.BT, z => Arr.BTN{z, Pk.Zt(d)}, Arr.AR.A.put(d, Sk.pre(d, T, k), k, w), Sk.pre(d, T, 1n+k), Sk.pre.step(d, T, k, hT, hk, Nat.is_lt(k, Arr.AR.H(d)), {==}))
      +e3 = Equal.trans(Arr.D.BT, Arr.AR.A.put(1n+d, Arr.BTN{Sk.pre(d, T, k), Pk.Zt(d)}, U32.to_nat(i), v), Arr.AR.A.put(1n+d, Arr.BTN{Sk.pre(d, T, k), Pk.Zt(d)}, k, w), Arr.BTN{Sk.pre(d, T, 1n+k), Pk.Zt(d)}, e3a,
        Equal.trans(Arr.D.BT, Arr.AR.A.put(1n+d, Arr.BTN{Sk.pre(d, T, k), Pk.Zt(d)}, k, w), Arr.BTN{Arr.AR.A.put(d, Sk.pre(d, T, k), k, w), Pk.Zt(d)}, Arr.BTN{Sk.pre(d, T, 1n+k), Pk.Zt(d)}, e3b, e3c))
      +e4 = Equal.cong(Arr.D.BT, W.Cw, z => W.Cw{Arr.AR.toArr(T), Arr.AR.toArr(z)}, Arr.AR.A.put(1n+d, Arr.BTN{Sk.pre(d, T, k), Pk.Zt(d)}, U32.to_nat(i), v), Arr.BTN{Sk.pre(d, T, 1n+k), Pk.Zt(d)}, e3)
      +es = Equal.trans(W.Cw, W.cw_put(Array.get(U32, Arr.AR.toArr(T), i), Arr.AR.toArr(Arr.BTN{Sk.pre(d, T, k), Pk.Zt(d)}), i), W.Cw{Arr.AR.toArr(T), Array.set(U32, Arr.AR.toArr(Arr.BTN{Sk.pre(d, T, k), Pk.Zt(d)}), i, v)}, W.Cw{Arr.AR.toArr(T), Arr.AR.toArr(Arr.BTN{Sk.pre(d, T, 1n+k), Pk.Zt(d)})}, e1,
        Equal.trans(W.Cw, W.Cw{Arr.AR.toArr(T), Array.set(U32, Arr.AR.toArr(Arr.BTN{Sk.pre(d, T, k), Pk.Zt(d)}), i, v)}, W.Cw{Arr.AR.toArr(T), Arr.AR.toArr(Arr.AR.A.put(1n+d, Arr.BTN{Sk.pre(d, T, k), Pk.Zt(d)}, U32.to_nat(i), v))}, W.Cw{Arr.AR.toArr(T), Arr.AR.toArr(Arr.BTN{Sk.pre(d, T, 1n+k), Pk.Zt(d)})}, e2, e4))
      +bd = Nt.lt.st(k, P, Arr.C4.Nat.up(32n, 1n), hk, Sk.p2.up(d, 32n, hd))
      +eS = Arr.C4.Nat.add_succ(p, k)
      +hb2 = Nt.lt.rw(Nat.add(p, 1n+k), 1n+Nat.add(p, k), 1n+P, eS, hb)
      +ih = CPL(p, d, hd1, T, hT, 1n+k, (i + 1 : U32), Nt.succ.gen(i, k, hi, bd), hb2)
      +ef = Equal.cong(Nat, W.Mv, z => W.Mv{Arr.AR.toArr(Arr.BTN{Sk.pre(d, T, z), Pk.Zt(d)})}, Nat.add(p, 1n+k), 1n+Nat.add(p, k), eS)
      Equal.trans(W.Mv, W.cp_loop(p, W.cw_put(Array.get(U32, Arr.AR.toArr(T), i), Arr.AR.toArr(Arr.BTN{Sk.pre(d, T, k), Pk.Zt(d)}), i), (i + 1 : U32)), W.cp_loop(p, W.Cw{Arr.AR.toArr(T), Arr.AR.toArr(Arr.BTN{Sk.pre(d, T, 1n+k), Pk.Zt(d)})}, (i + 1 : U32)), W.Mv{Arr.AR.toArr(Arr.BTN{Sk.pre(d, T, 1n+Nat.add(p, k)), Pk.Zt(d)})},
        Equal.cong(W.Cw, W.Mv, s => W.cp_loop(p, s, (i + 1 : U32)), W.cw_put(Array.get(U32, Arr.AR.toArr(T), i), Arr.AR.toArr(Arr.BTN{Sk.pre(d, T, k), Pk.Zt(d)}), i), W.Cw{Arr.AR.toArr(T), Arr.AR.toArr(Arr.BTN{Sk.pre(d, T, 1n+k), Pk.Zt(d)})}, es),
        Equal.trans(W.Mv, W.cp_loop(p, W.Cw{Arr.AR.toArr(T), Arr.AR.toArr(Arr.BTN{Sk.pre(d, T, 1n+k), Pk.Zt(d)})}, (i + 1 : U32)), W.Mv{Arr.AR.toArr(Arr.BTN{Sk.pre(d, T, Nat.add(p, 1n+k)), Pk.Zt(d)})}, W.Mv{Arr.AR.toArr(Arr.BTN{Sk.pre(d, T, 1n+Nat.add(p, k)), Pk.Zt(d)})}, ih, ef))

# The grow
# --------

# Exported: grow_in's array: the n = |rs| bytes packed at depth d, copied
# into 2^(1+d) words, are rs packed at depth 1 + d
def GA(+d: Nat, +hd2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +hl: {Nat.is_lt(Nat.add(Pk.lenn(rs), 3n), Nat.double(Nat.double(Arr.AR.P2(d)))) == True{} : Bool}) -> {W.mv_arr(W.cp_loop(U32.to_nat(((n + 3) >> 2n : U32)), W.Cw{Arr.AR.toArr(Pk.packr(d, rs)), Array.new(U32, 1n+d, 0)}, 0)) == Arr.AR.toArr(Pk.packr(1n+d, rs)) : Array<U32>}:
  +N = Pk.lenn(rs)
  +K = Pk.q4(Nat.add(N, 3n))
  +P = Arr.AR.P2(d)
  +U = Arr.C4.Nat.up(32n, 1n)
  +T = Pk.packr(d, rs)
  +hd1 = Pk.lt.pred(1n+d, 32n, hd2)
  +hl1 = Wo.ltl(N, 3n, Nat.double(Nat.double(P)), hl)
  +e3n = Nt.uaeq(n, 3, N, 3n, hn, {==})
  +hU3 = Nt.lt.rw(Nat.add(U32.to_nat(n), U32.to_nat(3)), Nat.add(N, 3n), U, e3n, Arr.BP.lt.trans(Nat.add(N, 3n), Arr.AR.P2(2n+d), U, hl, Nt.p2up(2n+d, 32n, hd2)))
  +e3 = Equal.trans(Nat, U32.to_nat((n + 3 : U32)), Nat.add(U32.to_nat(n), U32.to_nat(3)), Nat.add(N, 3n), Arr.BP.U.add(n, 3, hU3), e3n)
  +ew = Equal.trans(Nat, U32.to_nat(((n + 3) >> 2n : U32)), Pk.q4(U32.to_nat((n + 3 : U32))), K, Pk.idx.q((n + 3 : U32)),
    Equal.cong(Nat, Nat, z => Pk.q4(z), U32.to_nat((n + 3 : U32)), Nat.add(N, 3n), e3))
  +hK = Pk.q4.lt(Nat.add(N, 3n), P, hl)
  +hb = Nt.lt.rw(Nat.add(K, 0n), K, 1n+P, Arr.C4.Nat.add_zero(K), Nt.lt.le1(K, P, hK))
  +c1 = Equal.cong(Nat, Array<U32>, z => W.mv_arr(W.cp_loop(z, W.Cw{Arr.AR.toArr(T), Array.new(U32, 1n+d, 0)}, 0)), U32.to_nat(((n + 3) >> 2n : U32)), K, ew)
  +c2 = Equal.trans(Array<U32>, Array.new(U32, 1n+d, 0), Arr.AR.toArr(Pk.Zt(1n+d)), Arr.AR.toArr(Arr.BTN{Sk.pre(d, T, 0n), Pk.Zt(d)}), Pk.Zt.new(1n+d),
    Equal.cong(Arr.D.BT, Array<U32>, z => Arr.AR.toArr(Arr.BTN{z, Pk.Zt(d)}), Pk.Zt(d), Sk.pre(d, T, 0n), Equal.sym(Arr.D.BT, Sk.pre(d, T, 0n), Pk.Zt(d), Sk.pre.zero(d, T, Pk.packr.perf(d, rs)))))
  +c2a = Equal.cong(Array<U32>, Array<U32>, a => W.mv_arr(W.cp_loop(K, W.Cw{Arr.AR.toArr(T), a}, 0)), Array.new(U32, 1n+d, 0), Arr.AR.toArr(Arr.BTN{Sk.pre(d, T, 0n), Pk.Zt(d)}), c2)
  +c3 = Equal.cong(W.Mv, Array<U32>, s => W.mv_arr(s), W.cp_loop(K, W.Cw{Arr.AR.toArr(T), Arr.AR.toArr(Arr.BTN{Sk.pre(d, T, 0n), Pk.Zt(d)})}, 0), W.Mv{Arr.AR.toArr(Arr.BTN{Sk.pre(d, T, Nat.add(K, 0n)), Pk.Zt(d)})}, CPL(K, d, hd1, T, Pk.packr.perf(d, rs), 0n, 0, {==}, hb))
  +c4 = Equal.trans(Arr.D.BT, Sk.pre(d, T, Nat.add(K, 0n)), Sk.pre(d, T, K), T, Equal.cong(Nat, Arr.D.BT, z => Sk.pre(d, T, z), Nat.add(K, 0n), K, Arr.C4.Nat.add_zero(K)), PREK(d, rs, K, hl1, Wo.q3(N)))
  +c5 = Equal.trans(Arr.D.BT, Arr.BTN{Sk.pre(d, T, Nat.add(K, 0n)), Pk.Zt(d)}, Arr.BTN{T, Pk.Zt(d)}, Pk.packr(1n+d, rs), Equal.cong(Arr.D.BT, Arr.D.BT, z => Arr.BTN{z, Pk.Zt(d)}, Sk.pre(d, T, Nat.add(K, 0n)), T, c4), Equal.sym(Arr.D.BT, Pk.packr(1n+d, rs), Arr.BTN{T, Pk.Zt(d)}, PK2(d, rs, hl1)))
  +c6 = Equal.cong(Arr.D.BT, Array<U32>, z => Arr.AR.toArr(z), Arr.BTN{Sk.pre(d, T, Nat.add(K, 0n)), Pk.Zt(d)}, Pk.packr(1n+d, rs), c5)
  Equal.trans(Array<U32>, W.mv_arr(W.cp_loop(U32.to_nat(((n + 3) >> 2n : U32)), W.Cw{Arr.AR.toArr(T), Array.new(U32, 1n+d, 0)}, 0)), W.mv_arr(W.cp_loop(K, W.Cw{Arr.AR.toArr(T), Array.new(U32, 1n+d, 0)}, 0)), Arr.AR.toArr(Pk.packr(1n+d, rs)), c1,
    Equal.trans(Array<U32>, W.mv_arr(W.cp_loop(K, W.Cw{Arr.AR.toArr(T), Array.new(U32, 1n+d, 0)}, 0)), W.mv_arr(W.cp_loop(K, W.Cw{Arr.AR.toArr(T), Arr.AR.toArr(Arr.BTN{Sk.pre(d, T, 0n), Pk.Zt(d)})}, 0)), Arr.AR.toArr(Pk.packr(1n+d, rs)), c2a,
      Equal.trans(Array<U32>, W.mv_arr(W.cp_loop(K, W.Cw{Arr.AR.toArr(T), Arr.AR.toArr(Arr.BTN{Sk.pre(d, T, 0n), Pk.Zt(d)})}, 0)), Arr.AR.toArr(Arr.BTN{Sk.pre(d, T, Nat.add(K, 0n)), Pk.Zt(d)}), Arr.AR.toArr(Pk.packr(1n+d, rs)), c3, c6)))

# Exported: W.grow_in to depth 1 + d of a window holding rs (n bytes)
# packed at depth d holds rs packed at depth 1 + d, all else unchanged
def GROW(+d: Nat, +hd2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +hl: {Nat.is_lt(Nat.add(Pk.lenn(rs), 3n), Nat.double(Nat.double(Arr.AR.P2(d)))) == True{} : Bool}, +bp: U32, +buf: U32, +cnt: U32, -out: Array<U32>, +pos: U32, -ph: W.Ph, -last: Bool) -> {W.grow_in(W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), bp, n, buf, cnt}, out, pos, ph, last}, 1n+d) == W.Wz{D.Br{Arr.AR.toArr(Pk.packr(1n+d, rs)), bp, n, buf, cnt}, out, pos, ph, last} : W.Wz}:
  Equal.cong(Array<U32>, W.Wz, a => W.Wz{D.Br{a, bp, n, buf, cnt}, out, pos, ph, last}, W.mv_arr(W.cp_loop(U32.to_nat(((n + 3) >> 2n : U32)), W.Cw{Arr.AR.toArr(Pk.packr(d, rs)), Array.new(U32, 1n+d, 0)}, 0)), Arr.AR.toArr(Pk.packr(1n+d, rs)), GA(d, hd2, rs, n, hn, hl))
