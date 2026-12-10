# The windowed inflater's output window (window.bend's shift and slide):
# the window holds the most recent bytes os of the output (most recent
# first), packed as Pk.packr(d, os); shifting out s = 4Q of its pos bytes
# moves its words down by Q and zeroes the words they leave, which packs
# the most recent pos - s bytes: W.shift(packr(d, os), s, pos) ==
# packr(d, tk(pos - s, os)) (SHIFT). Through trees: ext (two perfect trees
# with the same leaves are equal), the packed words of a list (pk.hi:
# zero past its end; pk.shift: word Q + J of os is word J of its most
# recent |os| - 4Q bytes), and the loops' models (mvT: mv_loop, zT:
# zero_loop).
import Base
import ../window.bend as W
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ./sink.bend as Sk

# Lists
# -----

# the first n of xs
def tk(n: Nat, +xs: List<&2, U32>) -> List<&2, U32>:
  match n xs:
    case 0n xs:
      []
    case 1n+(+p) Nil{}:
      []
    case 1n+(+p) Con{+x, +t}:
      Con{x, tk(p, t)}

# all but the first n of xs
def dp(n: Nat, +xs: List<&2, U32>) -> List<&2, U32>:
  match n xs:
    case 0n xs:
      xs
    case 1n+(+p) Nil{}:
      []
    case 1n+(+p) Con{+x, +t}:
      dp(p, t)

def tk.dp(n: Nat, +xs: List<&2, U32>) -> {Lk.lapp(tk(n, xs), dp(n, xs)) == xs : List<&2, U32>}:
  match n xs:
    case 0n xs:
      {==}
    case 1n+(+p) Nil{}:
      {==}
    case 1n+(+p) Con{+x, +t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{x, z}, Lk.lapp(tk(p, t), dp(p, t)), t, tk.dp(p, t))

def tk.len(n: Nat, +xs: List<&2, U32>, +h: {Nat.is_lt(Pk.lenn(xs), n) == False{} : Bool}) -> {Pk.lenn(tk(n, xs)) == n : Nat}:
  match n xs:
    case 0n xs:
      {==}
    case 1n+(+p) Nil{}:
      Arr.C1.Bool.clash.tf({Pk.lenn(tk(1n+p, [])) == 1n+p : Nat}, h)
    case 1n+(+p) Con{+x, +t}:
      Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(tk(p, t)), p, tk.len(p, t, h))

# Trees
# -----

# a < B from a + b < B
def ltl(+a: Nat, +b: Nat, +B: Nat, +h: {Nat.is_lt(Nat.add(a, b), B) == True{} : Bool}) -> {Nat.is_lt(a, B) == True{} : Bool}:
  Nt.le.lt(a, Nat.add(a, b), B, Nt.le.addr(a, b), h)

# trees equal up to leaf k with the same leaf k are equal up to k + 1
# (Sk.pre: a tree's first k leaves, then zeros)
def pre.eq(+d: Nat, +t1: Arr.D.BT, +t2: Arr.D.BT, +h1: {Arr.AR.perf(d, t1) == True{} : Bool}, +h2: {Arr.AR.perf(d, t2) == True{} : Bool}, +k: Nat, +hk: {Nat.is_lt(k, Arr.AR.P2(d)) == True{} : Bool}, +ih: {Sk.pre(d, t1, k) == Sk.pre(d, t2, k) : Arr.D.BT}, +e: {Arr.AR.A.at(d, t1, k) == Arr.AR.A.at(d, t2, k) : U32}) -> {Sk.pre(d, t1, 1n+k) == Sk.pre(d, t2, 1n+k) : Arr.D.BT}:
  +c = Nat.is_lt(k, Arr.AR.H(d))
  Equal.trans(Arr.D.BT, Sk.pre(d, t1, 1n+k), Arr.AR.A.put(d, Sk.pre(d, t1, k), k, Arr.AR.A.at(d, t1, k)), Sk.pre(d, t2, 1n+k),
    Equal.sym(Arr.D.BT, Arr.AR.A.put(d, Sk.pre(d, t1, k), k, Arr.AR.A.at(d, t1, k)), Sk.pre(d, t1, 1n+k), Sk.pre.step(d, t1, k, h1, hk, c, {==})),
    Equal.trans(Arr.D.BT, Arr.AR.A.put(d, Sk.pre(d, t1, k), k, Arr.AR.A.at(d, t1, k)), Arr.AR.A.put(d, Sk.pre(d, t2, k), k, Arr.AR.A.at(d, t1, k)), Sk.pre(d, t2, 1n+k),
      Equal.cong(Arr.D.BT, Arr.D.BT, z => Arr.AR.A.put(d, z, k, Arr.AR.A.at(d, t1, k)), Sk.pre(d, t1, k), Sk.pre(d, t2, k), ih),
      Equal.trans(Arr.D.BT, Arr.AR.A.put(d, Sk.pre(d, t2, k), k, Arr.AR.A.at(d, t1, k)), Arr.AR.A.put(d, Sk.pre(d, t2, k), k, Arr.AR.A.at(d, t2, k)), Sk.pre(d, t2, 1n+k),
        Equal.cong(U32, Arr.D.BT, z => Arr.AR.A.put(d, Sk.pre(d, t2, k), k, z), Arr.AR.A.at(d, t1, k), Arr.AR.A.at(d, t2, k), e),
        Sk.pre.step(d, t2, k, h2, hk, c, {==}))))

# trees equal up to their last leaf are equal
def pre.all(+d: Nat, +t1: Arr.D.BT, +t2: Arr.D.BT, +h1: {Arr.AR.perf(d, t1) == True{} : Bool}, +h2: {Arr.AR.perf(d, t2) == True{} : Bool}, +ih: {Sk.pre(d, t1, Arr.AR.P2(d)) == Sk.pre(d, t2, Arr.AR.P2(d)) : Arr.D.BT}) -> {t1 == t2 : Arr.D.BT}:
  +P = Arr.AR.P2(d)
  Equal.trans(Arr.D.BT, t1, Sk.pre(d, t1, P), t2, Equal.sym(Arr.D.BT, Sk.pre(d, t1, P), t1, Sk.pre.full(d, t1, P, h1, Pk.lt.irrefl(P))),
    Equal.trans(Arr.D.BT, Sk.pre(d, t1, P), Sk.pre(d, t2, P), t2, ih, Sk.pre.full(d, t2, P, h2, Pk.lt.irrefl(P))))

# Packed words
# ------------

# 4 q4(L) <= L
def qdd(L: Nat) -> {Nat.is_lt(L, Nat.double(Nat.double(Pk.q4(L)))) == False{} : Bool}:
  match L:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n+(+x):
      qdd(x)

def q4.sh(Q: Nat, +m: Nat) -> {Pk.q4(Nat.add(Nat.double(Nat.double(Q)), m)) == Nat.add(Q, Pk.q4(m)) : Nat}:
  match Q:
    case 0n:
      {==}
    case 1n+(+P):
      Equal.cong(Nat, Nat, z => 1n+z, Pk.q4(Nat.add(Nat.double(Nat.double(P)), m)), Nat.add(P, Pk.q4(m)), q4.sh(P, m))

def r4.sh(Q: Nat, +m: Nat) -> {Pk.r4(Nat.add(Nat.double(Nat.double(Q)), m)) == Pk.r4(m) : Nat}:
  match Q:
    case 0n:
      {==}
    case 1n+(+P):
      r4.sh(P, m)

# a word at or past the bytes' end is not the word of the last byte
def ne.q4(c: Bool, +J: Nat, +L: Nat, +ec: {Nat.is_eq(J, Pk.q4(L)) == c : Bool}, +hg: {Nat.is_lt(Nat.double(Nat.double(J)), 1n+L) == False{} : Bool}) -> {Nat.is_eq(J, Pk.q4(L)) == False{} : Bool}:
  match c:
    case False{}:
      ec
    case True{}:
      +e = Pk.eq.true(J, Pk.q4(L), ec)
      +h1 = Nt.nlt.le(Nat.double(Nat.double(Pk.q4(L))), L, qdd(L))
      +h2 = Equal.trans(Bool, Nat.is_lt(Nat.double(Nat.double(Pk.q4(L))), 1n+L), Nat.is_lt(Nat.double(Nat.double(J)), 1n+L), False{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.double(Nat.double(z)), 1n+L), Pk.q4(L), J, Equal.sym(Nat, J, Pk.q4(L), e)), hg)
      Arr.C1.Bool.clash.tf({Nat.is_eq(J, Pk.q4(L)) == False{} : Bool}, Equal.trans(Bool, True{}, Nat.is_lt(Nat.double(Nat.double(Pk.q4(L))), 1n+L), False{}, Equal.sym(Bool, Nat.is_lt(Nat.double(Nat.double(Pk.q4(L))), 1n+L), True{}, h1), h2))

# Exported: a packed list's words at or past its end are zero
def pk.hi(+d: Nat, rs: List<&2, U32>, +J: Nat, +hl: {Nat.is_lt(Pk.lenn(rs), Nat.double(Nat.double(Arr.AR.P2(d)))) == True{} : Bool}, +hJ: {Nat.is_lt(J, Arr.AR.P2(d)) == True{} : Bool}, +hg: {Nat.is_lt(Nat.double(Nat.double(J)), Pk.lenn(rs)) == False{} : Bool}) -> {Arr.AR.A.at(d, Pk.packr(d, rs), J) == 0 : U32}:
  match rs:
    case Nil{}:
      Pk.Zt.at(d, J)
    case Con{+b, +r}:
      +L = Pk.lenn(r)
      +T = Pk.packr(d, r)
      +hl2 = Pk.lt.pred(L, Nat.double(Nat.double(Arr.AR.P2(d))), hl)
      +hk = Pk.q4.lt(L, Arr.AR.P2(d), hl2)
      +V = U32.or(Arr.AR.A.at(d, T, Pk.q4(L)), U32.shln(U32.and(b, 255), U32.to_nat(U32.shln(Pk.c4(Pk.r4(L)), 3n))))
      +ne = ne.q4(Nat.is_eq(J, Pk.q4(L)), J, L, {==}, hg)
      Equal.trans(U32, Arr.AR.A.at(d, Arr.AR.A.put(d, T, Pk.q4(L), V), J), Arr.AR.A.at(d, T, J), 0,
        Arr.AR.at.put.other(d, T, Pk.q4(L), J, V, Pk.packr.perf(d, r), hk, hJ, ne),
        pk.hi(d, r, J, hl2, hJ, Lk.ge.trans(Nat.double(Nat.double(J)), 1n+L, L, hg, Pk.ge.pred(1n+L, L, Pk.lt.irrefl(1n+L)))))

# a byte put at word Q + X of T and at word X of T2, read at Q + J and J
def SHC(c: Bool, +d: Nat, +T: Arr.D.BT, +T2: Arr.D.BT, +Q: Nat, +X: Nat, +J: Nat, +R: Nat, +v: U32, +hT: {Arr.AR.perf(d, T) == True{} : Bool}, +hT2: {Arr.AR.perf(d, T2) == True{} : Bool}, +hQX: {Nat.is_lt(Nat.add(Q, X), Arr.AR.P2(d)) == True{} : Bool}, +hX: {Nat.is_lt(X, Arr.AR.P2(d)) == True{} : Bool}, +hQJ: {Nat.is_lt(Nat.add(Q, J), Arr.AR.P2(d)) == True{} : Bool}, +hJ: {Nat.is_lt(J, Arr.AR.P2(d)) == True{} : Bool}, +ih1: {Arr.AR.A.at(d, T, Nat.add(Q, X)) == Arr.AR.A.at(d, T2, X) : U32}, +ih2: {Arr.AR.A.at(d, T, Nat.add(Q, J)) == Arr.AR.A.at(d, T2, J) : U32}, +ec: {Nat.is_eq(J, X) == c : Bool}) -> {Arr.AR.A.at(d, Pk.M.put_at(d, T, Nat.add(Q, X), R, v), Nat.add(Q, J)) == Arr.AR.A.at(d, Pk.M.put_at(d, T2, X, R, v), J) : U32}:
  match c:
    case True{}:
      +w = U32.shln(v, U32.to_nat(U32.shln(Pk.c4(R), 3n)))
      +QX = Nat.add(Q, X)
      +V1 = U32.or(Arr.AR.A.at(d, T, QX), w)
      +V2 = U32.or(Arr.AR.A.at(d, T2, X), w)
      +e = Pk.eq.true(J, X, ec)
      Equal.trans(U32, Arr.AR.A.at(d, Arr.AR.A.put(d, T, QX, V1), Nat.add(Q, J)), Arr.AR.A.at(d, Arr.AR.A.put(d, T, QX, V1), QX), Arr.AR.A.at(d, Arr.AR.A.put(d, T2, X, V2), J),
        Equal.cong(Nat, U32, z => Arr.AR.A.at(d, Arr.AR.A.put(d, T, QX, V1), Nat.add(Q, z)), J, X, e),
        Equal.trans(U32, Arr.AR.A.at(d, Arr.AR.A.put(d, T, QX, V1), QX), V1, Arr.AR.A.at(d, Arr.AR.A.put(d, T2, X, V2), J), Arr.AR.at.put.same(d, T, QX, V1, hT),
          Equal.trans(U32, V1, V2, Arr.AR.A.at(d, Arr.AR.A.put(d, T2, X, V2), J), Equal.cong(U32, U32, z => U32.or(z, w), Arr.AR.A.at(d, T, QX), Arr.AR.A.at(d, T2, X), ih1),
            Equal.trans(U32, V2, Arr.AR.A.at(d, Arr.AR.A.put(d, T2, X, V2), X), Arr.AR.A.at(d, Arr.AR.A.put(d, T2, X, V2), J), Equal.sym(U32, Arr.AR.A.at(d, Arr.AR.A.put(d, T2, X, V2), X), V2, Arr.AR.at.put.same(d, T2, X, V2, hT2)),
              Equal.cong(Nat, U32, z => Arr.AR.A.at(d, Arr.AR.A.put(d, T2, X, V2), z), X, J, Equal.sym(Nat, J, X, e))))))
    case False{}:
      +w = U32.shln(v, U32.to_nat(U32.shln(Pk.c4(R), 3n)))
      +QX = Nat.add(Q, X)
      +V1 = U32.or(Arr.AR.A.at(d, T, QX), w)
      +V2 = U32.or(Arr.AR.A.at(d, T2, X), w)
      +ne1 = Equal.trans(Bool, Nat.is_eq(Nat.add(Q, J), QX), Nat.is_eq(J, X), False{}, Arr.AR.eq.sh(Q, J, X), ec)
      Equal.trans(U32, Arr.AR.A.at(d, Arr.AR.A.put(d, T, QX, V1), Nat.add(Q, J)), Arr.AR.A.at(d, T, Nat.add(Q, J)), Arr.AR.A.at(d, Arr.AR.A.put(d, T2, X, V2), J),
        Arr.AR.at.put.other(d, T, QX, Nat.add(Q, J), V1, hT, hQX, hQJ, ne1),
        Equal.trans(U32, Arr.AR.A.at(d, T, Nat.add(Q, J)), Arr.AR.A.at(d, T2, J), Arr.AR.A.at(d, Arr.AR.A.put(d, T2, X, V2), J), ih2,
          Equal.sym(U32, Arr.AR.A.at(d, Arr.AR.A.put(d, T2, X, V2), J), Arr.AR.A.at(d, T2, J), Arr.AR.at.put.other(d, T2, X, J, V2, hT2, hX, hJ, ec))))

# Exported: word Q + J of a packed list of 4Q + m bytes is word J of its
# most recent m bytes
def pk.shift(+d: Nat, +Q: Nat, +m: Nat, +rs: List<&2, U32>, +he: {Pk.lenn(rs) == Nat.add(Nat.double(Nat.double(Q)), m) : Nat}, +hl: {Nat.is_lt(Pk.lenn(rs), Nat.double(Nat.double(Arr.AR.P2(d)))) == True{} : Bool}, +J: Nat, +hQJ: {Nat.is_lt(Nat.add(Q, J), Arr.AR.P2(d)) == True{} : Bool}) -> {Arr.AR.A.at(d, Pk.packr(d, rs), Nat.add(Q, J)) == Arr.AR.A.at(d, Pk.packr(d, tk(m, rs)), J) : U32}:
  match m rs:
    case 0n Nil{}:
      Equal.trans(U32, Arr.AR.A.at(d, Pk.Zt(d), Nat.add(Q, J)), 0, Arr.AR.A.at(d, Pk.Zt(d), J), Pk.Zt.at(d, Nat.add(Q, J)), Equal.sym(U32, Arr.AR.A.at(d, Pk.Zt(d), J), 0, Pk.Zt.at(d, J)))
    case 1n+(+p) Nil{}:
      Equal.trans(U32, Arr.AR.A.at(d, Pk.Zt(d), Nat.add(Q, J)), 0, Arr.AR.A.at(d, Pk.Zt(d), J), Pk.Zt.at(d, Nat.add(Q, J)), Equal.sym(U32, Arr.AR.A.at(d, Pk.Zt(d), J), 0, Pk.Zt.at(d, J)))
    case 0n Con{+b, +r}:
      +DQ = Nat.double(Nat.double(Q))
      +g1 = Lk.ge.add2(DQ, Nat.double(Nat.double(J)), DQ, 0n, Pk.lt.irrefl(DQ), Pk.lt0(Nat.double(Nat.double(J))))
      +g2 = Equal.trans(Bool, Nat.is_lt(Nat.double(Nat.double(Nat.add(Q, J))), Pk.lenn(Con{b, r})), Nat.is_lt(Nat.add(DQ, Nat.double(Nat.double(J))), Nat.add(DQ, 0n)), False{},
        Equal.trans(Bool, Nat.is_lt(Nat.double(Nat.double(Nat.add(Q, J))), Pk.lenn(Con{b, r})), Nat.is_lt(Nat.add(DQ, Nat.double(Nat.double(J))), Pk.lenn(Con{b, r})), Nat.is_lt(Nat.add(DQ, Nat.double(Nat.double(J))), Nat.add(DQ, 0n)),
          Equal.cong(Nat, Bool, z => Nat.is_lt(z, Pk.lenn(Con{b, r})), Nat.double(Nat.double(Nat.add(Q, J))), Nat.add(DQ, Nat.double(Nat.double(J))), Nt.DDA(Q, J)),
          Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(DQ, Nat.double(Nat.double(J))), z), Pk.lenn(Con{b, r}), Nat.add(DQ, 0n), he)),
        g1)
      Equal.trans(U32, Arr.AR.A.at(d, Pk.packr(d, Con{b, r}), Nat.add(Q, J)), 0, Arr.AR.A.at(d, Pk.Zt(d), J),
        pk.hi(d, Con{b, r}, Nat.add(Q, J), hl, hQJ, g2),
        Equal.sym(U32, Arr.AR.A.at(d, Pk.Zt(d), J), 0, Pk.Zt.at(d, J)))
    case 1n+(+p) Con{+b, +r}:
      +DQ = Nat.double(Nat.double(Q))
      +L = Pk.lenn(r)
      +T = Pk.packr(d, r)
      +r2 = tk(p, r)
      +T2 = Pk.packr(d, r2)
      +X = Pk.q4(p)
      +v = U32.and(b, 255)
      +eL = Equal.cong(Nat, Nat, z => Nt.prd(z), 1n+L, 1n+Nat.add(DQ, p), Equal.trans(Nat, 1n+L, Nat.add(DQ, 1n+p), 1n+Nat.add(DQ, p), he, Arr.C4.Nat.add_succ(DQ, p)))
      +hl2 = Pk.lt.pred(L, Nat.double(Nat.double(Arr.AR.P2(d))), hl)
      +hLp = Equal.trans(Bool, Nat.is_lt(L, p), Nat.is_lt(Nat.add(DQ, p), p), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, p), L, Nat.add(DQ, p), eL), Lk.ge.addl(DQ, p, p, Pk.lt.irrefl(p)))
      +eL2 = tk.len(p, r, hLp)
      +eq4 = Equal.trans(Nat, Pk.q4(L), Pk.q4(Nat.add(DQ, p)), Nat.add(Q, X), Equal.cong(Nat, Nat, z => Pk.q4(z), L, Nat.add(DQ, p), eL), q4.sh(Q, p))
      +er4 = Equal.trans(Nat, Pk.r4(L), Pk.r4(Nat.add(DQ, p)), Pk.r4(p), Equal.cong(Nat, Nat, z => Pk.r4(z), L, Nat.add(DQ, p), eL), r4.sh(Q, p))
      +hqL = Pk.q4.lt(L, Arr.AR.P2(d), hl2)
      +hQX = Nt.lt.rw(Nat.add(Q, X), Pk.q4(L), Arr.AR.P2(d), Equal.sym(Nat, Pk.q4(L), Nat.add(Q, X), eq4), hqL)
      +hX = Nt.lt.addr(Q, X, Arr.AR.P2(d), hQX)
      +hJ = Nt.lt.addr(Q, J, Arr.AR.P2(d), hQJ)
      +ih1 = pk.shift(d, Q, p, r, eL, hl2, X, hQX)
      +ih2 = pk.shift(d, Q, p, r, eL, hl2, J, hQJ)
      +s1 = Equal.trans(U32, Arr.AR.A.at(d, Pk.M.put_at(d, T, Pk.q4(L), Pk.r4(L), v), Nat.add(Q, J)), Arr.AR.A.at(d, Pk.M.put_at(d, T, Nat.add(Q, X), Pk.r4(L), v), Nat.add(Q, J)), Arr.AR.A.at(d, Pk.M.put_at(d, T, Nat.add(Q, X), Pk.r4(p), v), Nat.add(Q, J)),
        Equal.cong(Nat, U32, z => Arr.AR.A.at(d, Pk.M.put_at(d, T, z, Pk.r4(L), v), Nat.add(Q, J)), Pk.q4(L), Nat.add(Q, X), eq4),
        Equal.cong(Nat, U32, z => Arr.AR.A.at(d, Pk.M.put_at(d, T, Nat.add(Q, X), z, v), Nat.add(Q, J)), Pk.r4(L), Pk.r4(p), er4))
      +s2 = Equal.cong(Nat, U32, z => Arr.AR.A.at(d, Pk.M.put_at(d, T2, Pk.q4(z), Pk.r4(z), v), J), p, Pk.lenn(r2), Equal.sym(Nat, Pk.lenn(r2), p, eL2))
      Equal.trans(U32, Arr.AR.A.at(d, Pk.M.put_at(d, T, Pk.q4(L), Pk.r4(L), v), Nat.add(Q, J)), Arr.AR.A.at(d, Pk.M.put_at(d, T, Nat.add(Q, X), Pk.r4(p), v), Nat.add(Q, J)), Arr.AR.A.at(d, Pk.M.put_at(d, T2, Pk.q4(Pk.lenn(r2)), Pk.r4(Pk.lenn(r2)), v), J), s1,
        Equal.trans(U32, Arr.AR.A.at(d, Pk.M.put_at(d, T, Nat.add(Q, X), Pk.r4(p), v), Nat.add(Q, J)), Arr.AR.A.at(d, Pk.M.put_at(d, T2, X, Pk.r4(p), v), J), Arr.AR.A.at(d, Pk.M.put_at(d, T2, Pk.q4(Pk.lenn(r2)), Pk.r4(Pk.lenn(r2)), v), J),
          SHC(Nat.is_eq(J, X), d, T, T2, Q, X, J, Pk.r4(p), v, Pk.packr.perf(d, r), Pk.packr.perf(d, r2), hQX, hX, hQJ, hJ, ih1, ih2, {==}),
          s2))

# The loops
# ---------

# Q + I < B from Q + I + 1 + p <= B
def bI(+Q: Nat, +I: Nat, +p: Nat, +B: Nat, +hb: {Nat.is_lt(Nat.add(Q, Nat.add(I, 1n+p)), 1n+B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Q, I), B) == True{} : Bool}:
  +E = Equal.trans(Nat, Nat.add(Q, Nat.add(I, 1n+p)), Nat.add(Q, 1n+Nat.add(I, p)), 1n+Nat.add(Nat.add(Q, I), p),
    Equal.cong(Nat, Nat, z => Nat.add(Q, z), Nat.add(I, 1n+p), 1n+Nat.add(I, p), Arr.C4.Nat.add_succ(I, p)),
    Equal.trans(Nat, Nat.add(Q, 1n+Nat.add(I, p)), 1n+Nat.add(Q, Nat.add(I, p)), 1n+Nat.add(Nat.add(Q, I), p), Arr.C4.Nat.add_succ(Q, Nat.add(I, p)),
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Q, Nat.add(I, p)), Nat.add(Nat.add(Q, I), p), Equal.sym(Nat, Nat.add(Nat.add(Q, I), p), Nat.add(Q, Nat.add(I, p)), Arr.C4.Nat.add_assoc(Q, I, p)))))
  +h2 = Nt.lt.rw(1n+Nat.add(Nat.add(Q, I), p), Nat.add(Q, Nat.add(I, 1n+p)), 1n+B, Equal.sym(Nat, Nat.add(Q, Nat.add(I, 1n+p)), 1n+Nat.add(Nat.add(Q, I), p), E), hb)
  ltl(Nat.add(Q, I), p, B, h2)

# the bound one step on
def bS(+Q: Nat, +I: Nat, +p: Nat, +B: Nat, +hb: {Nat.is_lt(Nat.add(Q, Nat.add(I, 1n+p)), 1n+B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Q, Nat.add(1n+I, p)), 1n+B) == True{} : Bool}:
  Nt.lt.rw(Nat.add(Q, Nat.add(1n+I, p)), Nat.add(Q, Nat.add(I, 1n+p)), 1n+B, Equal.cong(Nat, Nat, z => Nat.add(Q, z), 1n+Nat.add(I, p), Nat.add(I, 1n+p), Equal.sym(Nat, Nat.add(I, 1n+p), 1n+Nat.add(I, p), Arr.C4.Nat.add_succ(I, p))), hb)

# Q + I + J < B from J < n and Q + I + n <= B
def midb(+Q: Nat, +I: Nat, +J: Nat, +n: Nat, +B: Nat, +hJ: {Nat.is_lt(J, n) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(Q, Nat.add(I, n)), 1n+B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Q, Nat.add(I, J)), B) == True{} : Bool}:
  Nt.lt.le(Nat.add(Q, Nat.add(I, n)), Nat.add(Q, Nat.add(I, J)), B, Nt.lt.addl(Q, Nat.add(I, J), Nat.add(I, n), Nt.lt.addl(I, J, n, hJ)), hb)

# 1 + I + x is past I
def ne.past(+I: Nat, +x: Nat, +Q: Nat) -> {Nat.is_eq(Nat.add(Q, 1n+Nat.add(I, x)), I) == False{} : Bool}:
  Pk.ge.ne(Nat.add(Q, 1n+Nat.add(I, x)), I, Lk.ge.addl(Q, 1n+Nat.add(I, x), 1n+I, Nt.le.flip(I, Nat.add(I, x), Nt.le.addr(I, x))))

# mv_loop's model: word I from word Q + I, n times on
def mvT(+d: Nat, n: Nat, +t: Arr.D.BT, +Q: Nat, +I: Nat) -> Arr.D.BT:
  match n:
    case 0n:
      t
    case 1n+(+p):
      mvT(d, p, Arr.AR.A.put(d, t, I, Arr.AR.A.at(d, t, Nat.add(Q, I))), Q, 1n+I)

def mvT.perf(+d: Nat, n: Nat, +t: Arr.D.BT, +Q: Nat, +I: Nat, +h: {Arr.AR.perf(d, t) == True{} : Bool}) -> {Arr.AR.perf(d, mvT(d, n, t, Q, I)) == True{} : Bool}:
  match n:
    case 0n:
      h
    case 1n+(+p):
      mvT.perf(d, p, Arr.AR.A.put(d, t, I, Arr.AR.A.at(d, t, Nat.add(Q, I))), Q, 1n+I, Arr.AR.perf.put(d, t, I, Arr.AR.A.at(d, t, Nat.add(Q, I)), h))

# Exported: mv_loop is its model
def MVL(n: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +s: U32, +i: U32, +Q: Nat, +I: Nat, +hQ: {U32.to_nat(s) == Q : Nat}, +hI: {U32.to_nat(i) == I : Nat}, +hb: {Nat.is_lt(Nat.add(Q, Nat.add(I, n)), 1n+Arr.AR.P2(d)) == True{} : Bool}) -> {W.mv_loop(n, W.Mv{Arr.AR.toArr(t)}, s, i) == W.Mv{Arr.AR.toArr(mvT(d, n, t, Q, I))} : W.Mv}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +P = Arr.AR.P2(d)
      +U = Arr.C4.Nat.up(32n, 1n)
      +hQI = bI(Q, I, p, P, hb)
      +hIP = Nt.lt.addr(Q, I, P, hQI)
      +hPU = Nt.p2up(d, 32n, hd)
      +eQI = Nt.uaeq(s, i, Q, I, hQ, hI)
      +hU = Nt.lt.rw(Nat.add(U32.to_nat(s), U32.to_nat(i)), Nat.add(Q, I), U, eQI, Arr.BP.lt.trans(Nat.add(Q, I), P, U, hQI, hPU))
      +esi = Equal.trans(Nat, U32.to_nat((s + i : U32)), Nat.add(U32.to_nat(s), U32.to_nat(i)), Nat.add(Q, I), Arr.BP.U.add(s, i, hU), eQI)
      +hsi = Nt.lt.rw(U32.to_nat((s + i : U32)), Nat.add(Q, I), P, esi, hQI)
      +hi = Nt.lt.rw(U32.to_nat(i), I, P, hI, hIP)
      +V = Arr.AR.A.at(d, t, U32.to_nat((s + i : U32)))
      +V0 = Arr.AR.A.at(d, t, Nat.add(Q, I))
      +t1 = Arr.AR.A.put(d, t, I, V0)
      +g = Arr.AR.get.ok(d, Arr.AR.toArr(t), t, {==}, h, hd, (s + i : U32), hsi)
      +st = Arr.AR.set.ok(d, Arr.AR.toArr(t), t, {==}, h, hd, i, V, hi)
      +e1 = Equal.trans(Array<U32>, Arr.AR.toArr(Arr.AR.A.put(d, t, U32.to_nat(i), V)), Arr.AR.toArr(Arr.AR.A.put(d, t, I, V)), Arr.AR.toArr(t1),
        Equal.cong(Nat, Array<U32>, z => Arr.AR.toArr(Arr.AR.A.put(d, t, z, V)), U32.to_nat(i), I, hI),
        Equal.cong(Nat, Array<U32>, z => Arr.AR.toArr(Arr.AR.A.put(d, t, I, Arr.AR.A.at(d, t, z))), U32.to_nat((s + i : U32)), Nat.add(Q, I), esi))
      +ei1 = Nt.succ.gen(i, I, hI, Nt.lt.st(I, P, U, hIP, hPU))
      +ih = MVL(p, d, hd, t1, Arr.AR.perf.put(d, t, I, V0, h), s, (i + 1 : U32), Q, 1n+I, hQ, ei1, bS(Q, I, p, P, hb))
      Equal.trans(W.Mv, W.mv_loop(p, W.mv_put(Array.get(U32, Arr.AR.toArr(t), (s + i : U32)), i), s, (i + 1 : U32)), W.mv_loop(p, W.Mv{Arr.AR.toArr(t1)}, s, (i + 1 : U32)), W.Mv{Arr.AR.toArr(mvT(d, p, t1, Q, 1n+I))},
        Equal.trans(W.Mv, W.mv_loop(p, W.mv_put(Array.get(U32, Arr.AR.toArr(t), (s + i : U32)), i), s, (i + 1 : U32)), W.mv_loop(p, W.mv_put((Arr.AR.toArr(t), V), i), s, (i + 1 : U32)), W.mv_loop(p, W.Mv{Arr.AR.toArr(t1)}, s, (i + 1 : U32)),
          Equal.cong(Array<U32> & U32, W.Mv, z => W.mv_loop(p, W.mv_put(z, i), s, (i + 1 : U32)), Array.get(U32, Arr.AR.toArr(t), (s + i : U32)), (Arr.AR.toArr(t), V), g),
          Equal.cong(Array<U32>, W.Mv, z => W.mv_loop(p, W.Mv{z}, s, (i + 1 : U32)), Array.set(U32, Arr.AR.toArr(t), i, V), Arr.AR.toArr(t1), Equal.trans(Array<U32>, Array.set(U32, Arr.AR.toArr(t), i, V), Arr.AR.toArr(Arr.AR.A.put(d, t, U32.to_nat(i), V)), Arr.AR.toArr(t1), st, e1))),
        ih)

# below I: untouched
def MV.lo(n: Nat, +d: Nat, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +Q: Nat, +I: Nat, +j: Nat, +hj: {Nat.is_lt(j, I) == True{} : Bool}, +hjP: {Nat.is_lt(j, Arr.AR.P2(d)) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(Q, Nat.add(I, n)), 1n+Arr.AR.P2(d)) == True{} : Bool}) -> {Arr.AR.A.at(d, mvT(d, n, t, Q, I), j) == Arr.AR.A.at(d, t, j) : U32}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +P = Arr.AR.P2(d)
      +hIP = Nt.lt.addr(Q, I, P, bI(Q, I, p, P, hb))
      +V0 = Arr.AR.A.at(d, t, Nat.add(Q, I))
      +t1 = Arr.AR.A.put(d, t, I, V0)
      Equal.trans(U32, Arr.AR.A.at(d, mvT(d, p, t1, Q, 1n+I), j), Arr.AR.A.at(d, t1, j), Arr.AR.A.at(d, t, j),
        MV.lo(p, d, t1, Arr.AR.perf.put(d, t, I, V0, h), Q, 1n+I, j, Nt.lt.succ(j, I, hj), hjP, bS(Q, I, p, P, hb)),
        Arr.AR.at.put.other(d, t, I, j, V0, h, hIP, hjP, Lk.lt.ne(j, I, hj)))

# at or past I + n: untouched
def MV.hi(n: Nat, +d: Nat, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +Q: Nat, +I: Nat, +j: Nat, +hj: {Nat.is_lt(j, Nat.add(I, n)) == False{} : Bool}, +hjP: {Nat.is_lt(j, Arr.AR.P2(d)) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(Q, Nat.add(I, n)), 1n+Arr.AR.P2(d)) == True{} : Bool}) -> {Arr.AR.A.at(d, mvT(d, n, t, Q, I), j) == Arr.AR.A.at(d, t, j) : U32}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +P = Arr.AR.P2(d)
      +hIP = Nt.lt.addr(Q, I, P, bI(Q, I, p, P, hb))
      +V0 = Arr.AR.A.at(d, t, Nat.add(Q, I))
      +t1 = Arr.AR.A.put(d, t, I, V0)
      +hj1 = Equal.trans(Bool, Nat.is_lt(j, 1n+Nat.add(I, p)), Nat.is_lt(j, Nat.add(I, 1n+p)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(j, z), 1n+Nat.add(I, p), Nat.add(I, 1n+p), Equal.sym(Nat, Nat.add(I, 1n+p), 1n+Nat.add(I, p), Arr.C4.Nat.add_succ(I, p))), hj)
      +ne = Pk.ge.ne(j, I, Lk.ge.trans(j, 1n+Nat.add(I, p), 1n+I, hj1, Nt.le.flip(I, Nat.add(I, p), Nt.le.addr(I, p))))
      Equal.trans(U32, Arr.AR.A.at(d, mvT(d, p, t1, Q, 1n+I), j), Arr.AR.A.at(d, t1, j), Arr.AR.A.at(d, t, j),
        MV.hi(p, d, t1, Arr.AR.perf.put(d, t, I, V0, h), Q, 1n+I, j, hj1, hjP, bS(Q, I, p, P, hb)),
        Arr.AR.at.put.other(d, t, I, j, V0, h, hIP, hjP, ne))

# Exported: word I + J for J < n holds word Q + I + J
def MV.mid(n: Nat, +d: Nat, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +Q: Nat, +I: Nat, J: Nat, +hJ: {Nat.is_lt(J, n) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(Q, Nat.add(I, n)), 1n+Arr.AR.P2(d)) == True{} : Bool}) -> {Arr.AR.A.at(d, mvT(d, n, t, Q, I), Nat.add(I, J)) == Arr.AR.A.at(d, t, Nat.add(Q, Nat.add(I, J))) : U32}:
  match n J:
    case 0n J:
      Nt.nolt0({Arr.AR.A.at(d, mvT(d, 0n, t, Q, I), Nat.add(I, J)) == Arr.AR.A.at(d, t, Nat.add(Q, Nat.add(I, J))) : U32}, J, hJ)
    case 1n+(+p) 0n:
      +P = Arr.AR.P2(d)
      +hIP = Nt.lt.addr(Q, I, P, bI(Q, I, p, P, hb))
      +V0 = Arr.AR.A.at(d, t, Nat.add(Q, I))
      +t1 = Arr.AR.A.put(d, t, I, V0)
      +eI = Arr.C4.Nat.add_zero(I)
      Equal.trans(U32, Arr.AR.A.at(d, mvT(d, p, t1, Q, 1n+I), Nat.add(I, 0n)), Arr.AR.A.at(d, mvT(d, p, t1, Q, 1n+I), I), Arr.AR.A.at(d, t, Nat.add(Q, Nat.add(I, 0n))),
        Equal.cong(Nat, U32, z => Arr.AR.A.at(d, mvT(d, p, t1, Q, 1n+I), z), Nat.add(I, 0n), I, eI),
        Equal.trans(U32, Arr.AR.A.at(d, mvT(d, p, t1, Q, 1n+I), I), Arr.AR.A.at(d, t1, I), Arr.AR.A.at(d, t, Nat.add(Q, Nat.add(I, 0n))),
          MV.lo(p, d, t1, Arr.AR.perf.put(d, t, I, V0, h), Q, 1n+I, I, Nt.lt.self(I), hIP, bS(Q, I, p, P, hb)),
          Equal.trans(U32, Arr.AR.A.at(d, t1, I), V0, Arr.AR.A.at(d, t, Nat.add(Q, Nat.add(I, 0n))), Arr.AR.at.put.same(d, t, I, V0, h),
            Equal.cong(Nat, U32, z => Arr.AR.A.at(d, t, Nat.add(Q, z)), I, Nat.add(I, 0n), Equal.sym(Nat, Nat.add(I, 0n), I, eI)))))
    case 1n+(+p) 1n+(+J1):
      +P = Arr.AR.P2(d)
      +hIP = Nt.lt.addr(Q, I, P, bI(Q, I, p, P, hb))
      +V0 = Arr.AR.A.at(d, t, Nat.add(Q, I))
      +t1 = Arr.AR.A.put(d, t, I, V0)
      +eS = Arr.C4.Nat.add_succ(I, J1)
      +X = Nat.add(Q, Nat.add(1n+I, J1))
      +hX = Nt.lt.rw(X, Nat.add(Q, Nat.add(I, 1n+J1)), P, Equal.cong(Nat, Nat, z => Nat.add(Q, z), 1n+Nat.add(I, J1), Nat.add(I, 1n+J1), Equal.sym(Nat, Nat.add(I, 1n+J1), 1n+Nat.add(I, J1), eS)), midb(Q, I, 1n+J1, 1n+p, P, hJ, hb))
      Equal.trans(U32, Arr.AR.A.at(d, mvT(d, p, t1, Q, 1n+I), Nat.add(I, 1n+J1)), Arr.AR.A.at(d, mvT(d, p, t1, Q, 1n+I), Nat.add(1n+I, J1)), Arr.AR.A.at(d, t, Nat.add(Q, Nat.add(I, 1n+J1))),
        Equal.cong(Nat, U32, z => Arr.AR.A.at(d, mvT(d, p, t1, Q, 1n+I), z), Nat.add(I, 1n+J1), 1n+Nat.add(I, J1), eS),
        Equal.trans(U32, Arr.AR.A.at(d, mvT(d, p, t1, Q, 1n+I), Nat.add(1n+I, J1)), Arr.AR.A.at(d, t1, X), Arr.AR.A.at(d, t, Nat.add(Q, Nat.add(I, 1n+J1))),
          MV.mid(p, d, t1, Arr.AR.perf.put(d, t, I, V0, h), Q, 1n+I, J1, hJ, bS(Q, I, p, P, hb)),
          Equal.trans(U32, Arr.AR.A.at(d, t1, X), Arr.AR.A.at(d, t, X), Arr.AR.A.at(d, t, Nat.add(Q, Nat.add(I, 1n+J1))),
            Arr.AR.at.put.other(d, t, I, X, V0, h, hIP, hX, ne.past(I, J1, Q)),
            Equal.cong(Nat, U32, z => Arr.AR.A.at(d, t, Nat.add(Q, z)), 1n+Nat.add(I, J1), Nat.add(I, 1n+J1), Equal.sym(Nat, Nat.add(I, 1n+J1), 1n+Nat.add(I, J1), eS)))))

# zero_loop's model: word I zeroed, n times on
def zT(+d: Nat, n: Nat, +t: Arr.D.BT, +I: Nat) -> Arr.D.BT:
  match n:
    case 0n:
      t
    case 1n+(+p):
      zT(d, p, Arr.AR.A.put(d, t, I, 0), 1n+I)

def zT.perf(+d: Nat, n: Nat, +t: Arr.D.BT, +I: Nat, +h: {Arr.AR.perf(d, t) == True{} : Bool}) -> {Arr.AR.perf(d, zT(d, n, t, I)) == True{} : Bool}:
  match n:
    case 0n:
      h
    case 1n+(+p):
      zT.perf(d, p, Arr.AR.A.put(d, t, I, 0), 1n+I, Arr.AR.perf.put(d, t, I, 0, h))

# I < B and the bound one step on, from I + 1 + p <= B
def zI(+I: Nat, +p: Nat, +B: Nat, +hb: {Nat.is_lt(Nat.add(I, 1n+p), 1n+B) == True{} : Bool}) -> {Nat.is_lt(I, B) == True{} : Bool}:
  bI(0n, I, p, B, hb)

def zS(+I: Nat, +p: Nat, +B: Nat, +hb: {Nat.is_lt(Nat.add(I, 1n+p), 1n+B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(1n+I, p), 1n+B) == True{} : Bool}:
  bS(0n, I, p, B, hb)

# Exported: zero_loop is its model
def ZLL(n: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +i: U32, +I: Nat, +hI: {U32.to_nat(i) == I : Nat}, +hb: {Nat.is_lt(Nat.add(I, n), 1n+Arr.AR.P2(d)) == True{} : Bool}) -> {W.zero_loop(n, Arr.AR.toArr(t), i) == Arr.AR.toArr(zT(d, n, t, I)) : Array<U32>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +P = Arr.AR.P2(d)
      +U = Arr.C4.Nat.up(32n, 1n)
      +hIP = zI(I, p, P, hb)
      +hPU = Nt.p2up(d, 32n, hd)
      +hi = Nt.lt.rw(U32.to_nat(i), I, P, hI, hIP)
      +t1 = Arr.AR.A.put(d, t, I, 0)
      +st = Equal.trans(Array<U32>, Array.set(U32, Arr.AR.toArr(t), i, 0), Arr.AR.toArr(Arr.AR.A.put(d, t, U32.to_nat(i), 0)), Arr.AR.toArr(t1), Arr.AR.set.ok(d, Arr.AR.toArr(t), t, {==}, h, hd, i, 0, hi),
        Equal.cong(Nat, Array<U32>, z => Arr.AR.toArr(Arr.AR.A.put(d, t, z, 0)), U32.to_nat(i), I, hI))
      +ei1 = Nt.succ.gen(i, I, hI, Nt.lt.st(I, P, U, hIP, hPU))
      Equal.trans(Array<U32>, W.zero_loop(p, Array.set(U32, Arr.AR.toArr(t), i, 0), (i + 1 : U32)), W.zero_loop(p, Arr.AR.toArr(t1), (i + 1 : U32)), Arr.AR.toArr(zT(d, p, t1, 1n+I)),
        Equal.cong(Array<U32>, Array<U32>, z => W.zero_loop(p, z, (i + 1 : U32)), Array.set(U32, Arr.AR.toArr(t), i, 0), Arr.AR.toArr(t1), st),
        ZLL(p, d, hd, t1, Arr.AR.perf.put(d, t, I, 0, h), (i + 1 : U32), 1n+I, ei1, zS(I, p, P, hb)))

def ZT.lo(n: Nat, +d: Nat, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +I: Nat, +j: Nat, +hj: {Nat.is_lt(j, I) == True{} : Bool}, +hjP: {Nat.is_lt(j, Arr.AR.P2(d)) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(I, n), 1n+Arr.AR.P2(d)) == True{} : Bool}) -> {Arr.AR.A.at(d, zT(d, n, t, I), j) == Arr.AR.A.at(d, t, j) : U32}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +P = Arr.AR.P2(d)
      +t1 = Arr.AR.A.put(d, t, I, 0)
      Equal.trans(U32, Arr.AR.A.at(d, zT(d, p, t1, 1n+I), j), Arr.AR.A.at(d, t1, j), Arr.AR.A.at(d, t, j),
        ZT.lo(p, d, t1, Arr.AR.perf.put(d, t, I, 0, h), 1n+I, j, Nt.lt.succ(j, I, hj), hjP, zS(I, p, P, hb)),
        Arr.AR.at.put.other(d, t, I, j, 0, h, zI(I, p, P, hb), hjP, Lk.lt.ne(j, I, hj)))

def ZT.hi(n: Nat, +d: Nat, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +I: Nat, +j: Nat, +hj: {Nat.is_lt(j, Nat.add(I, n)) == False{} : Bool}, +hjP: {Nat.is_lt(j, Arr.AR.P2(d)) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(I, n), 1n+Arr.AR.P2(d)) == True{} : Bool}) -> {Arr.AR.A.at(d, zT(d, n, t, I), j) == Arr.AR.A.at(d, t, j) : U32}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +P = Arr.AR.P2(d)
      +t1 = Arr.AR.A.put(d, t, I, 0)
      +hj1 = Equal.trans(Bool, Nat.is_lt(j, 1n+Nat.add(I, p)), Nat.is_lt(j, Nat.add(I, 1n+p)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(j, z), 1n+Nat.add(I, p), Nat.add(I, 1n+p), Equal.sym(Nat, Nat.add(I, 1n+p), 1n+Nat.add(I, p), Arr.C4.Nat.add_succ(I, p))), hj)
      +ne = Pk.ge.ne(j, I, Lk.ge.trans(j, 1n+Nat.add(I, p), 1n+I, hj1, Nt.le.flip(I, Nat.add(I, p), Nt.le.addr(I, p))))
      Equal.trans(U32, Arr.AR.A.at(d, zT(d, p, t1, 1n+I), j), Arr.AR.A.at(d, t1, j), Arr.AR.A.at(d, t, j),
        ZT.hi(p, d, t1, Arr.AR.perf.put(d, t, I, 0, h), 1n+I, j, hj1, hjP, zS(I, p, P, hb)),
        Arr.AR.at.put.other(d, t, I, j, 0, h, zI(I, p, P, hb), hjP, ne))

def ZT.in(n: Nat, +d: Nat, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +I: Nat, J: Nat, +hJ: {Nat.is_lt(J, n) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(I, n), 1n+Arr.AR.P2(d)) == True{} : Bool}) -> {Arr.AR.A.at(d, zT(d, n, t, I), Nat.add(I, J)) == 0 : U32}:
  match n J:
    case 0n J:
      Nt.nolt0({Arr.AR.A.at(d, zT(d, 0n, t, I), Nat.add(I, J)) == 0 : U32}, J, hJ)
    case 1n+(+p) 0n:
      +P = Arr.AR.P2(d)
      +t1 = Arr.AR.A.put(d, t, I, 0)
      +eI = Arr.C4.Nat.add_zero(I)
      Equal.trans(U32, Arr.AR.A.at(d, zT(d, p, t1, 1n+I), Nat.add(I, 0n)), Arr.AR.A.at(d, zT(d, p, t1, 1n+I), I), 0,
        Equal.cong(Nat, U32, z => Arr.AR.A.at(d, zT(d, p, t1, 1n+I), z), Nat.add(I, 0n), I, eI),
        Equal.trans(U32, Arr.AR.A.at(d, zT(d, p, t1, 1n+I), I), Arr.AR.A.at(d, t1, I), 0,
          ZT.lo(p, d, t1, Arr.AR.perf.put(d, t, I, 0, h), 1n+I, I, Nt.lt.self(I), zI(I, p, P, hb), zS(I, p, P, hb)),
          Arr.AR.at.put.same(d, t, I, 0, h)))
    case 1n+(+p) 1n+(+J1):
      +P = Arr.AR.P2(d)
      +t1 = Arr.AR.A.put(d, t, I, 0)
      Equal.trans(U32, Arr.AR.A.at(d, zT(d, p, t1, 1n+I), Nat.add(I, 1n+J1)), Arr.AR.A.at(d, zT(d, p, t1, 1n+I), Nat.add(1n+I, J1)), 0,
        Equal.cong(Nat, U32, z => Arr.AR.A.at(d, zT(d, p, t1, 1n+I), z), Nat.add(I, 1n+J1), 1n+Nat.add(I, J1), Arr.C4.Nat.add_succ(I, J1)),
        ZT.in(p, d, t1, Arr.AR.perf.put(d, t, I, 0, h), 1n+I, J1, hJ, zS(I, p, P, hb)))

# The shift
# ---------

# the words of N bytes reach N: 4 q4(N + 3) >= N
def q3(N: Nat) -> {Nat.is_lt(Nat.double(Nat.double(Pk.q4(Nat.add(N, 3n)))), N) == False{} : Bool}:
  match N:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n+(+x):
      q3(x)

# the window (os, packed), its words moved down by Q (K words), the Q
# words after them zeroed
def SF(+d: Nat, +os: List<&2, U32>, +Q: Nat, +K: Nat) -> Arr.D.BT:
  zT(d, Q, mvT(d, K, Pk.packr(d, os), Q, 0n), K)

def SF.perf(+d: Nat, +os: List<&2, U32>, +Q: Nat, +K: Nat) -> {Arr.AR.perf(d, SF(d, os, Q, K)) == True{} : Bool}:
  zT.perf(d, Q, mvT(d, K, Pk.packr(d, os), Q, 0n), K, mvT.perf(d, K, Pk.packr(d, os), Q, 0n, Pk.packr.perf(d, os)))

# word j of the shifted window, past the moved words: zero
def PW2(c2: Bool, +d: Nat, +os: List<&2, U32>, +Q: Nat, +M: Nat, +K: Nat, +he: {Pk.lenn(os) == Nat.add(Nat.double(Nat.double(Q)), M) : Nat}, +hK: {K == Pk.q4(Nat.add(M, 3n)) : Nat}, +hl: {Nat.is_lt(Pk.lenn(os), Nat.double(Nat.double(Arr.AR.P2(d)))) == True{} : Bool}, +hW: {Nat.is_lt(Nat.add(Q, K), Arr.AR.P2(d)) == True{} : Bool}, +j: Nat, +hj: {Nat.is_lt(j, Arr.AR.P2(d)) == True{} : Bool}, +ec1: {Nat.is_lt(j, K) == False{} : Bool}, +ec2: {Nat.is_lt(j, Nat.add(K, Q)) == c2 : Bool}) -> {Arr.AR.A.at(d, SF(d, os, Q, K), j) == Arr.AR.A.at(d, Pk.packr(d, tk(M, os)), j) : U32}:
  match c2:
    case True{}:
      +P = Arr.AR.P2(d)
      +n = Pk.lenn(os)
      +DQ = Nat.double(Nat.double(Q))
      +t = Pk.packr(d, os)
      +MT = mvT(d, K, t, Q, 0n)
      +hbM = Nt.lt.le1(Nat.add(Q, K), P, hW)
      +hbZ = Nt.lt.rw(Nat.add(K, Q), Nat.add(Q, K), 1n+P, Arr.C4.Nat.add_comm(K, Q), hbM)
      +hnM = Equal.trans(Bool, Nat.is_lt(n, M), Nat.is_lt(Nat.add(DQ, M), M), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, M), n, Nat.add(DQ, M), he), Lk.ge.addl(DQ, M, M, Pk.lt.irrefl(M)))
      +eTl = tk.len(M, os, hnM)
      +hlT = Nt.lt.rw(Pk.lenn(tk(M, os)), M, Nat.double(Nat.double(P)), eTl, Nt.le.lt(M, n, Nat.double(Nat.double(P)), Nt.nlt.le(M, n, hnM), hl))
      +eJ = Arr.V.Sub.back(j, K, ec1)
      +J = Nat.sub(j, K)
      +hJQ = Nt.lt.addl.inv(K, J, Q, Nt.lt.rw(Nat.add(K, J), j, Nat.add(K, Q), eJ, ec2))
      +hdK = Equal.trans(Bool, Nat.is_lt(Nat.double(Nat.double(K)), M), Nat.is_lt(Nat.double(Nat.double(Pk.q4(Nat.add(M, 3n)))), M), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.double(Nat.double(z)), M), K, Pk.q4(Nat.add(M, 3n)), hK), q3(M))
      +hg = Equal.trans(Bool, Nat.is_lt(Nat.double(Nat.double(j)), Pk.lenn(tk(M, os))), Nat.is_lt(Nat.double(Nat.double(j)), M), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.double(Nat.double(j)), z), Pk.lenn(tk(M, os)), M, eTl),
        Lk.ge.trans(Nat.double(Nat.double(j)), Nat.double(Nat.double(K)), M, Lk.dd.le(j, K, ec1), hdK))
      Equal.trans(U32, Arr.AR.A.at(d, SF(d, os, Q, K), j), 0, Arr.AR.A.at(d, Pk.packr(d, tk(M, os)), j),
        Equal.trans(U32, Arr.AR.A.at(d, zT(d, Q, MT, K), j), Arr.AR.A.at(d, zT(d, Q, MT, K), Nat.add(K, J)), 0,
          Equal.cong(Nat, U32, z => Arr.AR.A.at(d, zT(d, Q, MT, K), z), j, Nat.add(K, J), Equal.sym(Nat, Nat.add(K, J), j, eJ)),
          ZT.in(Q, d, MT, mvT.perf(d, K, t, Q, 0n, Pk.packr.perf(d, os)), K, J, hJQ, hbZ)),
        Equal.sym(U32, Arr.AR.A.at(d, Pk.packr(d, tk(M, os)), j), 0, pk.hi(d, tk(M, os), j, hlT, hj, hg)))
    case False{}:
      +P = Arr.AR.P2(d)
      +n = Pk.lenn(os)
      +DQ = Nat.double(Nat.double(Q))
      +t = Pk.packr(d, os)
      +MT = mvT(d, K, t, Q, 0n)
      +hbM = Nt.lt.le1(Nat.add(Q, K), P, hW)
      +hbZ = Nt.lt.rw(Nat.add(K, Q), Nat.add(Q, K), 1n+P, Arr.C4.Nat.add_comm(K, Q), hbM)
      +hnM = Equal.trans(Bool, Nat.is_lt(n, M), Nat.is_lt(Nat.add(DQ, M), M), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, M), n, Nat.add(DQ, M), he), Lk.ge.addl(DQ, M, M, Pk.lt.irrefl(M)))
      +eTl = tk.len(M, os, hnM)
      +hlT = Nt.lt.rw(Pk.lenn(tk(M, os)), M, Nat.double(Nat.double(P)), eTl, Nt.le.lt(M, n, Nat.double(Nat.double(P)), Nt.nlt.le(M, n, hnM), hl))
      +eW = Equal.trans(Nat, Pk.q4(Nat.add(n, 3n)), Pk.q4(Nat.add(DQ, Nat.add(M, 3n))), Nat.add(Q, K),
        Equal.trans(Nat, Pk.q4(Nat.add(n, 3n)), Pk.q4(Nat.add(Nat.add(DQ, M), 3n)), Pk.q4(Nat.add(DQ, Nat.add(M, 3n))),
          Equal.cong(Nat, Nat, z => Pk.q4(Nat.add(z, 3n)), n, Nat.add(DQ, M), he),
          Equal.cong(Nat, Nat, z => Pk.q4(z), Nat.add(Nat.add(DQ, M), 3n), Nat.add(DQ, Nat.add(M, 3n)), Arr.C4.Nat.add_assoc(DQ, M, 3n))),
        Equal.trans(Nat, Pk.q4(Nat.add(DQ, Nat.add(M, 3n))), Nat.add(Q, Pk.q4(Nat.add(M, 3n))), Nat.add(Q, K), q4.sh(Q, Nat.add(M, 3n)),
          Equal.cong(Nat, Nat, z => Nat.add(Q, z), Pk.q4(Nat.add(M, 3n)), K, Equal.sym(Nat, K, Pk.q4(Nat.add(M, 3n)), hK))))
      +hdW = Equal.trans(Bool, Nat.is_lt(Nat.double(Nat.double(Nat.add(K, Q))), n), Nat.is_lt(Nat.double(Nat.double(Pk.q4(Nat.add(n, 3n)))), n), False{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.double(Nat.double(z)), n), Nat.add(K, Q), Pk.q4(Nat.add(n, 3n)), Equal.trans(Nat, Nat.add(K, Q), Nat.add(Q, K), Pk.q4(Nat.add(n, 3n)), Arr.C4.Nat.add_comm(K, Q), Equal.sym(Nat, Pk.q4(Nat.add(n, 3n)), Nat.add(Q, K), eW))),
        q3(n))
      +hg = Lk.ge.trans(Nat.double(Nat.double(j)), Nat.double(Nat.double(Nat.add(K, Q))), n, Lk.dd.le(j, Nat.add(K, Q), ec2), hdW)
      +hg2 = Equal.trans(Bool, Nat.is_lt(Nat.double(Nat.double(j)), Pk.lenn(tk(M, os))), Nat.is_lt(Nat.double(Nat.double(j)), M), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.double(Nat.double(j)), z), Pk.lenn(tk(M, os)), M, eTl),
        Lk.ge.trans(Nat.double(Nat.double(j)), n, M, hg, hnM))
      Equal.trans(U32, Arr.AR.A.at(d, SF(d, os, Q, K), j), Arr.AR.A.at(d, MT, j), Arr.AR.A.at(d, Pk.packr(d, tk(M, os)), j),
        ZT.hi(Q, d, MT, mvT.perf(d, K, t, Q, 0n, Pk.packr.perf(d, os)), K, j, ec2, hj, hbZ),
        Equal.trans(U32, Arr.AR.A.at(d, MT, j), Arr.AR.A.at(d, t, j), Arr.AR.A.at(d, Pk.packr(d, tk(M, os)), j),
          MV.hi(K, d, t, Pk.packr.perf(d, os), Q, 0n, j, ec1, hj, hbM),
          Equal.trans(U32, Arr.AR.A.at(d, t, j), 0, Arr.AR.A.at(d, Pk.packr(d, tk(M, os)), j), pk.hi(d, os, j, hl, hj, hg),
            Equal.sym(U32, Arr.AR.A.at(d, Pk.packr(d, tk(M, os)), j), 0, pk.hi(d, tk(M, os), j, hlT, hj, hg2)))))

# word j of the shifted window, among the moved words: word Q + j
def PW1(c1: Bool, +d: Nat, +os: List<&2, U32>, +Q: Nat, +M: Nat, +K: Nat, +he: {Pk.lenn(os) == Nat.add(Nat.double(Nat.double(Q)), M) : Nat}, +hK: {K == Pk.q4(Nat.add(M, 3n)) : Nat}, +hl: {Nat.is_lt(Pk.lenn(os), Nat.double(Nat.double(Arr.AR.P2(d)))) == True{} : Bool}, +hW: {Nat.is_lt(Nat.add(Q, K), Arr.AR.P2(d)) == True{} : Bool}, +j: Nat, +hj: {Nat.is_lt(j, Arr.AR.P2(d)) == True{} : Bool}, +ec1: {Nat.is_lt(j, K) == c1 : Bool}) -> {Arr.AR.A.at(d, SF(d, os, Q, K), j) == Arr.AR.A.at(d, Pk.packr(d, tk(M, os)), j) : U32}:
  match c1:
    case True{}:
      +P = Arr.AR.P2(d)
      +t = Pk.packr(d, os)
      +MT = mvT(d, K, t, Q, 0n)
      +hbM = Nt.lt.le1(Nat.add(Q, K), P, hW)
      +hbZ = Nt.lt.rw(Nat.add(K, Q), Nat.add(Q, K), 1n+P, Arr.C4.Nat.add_comm(K, Q), hbM)
      +hQj = Arr.BP.lt.trans(Nat.add(Q, j), Nat.add(Q, K), P, Nt.lt.addl(Q, j, K, ec1), hW)
      Equal.trans(U32, Arr.AR.A.at(d, SF(d, os, Q, K), j), Arr.AR.A.at(d, MT, j), Arr.AR.A.at(d, Pk.packr(d, tk(M, os)), j),
        ZT.lo(Q, d, MT, mvT.perf(d, K, t, Q, 0n, Pk.packr.perf(d, os)), K, j, ec1, hj, hbZ),
        Equal.trans(U32, Arr.AR.A.at(d, MT, j), Arr.AR.A.at(d, t, Nat.add(Q, j)), Arr.AR.A.at(d, Pk.packr(d, tk(M, os)), j),
          MV.mid(K, d, t, Pk.packr.perf(d, os), Q, 0n, j, ec1, hbM),
          pk.shift(d, Q, M, os, he, hl, j, hQj)))
    case False{}:
      PW2(Nat.is_lt(j, Nat.add(K, Q)), d, os, Q, M, K, he, hK, hl, hW, j, hj, ec1, {==})

# the shifted window and the packed bytes agree up to word k
def SHP(k: Nat, +d: Nat, +os: List<&2, U32>, +Q: Nat, +M: Nat, +K: Nat, +he: {Pk.lenn(os) == Nat.add(Nat.double(Nat.double(Q)), M) : Nat}, +hK: {K == Pk.q4(Nat.add(M, 3n)) : Nat}, +hl: {Nat.is_lt(Pk.lenn(os), Nat.double(Nat.double(Arr.AR.P2(d)))) == True{} : Bool}, +hW: {Nat.is_lt(Nat.add(Q, K), Arr.AR.P2(d)) == True{} : Bool}, +hk: {Nat.is_lt(k, 1n+Arr.AR.P2(d)) == True{} : Bool}) -> {Sk.pre(d, SF(d, os, Q, K), k) == Sk.pre(d, Pk.packr(d, tk(M, os)), k) : Arr.D.BT}:
  match k:
    case 0n:
      Equal.trans(Arr.D.BT, Sk.pre(d, SF(d, os, Q, K), 0n), Pk.Zt(d), Sk.pre(d, Pk.packr(d, tk(M, os)), 0n), Sk.pre.zero(d, SF(d, os, Q, K), SF.perf(d, os, Q, K)),
        Equal.sym(Arr.D.BT, Sk.pre(d, Pk.packr(d, tk(M, os)), 0n), Pk.Zt(d), Sk.pre.zero(d, Pk.packr(d, tk(M, os)), Pk.packr.perf(d, tk(M, os)))))
    case 1n+(+p):
      pre.eq(d, SF(d, os, Q, K), Pk.packr(d, tk(M, os)), SF.perf(d, os, Q, K), Pk.packr.perf(d, tk(M, os)), p, hk,
        SHP(p, d, os, Q, M, K, he, hK, hl, hW, Nt.lt.le1(p, Arr.AR.P2(d), hk)),
        PW1(Nat.is_lt(p, K), d, os, Q, M, K, he, hK, hl, hW, p, hk, {==}))

# Exported: the shifted window's tree is the packed most recent bytes
def SFT(+d: Nat, +os: List<&2, U32>, +Q: Nat, +M: Nat, +K: Nat, +he: {Pk.lenn(os) == Nat.add(Nat.double(Nat.double(Q)), M) : Nat}, +hK: {K == Pk.q4(Nat.add(M, 3n)) : Nat}, +hl: {Nat.is_lt(Pk.lenn(os), Nat.double(Nat.double(Arr.AR.P2(d)))) == True{} : Bool}, +hW: {Nat.is_lt(Nat.add(Q, K), Arr.AR.P2(d)) == True{} : Bool}) -> {SF(d, os, Q, K) == Pk.packr(d, tk(M, os)) : Arr.D.BT}:
  pre.all(d, SF(d, os, Q, K), Pk.packr(d, tk(M, os)), SF.perf(d, os, Q, K), Pk.packr.perf(d, tk(M, os)),
    SHP(Arr.AR.P2(d), d, os, Q, M, K, he, hK, hl, hW, Nt.lt.self(Arr.AR.P2(d))))

# Exported: W.shift of the window holding os (pos bytes), by s = 4Q <= pos
# bytes, holds its most recent pos - s bytes
def SHIFT(+d: Nat, +hd2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +os: List<&2, U32>, +pos: U32, +s: U32, +Q: Nat, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hs: {U32.to_nat(s) == Nat.double(Nat.double(Q)) : Nat}, +hQ: {Nat.is_lt(Pk.lenn(os), Nat.double(Nat.double(Q))) == False{} : Bool}, +hl: {Nat.is_lt(Nat.add(Pk.lenn(os), 3n), Nat.double(Nat.double(Arr.AR.P2(d)))) == True{} : Bool}) -> {W.shift(Arr.AR.toArr(Pk.packr(d, os)), s, pos) == Arr.AR.toArr(Pk.packr(d, tk(Nat.sub(Pk.lenn(os), Nat.double(Nat.double(Q))), os))) : Array<U32>}:
  +n = Pk.lenn(os)
  +DQ = Nat.double(Nat.double(Q))
  +M = Nat.sub(n, DQ)
  +K = Pk.q4(Nat.add(M, 3n))
  +P = Arr.AR.P2(d)
  +U = Arr.C4.Nat.up(32n, 1n)
  +t = Pk.packr(d, os)
  +MT = mvT(d, K, t, Q, 0n)
  +hd = Pk.lt.pred(d, 32n, Pk.lt.pred(1n+d, 32n, hd2))
  +he = Equal.sym(Nat, Nat.add(DQ, M), n, Arr.V.Sub.back(n, DQ, hQ))
  +hl1 = ltl(n, 3n, Nat.double(Nat.double(P)), hl)
  +eW = Equal.trans(Nat, Pk.q4(Nat.add(n, 3n)), Pk.q4(Nat.add(DQ, Nat.add(M, 3n))), Nat.add(Q, K),
    Equal.trans(Nat, Pk.q4(Nat.add(n, 3n)), Pk.q4(Nat.add(Nat.add(DQ, M), 3n)), Pk.q4(Nat.add(DQ, Nat.add(M, 3n))),
      Equal.cong(Nat, Nat, z => Pk.q4(Nat.add(z, 3n)), n, Nat.add(DQ, M), he),
      Equal.cong(Nat, Nat, z => Pk.q4(z), Nat.add(Nat.add(DQ, M), 3n), Nat.add(DQ, Nat.add(M, 3n)), Arr.C4.Nat.add_assoc(DQ, M, 3n))),
    q4.sh(Q, Nat.add(M, 3n)))
  +hW = Nt.lt.rw(Nat.add(Q, K), Pk.q4(Nat.add(n, 3n)), P, Equal.sym(Nat, Pk.q4(Nat.add(n, 3n)), Nat.add(Q, K), eW), Pk.q4.lt(Nat.add(n, 3n), P, hl))
  +hbM = Nt.lt.le1(Nat.add(Q, K), P, hW)
  +hbZ = Nt.lt.rw(Nat.add(K, Q), Nat.add(Q, K), 1n+P, Arr.C4.Nat.add_comm(K, Q), hbM)
  +e3n = Nt.uaeq(pos, 3, n, 3n, hp, {==})
  +hU3 = Nt.lt.rw(Nat.add(U32.to_nat(pos), U32.to_nat(3)), Nat.add(n, 3n), U, e3n, Arr.BP.lt.trans(Nat.add(n, 3n), Arr.AR.P2(2n+d), U, hl, Nt.p2up(2n+d, 32n, hd2)))
  +e3 = Equal.trans(Nat, U32.to_nat((pos + 3 : U32)), Nat.add(U32.to_nat(pos), U32.to_nat(3)), Nat.add(n, 3n), Arr.BP.U.add(pos, 3, hU3), e3n)
  +Wv = ((pos + 3) >> 2n : U32)
  +Qv = (s >> 2n : U32)
  +ew = Equal.trans(Nat, U32.to_nat(Wv), Pk.q4(U32.to_nat((pos + 3 : U32))), Nat.add(Q, K), Pk.idx.q((pos + 3 : U32)),
    Equal.trans(Nat, Pk.q4(U32.to_nat((pos + 3 : U32))), Pk.q4(Nat.add(n, 3n)), Nat.add(Q, K), Equal.cong(Nat, Nat, z => Pk.q4(z), U32.to_nat((pos + 3 : U32)), Nat.add(n, 3n), e3), eW))
  +eq = Equal.trans(Nat, U32.to_nat(Qv), Pk.q4(U32.to_nat(s)), Q, Pk.idx.q(s),
    Equal.trans(Nat, Pk.q4(U32.to_nat(s)), Pk.q4(DQ), Q, Equal.cong(Nat, Nat, z => Pk.q4(z), U32.to_nat(s), DQ, hs), Pk.q4.c0(Q)))
  +hge = Equal.trans(Bool, Nat.is_lt(U32.to_nat(Wv), U32.to_nat(Qv)), Nat.is_lt(Nat.add(Q, K), Q), False{},
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(Wv), U32.to_nat(Qv)), Nat.is_lt(Nat.add(Q, K), U32.to_nat(Qv)), Nat.is_lt(Nat.add(Q, K), Q),
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(Qv)), U32.to_nat(Wv), Nat.add(Q, K), ew),
      Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(Q, K), z), U32.to_nat(Qv), Q, eq)),
    Nt.le.flip(Q, Nat.add(Q, K), Nt.le.addr(Q, K)))
  +Kv = (Wv - Qv : U32)
  +ek = Equal.trans(Nat, U32.to_nat(Kv), Nat.sub(U32.to_nat(Wv), U32.to_nat(Qv)), K, Arr.BP.U.sub(Wv, Qv, hge),
    Equal.trans(Nat, Nat.sub(U32.to_nat(Wv), U32.to_nat(Qv)), Nat.sub(Nat.add(Q, K), U32.to_nat(Qv)), K,
      Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(Qv)), U32.to_nat(Wv), Nat.add(Q, K), ew),
      Equal.trans(Nat, Nat.sub(Nat.add(Q, K), U32.to_nat(Qv)), Nat.sub(Nat.add(Q, K), Q), K,
        Equal.cong(Nat, Nat, z => Nat.sub(Nat.add(Q, K), z), U32.to_nat(Qv), Q, eq), Arr.V.Sub.add(Q, K))))
  +c1 = Equal.cong(Nat, Array<U32>, z => W.zero_loop(z, W.mv_arr(W.mv_loop(U32.to_nat(Kv), W.Mv{Arr.AR.toArr(t)}, Qv, 0)), Kv), U32.to_nat(Qv), Q, eq)
  +c2 = Equal.cong(Nat, Array<U32>, z => W.zero_loop(Q, W.mv_arr(W.mv_loop(z, W.Mv{Arr.AR.toArr(t)}, Qv, 0)), Kv), U32.to_nat(Kv), K, ek)
  +c3 = Equal.cong(W.Mv, Array<U32>, z => W.zero_loop(Q, W.mv_arr(z), Kv), W.mv_loop(K, W.Mv{Arr.AR.toArr(t)}, Qv, 0), W.Mv{Arr.AR.toArr(MT)}, MVL(K, d, hd, t, Pk.packr.perf(d, os), Qv, 0, Q, 0n, eq, {==}, hbM))
  +c4 = ZLL(Q, d, hd, MT, mvT.perf(d, K, t, Q, 0n, Pk.packr.perf(d, os)), Kv, K, ek, hbZ)
  +c5 = Equal.cong(Arr.D.BT, Array<U32>, z => Arr.AR.toArr(z), SF(d, os, Q, K), Pk.packr(d, tk(M, os)), SFT(d, os, Q, M, K, he, {==}, hl1, hW))
  Equal.trans(Array<U32>, W.zero_loop(U32.to_nat(Qv), W.mv_arr(W.mv_loop(U32.to_nat(Kv), W.Mv{Arr.AR.toArr(t)}, Qv, 0)), Kv), W.zero_loop(Q, W.mv_arr(W.mv_loop(U32.to_nat(Kv), W.Mv{Arr.AR.toArr(t)}, Qv, 0)), Kv), Arr.AR.toArr(Pk.packr(d, tk(M, os))), c1,
    Equal.trans(Array<U32>, W.zero_loop(Q, W.mv_arr(W.mv_loop(U32.to_nat(Kv), W.Mv{Arr.AR.toArr(t)}, Qv, 0)), Kv), W.zero_loop(Q, W.mv_arr(W.mv_loop(K, W.Mv{Arr.AR.toArr(t)}, Qv, 0)), Kv), Arr.AR.toArr(Pk.packr(d, tk(M, os))), c2,
      Equal.trans(Array<U32>, W.zero_loop(Q, W.mv_arr(W.mv_loop(K, W.Mv{Arr.AR.toArr(t)}, Qv, 0)), Kv), W.zero_loop(Q, Arr.AR.toArr(MT), Kv), Arr.AR.toArr(Pk.packr(d, tk(M, os))), c3,
        Equal.trans(Array<U32>, W.zero_loop(Q, Arr.AR.toArr(MT), Kv), Arr.AR.toArr(SF(d, os, Q, K)), Arr.AR.toArr(Pk.packr(d, tk(M, os))), c4, c5))))
