# Lemma C's accept step, on lists (PAR-PLAN.md 3, C, Accept). A run's
# output so far is a suffix of the whole output F it ends with (wdi's
# FSFX: the model only prepends), and its output window os2 has as many
# elements as its pos says. So os2 is the last |os2| elements of F
# (whatever the model at the stop is: nothing compares models). With the
# true F = rmap(W, Y) ++ G and each plane's F = rmap(Pi, Y), the three
# windows are rmap(W, Ys) and rmap(Pi, Ys) for the same suffix Ys of the
# marker-level output Y, and plst's RES2 resolves the planes through W.
import Base
import ../specx.bend as X
import ./plst.bend as Ps
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

# Lists, most recent first
# ------------------------

def lenn.lapp(+xs: List<&2, U32>, +ys: List<&2, U32>) -> {Pk.lenn(Lk.lapp(xs, ys)) == Nat.add(Pk.lenn(xs), Pk.lenn(ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(Lk.lapp(t, ys)), Nat.add(Pk.lenn(t), Pk.lenn(ys)), lenn.lapp(t, ys))

def add.cl(+c: Nat, +a: Nat, +b: Nat, +e: {Nat.add(c, a) == Nat.add(c, b) : Nat}) -> {a == b : Nat}:
  match c:
    case 0n:
      e
    case 1n+(+k):
      add.cl(k, a, b, Equal.cong(Nat, Nat, z => Nt.prd(z), 1n+Nat.add(k, a), 1n+Nat.add(k, b), e))

def add.cr(+c: Nat, +a: Nat, +b: Nat, +e: {Nat.add(a, c) == Nat.add(b, c) : Nat}) -> {a == b : Nat}:
  add.cl(c, a, b, Equal.trans(Nat, Nat.add(c, a), Nat.add(a, c), Nat.add(c, b), Arr.C4.Nat.add_comm(c, a),
    Equal.trans(Nat, Nat.add(a, c), Nat.add(b, c), Nat.add(c, b), e, Arr.C4.Nat.add_comm(b, c))))

def hd0(+l: List<&2, U32>) -> U32:
  match l:
    case Nil{}:
      0
    case Con{+h, +t}:
      h

def tl0(+l: List<&2, U32>) -> List<&2, U32>:
  match l:
    case Nil{}:
      []
    case Con{+h, +t}:
      t

def rcancel.go(+x: List<&2, U32>, +y: List<&2, U32>, +g: List<&2, U32>, +hl: {Pk.lenn(x) == Pk.lenn(y) : Nat}, +e: {Lk.lapp(x, g) == Lk.lapp(y, g) : List<&2, U32>}) -> {x == y : List<&2, U32>}:
  match x y:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+b, +u}:
      Nt.clash0({Nil{} == Con{b, u} : List<&2, U32>}, Pk.lenn(u), hl)
    case Con{+a, +t} Nil{}:
      Nt.clash0({Con{a, t} == Nil{} : List<&2, U32>}, Pk.lenn(t), Equal.sym(Nat, 1n+Pk.lenn(t), 0n, hl))
    case Con{+a, +t} Con{+b, +u}:
      +eh = Equal.cong(List<&2, U32>, U32, l => hd0(l), Con{a, Lk.lapp(t, g)}, Con{b, Lk.lapp(u, g)}, e)
      +et = Equal.cong(List<&2, U32>, List<&2, U32>, l => tl0(l), Con{a, Lk.lapp(t, g)}, Con{b, Lk.lapp(u, g)}, e)
      +hl2 = Equal.cong(Nat, Nat, z => Nt.prd(z), 1n+Pk.lenn(t), 1n+Pk.lenn(u), hl)
      +ih = rcancel.go(t, u, g, hl2, et)
      Equal.trans(List<&2, U32>, Con{a, t}, Con{b, t}, Con{b, u}, Equal.cong(U32, List<&2, U32>, v => Con{v, t}, a, b, eh), Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{b, l}, t, u, ih))

# x ++ g == y ++ g gives x == y
def rcancel(+x: List<&2, U32>, +y: List<&2, U32>, +g: List<&2, U32>, +e: {Lk.lapp(x, g) == Lk.lapp(y, g) : List<&2, U32>}) -> {x == y : List<&2, U32>}:
  +el = Equal.trans(Nat, Nat.add(Pk.lenn(x), Pk.lenn(g)), Pk.lenn(Lk.lapp(x, g)), Nat.add(Pk.lenn(y), Pk.lenn(g)), Equal.sym(Nat, Pk.lenn(Lk.lapp(x, g)), Nat.add(Pk.lenn(x), Pk.lenn(g)), lenn.lapp(x, g)),
    Equal.trans(Nat, Pk.lenn(Lk.lapp(x, g)), Pk.lenn(Lk.lapp(y, g)), Nat.add(Pk.lenn(y), Pk.lenn(g)), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), Lk.lapp(x, g), Lk.lapp(y, g), e), lenn.lapp(y, g)))
  rcancel.go(x, y, g, add.cr(Pk.lenn(g), Pk.lenn(x), Pk.lenn(y), el), e)

def drop0(+s: List<&2, U32>) -> {List.drop(&2, U32, s, 0n) == s : List<&2, U32>}:
  match s:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      {==}

# dropping the |d| prepended elements leaves s
def drop.lapp(+d: List<&2, U32>, +s: List<&2, U32>) -> {List.drop(&2, U32, Lk.lapp(d, s), Pk.lenn(d)) == s : List<&2, U32>}:
  match d:
    case Nil{}:
      drop0(s)
    case Con{+h, +t}:
      drop.lapp(t, s)

def drop.rmap(+w: List<&2, U32>, +ys: List<&2, U32>, +k: Nat) -> {List.drop(&2, U32, X.rmap(w, ys), k) == X.rmap(w, List.drop(&2, U32, ys, k)) : List<&2, U32>}:
  match ys k:
    case Nil{} k:
      {==}
    case Con{+y, +t} 0n:
      {==}
    case Con{+y, +t} 1n+(+p):
      drop.rmap(w, t, p)

def sub.addl(+a: Nat, +b: Nat) -> {Nat.sub(Nat.add(a, b), b) == a : Nat}:
  match b:
    case 0n:
      Equal.trans(Nat, Nat.sub(Nat.add(a, 0n), 0n), Nat.add(a, 0n), a, Lk.sub0(Nat.add(a, 0n)), Arr.C4.Nat.add_zero(a))
    case 1n+(+k):
      Equal.trans(Nat, Nat.sub(Nat.add(a, 1n+k), 1n+k), Nat.sub(1n+Nat.add(a, k), 1n+k), a, Equal.cong(Nat, Nat, z => Nat.sub(z, 1n+k), Nat.add(a, 1n+k), 1n+Nat.add(a, k), Arr.C4.Nat.add_succ(a, k)), sub.addl(a, k))

def rmap.lenn(+w: List<&2, U32>, +a: List<&2, U32>) -> {Pk.lenn(X.rmap(w, a)) == Pk.lenn(a) : Nat}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(X.rmap(w, t)), Pk.lenn(t), rmap.lenn(w, t))

# the window's elements, k from the end
def sfx(+L: Nat, +M: List<&2, U32>) -> List<&2, U32>:
  List.drop(&2, U32, M, Nat.sub(Pk.lenn(M), L))

# Exported: a window os2 whose ++ g is a suffix of M ++ g is M's last |os2|
def SUF(+M: List<&2, U32>, +os2: List<&2, U32>, +g: List<&2, U32>, +d: List<&2, U32>, +e: {Lk.lapp(M, g) == Lk.lapp(d, Lk.lapp(os2, g)) : List<&2, U32>}) -> {os2 == sfx(Pk.lenn(os2), M) : List<&2, U32>}:
  +eM = rcancel(M, Lk.lapp(d, os2), g, Equal.trans(List<&2, U32>, Lk.lapp(M, g), Lk.lapp(d, Lk.lapp(os2, g)), Lk.lapp(Lk.lapp(d, os2), g), e, Equal.sym(List<&2, U32>, Lk.lapp(Lk.lapp(d, os2), g), Lk.lapp(d, Lk.lapp(os2, g)), Lk.lapp.assoc(d, os2, g))))
  +eL = Equal.trans(Nat, Nat.sub(Pk.lenn(M), Pk.lenn(os2)), Nat.sub(Pk.lenn(Lk.lapp(d, os2)), Pk.lenn(os2)), Pk.lenn(d), Equal.cong(List<&2, U32>, Nat, l => Nat.sub(Pk.lenn(l), Pk.lenn(os2)), M, Lk.lapp(d, os2), eM),
    Equal.trans(Nat, Nat.sub(Pk.lenn(Lk.lapp(d, os2)), Pk.lenn(os2)), Nat.sub(Nat.add(Pk.lenn(d), Pk.lenn(os2)), Pk.lenn(os2)), Pk.lenn(d), Equal.cong(Nat, Nat, z => Nat.sub(z, Pk.lenn(os2)), Pk.lenn(Lk.lapp(d, os2)), Nat.add(Pk.lenn(d), Pk.lenn(os2)), lenn.lapp(d, os2)), sub.addl(Pk.lenn(d), Pk.lenn(os2))))
  Equal.sym(List<&2, U32>, sfx(Pk.lenn(os2), M), os2,
    Equal.trans(List<&2, U32>, List.drop(&2, U32, M, Nat.sub(Pk.lenn(M), Pk.lenn(os2))), List.drop(&2, U32, Lk.lapp(d, os2), Pk.lenn(d)), os2,
      Equal.trans(List<&2, U32>, List.drop(&2, U32, M, Nat.sub(Pk.lenn(M), Pk.lenn(os2))), List.drop(&2, U32, M, Pk.lenn(d)), List.drop(&2, U32, Lk.lapp(d, os2), Pk.lenn(d)),
        Equal.cong(Nat, List<&2, U32>, k => List.drop(&2, U32, M, k), Nat.sub(Pk.lenn(M), Pk.lenn(os2)), Pk.lenn(d), eL),
        Equal.cong(List<&2, U32>, List<&2, U32>, l => List.drop(&2, U32, l, Pk.lenn(d)), M, Lk.lapp(d, os2), eM)),
      drop.lapp(d, os2)))

# the last L of rmap(w, ys) are rmap(w, ·) of the last L of ys
def sfx.rmap(+w: List<&2, U32>, +ys: List<&2, U32>, +L: Nat) -> {sfx(L, X.rmap(w, ys)) == X.rmap(w, sfx(L, ys)) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, List.drop(&2, U32, X.rmap(w, ys), Nat.sub(Pk.lenn(X.rmap(w, ys)), L)), List.drop(&2, U32, X.rmap(w, ys), Nat.sub(Pk.lenn(ys), L)), X.rmap(w, sfx(L, ys)),
    Equal.cong(Nat, List<&2, U32>, z => List.drop(&2, U32, X.rmap(w, ys), Nat.sub(z, L)), Pk.lenn(X.rmap(w, ys)), Pk.lenn(ys), rmap.lenn(w, ys)),
    drop.rmap(w, ys, Nat.sub(Pk.lenn(ys), L)))

# Exported: the accept step's three windows. The true run's whole output
# is rmap(W, Y) ++ G and its window osT (++ G) a suffix of it; each plane's
# is rmap(Pi, Y) and its window osi a suffix; the three windows have the
# same length. Then the planes' windows resolve through W to the true one.
def ACC3(+W: List<&2, U32>, +N: Nat, +hN: {Nat.mul(128n, 256n) == N : Nat}, +hW: {List.length(&2, U32, W) == N : Nat}, +Y: List<&2, U32>, +G: List<&2, U32>,
    +osT: List<&2, U32>, +dT: List<&2, U32>, +eT: {Lk.lapp(X.rmap(W, Y), G) == Lk.lapp(dT, Lk.lapp(osT, G)) : List<&2, U32>},
    +os1: List<&2, U32>, +d1: List<&2, U32>, +e1: {Lk.lapp(X.rmap(X.plane1(X.marks_go(N, 0)), Y), []) == Lk.lapp(d1, Lk.lapp(os1, [])) : List<&2, U32>},
    +os2: List<&2, U32>, +d2: List<&2, U32>, +e2: {Lk.lapp(X.rmap(X.plane2(X.marks_go(N, 0)), Y), []) == Lk.lapp(d2, Lk.lapp(os2, [])) : List<&2, U32>},
    +L: Nat, +hT: {Pk.lenn(osT) == L : Nat}, +h1: {Pk.lenn(os1) == L : Nat}, +h2: {Pk.lenn(os2) == L : Nat}) -> {X.rmap2(W, os1, os2) == osT : List<&2, U32>}:
  +P1 = X.plane1(X.marks_go(N, 0))
  +P2 = X.plane2(X.marks_go(N, 0))
  +Ys = sfx(L, Y)
  +sT = Equal.trans(List<&2, U32>, osT, sfx(Pk.lenn(osT), X.rmap(W, Y)), X.rmap(W, Ys), SUF(X.rmap(W, Y), osT, G, dT, eT),
    Equal.trans(List<&2, U32>, sfx(Pk.lenn(osT), X.rmap(W, Y)), sfx(L, X.rmap(W, Y)), X.rmap(W, Ys), Equal.cong(Nat, List<&2, U32>, k => sfx(k, X.rmap(W, Y)), Pk.lenn(osT), L, hT), sfx.rmap(W, Y, L)))
  +s1 = Equal.trans(List<&2, U32>, os1, sfx(Pk.lenn(os1), X.rmap(P1, Y)), X.rmap(P1, Ys), SUF(X.rmap(P1, Y), os1, [], d1, e1),
    Equal.trans(List<&2, U32>, sfx(Pk.lenn(os1), X.rmap(P1, Y)), sfx(L, X.rmap(P1, Y)), X.rmap(P1, Ys), Equal.cong(Nat, List<&2, U32>, k => sfx(k, X.rmap(P1, Y)), Pk.lenn(os1), L, h1), sfx.rmap(P1, Y, L)))
  +s2 = Equal.trans(List<&2, U32>, os2, sfx(Pk.lenn(os2), X.rmap(P2, Y)), X.rmap(P2, Ys), SUF(X.rmap(P2, Y), os2, [], d2, e2),
    Equal.trans(List<&2, U32>, sfx(Pk.lenn(os2), X.rmap(P2, Y)), sfx(L, X.rmap(P2, Y)), X.rmap(P2, Ys), Equal.cong(Nat, List<&2, U32>, k => sfx(k, X.rmap(P2, Y)), Pk.lenn(os2), L, h2), sfx.rmap(P2, Y, L)))
  Equal.trans(List<&2, U32>, X.rmap2(W, os1, os2), X.rmap2(W, X.rmap(P1, Ys), X.rmap(P2, Ys)), osT,
    Equal.trans(List<&2, U32>, X.rmap2(W, os1, os2), X.rmap2(W, X.rmap(P1, Ys), os2), X.rmap2(W, X.rmap(P1, Ys), X.rmap(P2, Ys)),
      Equal.cong(List<&2, U32>, List<&2, U32>, l => X.rmap2(W, l, os2), os1, X.rmap(P1, Ys), s1),
      Equal.cong(List<&2, U32>, List<&2, U32>, l => X.rmap2(W, X.rmap(P1, Ys), l), os2, X.rmap(P2, Ys), s2)),
    Equal.trans(List<&2, U32>, X.rmap2(W, X.rmap(P1, Ys), X.rmap(P2, Ys)), X.rmap(W, Ys), osT, Ps.RES2(W, N, hN, hW, Ys), Equal.sym(List<&2, U32>, osT, X.rmap(W, Ys), sT)))
