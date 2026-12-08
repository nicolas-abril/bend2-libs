# SPEC.bend against the proof's model, copies (PROOF-PLAN.md, "SPEC.bend and
# the model"): SPEC's output grows at the end, the model's history (onto
# the output, most recent first) at the front; SPEC's copy is the model's
# rep, for a distance within the output.
import Base
import ../SPEC.bend as Sp
import ./stream.bend as St
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk
import ./hufflens.bend as Hl
import ./hmath.bend as H

def onto.app(+o: List<&2, U32>, +ys: List<&2, U32>, +h: List<&2, U32>) -> {St.onto(List.append(&2, U32, o, ys), h) == St.onto(ys, St.onto(o, h)) : List<&2, U32>}:
  match o:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      onto.app(t, ys, Con{x, h})

def onto.len(+o: List<&2, U32>, +h: List<&2, U32>) -> {Pk.lenn(St.onto(o, h)) == Nat.add(List.length(&2, U32, o), Pk.lenn(h)) : Nat}:
  match o:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.trans(Nat, Pk.lenn(St.onto(t, Con{x, h})), Nat.add(List.length(&2, U32, t), 1n+Pk.lenn(h)), 1n+Nat.add(List.length(&2, U32, t), Pk.lenn(h)), onto.len(t, Con{x, h}), Arr.C4.Nat.add_succ(List.length(&2, U32, t), Pk.lenn(h)))

def len.snoc(+o: List<&2, U32>, +x: U32) -> {List.length(&2, U32, List.append(&2, U32, o, [x])) == 1n+List.length(&2, U32, o) : Nat}:
  match o:
    case Nil{}:
      {==}
    case Con{+y, +t}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, U32, List.append(&2, U32, t, [x])), 1n+List.length(&2, U32, t), len.snoc(t, x))

# reaching past o's own bytes reads h's
def back.far(+o: List<&2, U32>, +g: List<&2, U32>, +j: Nat) -> {St.back(St.onto(o, g), Nat.add(List.length(&2, U32, o), 1n+j)) == St.back(g, 1n+j) : U32}:
  match o:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +L = List.length(&2, U32, t)
      Equal.trans(U32, St.back(St.onto(t, Con{x, g}), 1n+Nat.add(L, 1n+j)), St.back(St.onto(t, Con{x, g}), Nat.add(L, 2n+j)), St.back(g, 1n+j),
        Equal.cong(Nat, U32, z => St.back(St.onto(t, Con{x, g}), z), 1n+Nat.add(L, 1n+j), Nat.add(L, 2n+j), Equal.sym(Nat, Nat.add(L, 2n+j), 1n+Nat.add(L, 1n+j), Arr.C4.Nat.add_succ(L, 1n+j))),
        back.far(t, Con{x, g}, 1n+j))

def s1(+L: Nat) -> {Nat.add(L, 1n) == 1n+L : Nat}:
  Equal.trans(Nat, Nat.add(L, 1n), 1n+Nat.add(L, 0n), 1n+L, Arr.C4.Nat.add_succ(L, 0n), Equal.cong(Nat, Nat, z => 1n+z, Nat.add(L, 0n), L, Arr.C4.Nat.add_zero(L)))

# byte i of o is the one length(o) - i back
def at.back(+o: List<&2, U32>, +g: List<&2, U32>, +i: Nat, +hi: {Nat.is_lt(i, List.length(&2, U32, o)) == True{} : Bool}) -> {Sp.at(o, i) == St.back(St.onto(o, g), Nat.sub(List.length(&2, U32, o), i)) : U32}:
  match o i:
    case Nil{} i:
      Nt.nolt0({Sp.at([], i) == St.back(St.onto([], g), Nat.sub(0n, i)) : U32}, i, hi)
    case Con{+x, +t} 0n:
      +L = List.length(&2, U32, t)
      Equal.sym(U32, St.back(St.onto(t, Con{x, g}), 1n+L), x,
        Equal.trans(U32, St.back(St.onto(t, Con{x, g}), 1n+L), St.back(St.onto(t, Con{x, g}), Nat.add(L, 1n)), x,
          Equal.cong(Nat, U32, z => St.back(St.onto(t, Con{x, g}), z), 1n+L, Nat.add(L, 1n), Equal.sym(Nat, Nat.add(L, 1n), 1n+L, s1(L))),
          back.far(t, Con{x, g}, 0n)))
    case Con{+x, +t} 1n+(+p):
      at.back(t, Con{x, g}, p, hi)

def at.oob(+o: List<&2, U32>) -> {Sp.at(o, List.length(&2, U32, o)) == 0 : U32}:
  match o:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      at.oob(t)

def back0(+h: List<&2, U32>) -> {St.back(h, 0n) == 0 : U32}:
  match h:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      {==}

def sub0(+L: Nat) -> {Nat.sub(L, 0n) == L : Nat}:
  match L:
    case 0n:
      {==}
    case 1n+(+p):
      {==}

def subself(+M: Nat) -> {Nat.sub(1n+M, 1n+M) == 0n : Nat}:
  match M:
    case 0n:
      {==}
    case 1n+(+q):
      subself(q)

# M - e <= M
def sub.le(+M: Nat, +e: Nat) -> {Nat.is_lt(M, Nat.sub(M, e)) == False{} : Bool}:
  match M e:
    case 0n e:
      {==}
    case 1n+(+q) 0n:
      H.lt.irr(1n+q)
    case 1n+(+q) 1n+(+f):
      Hl.nl.trans(Nat.sub(q, f), q, 1n+q, sub.le(q, f), Arr.V.Lt.asym(q, 1n+q, Nt.lt.self(q)))

# (1 + M) - k = 1 + (M - k) for k <= M
def subsucc(+M: Nat, +k: Nat, +h: {Nat.is_lt(M, k) == False{} : Bool}) -> {Nat.sub(1n+M, k) == 1n+Nat.sub(M, k) : Nat}:
  match M k:
    case M 0n:
      Equal.cong(Nat, Nat, z => 1n+z, M, Nat.sub(M, 0n), Equal.sym(Nat, Nat.sub(M, 0n), M, sub0(M)))
    case 0n 1n+(+j):
      Arr.C1.Bool.clash.tf({Nat.sub(1n, 1n+j) == 1n+Nat.sub(0n, 1n+j) : Nat}, h)
    case 1n+(+N) 1n+(+j):
      subsucc(N, j, h)

# L - (L - d) = d and L - d < L, for 1 <= d <= L
def subsub(+L: Nat, +d: Nat, +h: {Nat.is_lt(d, 1n+L) == True{} : Bool}) -> {Nat.sub(L, Nat.sub(L, d)) == d : Nat}:
  match L d:
    case 0n 0n:
      {==}
    case 0n 1n+(+e):
      Nt.nolt0({Nat.sub(0n, Nat.sub(0n, 1n+e)) == 1n+e : Nat}, e, h)
    case 1n+(+M) 0n:
      Equal.trans(Nat, Nat.sub(1n+M, Nat.sub(1n+M, 0n)), Nat.sub(1n+M, 1n+M), 0n, {==}, subself(M))
    case 1n+(+M) 1n+(+e):
      Equal.trans(Nat, Nat.sub(1n+M, Nat.sub(M, e)), 1n+Nat.sub(M, Nat.sub(M, e)), 1n+e, subsucc(M, Nat.sub(M, e), sub.le(M, e)), Equal.cong(Nat, Nat, z => 1n+z, Nat.sub(M, Nat.sub(M, e)), e, subsub(M, e, h)))

def sub.lt1(+L: Nat, +e: Nat, +h: {Nat.is_lt(e, L) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(L, 1n+e), L) == True{} : Bool}:
  match L e:
    case 0n e:
      Nt.nolt0({Nat.is_lt(Nat.sub(0n, 1n+e), 0n) == True{} : Bool}, e, h)
    case 1n+(+M) 0n:
      Equal.trans(Bool, Nat.is_lt(Nat.sub(M, 0n), 1n+M), Nat.is_lt(M, 1n+M), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+M), Nat.sub(M, 0n), M, sub0(M)), Nt.lt.self(M))
    case 1n+(+M) 1n+(+f):
      Arr.V.Lt.succ(Nat.sub(M, 1n+f), M, sub.lt1(M, f, h))

# the byte d back (d <= length(o)): SPEC's index, the model's back
def at.d(+o: List<&2, U32>, +d: Nat, +hd: {Nat.is_lt(d, 1n+List.length(&2, U32, o)) == True{} : Bool}) -> {Sp.at(o, Nat.sub(List.length(&2, U32, o), d)) == St.back(St.onto(o, []), d) : U32}:
  match d:
    case 0n:
      Equal.trans(U32, Sp.at(o, Nat.sub(List.length(&2, U32, o), 0n)), 0, St.back(St.onto(o, []), 0n),
        Equal.trans(U32, Sp.at(o, Nat.sub(List.length(&2, U32, o), 0n)), Sp.at(o, List.length(&2, U32, o)), 0, Equal.cong(Nat, U32, z => Sp.at(o, z), Nat.sub(List.length(&2, U32, o), 0n), List.length(&2, U32, o), sub0(List.length(&2, U32, o))), at.oob(o)),
        Equal.sym(U32, St.back(St.onto(o, []), 0n), 0, back0(St.onto(o, []))))
    case 1n+(+e):
      Equal.trans(U32, Sp.at(o, Nat.sub(List.length(&2, U32, o), 1n+e)), St.back(St.onto(o, []), Nat.sub(List.length(&2, U32, o), Nat.sub(List.length(&2, U32, o), 1n+e))), St.back(St.onto(o, []), 1n+e),
        at.back(o, [], Nat.sub(List.length(&2, U32, o), 1n+e), sub.lt1(List.length(&2, U32, o), e, hd)),
        Equal.cong(Nat, U32, z => St.back(St.onto(o, []), z), Nat.sub(List.length(&2, U32, o), Nat.sub(List.length(&2, U32, o), 1n+e)), 1n+e, subsub(List.length(&2, U32, o), 1n+e, hd)))

# SPEC's copy is rep on the history
def copy.eq(l: Nat, +out: List<&2, U32>, +d: Nat, +hd: {Nat.is_lt(d, 1n+List.length(&2, U32, out)) == True{} : Bool}) -> {St.onto(Sp.copy(l, out, d), []) == St.rep(l, d, St.onto(out, [])) : List<&2, U32>}:
  match l:
    case 0n:
      {==}
    case 1n+(+k):
      +x = Sp.at(out, Nat.sub(List.length(&2, U32, out), d))
      +o2 = List.append(&2, U32, out, [x])
      +H = St.onto(out, [])
      +hd2 = Equal.trans(Bool, Nat.is_lt(d, 1n+List.length(&2, U32, o2)), Nat.is_lt(d, 2n+List.length(&2, U32, out)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(d, 1n+z), List.length(&2, U32, o2), 1n+List.length(&2, U32, out), len.snoc(out, x)),
        Arr.V.Lt.succ(d, 1n+List.length(&2, U32, out), hd))
      +e1 = Equal.trans(List<&2, U32>, St.onto(o2, []), St.onto([x], H), Con{St.back(H, d), H}, onto.app(out, [x], []),
        Equal.cong(U32, List<&2, U32>, z => Con{z, H}, x, St.back(H, d), at.d(out, d, hd)))
      Equal.trans(List<&2, U32>, St.onto(Sp.copy(k, o2, d), []), St.rep(k, d, St.onto(o2, [])), St.rep(k, d, Con{St.back(H, d), H}),
        copy.eq(k, o2, d, hd2),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => St.rep(k, d, z), St.onto(o2, []), Con{St.back(H, d), H}, e1))
