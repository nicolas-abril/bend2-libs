# Huffman layer, the decoder's tables: offsets, symbols in canonical order,
# the canonical walk and the fast table, against spec.bend's codes.
import Base
import ./spec.bend as S
import ./array.bend as Arr
import ./hmath.bend as H
import ./hbits.bend as B
import ./hcnt.bend as K
import ./packed.bend as Pk
import ../deflate.bend as D

# Offsets: how many live symbols have a shorter code
# ---------------------------------------------------

def osc(+l: List<&2, Nat>, +j: Nat) -> Nat:
  match l:
    case Nil{}:
      0n
    case Con{+h, +t}:
      Nat.add(H.pk(Bool.and(Nat.is_lt(0n, h), Nat.is_lt(h, j))), osc(t, j))

def ix(+h: Nat, +x: Nat) -> Nat:
  Bool.pick(Nat, Nat.is_eq(h, x), 1n, 0n)

def ind3.z(+g: Nat) -> {H.pk(Bool.and(Nat.is_lt(0n, 2n+g), Nat.is_lt(2n+g, 2n))) == Nat.add(H.pk(Bool.and(Nat.is_lt(0n, 2n+g), Nat.is_lt(2n+g, 1n))), ix(2n+g, 1n)) : Nat}:
  %Equal.sym(Bool, Nat.is_lt(g, 0n), False{}, Arr.V.Lt.no0(g)) : {H.pk(_) == 0n : Nat}
  {==}

# [0 < h < 2 + m] = [0 < h < 1 + m] + [h = 1 + m]
def ind3(+h: Nat, +m: Nat) -> {H.pk(Bool.and(Nat.is_lt(0n, h), Nat.is_lt(h, 2n+m))) == Nat.add(H.pk(Bool.and(Nat.is_lt(0n, h), Nat.is_lt(h, 1n+m))), ix(h, 1n+m)) : Nat}:
  match h m:
    case 0n m:
      {==}
    case 1n 0n:
      {==}
    case 1n 1n+(+k):
      {==}
    case 2n+(+g) 0n:
      ind3.z(g)
    case 2n+(+g) 1n+(+k):
      ind3(1n+g, k)

# osc(l, 2 + m) = osc(l, 1 + m) + hcount(l, 1 + m)
def os.step(+l: List<&2, Nat>, +m: Nat) -> {osc(l, 2n+m) == Nat.add(osc(l, 1n+m), S.hcnt(l, S.lenl(l), 1n+m)) : Nat}:
  match l:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +A = H.pk(Bool.and(Nat.is_lt(0n, h), Nat.is_lt(h, 1n+m)))
      +I = ix(h, 1n+m)
      +O = osc(t, 1n+m)
      +Hc = S.hcnt(t, S.lenl(t), 1n+m)
      Equal.trans(Nat, Nat.add(H.pk(Bool.and(Nat.is_lt(0n, h), Nat.is_lt(h, 2n+m))), osc(t, 2n+m)), Nat.add(Nat.add(A, I), Nat.add(O, Hc)), Nat.add(Nat.add(A, O), Nat.add(I, Hc)),
        Equal.trans(Nat, Nat.add(H.pk(Bool.and(Nat.is_lt(0n, h), Nat.is_lt(h, 2n+m))), osc(t, 2n+m)), Nat.add(Nat.add(A, I), osc(t, 2n+m)), Nat.add(Nat.add(A, I), Nat.add(O, Hc)),
          Equal.cong(Nat, Nat, z => Nat.add(z, osc(t, 2n+m)), H.pk(Bool.and(Nat.is_lt(0n, h), Nat.is_lt(h, 2n+m))), Nat.add(A, I), ind3(h, m)),
          Equal.cong(Nat, Nat, z => Nat.add(Nat.add(A, I), z), osc(t, 2n+m), Nat.add(O, Hc), os.step(t, m))),
        Arr.C4.Nat.add_swap(A, I, O, Hc))

def os.one1(+h: Nat, +t: List<&2, Nat>, +e: {osc(t, 1n) == 0n : Nat}) -> {Nat.add(H.pk(Bool.and(Nat.is_lt(0n, h), Nat.is_lt(h, 1n))), osc(t, 1n)) == 0n : Nat}:
  match h:
    case 0n:
      e
    case 1n+(+k):
      %Equal.sym(Bool, Nat.is_lt(k, 0n), False{}, Arr.V.Lt.no0(k)) : {Nat.add(H.pk(_), osc(t, 1n)) == 0n : Nat}
      e

def succ.no(+l: Nat) -> {Nat.is_lt(1n+l, l) == False{} : Bool}:
  match l:
    case 0n:
      {==}
    case 1n+(+k):
      succ.no(k)

def os.le1(b: Bool, +n: Nat, +o: Nat, +h: {Nat.is_lt(n, o) == False{} : Bool}) -> {Nat.is_lt(1n+n, Nat.add(H.pk(b), o)) == False{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      H.le.trans(o, n, 1n+n, h, succ.no(n))

def os.one(+l: List<&2, Nat>) -> {osc(l, 1n) == 0n : Nat}:
  match l:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      os.one1(h, t, os.one(t))

def os.le(+l: List<&2, Nat>, +j: Nat) -> {Nat.is_lt(S.lenl(l), osc(l, j)) == False{} : Bool}:
  match l:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      os.le1(Bool.and(Nat.is_lt(0n, h), Nat.is_lt(h, j)), S.lenl(t), osc(t, j), os.le(t, j))
