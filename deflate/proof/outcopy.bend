# inflate's word-wide copies (copy_words, copy_wide, copy_pick) against the
# byte-at-a-time copy spec Ob.cpy: with dist >= 4 a four-byte window read
# from dist back never overlaps the bytes it is about to write.
import Base
import ./spec.bend as S
import ./rbits.bend as RB
import ./array.bend as Arr
import ./packed.bend as Pk
import ./bytes.bend as By
import ./link.bend as Lk
import ./reader.bend as Rd
import ./outbuf.bend as Ob
import ./outword.bend as Ow
import ../deflate.bend as D
import gralha-byte-words@0.1.0.0/words.bend as Words

# Lists
# -----

# growing the list does not change the bytes before its old end
def SpS(+b: U32, +r: List<&2, U32>, +j: Nat, +h: {Nat.is_lt(j, Pk.lenn(r)) == True{} : Bool}) -> {Pk.Sp(Con{b, r}, j) == Pk.Sp(r, j) : U32}:
  Equal.cong(Bool, U32, c => Bool.pick(U32, c, U32.and(b, 255), Pk.Sp(r, j)), Nat.is_eq(j, Pk.lenn(r)), False{}, Lk.lt.ne(j, Pk.lenn(r), h))

def sub.s1(+Dd: Nat, +n: Nat, +h: {Nat.is_lt(n, Dd) == False{} : Bool}) -> {Nat.sub(1n+n, Dd) == 1n+Nat.sub(n, Dd) : Nat}:
  match Dd n:
    case 0n n:
      Equal.cong(Nat, Nat, z => 1n+z, n, Nat.sub(n, 0n), Equal.sym(Nat, Nat.sub(n, 0n), n, Lk.sub0(n)))
    case 1n+(+e) 0n:
      Arr.C1.Bool.clash.tf({Nat.sub(1n, 1n+e) == 1n+Nat.sub(0n, 1n+e) : Nat}, h)
    case 1n+(+e) 1n+(+m):
      sub.s1(e, m, h)

# k + (n - D) < n for k < D <= n
def sub.lt2(+Dd: Nat, +n: Nat, +k: Nat, +hk: {Nat.is_lt(k, Dd) == True{} : Bool}, +hD: {Nat.is_lt(n, Dd) == False{} : Bool}) -> {Nat.is_lt(Nat.add(k, Nat.sub(n, Dd)), n) == True{} : Bool}:
  match Dd n k:
    case 0n n k:
      Rd.nolt0({Nat.is_lt(Nat.add(k, Nat.sub(n, 0n)), n) == True{} : Bool}, k, hk)
    case 1n+(+e) 0n k:
      Arr.C1.Bool.clash.tf({Nat.is_lt(Nat.add(k, Nat.sub(0n, 1n+e)), 0n) == True{} : Bool}, hD)
    case 1n+(+e) 1n+(+m) 0n:
      Rd.sub.lt(m, e, 1n+m, Lk.lt.self(m))
    case 1n+(+e) 1n+(+m) 1n+(+j):
      sub.lt2(e, m, j, hk, hD)

def lt.up(+a: Nat, +n: Nat, +h: {Nat.is_lt(a, n) == True{} : Bool}) -> {Nat.is_lt(a, 1n+n) == True{} : Bool}:
  Arr.V.Lt.succ(a, n, h)

# a byte is the U32 of its low byte
def sp.b4(+os: List<&2, U32>, +k: Nat) -> {Pk.Sp(os, k) == By.b4(By.byte0(Pk.Sp(os, k)), Word.zero(8n), Word.zero(8n), Word.zero(8n)) : U32}:
  Equal.trans(U32, Pk.Sp(os, k), U32.and(Pk.Sp(os, k), 255), By.b4(By.byte0(Pk.Sp(os, k)), Word.zero(8n), Word.zero(8n), Word.zero(8n)),
    Equal.sym(U32, U32.and(Pk.Sp(os, k), 255), Pk.Sp(os, k), Ob.and255(Pk.Sp(os, k), Rd.Sp.hi(os, k))), Pk.mask.b4(Pk.Sp(os, k)))

# Four bytes of a copy from at least four back
# --------------------------------------------

def cpy4(+os: List<&2, U32>, +Dd: Nat, +h4: {Nat.is_lt(Dd, 4n) == False{} : Bool}, +hD: {Nat.is_lt(Pk.lenn(os), Dd) == False{} : Bool}) -> {Ob.cpy(4n, os, Dd) == Con{Pk.Sp(os, 3n+Nat.sub(Pk.lenn(os), Dd)), Con{Pk.Sp(os, 2n+Nat.sub(Pk.lenn(os), Dd)), Con{Pk.Sp(os, 1n+Nat.sub(Pk.lenn(os), Dd)), Con{Pk.Sp(os, Nat.sub(Pk.lenn(os), Dd)), os}}}} : List<&2, U32>}:
  +n = Pk.lenn(os)
  +J = Nat.sub(n, Dd)
  +L1 : List<&2, U32> = Con{Pk.Sp(os, J), os}
  +L2 : List<&2, U32> = Con{Pk.Sp(os, 1n+J), L1}
  +L3 : List<&2, U32> = Con{Pk.Sp(os, 2n+J), L2}
  +L4 : List<&2, U32> = Con{Pk.Sp(os, 3n+J), L3}
  +hDl1 = Ob.le.succ(n, Dd, hD)
  +k2 = Rd.lt.le(4n, 2n, Dd, {==}, Rd.ge.lt(Dd, 4n, h4))
  +k3 = Rd.lt.le(4n, 3n, Dd, {==}, Rd.ge.lt(Dd, 4n, h4))
  +j1 = sub.lt2(Dd, n, 1n, Rd.lt.le(4n, 1n, Dd, {==}, Rd.ge.lt(Dd, 4n, h4)), hD)
  +j2 = sub.lt2(Dd, n, 2n, k2, hD)
  +j3 = sub.lt2(Dd, n, 3n, k3, hD)
  +s1 = Equal.trans(U32, Pk.Sp(L1, Nat.sub(1n+n, Dd)), Pk.Sp(L1, 1n+J), Pk.Sp(os, 1n+J), Equal.cong(Nat, U32, z => Pk.Sp(L1, z), Nat.sub(1n+n, Dd), 1n+J, sub.s1(Dd, n, hD)), SpS(Pk.Sp(os, J), os, 1n+J, j1))
  +s2 = Equal.trans(U32, Pk.Sp(L2, Nat.sub(2n+n, Dd)), Pk.Sp(L2, 2n+J), Pk.Sp(os, 2n+J),
    Equal.cong(Nat, U32, z => Pk.Sp(L2, z), Nat.sub(2n+n, Dd), 2n+J, Equal.trans(Nat, Nat.sub(2n+n, Dd), 1n+Nat.sub(1n+n, Dd), 2n+J, sub.s1(Dd, 1n+n, hDl1), Equal.cong(Nat, Nat, z => 1n+z, Nat.sub(1n+n, Dd), 1n+J, sub.s1(Dd, n, hD)))),
    Equal.trans(U32, Pk.Sp(L2, 2n+J), Pk.Sp(L1, 2n+J), Pk.Sp(os, 2n+J), SpS(Pk.Sp(os, 1n+J), L1, 2n+J, lt.up(2n+J, n, j2)), SpS(Pk.Sp(os, J), os, 2n+J, j2)))
  +hDl2 = Ob.le.succ(1n+n, Dd, hDl1)
  +s3 = Equal.trans(U32, Pk.Sp(L3, Nat.sub(3n+n, Dd)), Pk.Sp(L3, 3n+J), Pk.Sp(os, 3n+J),
    Equal.cong(Nat, U32, z => Pk.Sp(L3, z), Nat.sub(3n+n, Dd), 3n+J, Equal.trans(Nat, Nat.sub(3n+n, Dd), 1n+Nat.sub(2n+n, Dd), 3n+J, sub.s1(Dd, 2n+n, hDl2), Equal.cong(Nat, Nat, z => 1n+z, Nat.sub(2n+n, Dd), 2n+J, Equal.trans(Nat, Nat.sub(2n+n, Dd), 1n+Nat.sub(1n+n, Dd), 2n+J, sub.s1(Dd, 1n+n, hDl1), Equal.cong(Nat, Nat, z => 1n+z, Nat.sub(1n+n, Dd), 1n+J, sub.s1(Dd, n, hD)))))),
    Equal.trans(U32, Pk.Sp(L3, 3n+J), Pk.Sp(L2, 3n+J), Pk.Sp(os, 3n+J), SpS(Pk.Sp(os, 2n+J), L2, 3n+J, lt.up(3n+J, 1n+n, lt.up(3n+J, n, j3))),
      Equal.trans(U32, Pk.Sp(L2, 3n+J), Pk.Sp(L1, 3n+J), Pk.Sp(os, 3n+J), SpS(Pk.Sp(os, 1n+J), L1, 3n+J, lt.up(3n+J, n, j3)), SpS(Pk.Sp(os, J), os, 3n+J, j3))))
  Equal.trans(List<&2, U32>, Ob.cpy(3n, L1, Dd), Ob.cpy(2n, L2, Dd), L4,
    Equal.cong(U32, List<&2, U32>, x => Ob.cpy(2n, Con{x, L1}, Dd), Pk.Sp(L1, Nat.sub(1n+n, Dd)), Pk.Sp(os, 1n+J), s1),
    Equal.trans(List<&2, U32>, Ob.cpy(2n, L2, Dd), Ob.cpy(1n, L3, Dd), L4,
      Equal.cong(U32, List<&2, U32>, x => Ob.cpy(1n, Con{x, L2}, Dd), Pk.Sp(L2, Nat.sub(2n+n, Dd)), Pk.Sp(os, 2n+J), s2),
      Equal.cong(U32, List<&2, U32>, x => Con{x, L3}, Pk.Sp(L3, Nat.sub(3n+n, Dd)), Pk.Sp(os, 3n+J), s3)))
