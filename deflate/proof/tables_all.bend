# The check of every distance 1..32768 that proof/tables.bend's distance
# lemmas take as hD. It runs the encoder's distance code 32768 times, so
# only the top proof imports this file. It runs chk2, which computes the
# distance code once per distance (T.dok recomputes it in every conjunct),
# and chk.eq shows chk2 is T.chk.
import Base
import ./tables.bend as T
import ../deflate.bend as D

def dk(+dist: U32, +c: U32) -> Bool:
  +e = D.dist_extra(c)
  +b = D.dist_base(c)
  +x = (dist - b : U32)
  Bool.and(U32.is_le(c, 29), Bool.and(U32.is_lt(x, U32.shln(1, U32.to_nat(e))), Bool.and(U32.is_eq(U32.add(b, x), dist), U32.is_lt(e, 16))))

def dko(+dist: U32) -> Bool:
  dk(dist, T.dc(dist))

def chk2(+n: Nat, +k: U32) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+(+p):
      Bool.and(dko(k), chk2(p, (k + 1 : U32)))

def chk.eq(+n: Nat, +k: U32) -> {T.chk(T.KD{}, n, k) == chk2(n, k) : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Bool, Bool, r => Bool.and(T.dok(k), r), T.chk(T.KD{}, p, (k + 1 : U32)), chk2(p, (k + 1 : U32)), chk.eq(p, (k + 1 : U32)))


def dists() -> {T.chk(T.KD{}, U32.to_nat(32768), 1) == True{} : Bool}:
  Equal.trans(Bool, T.chk(T.KD{}, U32.to_nat(32768), 1), chk2(U32.to_nat(32768), 1), True{}, chk.eq(U32.to_nat(32768), 1), {==})
