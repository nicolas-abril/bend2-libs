# inflate's word-wide copies (copy_words, copy_wide, copy_pick) against the
# byte-at-a-time copy spec Ob.cpy: with dist >= 4 a four-byte window read
# from dist back never overlaps the bytes it is about to write.
import Base
import ./spec.bend as S
import ./rbits.bend as RB
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/bytes.bend as By
import ../../proof-kit/lists.bend as Lk
import ./reader.bend as Rd
import ./outbuf.bend as Ob
import ./outword.bend as Ow
import ../deflate.bend as D
import ../../byte-words/words.bend as Words
import ../../proof-kit/nat.bend as Nt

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
      Nt.nolt0({Nat.is_lt(Nat.add(k, Nat.sub(n, 0n)), n) == True{} : Bool}, k, hk)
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
  +k2 = Nt.lt.le(4n, 2n, Dd, {==}, Nt.ge.lt(Dd, 4n, h4))
  +k3 = Nt.lt.le(4n, 3n, Dd, {==}, Nt.ge.lt(Dd, 4n, h4))
  +j1 = sub.lt2(Dd, n, 1n, Nt.lt.le(4n, 1n, Dd, {==}, Nt.ge.lt(Dd, 4n, h4)), hD)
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

def con4(+os: List<&2, U32>, +a0: U32, +a1: U32, +a2: U32, +a3: U32, +c0: U32, +c1: U32, +c2: U32, +c3: U32, +e0: {a0 == c0 : U32}, +e1: {a1 == c1 : U32}, +e2: {a2 == c2 : U32}, +e3: {a3 == c3 : U32}) -> {Con{a3, Con{a2, Con{a1, Con{a0, os}}}} == Con{c3, Con{c2, Con{c1, Con{c0, os}}}} : List<&2, U32>}:
  %e0 : {Con{a3, Con{a2, Con{a1, Con{a0, os}}}} == Con{c3, Con{c2, Con{c1, Con{_, os}}}} : List<&2, U32>}
  %e1 : {Con{a3, Con{a2, Con{a1, Con{a0, os}}}} == Con{c3, Con{c2, Con{_, Con{a0, os}}}} : List<&2, U32>}
  %e2 : {Con{a3, Con{a2, Con{a1, Con{a0, os}}}} == Con{c3, Con{_, Con{a1, Con{a0, os}}}} : List<&2, U32>}
  %e3 : {Con{a3, Con{a2, Con{a1, Con{a0, os}}}} == Con{_, Con{a2, Con{a1, Con{a0, os}}}} : List<&2, U32>}
  {==}

def lenn.cpy(k: Nat, +os: List<&2, U32>, +Dd: Nat) -> {Pk.lenn(Ob.cpy(k, os, Dd)) == Nat.add(k, Pk.lenn(os)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+j):
      Equal.trans(Nat, Pk.lenn(Ob.cpy(j, Con{Pk.Sp(os, Nat.sub(Pk.lenn(os), Dd)), os}, Dd)), Nat.add(j, 1n+Pk.lenn(os)), 1n+Nat.add(j, Pk.lenn(os)),
        lenn.cpy(j, Con{Pk.Sp(os, Nat.sub(Pk.lenn(os), Dd)), os}, Dd), Arr.C4.Nat.add_succ(j, Pk.lenn(os)))

def add4s(+x: Nat, +y: Nat) -> {Nat.add(x, 4n+y) == 4n+Nat.add(x, y) : Nat}:
  Equal.trans(Nat, Nat.add(x, 4n+y), 1n+Nat.add(x, 3n+y), 4n+Nat.add(x, y), Arr.C4.Nat.add_succ(x, 3n+y),
    Equal.cong(Nat, Nat, z => 1n+z, Nat.add(x, 3n+y), 3n+Nat.add(x, y), Equal.trans(Nat, Nat.add(x, 3n+y), 1n+Nat.add(x, 2n+y), 3n+Nat.add(x, y), Arr.C4.Nat.add_succ(x, 2n+y),
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(x, 2n+y), 2n+Nat.add(x, y), Equal.trans(Nat, Nat.add(x, 2n+y), 1n+Nat.add(x, 1n+y), 2n+Nat.add(x, y), Arr.C4.Nat.add_succ(x, 1n+y),
        Equal.cong(Nat, Nat, z => 1n+z, Nat.add(x, 1n+y), 1n+Nat.add(x, y), Arr.C4.Nat.add_succ(x, y)))))))

def four() -> {U32.to_nat(4) == 4n : Nat}:
  {==}

# pos + 4 counts four more
def add4.ok(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +p: U32, +n: Nat, +hP: {U32.to_nat(p) == n : Nat}, +h: {Nat.is_lt(4n+n, Lk.Bd(d)) == True{} : Bool}) -> {U32.to_nat((p + 4 : U32)) == 4n+n : Nat}:
  +h1 = Arr.BP.lt.trans(4n+n, Lk.Bd(d), Arr.C4.Nat.up(32n, 1n), h, Lk.Bd.lt(d, h2))
  +e1 = Equal.trans(Nat, Nat.add(U32.to_nat(p), U32.to_nat(4)), Nat.add(n, 4n), 4n+n,
    Equal.trans(Nat, Nat.add(U32.to_nat(p), U32.to_nat(4)), Nat.add(n, U32.to_nat(4)), Nat.add(n, 4n), Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(4)), U32.to_nat(p), n, hP), Equal.cong(Nat, Nat, z => Nat.add(n, z), U32.to_nat(4), 4n, four())),
    Arr.C4.Nat.add_comm(n, 4n))
  +hs = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(p), U32.to_nat(4)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(4n+n, Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(U32.to_nat(p), U32.to_nat(4)), 4n+n, e1), h1)
  Equal.trans(Nat, U32.to_nat((p + 4 : U32)), Nat.add(U32.to_nat(p), U32.to_nat(4)), 4n+n, Arr.BP.U.add(p, 4, hs), e1)

# nw words of a copy, four bytes at a time
def cpyw(nw: Nat, +os: List<&2, U32>, +Dd: Nat) -> List<&2, U32>:
  match nw:
    case 0n:
      os
    case 1n+(+p):
      cpyw(p, Ob.cpy(4n, os, Dd), Dd)

def ge4(+n: Nat, +Dd: Nat, +h: {Nat.is_lt(n, Dd) == False{} : Bool}) -> {Nat.is_lt(4n+n, Dd) == False{} : Bool}:
  Ob.le.succ(3n+n, Dd, Ob.le.succ(2n+n, Dd, Ob.le.succ(1n+n, Dd, Ob.le.succ(n, Dd, h))))

# copy_words appends nw words of the copy
def cw.ok(nw: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +os: List<&2, U32>, +pos: U32, +dist: U32, +Dd: Nat, +hP: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hD: {U32.to_nat(dist) == Dd : Nat}, +h4: {Nat.is_lt(Dd, 4n) == False{} : Bool}, +hDl: {Nat.is_lt(Pk.lenn(os), Dd) == False{} : Bool}, +hb: {Nat.is_lt(Nat.add(Ob.dd(nw), Pk.lenn(os)), Lk.Bd(d)) == True{} : Bool}) -> {D.copy_words(nw, D.Cp{Arr.AR.toArr(Pk.packr(d, os))}, pos, dist) == D.Cp{Arr.AR.toArr(Pk.packr(d, cpyw(nw, os, Dd)))} : D.Cp}:
  match nw:
    case 0n:
      {==}
    case 1n+(+p):
      +n = Pk.lenn(os)
      +J = Nat.sub(n, Dd)
      +T = Pk.packr(d, os)
      +os2 = Ob.cpy(4n, os, Dd)
      +hb2 = Equal.trans(Bool, Nat.is_lt(Nat.add(Ob.dd(p), 4n+n), Lk.Bd(d)), Nat.is_lt(4n+Nat.add(Ob.dd(p), n), Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(d)), Nat.add(Ob.dd(p), 4n+n), 4n+Nat.add(Ob.dd(p), n), add4s(Ob.dd(p), n)), hb)
      +h4n = Nt.lt.addr(Ob.dd(p), 4n+n, Lk.Bd(d), hb2)
      +hl = Nt.lt.addr(4n, n, Lk.Bd(d), h4n)
      +hj = Rd.tk.cnt(pos, dist, n, Dd, hP, hD, hDl)
      +hJ4 = Arr.BP.lt.trans(Nat.add(4n, J), 1n+n, Lk.Bd(d), sub.lt2(Dd, n, 3n, Nt.lt.le(4n, 3n, Dd, {==}, Nt.ge.lt(Dd, 4n, h4)), hDl), Nt.lt.addr(3n, 1n+n, Lk.Bd(d), h4n))
      +V = By.b4(By.byte0(Pk.Sp(os, J)), By.byte0(Pk.Sp(os, 1n+J)), By.byte0(Pk.Sp(os, 2n+J)), By.byte0(Pk.Sp(os, 3n+J)))
      +Z = Word.zero(8n)
      +el = Equal.cong(Array<U32> & U32, D.Cp, r => D.copy_word(r, pos), Words.le32_at(Arr.AR.toArr(T), (pos - dist : U32)), (Arr.AR.toArr(T), V), Ow.le.ok(d, hd, h2, os, (pos - dist : U32), J, hj, hl, hJ4))
      +ew = Equal.cong(Array<U32>, D.Cp, a => D.Cp{a}, D.inf_word(Arr.AR.toArr(T), pos, V), Arr.AR.toArr(Pk.packr(d, Con{By.b4(By.byte0(Pk.Sp(os, 3n+J)), Z, Z, Z), Con{By.b4(By.byte0(Pk.Sp(os, 2n+J)), Z, Z, Z), Con{By.b4(By.byte0(Pk.Sp(os, 1n+J)), Z, Z, Z), Con{By.b4(By.byte0(Pk.Sp(os, J)), Z, Z, Z), os}}}})), Ow.iw.ok(d, hd, h2, os, pos, By.byte0(Pk.Sp(os, J)), By.byte0(Pk.Sp(os, 1n+J)), By.byte0(Pk.Sp(os, 2n+J)), By.byte0(Pk.Sp(os, 3n+J)), hP, h4n))
      +ec = Equal.trans(List<&2, U32>, Con{By.b4(By.byte0(Pk.Sp(os, 3n+J)), Z, Z, Z), Con{By.b4(By.byte0(Pk.Sp(os, 2n+J)), Z, Z, Z), Con{By.b4(By.byte0(Pk.Sp(os, 1n+J)), Z, Z, Z), Con{By.b4(By.byte0(Pk.Sp(os, J)), Z, Z, Z), os}}}}, Con{Pk.Sp(os, 3n+J), Con{Pk.Sp(os, 2n+J), Con{Pk.Sp(os, 1n+J), Con{Pk.Sp(os, J), os}}}}, os2,
        con4(os, By.b4(By.byte0(Pk.Sp(os, J)), Z, Z, Z), By.b4(By.byte0(Pk.Sp(os, 1n+J)), Z, Z, Z), By.b4(By.byte0(Pk.Sp(os, 2n+J)), Z, Z, Z), By.b4(By.byte0(Pk.Sp(os, 3n+J)), Z, Z, Z), Pk.Sp(os, J), Pk.Sp(os, 1n+J), Pk.Sp(os, 2n+J), Pk.Sp(os, 3n+J),
          Equal.sym(U32, Pk.Sp(os, J), By.b4(By.byte0(Pk.Sp(os, J)), Z, Z, Z), sp.b4(os, J)), Equal.sym(U32, Pk.Sp(os, 1n+J), By.b4(By.byte0(Pk.Sp(os, 1n+J)), Z, Z, Z), sp.b4(os, 1n+J)), Equal.sym(U32, Pk.Sp(os, 2n+J), By.b4(By.byte0(Pk.Sp(os, 2n+J)), Z, Z, Z), sp.b4(os, 2n+J)), Equal.sym(U32, Pk.Sp(os, 3n+J), By.b4(By.byte0(Pk.Sp(os, 3n+J)), Z, Z, Z), sp.b4(os, 3n+J))),
        Equal.sym(List<&2, U32>, os2, Con{Pk.Sp(os, 3n+J), Con{Pk.Sp(os, 2n+J), Con{Pk.Sp(os, 1n+J), Con{Pk.Sp(os, J), os}}}}, cpy4(os, Dd, h4, hDl)))
      +ln = lenn.cpy(4n, os, Dd)
      +hP2 = Equal.trans(Nat, U32.to_nat((pos + 4 : U32)), 4n+n, Pk.lenn(os2), add4.ok(d, h2, pos, n, hP, h4n), Equal.sym(Nat, Pk.lenn(os2), 4n+n, ln))
      +hDl2 = Equal.trans(Bool, Nat.is_lt(Pk.lenn(os2), Dd), Nat.is_lt(4n+n, Dd), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Dd), Pk.lenn(os2), 4n+n, ln), ge4(n, Dd, hDl))
      +hb3 = Equal.trans(Bool, Nat.is_lt(Nat.add(Ob.dd(p), Pk.lenn(os2)), Lk.Bd(d)), Nat.is_lt(Nat.add(Ob.dd(p), 4n+n), Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(Ob.dd(p), z), Lk.Bd(d)), Pk.lenn(os2), 4n+n, ln), hb2)
      +ih = cw.ok(p, d, hd, h2, os2, (pos + 4 : U32), dist, Dd, hP2, hD, h4, hDl2, hb3)
      Equal.trans(D.Cp, D.copy_words(p, D.copy_word(Words.le32_at(Arr.AR.toArr(T), (pos - dist : U32)), pos), (pos + 4 : U32), dist), D.copy_words(p, D.Cp{Arr.AR.toArr(Pk.packr(d, os2))}, (pos + 4 : U32), dist), D.Cp{Arr.AR.toArr(Pk.packr(d, cpyw(p, os2, Dd)))},
        Equal.cong(D.Cp, D.Cp, c => D.copy_words(p, c, (pos + 4 : U32), dist), D.copy_word(Words.le32_at(Arr.AR.toArr(T), (pos - dist : U32)), pos), D.Cp{Arr.AR.toArr(Pk.packr(d, os2))},
          Equal.trans(D.Cp, D.copy_word(Words.le32_at(Arr.AR.toArr(T), (pos - dist : U32)), pos), D.copy_word((Arr.AR.toArr(T), V), pos), D.Cp{Arr.AR.toArr(Pk.packr(d, os2))}, el,
            Equal.trans(D.Cp, D.Cp{D.inf_word(Arr.AR.toArr(T), pos, V)}, D.Cp{Arr.AR.toArr(Pk.packr(d, Con{By.b4(By.byte0(Pk.Sp(os, 3n+J)), Z, Z, Z), Con{By.b4(By.byte0(Pk.Sp(os, 2n+J)), Z, Z, Z), Con{By.b4(By.byte0(Pk.Sp(os, 1n+J)), Z, Z, Z), Con{By.b4(By.byte0(Pk.Sp(os, J)), Z, Z, Z), os}}}}))}, D.Cp{Arr.AR.toArr(Pk.packr(d, os2))}, ew,
              Equal.cong(List<&2, U32>, D.Cp, l => D.Cp{Arr.AR.toArr(Pk.packr(d, l))}, Con{By.b4(By.byte0(Pk.Sp(os, 3n+J)), Z, Z, Z), Con{By.b4(By.byte0(Pk.Sp(os, 2n+J)), Z, Z, Z), Con{By.b4(By.byte0(Pk.Sp(os, 1n+J)), Z, Z, Z), Con{By.b4(By.byte0(Pk.Sp(os, J)), Z, Z, Z), os}}}}, os2, ec)))),
        ih)

# Lengths split into words and bytes
# ----------------------------------

def m3.bits() -> {S.bitsn(32n, 4294967292) == S.app(S.zeros(2n), RB.ones(30n)) : List<&2, Bool>}:
  {==}

# len & ~3 keeps len's words: 4 (len >> 2)
def andm3(+len: U32) -> {U32.to_nat(U32.and(len, 4294967292)) == Ob.dd(U32.to_nat(U32.shrn(len, 2n))) : Nat}:
  +x = U32.shrn(len, 2n)
  +X = S.bitsn(2n, len)
  +Y = S.bitsn(30n, x)
  +lx = Equal.trans(Nat, S.blen(X), 2n, S.blen(S.zeros(2n)), RB.bits.len(2n, len), Equal.sym(Nat, S.blen(S.zeros(2n)), 2n, RB.zeros.len(2n)))
  +ez = Equal.trans(List<&2, Bool>, RB.zand(X, S.zeros(2n)), RB.zand(X, S.zeros(S.blen(X))), S.zeros(2n),
    Equal.cong(Nat, List<&2, Bool>, k => RB.zand(X, S.zeros(k)), 2n, S.blen(X), Equal.sym(Nat, S.blen(X), 2n, RB.bits.len(2n, len))),
    Equal.trans(List<&2, Bool>, RB.zand(X, S.zeros(S.blen(X))), S.zeros(S.blen(X)), S.zeros(2n), RB.zand.zeros(X), Equal.cong(Nat, List<&2, Bool>, k => S.zeros(k), S.blen(X), 2n, RB.bits.len(2n, len))))
  +eo = Equal.trans(List<&2, Bool>, RB.zand(Y, RB.ones(30n)), RB.zand(Y, RB.ones(S.blen(Y))), Y,
    Equal.cong(Nat, List<&2, Bool>, k => RB.zand(Y, RB.ones(k)), 30n, S.blen(Y), Equal.sym(Nat, S.blen(Y), 30n, RB.bits.len(30n, x))), RB.zand.ones1(Y))
  +eb = Equal.trans(List<&2, Bool>, S.bitsn(32n, U32.and(len, 4294967292)), RB.zand(S.bitsn(32n, len), S.bitsn(32n, 4294967292)), S.app(S.zeros(2n), Y), RB.bits.and(32n, len, 4294967292),
    Equal.trans(List<&2, Bool>, RB.zand(S.bitsn(32n, len), S.bitsn(32n, 4294967292)), RB.zand(S.app(X, Y), S.app(S.zeros(2n), RB.ones(30n))), S.app(S.zeros(2n), Y),
      Equal.trans(List<&2, Bool>, RB.zand(S.bitsn(32n, len), S.bitsn(32n, 4294967292)), RB.zand(S.app(X, Y), S.bitsn(32n, 4294967292)), RB.zand(S.app(X, Y), S.app(S.zeros(2n), RB.ones(30n))),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, l => RB.zand(l, S.bitsn(32n, 4294967292)), S.bitsn(32n, len), S.app(X, Y), RB.split(2n, 30n, len)),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, l => RB.zand(S.app(X, Y), l), S.bitsn(32n, 4294967292), S.app(S.zeros(2n), RB.ones(30n)), m3.bits())),
      Equal.trans(List<&2, Bool>, RB.zand(S.app(X, Y), S.app(S.zeros(2n), RB.ones(30n))), S.app(RB.zand(X, S.zeros(2n)), RB.zand(Y, RB.ones(30n))), S.app(S.zeros(2n), Y), RB.zand.app(X, Y, S.zeros(2n), RB.ones(30n), lx),
        Equal.trans(List<&2, Bool>, S.app(RB.zand(X, S.zeros(2n)), RB.zand(Y, RB.ones(30n))), S.app(S.zeros(2n), RB.zand(Y, RB.ones(30n))), S.app(S.zeros(2n), Y),
          Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, RB.zand(Y, RB.ones(30n))), RB.zand(X, S.zeros(2n)), S.zeros(2n), ez),
          Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(S.zeros(2n), l), RB.zand(Y, RB.ones(30n)), Y, eo)))))
  +sx = Equal.trans(U32, U32.shrn(x, 30n), U32.shrn(len, Nat.add(30n, 2n)), 0, RB.shrn.add(len, 2n, 30n), RB.shrn32(len))
  +ey = Equal.trans(List<&2, Bool>, S.bitsn(32n, x), S.app(Y, S.bitsn(2n, U32.shrn(x, 30n))), S.app(Y, S.zeros(2n)), RB.split(30n, 2n, x),
    Equal.trans(List<&2, Bool>, S.app(Y, S.bitsn(2n, U32.shrn(x, 30n))), S.app(Y, S.bitsn(2n, 0)), S.app(Y, S.zeros(2n)), Equal.cong(U32, List<&2, Bool>, z => S.app(Y, S.bitsn(2n, z)), U32.shrn(x, 30n), 0, sx), {==}))
  +vy = Equal.trans(Nat, S.val(Y), S.val(S.app(Y, S.zeros(2n))), U32.to_nat(x), Equal.sym(Nat, S.val(S.app(Y, S.zeros(2n))), S.val(Y), RB.val.zeros(Y, 2n)),
    Equal.trans(Nat, S.val(S.app(Y, S.zeros(2n))), S.val(S.bitsn(32n, x)), U32.to_nat(x), Equal.cong(List<&2, Bool>, Nat, l => S.val(l), S.app(Y, S.zeros(2n)), S.bitsn(32n, x), Equal.sym(List<&2, Bool>, S.bitsn(32n, x), S.app(Y, S.zeros(2n)), ey)), RB.val.u32(x)))
  Equal.trans(Nat, U32.to_nat(U32.and(len, 4294967292)), S.val(S.bitsn(32n, U32.and(len, 4294967292))), Ob.dd(U32.to_nat(x)), Equal.sym(Nat, S.val(S.bitsn(32n, U32.and(len, 4294967292))), U32.to_nat(U32.and(len, 4294967292)), RB.val.u32(U32.and(len, 4294967292))),
    Equal.trans(Nat, S.val(S.bitsn(32n, U32.and(len, 4294967292))), S.val(S.app(S.zeros(2n), Y)), Ob.dd(U32.to_nat(x)), Equal.cong(List<&2, Bool>, Nat, l => S.val(l), S.bitsn(32n, U32.and(len, 4294967292)), S.app(S.zeros(2n), Y), eb),
      Equal.cong(Nat, Nat, z => Ob.dd(z), S.val(Y), U32.to_nat(x), vy)))

def cpy.add(a: Nat, +b: Nat, +os: List<&2, U32>, +Dd: Nat) -> {Ob.cpy(Nat.add(a, b), os, Dd) == Ob.cpy(b, Ob.cpy(a, os, Dd), Dd) : List<&2, U32>}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      cpy.add(p, b, Con{Pk.Sp(os, Nat.sub(Pk.lenn(os), Dd)), os}, Dd)

def cpyw.eq(nw: Nat, +os: List<&2, U32>, +Dd: Nat) -> {cpyw(nw, os, Dd) == Ob.cpy(Ob.dd(nw), os, Dd) : List<&2, U32>}:
  match nw:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(List<&2, U32>, cpyw(p, Ob.cpy(4n, os, Dd), Dd), Ob.cpy(Ob.dd(p), Ob.cpy(4n, os, Dd), Dd), Ob.cpy(Ob.dd(1n+p), os, Dd), cpyw.eq(p, Ob.cpy(4n, os, Dd), Dd),
        Equal.sym(List<&2, U32>, Ob.cpy(Nat.add(4n, Ob.dd(p)), os, Dd), Ob.cpy(Ob.dd(p), Ob.cpy(4n, os, Dd), Dd), cpy.add(4n, Ob.dd(p), os, Dd)))

def c4.nat(+r: Nat, +h: {Nat.is_lt(r, 4n) == True{} : Bool}) -> {U32.to_nat(Pk.c4(r)) == r : Nat}:
  match r:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n+(+x):
      Nt.nolt0({U32.to_nat(Pk.c4(4n+x)) == 4n+x : Nat}, x, h)

def ge.add(a: Nat, +n: Nat, +Dd: Nat, +h: {Nat.is_lt(n, Dd) == False{} : Bool}) -> {Nat.is_lt(Nat.add(a, n), Dd) == False{} : Bool}:
  match a:
    case 0n:
      h
    case 1n+(+p):
      Ob.le.succ(Nat.add(p, n), Dd, ge.add(p, n, Dd, h))

def add.swap(+a: Nat, +k: Nat, +n: Nat) -> {Nat.add(Nat.add(a, k), n) == Nat.add(k, Nat.add(a, n)) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(a, k), n), Nat.add(Nat.add(k, a), n), Nat.add(k, Nat.add(a, n)), Equal.cong(Nat, Nat, z => Nat.add(z, n), Nat.add(a, k), Nat.add(k, a), Arr.C4.Nat.add_comm(a, k)), Arr.C4.Nat.add_assoc(k, a, n))

# copy_wide: the words, then the bytes left
def cwide.ok(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +os: List<&2, U32>, +pos: U32, +len: U32, +dist: U32, +Dd: Nat, +L: Nat, +hP: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hD: {U32.to_nat(dist) == Dd : Nat}, +hL: {U32.to_nat(len) == L : Nat}, +h4: {Nat.is_lt(Dd, 4n) == False{} : Bool}, +hDl: {Nat.is_lt(Pk.lenn(os), Dd) == False{} : Bool}, +hb: {Nat.is_lt(Nat.add(L, Pk.lenn(os)), Lk.Bd(d)) == True{} : Bool}) -> {D.cp_out(D.copy_wide(len, Arr.AR.toArr(Pk.packr(d, os)), pos, dist)) == Arr.AR.toArr(Pk.packr(d, Ob.cpy(L, os, Dd))) : Array<U32>}:
  +n = Pk.lenn(os)
  +nw = U32.to_nat(U32.shrn(len, 2n))
  +k = U32.to_nat(U32.and(len, 3))
  +hnw = Equal.trans(Nat, nw, Pk.q4(U32.to_nat(len)), Pk.q4(L), Pk.idx.q(len), Equal.cong(Nat, Nat, z => Pk.q4(z), U32.to_nat(len), L, hL))
  +hk = Equal.trans(Nat, k, U32.to_nat(Pk.c4(Pk.r4(U32.to_nat(len)))), Pk.r4(L), Equal.cong(U32, Nat, x => U32.to_nat(x), U32.and(len, 3), Pk.c4(Pk.r4(U32.to_nat(len))), Pk.idx.r(len)),
    Equal.trans(Nat, U32.to_nat(Pk.c4(Pk.r4(U32.to_nat(len)))), Pk.r4(U32.to_nat(len)), Pk.r4(L), c4.nat(Pk.r4(U32.to_nat(len)), Pk.r4.lt(U32.to_nat(len))), Equal.cong(Nat, Nat, z => Pk.r4(z), U32.to_nat(len), L, hL)))
  +E = Equal.trans(Nat, Nat.add(Ob.dd(nw), k), Nat.add(Ob.dd(Pk.q4(L)), Pk.r4(L)), L,
    Equal.trans(Nat, Nat.add(Ob.dd(nw), k), Nat.add(Ob.dd(Pk.q4(L)), k), Nat.add(Ob.dd(Pk.q4(L)), Pk.r4(L)), Equal.cong(Nat, Nat, z => Nat.add(Ob.dd(z), k), nw, Pk.q4(L), hnw), Equal.cong(Nat, Nat, z => Nat.add(Ob.dd(Pk.q4(L)), z), k, Pk.r4(L), hk)),
    Equal.trans(Nat, Nat.add(Ob.dd(Pk.q4(L)), Pk.r4(L)), Nat.add(Pk.r4(L), Ob.dd(Pk.q4(L))), L, Arr.C4.Nat.add_comm(Ob.dd(Pk.q4(L)), Pk.r4(L)), Equal.sym(Nat, L, Nat.add(Pk.r4(L), Ob.dd(Pk.q4(L))), Ob.dec4(L))))
  +hbk = Equal.trans(Bool, Nat.is_lt(Nat.add(k, Nat.add(Ob.dd(nw), n)), Lk.Bd(d)), Nat.is_lt(Nat.add(L, n), Lk.Bd(d)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(d)), Nat.add(k, Nat.add(Ob.dd(nw), n)), Nat.add(L, n), Equal.trans(Nat, Nat.add(k, Nat.add(Ob.dd(nw), n)), Nat.add(Nat.add(Ob.dd(nw), k), n), Nat.add(L, n), Equal.sym(Nat, Nat.add(Nat.add(Ob.dd(nw), k), n), Nat.add(k, Nat.add(Ob.dd(nw), n)), add.swap(Ob.dd(nw), k, n)), Equal.cong(Nat, Nat, z => Nat.add(z, n), Nat.add(Ob.dd(nw), k), L, E))), hb)
  +hbw = Nt.lt.addr(k, Nat.add(Ob.dd(nw), n), Lk.Bd(d), hbk)
  +os1 = cpyw(nw, os, Dd)
  +ln1 = Equal.trans(Nat, Pk.lenn(os1), Pk.lenn(Ob.cpy(Ob.dd(nw), os, Dd)), Nat.add(Ob.dd(nw), n), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), os1, Ob.cpy(Ob.dd(nw), os, Dd), cpyw.eq(nw, os, Dd)), lenn.cpy(Ob.dd(nw), os, Dd))
  +pw = (pos + U32.and(len, 4294967292) : U32)
  +e1 = Equal.trans(Nat, Nat.add(U32.to_nat(pos), U32.to_nat(U32.and(len, 4294967292))), Nat.add(n, Ob.dd(nw)), Nat.add(Ob.dd(nw), n),
    Equal.trans(Nat, Nat.add(U32.to_nat(pos), U32.to_nat(U32.and(len, 4294967292))), Nat.add(n, U32.to_nat(U32.and(len, 4294967292))), Nat.add(n, Ob.dd(nw)), Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(U32.and(len, 4294967292))), U32.to_nat(pos), n, hP), Equal.cong(Nat, Nat, z => Nat.add(n, z), U32.to_nat(U32.and(len, 4294967292)), Ob.dd(nw), andm3(len))),
    Arr.C4.Nat.add_comm(n, Ob.dd(nw)))
  +hs = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(pos), U32.to_nat(U32.and(len, 4294967292))), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(Nat.add(Ob.dd(nw), n), Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(U32.to_nat(pos), U32.to_nat(U32.and(len, 4294967292))), Nat.add(Ob.dd(nw), n), e1), Arr.BP.lt.trans(Nat.add(Ob.dd(nw), n), Lk.Bd(d), Arr.C4.Nat.up(32n, 1n), hbw, Lk.Bd.lt(d, h2)))
  +hP1 = Equal.trans(Nat, U32.to_nat(pw), Nat.add(Ob.dd(nw), n), Pk.lenn(os1), Equal.trans(Nat, U32.to_nat(pw), Nat.add(U32.to_nat(pos), U32.to_nat(U32.and(len, 4294967292))), Nat.add(Ob.dd(nw), n), Arr.BP.U.add(pos, U32.and(len, 4294967292), hs), e1), Equal.sym(Nat, Pk.lenn(os1), Nat.add(Ob.dd(nw), n), ln1))
  +hDl1 = Equal.trans(Bool, Nat.is_lt(Pk.lenn(os1), Dd), Nat.is_lt(Nat.add(Ob.dd(nw), n), Dd), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Dd), Pk.lenn(os1), Nat.add(Ob.dd(nw), n), ln1), ge.add(Ob.dd(nw), n, Dd, hDl))
  +hb1 = Equal.trans(Bool, Nat.is_lt(Nat.add(k, Pk.lenn(os1)), Lk.Bd(d)), Nat.is_lt(Nat.add(k, Nat.add(Ob.dd(nw), n)), Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(k, z), Lk.Bd(d)), Pk.lenn(os1), Nat.add(Ob.dd(nw), n), ln1), hbk)
  +ew = Equal.cong(D.Cp, D.Cp, c => D.copy_loop(k, c, pw, dist), D.copy_words(nw, D.Cp{Arr.AR.toArr(Pk.packr(d, os))}, pos, dist), D.Cp{Arr.AR.toArr(Pk.packr(d, os1))}, cw.ok(nw, d, hd, h2, os, pos, dist, Dd, hP, hD, h4, hDl, hbw))
  +el = Ob.cl.ok(k, d, hd, h2, os1, pw, dist, Dd, hP1, hD, hDl1, hb1)
  +er = Equal.trans(List<&2, U32>, Ob.cpy(k, os1, Dd), Ob.cpy(k, Ob.cpy(Ob.dd(nw), os, Dd), Dd), Ob.cpy(L, os, Dd), Equal.cong(List<&2, U32>, List<&2, U32>, l => Ob.cpy(k, l, Dd), os1, Ob.cpy(Ob.dd(nw), os, Dd), cpyw.eq(nw, os, Dd)),
    Equal.trans(List<&2, U32>, Ob.cpy(k, Ob.cpy(Ob.dd(nw), os, Dd), Dd), Ob.cpy(Nat.add(Ob.dd(nw), k), os, Dd), Ob.cpy(L, os, Dd), Equal.sym(List<&2, U32>, Ob.cpy(Nat.add(Ob.dd(nw), k), os, Dd), Ob.cpy(k, Ob.cpy(Ob.dd(nw), os, Dd), Dd), cpy.add(Ob.dd(nw), k, os, Dd)),
      Equal.cong(Nat, List<&2, U32>, z => Ob.cpy(z, os, Dd), Nat.add(Ob.dd(nw), k), L, E)))
  Equal.cong(D.Cp, Array<U32>, c => D.cp_out(c), D.copy_loop(k, D.copy_words(nw, D.Cp{Arr.AR.toArr(Pk.packr(d, os))}, pos, dist), pw, dist), D.Cp{Arr.AR.toArr(Pk.packr(d, Ob.cpy(L, os, Dd)))},
    Equal.trans(D.Cp, D.copy_loop(k, D.copy_words(nw, D.Cp{Arr.AR.toArr(Pk.packr(d, os))}, pos, dist), pw, dist), D.copy_loop(k, D.Cp{Arr.AR.toArr(Pk.packr(d, os1))}, pw, dist), D.Cp{Arr.AR.toArr(Pk.packr(d, Ob.cpy(L, os, Dd)))}, ew,
      Equal.trans(D.Cp, D.copy_loop(k, D.Cp{Arr.AR.toArr(Pk.packr(d, os1))}, pw, dist), D.Cp{Arr.AR.toArr(Pk.packr(d, Ob.cpy(k, os1, Dd)))}, D.Cp{Arr.AR.toArr(Pk.packr(d, Ob.cpy(L, os, Dd)))}, el,
        Equal.cong(List<&2, U32>, D.Cp, l => D.Cp{Arr.AR.toArr(Pk.packr(d, l))}, Ob.cpy(k, os1, Dd), Ob.cpy(L, os, Dd), er))))

def ge.nlt(+c: Cmp, +h: {Cmp.is_ge(c) == True{} : Bool}) -> {Cmp.is_lt(c) == False{} : Bool}:
  match c:
    case LT{}:
      Arr.C1.Bool.clash.ft({Cmp.is_lt(LT{}) == False{} : Bool}, h)
    case EQ{}:
      {==}
    case GT{}:
      {==}

# dist >= 4 as Nats
def ge4.nat(+dist: U32, +Dd: Nat, +hD: {U32.to_nat(dist) == Dd : Nat}, +h: {U32.is_ge(dist, 4) == True{} : Bool}) -> {Nat.is_lt(Dd, 4n) == False{} : Bool}:
  +ec = Equal.trans(Cmp, Nat.cmp(Dd, 4n), Nat.cmp(U32.to_nat(dist), U32.to_nat(4)), U32.cmp(dist, 4),
    Equal.trans(Cmp, Nat.cmp(Dd, 4n), Nat.cmp(U32.to_nat(dist), 4n), Nat.cmp(U32.to_nat(dist), U32.to_nat(4)), Equal.cong(Nat, Cmp, z => Nat.cmp(z, 4n), Dd, U32.to_nat(dist), Equal.sym(Nat, U32.to_nat(dist), Dd, hD)), Equal.cong(Nat, Cmp, z => Nat.cmp(U32.to_nat(dist), z), 4n, U32.to_nat(4), Equal.sym(Nat, U32.to_nat(4), 4n, four()))),
    Arr.BP.U.cmp(dist, 4))
  +hg = Equal.trans(Bool, Cmp.is_ge(Nat.cmp(Dd, 4n)), Cmp.is_ge(U32.cmp(dist, 4)), True{}, Equal.cong(Cmp, Bool, c => Cmp.is_ge(c), Nat.cmp(Dd, 4n), U32.cmp(dist, 4), ec), h)
  ge.nlt(Nat.cmp(Dd, 4n), hg)

# copy_pick: whichever way, the copy
def cpick.ok(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +os: List<&2, U32>, +pos: U32, +len: U32, +dist: U32, +Dd: Nat, +L: Nat, +hP: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hD: {U32.to_nat(dist) == Dd : Nat}, +hL: {U32.to_nat(len) == L : Nat}, +hDl: {Nat.is_lt(Pk.lenn(os), Dd) == False{} : Bool}, +hb: {Nat.is_lt(Nat.add(L, Pk.lenn(os)), Lk.Bd(d)) == True{} : Bool}, w: Bool, +hw: {Bool.and(U32.is_ge(dist, 4), U32.is_ge(len, 4)) == w : Bool}) -> {D.cp_out(D.copy_pick(len, Arr.AR.toArr(Pk.packr(d, os)), pos, dist, w)) == Arr.AR.toArr(Pk.packr(d, Ob.cpy(L, os, Dd))) : Array<U32>}:
  match w:
    case True{}:
      +h4 = ge4.nat(dist, Dd, hD, Arr.BP.and.l(U32.is_ge(dist, 4), U32.is_ge(len, 4), hw))
      cwide.ok(d, hd, h2, os, pos, len, dist, Dd, L, hP, hD, hL, h4, hDl, hb)
    case False{}:
      +hb2 = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(len), Pk.lenn(os)), Lk.Bd(d)), Nat.is_lt(Nat.add(L, Pk.lenn(os)), Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, Pk.lenn(os)), Lk.Bd(d)), U32.to_nat(len), L, hL), hb)
      Equal.cong(D.Cp, Array<U32>, c => D.cp_out(c), D.copy_loop(U32.to_nat(len), D.Cp{Arr.AR.toArr(Pk.packr(d, os))}, pos, dist), D.Cp{Arr.AR.toArr(Pk.packr(d, Ob.cpy(L, os, Dd)))},
        Equal.trans(D.Cp, D.copy_loop(U32.to_nat(len), D.Cp{Arr.AR.toArr(Pk.packr(d, os))}, pos, dist), D.Cp{Arr.AR.toArr(Pk.packr(d, Ob.cpy(U32.to_nat(len), os, Dd)))}, D.Cp{Arr.AR.toArr(Pk.packr(d, Ob.cpy(L, os, Dd)))},
          Ob.cl.ok(U32.to_nat(len), d, hd, h2, os, pos, dist, Dd, hP, hD, hDl, hb2),
          Equal.cong(Nat, D.Cp, z => D.Cp{Arr.AR.toArr(Pk.packr(d, Ob.cpy(z, os, Dd)))}, U32.to_nat(len), L, hL)))
