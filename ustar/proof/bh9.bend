# read_head, part 2: ustar's split read back. A path SPEC's split fits
# (path_pax false) is its prefix, '/' and name again, or its name alone
# when the prefix is empty (SPI: SPEC's path_of.if of the split's parts),
# with a name below 101 bytes and a prefix below 156; the '/' slash_from
# finds is one, at or past k (SFL). A field of a NUL-free list below its
# width reads back through cstr (CSF).
import Base
import ../SPEC.bend as U
import ../tar.bend as T
import ../../byte-words/lists.bend as BL
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ./bs7.bend as B7
import ./sl.bend as SL
import ./tar3.bend as T3
import ./ux1.bend as X1
import ./ux3.bend as X3

# Nats
# ----

def SUB0(i: Nat) -> {Nat.sub(i, 0n) == i : Nat}:
  match i:
    case 0n:
      {==}
    case 1n+p:
      {==}

# (a + D) - a is D
def SUBA(a: Nat, +D: Nat) -> {Nat.sub(Nat.add(a, D), a) == D : Nat}:
  match a:
    case 0n:
      SUB0(D)
    case 1n+p:
      SUBA(p, D)

# a - b at most j: a at most b + j
def SUBLE(a: Nat, b: Nat, +j: Nat, +h: {Nat.is_le(Nat.sub(a, b), j) == True{} : Bool}) -> {Nat.is_lt(a, 1n+Nat.add(b, j)) == True{} : Bool}:
  match a b:
    case 0n b:
      {==}
    case 1n+ap 0n:
      Equal.trans(Bool, Nat.is_lt(1n+ap, 1n+j), Nat.is_le(1n+ap, j), True{}, Equal.sym(Bool, Nat.is_le(1n+ap, j), Nat.is_lt(1n+ap, 1n+j), B7.NLT1(1n+ap, j)), h)
    case 1n+ap 1n+bp:
      SUBLE(ap, bp, j, h)

# Maybes
# ------

def isS(m: Maybe<&2, Nat>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{x}:
      True{}

def unS(m: Maybe<&2, Nat>) -> Nat:
  match m:
    case None{}:
      0n
    case Some{x}:
      x

# slash_from
# ----------

# what slash_from(s, i, k, False) == Some{j} says: j is i + m, s[m] is
# '/', at or past k
type SFR<-s: List<&2, U32>, -i: Nat, -k: Nat, -j: Nat> is Data:
  SFR{m: Nat, hj: {Nat.add(i, m) == j : Nat}, hm: {Nat.is_lt(m, Pk.lenn(s)) == True{} : Bool}, hc: {U.at(s, m) == 47 : U32}, hk: {Nat.is_le(k, j) == True{} : Bool}}

def SFU(+c: U32, +t: List<&2, U32>, +i: Nat, +k: Nat, +j: Nat, r: SFR<t, 1n+i, k, j>) -> SFR<c <> t, i, k, j>:
  match r:
    case SFR{+m, +hj, +hm, +hc, +hk}:
      SFR{1n+m, Equal.trans(Nat, Nat.add(i, 1n+m), 1n+Nat.add(i, m), j, Arr.C4.Nat.add_succ(i, m), hj), hm, hc, hk}

# a hit: slash_from's index is the one before (t matched: slash_from
# matches s first)
def SFT(t: List<&2, U32>, +i: Nat, +k: Nat, +j: Nat, +e: {U.slash_from(t, 1n+i, k, True{}) == Some{j} : Maybe<&2, Nat>}) -> {i == j : Nat}:
  match t:
    case Nil{}:
      Equal.trans(Nat, i, Nat.sub(i, 0n), j, Equal.sym(Nat, Nat.sub(i, 0n), i, SUB0(i)), Equal.cong(Maybe<&2, Nat>, Nat, z => unS(z), Some{Nat.sub(i, 0n)}, Some{j}, e))
    case Con{+c, +u}:
      Equal.trans(Nat, i, Nat.sub(i, 0n), j, Equal.sym(Nat, Nat.sub(i, 0n), i, SUB0(i)), Equal.cong(Maybe<&2, Nat>, Nat, z => unS(z), Some{Nat.sub(i, 0n)}, Some{j}, e))

def SFK(+c: U32, +t: List<&2, U32>, +i: Nat, +k: Nat, +j: Nat, +eb: {Bool.and(Nat.is_le(k, i), U32.is_eq(c, 47)) == True{} : Bool}, +ej: {i == j : Nat}) -> SFR<c <> t, i, k, j>:
  +h1 = Arr.BP.and.l(Nat.is_le(k, i), U32.is_eq(c, 47), eb)
  +h2 = Arr.BP.and.r(Nat.is_le(k, i), U32.is_eq(c, 47), eb)
  SFR{0n, Equal.trans(Nat, Nat.add(i, 0n), i, j, Arr.C4.Nat.add_zero(i), ej), {==}, Nt.ueq(c, 47, h2), Equal.trans(Bool, Nat.is_le(k, j), Nat.is_le(k, i), True{}, Equal.cong(Nat, Bool, z => Nat.is_le(k, z), j, i, Equal.sym(Nat, i, j, ej)), h1)}

def SFC(t: List<&2, U32>, +c: U32, +i: Nat, +k: Nat, +j: Nat, b: Bool, +eb: {Bool.and(Nat.is_le(k, i), U32.is_eq(c, 47)) == b : Bool}, +e: {U.slash_from(t, 1n+i, k, b) == Some{j} : Maybe<&2, Nat>}) -> SFR<c <> t, i, k, j>:
  match t:
    case Nil{}:
      match b:
        case True{}:
          SFK(c, [], i, k, j, eb, SFT([], i, k, j, e))
        case False{}:
          Nt.clash.ft(SFR<c <> [], i, k, j>, Equal.cong(Maybe<&2, Nat>, Bool, z => isS(z), None{}, Some{j}, e))
    case Con{+c2, +t2}:
      match b:
        case True{}:
          SFK(c, c2 <> t2, i, k, j, eb, SFT(c2 <> t2, i, k, j, e))
        case False{}:
          SFU(c, c2 <> t2, i, k, j, SFC(t2, c2, 1n+i, k, j, Bool.and(Nat.is_le(k, 1n+i), U32.is_eq(c2, 47)), {==}, e))

def SFL(s: List<&2, U32>, +i: Nat, +k: Nat, +j: Nat, +e: {U.slash_from(s, i, k, False{}) == Some{j} : Maybe<&2, Nat>}) -> SFR<s, i, k, j>:
  match s:
    case Nil{}:
      Nt.clash.ft(SFR<[], i, k, j>, Equal.cong(Maybe<&2, Nat>, Bool, z => isS(z), None{}, Some{j}, e))
    case Con{+c, +t}:
      SFC(t, c, i, k, j, Bool.and(Nat.is_le(k, i), U32.is_eq(c, 47)), {==}, e)

# NUL-free fields
# ---------------

# no byte is NUL
def NZ(l: List<&2, U32>) -> Bool:
  match l:
    case Nil{}:
      True{}
    case Con{c, t}:
      Bool.and(Bool.not(U32.is_eq(c, 0)), NZ(t))

def NZS(s: String, +h: {T.nchars_ok(s) == True{} : Bool}) -> {NZ(BL.str_bytes(s)) == True{} : Bool}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      +A = Bool.and(U32.is_lt(0, c), U32.is_lt(c, 256))
      +ha = Arr.BP.and.l(A, T.nchars_ok(t), h)
      +ht = Arr.BP.and.r(A, T.nchars_ok(t), h)
      +hz = T3.ne0(c, Arr.BP.and.l(U32.is_lt(0, c), U32.is_lt(c, 256), ha))
      Equal.trans(Bool, Bool.and(Bool.not(U32.is_eq(c, 0)), NZ(BL.str_bytes(t))), Bool.and(Bool.not(False{}), NZ(BL.str_bytes(t))), True{}, Equal.cong(Bool, Bool, z => Bool.and(Bool.not(z), NZ(BL.str_bytes(t))), U32.is_eq(c, 0), False{}, hz), NZS(t, ht))

def NZT(l: List<&2, U32>, n: Nat, +h: {NZ(l) == True{} : Bool}) -> {NZ(List.take(&2, U32, l, n)) == True{} : Bool}:
  match l n:
    case Nil{} n:
      {==}
    case Con{+c, +t} 0n:
      {==}
    case Con{+c, +t} 1n+p:
      +X = Bool.not(U32.is_eq(c, 0))
      Equal.trans(Bool, Bool.and(X, NZ(List.take(&2, U32, t, p))), Bool.and(True{}, NZ(List.take(&2, U32, t, p))), True{}, Equal.cong(Bool, Bool, z => Bool.and(z, NZ(List.take(&2, U32, t, p))), X, True{}, Arr.BP.and.l(X, NZ(t), h)), NZT(t, p, Arr.BP.and.r(X, NZ(t), h)))

def NZD(l: List<&2, U32>, n: Nat, +h: {NZ(l) == True{} : Bool}) -> {NZ(List.drop(&2, U32, l, n)) == True{} : Bool}:
  match l n:
    case Nil{} n:
      {==}
    case Con{+c, +t} 0n:
      h
    case Con{+c, +t} 1n+p:
      NZD(t, p, Arr.BP.and.r(Bool.not(U32.is_eq(c, 0)), NZ(t), h))

# the first NUL of X ++ Z, X NUL-free
def NLA(X: List<&2, U32>, +Z: List<&2, U32>, +h: {NZ(X) == True{} : Bool}) -> {U.nul_at(List.append(&2, U32, X, Z)) == Nat.add(Pk.lenn(X), U.nul_at(Z)) : Nat}:
  match X:
    case Nil{}:
      {==}
    case Con{+c, +t}:
      +hz = Nt.not.t(U32.is_eq(c, 0), Equal.sym(Bool, Bool.not(U32.is_eq(c, 0)), True{}, Arr.BP.and.l(Bool.not(U32.is_eq(c, 0)), NZ(t), h)))
      +r = U.nul_at(List.append(&2, U32, t, Z))
      Equal.trans(Nat, U.nul_at.if(U32.is_eq(c, 0), r), U.nul_at.if(False{}, r), 1n+Nat.add(Pk.lenn(t), U.nul_at(Z)), Equal.cong(Bool, Nat, z => U.nul_at.if(z, r), U32.is_eq(c, 0), False{}, hz),
        Equal.cong(Nat, Nat, z => 1n+z, r, Nat.add(Pk.lenn(t), U.nul_at(Z)), NLA(t, Z, Arr.BP.and.r(Bool.not(U32.is_eq(c, 0)), NZ(t), h))))

def NUR(m: Nat) -> {U.nul_at(List.replicate(U32, m, 0)) == 0n : Nat}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      {==}

# a NUL-free X in a field of k >= |X| bytes reads back
def CSF(+X: List<&2, U32>, +k: Nat, +hX: {NZ(X) == True{} : Bool}, +hk: {Nat.is_lt(Pk.lenn(X), 1n+k) == True{} : Bool}) -> {U.cstr(U.fieldn(k, X)) == X : List<&2, U32>}:
  +R = List.replicate(U32, Nat.sub(k, List.length(&2, U32, X)), 0)
  +F = List.append(&2, U32, X, R)
  +eF = Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, R), List.take(&2, U32, X, k), X, X3.TKW(X, k, hk))
  +en = Equal.trans(Nat, U.nul_at(F), Nat.add(Pk.lenn(X), U.nul_at(R)), Pk.lenn(X), NLA(X, R, hX), Equal.trans(Nat, Nat.add(Pk.lenn(X), U.nul_at(R)), Nat.add(Pk.lenn(X), 0n), Pk.lenn(X), Equal.cong(Nat, Nat, z => Nat.add(Pk.lenn(X), z), U.nul_at(R), 0n, NUR(Nat.sub(k, List.length(&2, U32, X)))), Arr.C4.Nat.add_zero(Pk.lenn(X))))
  Equal.trans(List<&2, U32>, U.cstr(U.fieldn(k, X)), U.cstr(F), X, Equal.cong(List<&2, U32>, List<&2, U32>, z => U.cstr(z), U.fieldn(k, X), F, eF),
    Equal.trans(List<&2, U32>, List.take(&2, U32, F, U.nul_at(F)), List.take(&2, U32, F, Pk.lenn(X)), X, Equal.cong(Nat, List<&2, U32>, z => List.take(&2, U32, F, z), U.nul_at(F), Pk.lenn(X), en),
      Equal.trans(List<&2, U32>, List.take(&2, U32, F, Pk.lenn(X)), List.take(&2, U32, BL.app(X, R), Pk.lenn(X)), X, Equal.cong(List<&2, U32>, List<&2, U32>, z => List.take(&2, U32, z, Pk.lenn(X)), F, BL.app(X, R), SL.LA(X, R)), SL.TKX(X, R))))

# The split
# ---------

def SN(sp: U.Split) -> List<&2, U32>:
  match sp:
    case U.Split{f, p, n}:
      n

def SP(sp: U.Split) -> List<&2, U32>:
  match sp:
    case U.Split{f, p, n}:
      p

# what a fitting split of s is: s's prefix "/" name (or its name), the
# name below 101 bytes, the prefix below 156, both NUL-free (s is)
type SI<-s: List<&2, U32>, -sp: U.Split> is Data:
  SI{he: {U.path_of.if(SN(sp), SP(sp), List.is_empty(&2, U32, SP(sp))) == s : List<&2, U32>}, hn: {Nat.is_lt(Pk.lenn(SN(sp)), 101n) == True{} : Bool}, hp: {Nat.is_lt(Pk.lenn(SP(sp)), 156n) == True{} : Bool}, zn: {NZ(SN(sp)) == True{} : Bool}, zp: {NZ(SP(sp)) == True{} : Bool}}

# s is its bytes before j, '/', and its bytes after j, when s[j] is '/'
def JOIN(+s: List<&2, U32>, +j: Nat, +hj: {Nat.is_lt(j, Pk.lenn(s)) == True{} : Bool}, +hc: {U.at(s, j) == 47 : U32}) -> {List.append(&2, U32, List.take(&2, U32, s, j), 47 <> List.drop(&2, U32, s, 1n+j)) == s : List<&2, U32>}:
  +T = List.take(&2, U32, s, j)
  +D1 = List.drop(&2, U32, s, 1n+j)
  +e1 = Equal.trans(List<&2, U32>, List.drop(&2, U32, s, j), U.at(s, j) <> D1, 47 <> D1, X1.DRP(s, j, hj), Equal.cong(U32, List<&2, U32>, z => z <> D1, U.at(s, j), 47, hc))
  Equal.trans(List<&2, U32>, List.append(&2, U32, T, 47 <> D1), BL.app(T, 47 <> D1), s, SL.LA(T, 47 <> D1),
    Equal.trans(List<&2, U32>, BL.app(T, 47 <> D1), BL.app(T, List.drop(&2, U32, s, j)), s, Equal.cong(List<&2, U32>, List<&2, U32>, z => BL.app(T, z), 47 <> D1, List.drop(&2, U32, s, j), Equal.sym(List<&2, U32>, List.drop(&2, U32, s, j), 47 <> D1, e1)), X1.TKD(s, j)))

# a prefix of one byte or more is not empty
def TNE(s: List<&2, U32>, +j: Nat, +i: Nat, +hj1: {j == 1n+i : Nat}, +hjs: {Nat.is_lt(j, Pk.lenn(s)) == True{} : Bool}) -> {List.is_empty(&2, U32, List.take(&2, U32, s, j)) == False{} : Bool}:
  match s:
    case Nil{}:
      Nt.clash.ft({List.is_empty(&2, U32, List.take(&2, U32, [], j)) == False{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(j, 0n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 0n), 1n+i, j, Equal.sym(Nat, j, 1n+i, hj1)), hjs))
    case Con{+c, +t}:
      Equal.cong(Nat, Bool, z => List.is_empty(&2, U32, List.take(&2, U32, c <> t, z)), j, 1n+i, hj1)

def SATb(bad: Bool, +s: List<&2, U32>, +hz: {NZ(s) == True{} : Bool}, +len: Nat, +el: {Pk.lenn(s) == len : Nat}, +j: Nat, +i: Nat, +eb: {Bool.or(Nat.is_eq(1n+j, len), Nat.is_lt(155n, j)) == bad : Bool}, +hj1: {j == 1n+i : Nat}, +hjs: {Nat.is_lt(j, Pk.lenn(s)) == True{} : Bool}, +hc: {U.at(s, j) == 47 : U32}, +hk: {Nat.is_le(Nat.sub(len, 101n), j) == True{} : Bool}, +hf: {U.split_fits(U.split.at_if(bad, s, len, j)) == True{} : Bool}) -> SI<s, U.split.at_if(bad, s, len, j)>:
  match bad:
    case True{}:
      Nt.clash.ft(SI<s, U.split.at_if(True{}, s, len, j)>, hf)
    case False{}:
      +P = List.take(&2, U32, s, j)
      +N = U.sub(s, 1n+j, len)
      +D1 = List.drop(&2, U32, s, 1n+j)
      +Dn = Pk.lenn(D1)
      +eD = X1.DRL(s, 1n+j, hjs)
      +eK = Equal.trans(Nat, Nat.sub(len, 1n+j), Nat.sub(Nat.add(1n+j, Dn), 1n+j), Dn, Equal.cong(Nat, Nat, z => Nat.sub(z, 1n+j), len, Nat.add(1n+j, Dn), Equal.trans(Nat, len, Pk.lenn(s), Nat.add(1n+j, Dn), Equal.sym(Nat, Pk.lenn(s), len, el), Equal.sym(Nat, Nat.add(1n+j, Dn), Pk.lenn(s), eD))), SUBA(1n+j, Dn))
      +eN = Equal.trans(List<&2, U32>, N, List.take(&2, U32, D1, Dn), D1, Equal.cong(Nat, List<&2, U32>, z => List.take(&2, U32, D1, z), Nat.sub(len, 1n+j), Dn, eK), X3.TKW(D1, Dn, Nt.lt.self(Dn)))
      +he = Equal.trans(List<&2, U32>, U.path_of.if(N, P, List.is_empty(&2, U32, P)), U.path_of.if(N, P, False{}), s, Equal.cong(Bool, List<&2, U32>, z => U.path_of.if(N, P, z), List.is_empty(&2, U32, P), False{}, TNE(s, j, i, hj1, hjs)),
        Equal.trans(List<&2, U32>, List.append(&2, U32, P, 47 <> N), List.append(&2, U32, P, 47 <> D1), s, Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, P, 47 <> z), N, D1, eN), JOIN(s, j, hjs, hc)))
      +h0 = SUBLE(len, 101n, j, hk)
      +h1 = Equal.trans(Bool, Nat.is_lt(Nat.add(1n+j, Dn), 1n+Nat.add(101n, j)), Nat.is_lt(len, 1n+Nat.add(101n, j)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Nat.add(101n, j)), Nat.add(1n+j, Dn), len, Equal.trans(Nat, Nat.add(1n+j, Dn), Pk.lenn(s), len, eD, el)), h0)
      +h2 = Equal.trans(Bool, Nat.is_lt(Nat.add(j, Dn), Nat.add(j, 101n)), Nat.is_lt(Nat.add(j, Dn), Nat.add(101n, j)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(j, Dn), z), Nat.add(j, 101n), Nat.add(101n, j), Nt.add.comm(j, 101n)), h1)
      +hDn = Nt.lt.addl.inv(j, Dn, 101n, h2)
      +hn = Equal.trans(Bool, Nat.is_lt(Pk.lenn(N), 101n), Nat.is_lt(Dn, 101n), True{}, Equal.cong(List<&2, U32>, Bool, z => Nat.is_lt(Pk.lenn(z), 101n), N, D1, eN), hDn)
      +hj = Nt.nlt.le(j, 155n, Nt.ORR(Nat.is_eq(1n+j, len), Nat.is_lt(155n, j), eb))
      +hp = Equal.trans(Bool, Nat.is_lt(Pk.lenn(P), 156n), Nat.is_lt(j, 156n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 156n), Pk.lenn(P), j, X1.TKL(s, j, Nt.lt.le1(j, Pk.lenn(s), hjs))), hj)
      SI{he, hn, hp, NZT(List.drop(&2, U32, s, 1n+j), Nat.sub(len, 1n+j), NZD(s, 1n+j, hz)), NZT(s, j, hz)}

def SAT(+s: List<&2, U32>, +hz: {NZ(s) == True{} : Bool}, +len: Nat, +el: {Pk.lenn(s) == len : Nat}, +j: Nat, +i: Nat, +hj1: {j == 1n+i : Nat}, +hjs: {Nat.is_lt(j, Pk.lenn(s)) == True{} : Bool}, +hc: {U.at(s, j) == 47 : U32}, +hk: {Nat.is_le(Nat.sub(len, 101n), j) == True{} : Bool}, +hf: {U.split_fits(U.split.at(s, len, Some{j})) == True{} : Bool}) -> SI<s, U.split.at(s, len, Some{j})>:
  SATb(Bool.or(Nat.is_eq(1n+j, len), Nat.is_lt(155n, j)), s, hz, len, el, j, i, {==}, hj1, hjs, hc, hk, hf)

# s[1 + m] is the byte m of s without its first
def ATD(s: List<&2, U32>, +m: Nat, +h: {Nat.is_lt(0n, Pk.lenn(s)) == True{} : Bool}) -> {U.at(List.drop(&2, U32, s, 1n), m) == U.at(s, 1n+m) : U32}:
  match s:
    case Nil{}:
      Nt.clash.ft({U.at(List.drop(&2, U32, [], 1n), m) == U.at([], 1n+m) : U32}, h)
    case Con{+c, +t}:
      Equal.cong(List<&2, U32>, U32, z => U.at(z, m), List.drop(&2, U32, t, 0n), t, SL.DR0(t))

def SPMs(+s: List<&2, U32>, +hz: {NZ(s) == True{} : Bool}, +len: Nat, +el: {Pk.lenn(s) == len : Nat}, +hs1: {Nat.is_lt(0n, Pk.lenn(s)) == True{} : Bool}, +hk: {Nat.is_le(Nat.sub(len, 101n), 0n) == True{} : Bool}, +j: Nat, +hf: {U.split_fits(U.split.at(s, len, Some{j})) == True{} : Bool}, r: SFR<List.drop(&2, U32, s, 1n), 1n, 1n, j>) -> SI<s, U.split.at(s, len, Some{j})>:
  match r:
    case SFR{+m, +hj, +hm, +hc, +hk1}:
      +D = List.drop(&2, U32, s, 1n)
      +ej : {j == 1n+m : Nat} = Equal.sym(Nat, 1n+m, j, hj)
      +eD = X1.DRL(s, 1n, hs1)
      +hjs = Equal.trans(Bool, Nat.is_lt(j, Pk.lenn(s)), Nat.is_lt(1n+m, 1n+Pk.lenn(D)), True{},
        Equal.trans(Bool, Nat.is_lt(j, Pk.lenn(s)), Nat.is_lt(1n+m, Pk.lenn(s)), Nat.is_lt(1n+m, 1n+Pk.lenn(D)), Equal.cong(Nat, Bool, z => Nat.is_lt(z, Pk.lenn(s)), j, 1n+m, ej), Equal.cong(Nat, Bool, z => Nat.is_lt(1n+m, z), Pk.lenn(s), 1n+Pk.lenn(D), Equal.sym(Nat, 1n+Pk.lenn(D), Pk.lenn(s), eD))), hm)
      +hc2 = Equal.trans(U32, U.at(s, j), U.at(s, 1n+m), 47, Equal.cong(Nat, U32, z => U.at(s, z), j, 1n+m, ej), Equal.trans(U32, U.at(s, 1n+m), U.at(D, m), 47, Equal.sym(U32, U.at(D, m), U.at(s, 1n+m), ATD(s, m, hs1)), hc))
      +X = Nat.sub(len, 101n)
      +ha = Equal.trans(Bool, Nat.is_lt(X, 1n), Nat.is_le(X, 0n), True{}, Equal.sym(Bool, Nat.is_le(X, 0n), Nat.is_lt(X, 1n), B7.NLT1(X, 0n)), hk)
      +hk2 = Equal.trans(Bool, Nat.is_le(X, j), Nat.is_lt(X, 1n+j), True{}, B7.NLT1(X, j), Nt.le.trans(X, 0n, j, ha, {==}))
      SAT(s, hz, len, el, j, m, ej, hjs, hc2, hk2, hf)

# a '/' at 0 does not split: the next one, from 1
def SPM(+s: List<&2, U32>, +hz: {NZ(s) == True{} : Bool}, +len: Nat, +el: {Pk.lenn(s) == len : Nat}, +hs1: {Nat.is_lt(0n, Pk.lenn(s)) == True{} : Bool}, +hk: {Nat.is_le(Nat.sub(len, 101n), 0n) == True{} : Bool}, p: Maybe<&2, Nat>, +ep: {U.slash_from(List.drop(&2, U32, s, 1n), 1n, 1n, False{}) == p : Maybe<&2, Nat>}, +hf: {U.split_fits(U.split.at(s, len, p)) == True{} : Bool}) -> SI<s, U.split.at(s, len, p)>:
  match p:
    case None{}:
      Nt.clash.ft(SI<s, U.split.at(s, len, None{})>, hf)
    case Some{+j}:
      SPMs(s, hz, len, el, hs1, hk, j, hf, SFL(List.drop(&2, U32, s, 1n), 1n, 1n, j, ep))

def SPJ(j: Nat, +s: List<&2, U32>, +hz: {NZ(s) == True{} : Bool}, +len: Nat, +el: {Pk.lenn(s) == len : Nat}, +hs1: {Nat.is_lt(0n, Pk.lenn(s)) == True{} : Bool}, +hjs: {Nat.is_lt(j, Pk.lenn(s)) == True{} : Bool}, +hc: {U.at(s, j) == 47 : U32}, +hk: {Nat.is_le(Nat.sub(len, 101n), j) == True{} : Bool}, +hf: {U.split_fits(U.split.p0j(s, len, j)) == True{} : Bool}) -> SI<s, U.split.p0j(s, len, j)>:
  match j:
    case 0n:
      SPM(s, hz, len, el, hs1, hk, U.slash_from(List.drop(&2, U32, s, 1n), 1n, 1n, False{}), {==}, hf)
    case 1n+(+i):
      SAT(s, hz, len, el, 1n+i, i, {==}, hjs, hc, hk, hf)

def SP0s(+s: List<&2, U32>, +hz: {NZ(s) == True{} : Bool}, +len: Nat, +el: {Pk.lenn(s) == len : Nat}, +hs1: {Nat.is_lt(0n, Pk.lenn(s)) == True{} : Bool}, +j: Nat, +hf: {U.split_fits(U.split.p0(s, len, Some{j})) == True{} : Bool}, r: SFR<s, 0n, Nat.sub(len, 101n), j>) -> SI<s, U.split.p0(s, len, Some{j})>:
  match r:
    case SFR{+m, +hj, +hm, +hc, +hk}:
      +hjs = Equal.trans(Bool, Nat.is_lt(j, Pk.lenn(s)), Nat.is_lt(m, Pk.lenn(s)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Pk.lenn(s)), j, m, Equal.sym(Nat, m, j, hj)), hm)
      +hc2 = Equal.trans(U32, U.at(s, j), U.at(s, m), 47, Equal.cong(Nat, U32, z => U.at(s, z), j, m, Equal.sym(Nat, m, j, hj)), hc)
      SPJ(j, s, hz, len, el, hs1, hjs, hc2, hk, hf)

def SP0(+s: List<&2, U32>, +hz: {NZ(s) == True{} : Bool}, +len: Nat, +el: {Pk.lenn(s) == len : Nat}, +hs1: {Nat.is_lt(0n, Pk.lenn(s)) == True{} : Bool}, p: Maybe<&2, Nat>, +ep: {U.slash_from(s, 0n, Nat.sub(len, 101n), False{}) == p : Maybe<&2, Nat>}, +hf: {U.split_fits(U.split.p0(s, len, p)) == True{} : Bool}) -> SI<s, U.split.p0(s, len, p)>:
  match p:
    case None{}:
      Nt.clash.ft(SI<s, U.split.p0(s, len, None{})>, hf)
    case Some{+j}:
      SP0s(s, hz, len, el, hs1, j, hf, SFL(s, 0n, Nat.sub(len, 101n), j, ep))

# a Nat not below 101 is past 0
def POS(a: Nat, +h: {Nat.is_lt(a, 101n) == False{} : Bool}) -> {Nat.is_lt(0n, a) == True{} : Bool}:
  match a:
    case 0n:
      Nt.clash.ft({Nat.is_lt(0n, 0n) == True{} : Bool}, Equal.sym(Bool, Nat.is_lt(0n, 101n), False{}, h))
    case 1n+p:
      {==}

def SIF(short: Bool, +s: List<&2, U32>, +hz: {NZ(s) == True{} : Bool}, +es: {Nat.is_le(List.length(&2, U32, s), 100n) == short : Bool}, +hf: {U.split_fits(U.split.if(short, s, List.length(&2, U32, s))) == True{} : Bool}) -> SI<s, U.split.if(short, s, List.length(&2, U32, s))>:
  match short:
    case True{}:
      +len = List.length(&2, U32, s)
      +el = Equal.sym(Nat, len, Pk.lenn(s), SL.LEN(s))
      +e101 = Equal.trans(Bool, Nat.is_lt(len, 101n), Nat.is_le(len, 100n), True{}, Equal.sym(Bool, Nat.is_le(len, 100n), Nat.is_lt(len, 101n), B7.NLT1(len, 100n)), es)
      +hn = Equal.trans(Bool, Nat.is_lt(Pk.lenn(s), 101n), Nat.is_lt(len, 101n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 101n), Pk.lenn(s), len, el), e101)
      SI{{==}, hn, {==}, hz, {==}}
    case False{}:
      +len = List.length(&2, U32, s)
      +el = Equal.sym(Nat, len, Pk.lenn(s), SL.LEN(s))
      +e101 = Equal.trans(Bool, Nat.is_lt(len, 101n), Nat.is_le(len, 100n), False{}, Equal.sym(Bool, Nat.is_le(len, 100n), Nat.is_lt(len, 101n), B7.NLT1(len, 100n)), es)
      +hs0 = POS(len, e101)
      +hs1 = Equal.trans(Bool, Nat.is_lt(0n, Pk.lenn(s)), Nat.is_lt(0n, len), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(0n, z), Pk.lenn(s), len, el), hs0)
      SP0(s, hz, len, el, hs1, U.slash_from(s, 0n, Nat.sub(len, 101n), False{}), {==}, hf)

# a split that fits gives s back
def SPI(+s: List<&2, U32>, +hz: {NZ(s) == True{} : Bool}, +hf: {U.split_fits(U.split(s)) == True{} : Bool}) -> SI<s, U.split(s)>:
  SIF(Nat.is_le(List.length(&2, U32, s), 100n), s, hz, {==}, hf)

