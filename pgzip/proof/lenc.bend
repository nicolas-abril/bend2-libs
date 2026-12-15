# Every length SPEC.bend allows copies at least one element (used by
# lemma 4's converse): a length code 257 <= c <= 285 indexes LEN_BASE at
# k = c - 257 < 29, every such entry is at least 3, and its extra bits add
# without wrapping (RFC 1951's table, checked by computation: ltab).
import Base
import ../../deflate/SPEC.bend as S
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ./lst.bend as Ls
import ./dist.bend as Di

def E2(+k: Nat) -> Nat:
  U32.to_nat(S.at(S.LEN_EXTRA(), k))

def B2(+k: Nat) -> Nat:
  U32.to_nat(S.at(S.LEN_BASE(), k))

def lcond(+k: Nat) -> Bool:
  Bool.and(Nat.is_le(Nat.add(B2(k), Arr.AR.P2(E2(k))), 300n), Bool.and(Nat.is_le(1n, B2(k)), Nat.is_lt(E2(k), 32n)))

def lconds(n: Nat, +m: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+j:
      Bool.and(lcond(m), lconds(j, 1n+m))

def ltab() -> {lconds(29n, 0n) == True{} : Bool}:
  {==}

def lconds.get(n: Nat, +m: Nat, +i: Nat, +hi: {Nat.is_lt(i, n) == True{} : Bool}, +ha: {lconds(n, m) == True{} : Bool}) -> {lcond(Nat.add(i, m)) == True{} : Bool}:
  match n i:
    case 0n i:
      Nt.lt0.no({lcond(Nat.add(i, m)) == True{} : Bool}, i, hi)
    case 1n+(+j) 0n:
      Arr.BP.and.l(lcond(m), lconds(j, 1n+m), ha)
    case 1n+(+j) 1n+(+p):
      +ih = lconds.get(j, 1n+m, p, hi, Arr.BP.and.r(lcond(m), lconds(j, 1n+m), ha))
      +e = Ls.add.succ(p, m)
      %e : {lcond(_) == True{} : Bool}
      ih

def lcond.at(+k: Nat, +hk: {Nat.is_lt(k, 29n) == True{} : Bool}) -> {lcond(k) == True{} : Bool}:
  +e = Arr.C4.Nat.add_zero(k)
  %e : {lcond(_) == True{} : Bool}
  lconds.get(29n, 0n, k, hk, ltab())

# C <= a gives C - b < 1 + (a - b)
def le.sub(+b: Nat, +C: Nat, +a: Nat, +h: {Nat.is_lt(a, C) == False{} : Bool}) -> {Nat.is_lt(Nat.sub(C, b), 1n+Nat.sub(a, b)) == True{} : Bool}:
  match b C a:
    case 0n C a:
      +e1 = Equal.sym(Nat, Nat.sub(C, 0n), C, Ls.sub0(C))
      +e2 = Equal.sym(Nat, Nat.sub(a, 0n), a, Ls.sub0(a))
      %e1 : {Nat.is_lt(_, 1n+Nat.sub(a, 0n)) == True{} : Bool}
      %e2 : {Nat.is_lt(C, 1n+_) == True{} : Bool}
      Nt.nlt.le(C, a, h)
    case 1n+(+q) 0n a:
      {==}
    case 1n+(+q) 1n+(+D) 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(Nat.sub(1n+D, 1n+q), 1n+Nat.sub(0n, 1n+q)) == True{} : Bool}, Equal.sym(Bool, True{}, False{}, h))
    case 1n+(+q) 1n+(+D) 1n+(+p):
      le.sub(q, D, p, h)

def not.true(+x: Bool, +h: {Bool.not(x) == True{} : Bool}) -> {x == False{} : Bool}:
  match x:
    case False{}:
      {==}
    case True{}:
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, h)

# a length code's length is at least 1
def len.ge1(+c: U32, +e: U32, +b1: List<&2, Bool>, +b2: List<&2, Bool>, +hc: {S.len_code_ok(c, e) == True{} : Bool}, +eb: S.Bits<S.len_extra(c), b1, e, b2>) -> {Nat.is_le(1n, U32.to_nat(S.length(c, e))) == True{} : Bool}:
  match eb:
    case S.Bits{+ex, +hn, +hb, +hv}:
      +P = Bool.and(U32.is_le(257, c), U32.is_le(c, 285))
      +Q = Bool.not(Bool.and(U32.is_eq(c, 284), U32.is_eq(e, 31)))
      +hP = Arr.BP.and.l(P, Q, hc)
      +hlo = Arr.BP.and.l(U32.is_le(257, c), U32.is_le(c, 285), hP)
      +hhi = Arr.BP.and.r(U32.is_le(257, c), U32.is_le(c, 285), hP)
      +n1 = not.true(Nat.is_lt(U32.to_nat(c), U32.to_nat(257)), Equal.trans(Bool, Bool.not(Nat.is_lt(U32.to_nat(c), U32.to_nat(257))), U32.is_le(257, c), True{}, Equal.sym(Bool, U32.is_le(257, c), Bool.not(Nat.is_lt(U32.to_nat(c), U32.to_nat(257))), Arr.BP.U.le(257, c)), hlo))
      +n2 = not.true(Nat.is_lt(U32.to_nat(285), U32.to_nat(c)), Equal.trans(Bool, Bool.not(Nat.is_lt(U32.to_nat(285), U32.to_nat(c))), U32.is_le(c, 285), True{}, Equal.sym(Bool, U32.is_le(c, 285), Bool.not(Nat.is_lt(U32.to_nat(285), U32.to_nat(c))), Arr.BP.U.le(c, 285)), hhi))
      +k = U32.to_nat((c - 257 : U32))
      +ek = Arr.BP.U.sub(c, 257, n1)
      +hk = Equal.trans(Bool, Nat.is_lt(k, 29n), Nat.is_lt(Nat.sub(U32.to_nat(c), 257n), 29n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 29n), k, Nat.sub(U32.to_nat(c), 257n), ek), le.sub(257n, U32.to_nat(c), 285n, n2))
      +lc = lcond.at(k, hk)
      +hBE = Arr.BP.and.l(Nat.is_le(Nat.add(B2(k), Arr.AR.P2(E2(k))), 300n), Bool.and(Nat.is_le(1n, B2(k)), Nat.is_lt(E2(k), 32n)), lc)
      +hr = Arr.BP.and.r(Nat.is_le(Nat.add(B2(k), Arr.AR.P2(E2(k))), 300n), Bool.and(Nat.is_le(1n, B2(k)), Nat.is_lt(E2(k), 32n)), lc)
      +h1 = Arr.BP.and.l(Nat.is_le(1n, B2(k)), Nat.is_lt(E2(k), 32n), hr)
      +h32 = Arr.BP.and.r(Nat.is_le(1n, B2(k)), Nat.is_lt(E2(k), 32n), hr)
      +hl = Equal.trans(Bool, Nat.is_lt(List.length(&2, Bool, ex), 32n), Nat.is_lt(E2(k), 32n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 32n), List.length(&2, Bool, ex), E2(k), hn), h32)
      +eF = Equal.trans(Nat, U32.to_nat(e), U32.to_nat(S.lsb(ex)), Di.val(ex), Equal.cong(U32, Nat, z => U32.to_nat(z), e, S.lsb(ex), Equal.sym(U32, S.lsb(ex), e, hv)), Di.lsb.nat(ex, hl))
      +hF = Equal.trans(Bool, Nat.is_lt(Di.val(ex), Arr.AR.P2(E2(k))), Nat.is_lt(Di.val(ex), Arr.AR.P2(List.length(&2, Bool, ex))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Di.val(ex), Arr.AR.P2(z)), E2(k), List.length(&2, Bool, ex), Equal.sym(Nat, List.length(&2, Bool, ex), E2(k), hn)), Di.val.lt(ex))
      +B = S.at(S.LEN_BASE(), k)
      +X = Nat.add(B2(k), Arr.AR.P2(E2(k)))
      +h2 = Nt.lt.rw(Nat.add(U32.to_nat(B), U32.to_nat(e)), Nat.add(U32.to_nat(B), Di.val(ex)), X, Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(B), z), U32.to_nat(e), Di.val(ex), eF), Di.lt.addl(U32.to_nat(B), Di.val(ex), Arr.AR.P2(E2(k)), hF))
      +hU = Arr.BP.lt.trans(Nat.add(U32.to_nat(B), U32.to_nat(e)), X, Arr.C4.Nat.up(32n, 1n), h2, Arr.BP.lt.trans(X, 301n, Arr.C4.Nat.up(32n, 1n), Ls.le.lt1(X, 300n, hBE), {==}))
      +eS = Equal.sym(Nat, U32.to_nat(U32.add(B, e)), Nat.add(U32.to_nat(B), U32.to_nat(e)), Arr.BP.U.add(B, e, hU))
      %eS : {Nat.is_le(1n, _) == True{} : Bool}
      Ls.le.trans(1n, U32.to_nat(B), Nat.add(U32.to_nat(B), U32.to_nat(e)), h1, Ls.le.addr(U32.to_nat(B), U32.to_nat(e)))
