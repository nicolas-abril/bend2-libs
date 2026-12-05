# Passing tar c's check bounds the archive: the members' total (TW, as
# totW over the files) is the archive's length less its two zero blocks
# (AR), so room(total) gives R.large of the archive (LARGE).
import Base
import ../../deflate/proof/array.bend as Arr
import ../../deflate/proof/link.bend as Lk
import ../../deflate/proof/packed.bend as Pk
import ../../deflate/proof/lz77.bend as Lz
import ../../deflate/proof/tar1.bend as T1
import ../../deflate/proof/tar2.bend as T2
import ../../deflate/proof/tar5.bend as T5
import ../../deflate/tar.bend as T
import ../../deflate/roundtrip.bend as R
import ../../ustar/ustar.bend as Ustar
import ../core.bend as Tar
import ../world.bend as Wo
import ./gl.bend as GL
import ./gzd3.bend as G3
import ./ck.bend as CK
import ./sf.bend as Sf

# Nats
# ----

def DBL(x: Nat) -> {Nat.double(x) == Nat.add(x, x) : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Nat, 2n+Nat.double(p), 2n+Nat.add(p, p), 1n+Nat.add(p, 1n+p),
        Equal.cong(Nat, Nat, z => 2n+z, Nat.double(p), Nat.add(p, p), DBL(p)),
        Equal.cong(Nat, Nat, z => 1n+z, 1n+Nat.add(p, p), Nat.add(p, 1n+p), Equal.sym(Nat, Nat.add(p, 1n+p), 1n+Nat.add(p, p), Arr.C4.Nat.add_succ(p, p))))

# a <= b: a < 1 + b
def NL(a: Nat, b: Nat, h: {Nat.is_lt(b, a) == False{} : Bool}) -> {Nat.is_lt(a, 1n+b) == True{} : Bool}:
  match a, b:
    case 0n, y:
      {==}
    case 1n+x, 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(1n+x, 1n) == True{} : Bool}, h)
    case 1n+x, 1n+y:
      NL(x, y, h)

# c > b
def NL2(b: Nat, c: Nat, h: {Nat.is_lt(c, 1n+b) == False{} : Bool}) -> {Nat.is_lt(b, c) == True{} : Bool}:
  match b, c:
    case y, 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(y, 0n) == True{} : Bool}, h)
    case 0n, 1n+z:
      {==}
    case 1n+y, 1n+z:
      NL2(y, z, h)

def WK(c: Nat, k: Nat, h: {Nat.is_lt(c, 1n+k) == False{} : Bool}) -> {Nat.is_lt(c, k) == False{} : Bool}:
  match c, k:
    case 0n, 0n:
      {==}
    case 0n, 1n+j:
      Arr.C1.Bool.clash.tf({Nat.is_lt(0n, 1n+j) == False{} : Bool}, h)
    case 1n+d, 0n:
      {==}
    case 1n+d, 1n+j:
      WK(d, j, h)

# c >= 1 + a + b: b < c
def GP(a: Nat, +b: Nat, +c: Nat, h: {Nat.is_lt(c, 1n+Nat.add(a, b)) == False{} : Bool}) -> {Nat.is_lt(b, c) == True{} : Bool}:
  match a:
    case 0n:
      NL2(b, c, h)
    case 1n+(+e):
      GP(e, b, c, WK(c, 1n+Nat.add(e, b), h))

def ALG(X: Nat, +A: Nat, +B: Nat) -> {Nat.add(Nat.add(X, Nat.add(Nat.add(512n, A), B)), 1024n) == Nat.add(Nat.add(512n, Nat.add(A, B)), Nat.add(X, 1024n)) : Nat}:
  match X:
    case 0n:
      Equal.cong(Nat, Nat, z => Nat.add(z, 1024n), Nat.add(Nat.add(512n, A), B), Nat.add(512n, Nat.add(A, B)), Arr.C4.Nat.add_assoc(512n, A, B))
    case 1n+(+Y):
      Equal.trans(Nat, 1n+Nat.add(Nat.add(Y, Nat.add(Nat.add(512n, A), B)), 1024n), 1n+Nat.add(Nat.add(512n, Nat.add(A, B)), Nat.add(Y, 1024n)), Nat.add(Nat.add(512n, Nat.add(A, B)), 1n+Nat.add(Y, 1024n)),
        Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Nat.add(Y, Nat.add(Nat.add(512n, A), B)), 1024n), Nat.add(Nat.add(512n, Nat.add(A, B)), Nat.add(Y, 1024n)), ALG(Y, A, B)),
        Equal.sym(Nat, Nat.add(Nat.add(512n, Nat.add(A, B)), 1n+Nat.add(Y, 1024n)), 1n+Nat.add(Nat.add(512n, Nat.add(A, B)), Nat.add(Y, 1024n)), Arr.C4.Nat.add_succ(Nat.add(512n, Nat.add(A, B)), Nat.add(Y, 1024n))))

# 2^30 and below
# -------------

def ev30() -> {U32.to_nat(R.pow2(30n)) == Arr.AR.P2(30n) : Nat}:
  Equal.trans(Nat, U32.to_nat(R.pow2(30n)), U32.to_nat(Arr.AR.A.pow(30n)), Arr.AR.P2(30n), Equal.cong(U32, Nat, w => U32.to_nat(w), R.pow2(30n), Arr.AR.A.pow(30n), Lk.pw.eq(30n)), Arr.AR.pow.val(30n, {==}))

def LTN(+x: U32, +h: {U32.is_lt(R.pow2(30n), x) == False{} : Bool}) -> {Nat.is_lt(Arr.AR.P2(30n), U32.to_nat(x)) == False{} : Bool}:
  +n2 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(R.pow2(30n)), U32.to_nat(x)), U32.is_lt(R.pow2(30n), x), False{}, Lk.u.lt(R.pow2(30n), x), h)
  Equal.trans(Bool, Nat.is_lt(Arr.AR.P2(30n), U32.to_nat(x)), Nat.is_lt(U32.to_nat(R.pow2(30n)), U32.to_nat(x)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(x)), Arr.AR.P2(30n), U32.to_nat(R.pow2(30n)), Equal.sym(Nat, U32.to_nat(R.pow2(30n)), Arr.AR.P2(30n), ev30())), n2)

def LEN(+x: U32, +h: {U32.is_le(x, R.pow2(30n)) == True{} : Bool}) -> {Nat.is_lt(Arr.AR.P2(30n), U32.to_nat(x)) == False{} : Bool}:
  +n1 = Equal.trans(Bool, Bool.not(Nat.is_lt(U32.to_nat(R.pow2(30n)), U32.to_nat(x))), U32.is_le(x, R.pow2(30n)), True{}, Equal.sym(Bool, U32.is_le(x, R.pow2(30n)), Bool.not(Nat.is_lt(U32.to_nat(R.pow2(30n)), U32.to_nat(x))), Arr.BP.U.le(x, R.pow2(30n))), h)
  +n2 = GL.nott(Nat.is_lt(U32.to_nat(R.pow2(30n)), U32.to_nat(x)), n1)
  Equal.trans(Bool, Nat.is_lt(Arr.AR.P2(30n), U32.to_nat(x)), Nat.is_lt(U32.to_nat(R.pow2(30n)), U32.to_nat(x)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(x)), Arr.AR.P2(30n), U32.to_nat(R.pow2(30n)), Equal.sym(Nat, U32.to_nat(R.pow2(30n)), Arr.AR.P2(30n), ev30())), n2)

def P31() -> {Nat.is_lt(Arr.AR.P2(30n), Arr.AR.P2(31n)) == True{} : Bool}:
  Arr.AR.p2.lt(30n, 31n, {==})

# at most 2^30: below 2^31
def LT31(+N: Nat, +h: {Nat.is_lt(Arr.AR.P2(30n), N) == False{} : Bool}) -> {Nat.is_lt(N, 1n+Arr.AR.P2(31n)) == True{} : Bool}:
  Arr.V.Lt.succ(N, Arr.AR.P2(31n), Arr.BP.le.lt.trans(N, Arr.AR.P2(30n), Arr.AR.P2(31n), h, P31()))

# below 2^k plus at most 2^k: below 2^K = 2^(k+1)
def UPSg(+k: Nat, +K: Nat, +A: Nat, +B: Nat, +hA: {Nat.is_lt(A, Arr.AR.P2(k)) == True{} : Bool}, +hB: {Nat.is_lt(B, 1n+Arr.AR.P2(k)) == True{} : Bool}, +he: {1n+k == K : Nat}) -> {Nat.is_lt(Nat.add(A, B), Arr.C4.Nat.up(K, 1n)) == True{} : Bool}:
  +l = Lz.lt.add2(A, Arr.AR.P2(k), B, Arr.AR.P2(k), hA, hB)
  +l2 = Equal.trans(Bool, Nat.is_lt(Nat.add(A, B), Nat.double(Arr.AR.P2(k))), Nat.is_lt(Nat.add(A, B), Nat.add(Arr.AR.P2(k), Arr.AR.P2(k))), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(A, B), z), Nat.double(Arr.AR.P2(k)), Nat.add(Arr.AR.P2(k), Arr.AR.P2(k)), DBL(Arr.AR.P2(k))), l)
  Equal.trans(Bool, Nat.is_lt(Nat.add(A, B), Arr.C4.Nat.up(K, 1n)), Nat.is_lt(Nat.add(A, B), Arr.C4.Nat.up(1n+k, 1n)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(A, B), Arr.C4.Nat.up(z, 1n)), K, 1n+k, Equal.sym(Nat, 1n+k, K, he)), l2)

def UPS(+A: Nat, +B: Nat, +hA: {Nat.is_lt(A, Arr.AR.P2(31n)) == True{} : Bool}, +hB: {Nat.is_lt(B, 1n+Arr.AR.P2(31n)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(A, B), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  UPSg(31n, 32n, A, B, hA, hB, {==})

# a + c < 2^(k+1) when a < 2^k and c <= 2^k
def LTDg(+k: Nat, +a: Nat, +c: Nat, +ha: {Nat.is_lt(a, Arr.AR.P2(k)) == True{} : Bool}, +hc: {Nat.is_lt(Arr.AR.P2(k), c) == False{} : Bool}) -> {Nat.is_lt(Nat.add(a, c), Arr.AR.P2(1n+k)) == True{} : Bool}:
  +l = Lz.lt.add2(a, Arr.AR.P2(k), c, Arr.AR.P2(k), ha, NL(c, Arr.AR.P2(k), hc))
  Equal.trans(Bool, Nat.is_lt(Nat.add(a, c), Nat.double(Arr.AR.P2(k))), Nat.is_lt(Nat.add(a, c), Nat.add(Arr.AR.P2(k), Arr.AR.P2(k))), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(a, c), z), Nat.double(Arr.AR.P2(k)), Nat.add(Arr.AR.P2(k), Arr.AR.P2(k)), DBL(Arr.AR.P2(k))), l)

def LTD(+a: Nat, +c: Nat, +ha: {Nat.is_lt(a, Arr.AR.P2(30n)) == True{} : Bool}, +hc: {Nat.is_lt(Arr.AR.P2(30n), c) == False{} : Bool}) -> {Nat.is_lt(Nat.add(a, c), Arr.AR.P2(31n)) == True{} : Bool}:
  LTDg(30n, a, c, ha, hc)

# below 2^(d+2): below Bd(d)
def BDg(+d: Nat, +X: Nat, +h: {Nat.is_lt(X, Nat.double(Arr.AR.P2(1n+d))) == True{} : Bool}) -> {Nat.is_lt(X, Lk.Bd(d)) == True{} : Bool}:
  h

def K1024() -> {Nat.is_lt(Arr.AR.P2(10n), Arr.AR.P2(30n)) == True{} : Bool}:
  Arr.AR.p2.lt(10n, 30n, {==})

# 512 plus a padding is below 2^30
def K1(+Pd: Nat, +hp: {Nat.is_lt(Pd, U32.to_nat(512)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(U32.to_nat(512), Pd), Arr.AR.P2(30n)) == True{} : Bool}:
  Arr.BP.lt.trans(Nat.add(U32.to_nat(512), Pd), Arr.AR.P2(10n), Arr.AR.P2(30n), T5.lt.addl(U32.to_nat(512), Pd, U32.to_nat(512), hp), K1024())

def K512() -> {Nat.is_lt(U32.to_nat(512), Arr.AR.P2(30n)) == True{} : Bool}:
  Arr.BP.lt.trans(U32.to_nat(512), Arr.AR.P2(10n), Arr.AR.P2(30n), {==}, K1024())

# Booleans
# --------

def ORF.l(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      Arr.C1.Bool.clash.tf({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def ORF.r(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case True{}:
      Arr.C1.Bool.clash.tf({b == False{} : Bool}, h)
    case False{}:
      h

# The total
# ---------

def totW(V: List<&2, Tar.Wf>) -> U32:
  match V:
    case Nil{}:
      0
    case Con{Tar.Wf{n, b}, t}:
      Tar.tot_add(totW(t), Tar.fsize(b))

def TS(+n: String, +b: List<&2, U32>, +t: List<&2, Tar.Wf>, xs: List<&2, String>, +h: {Wo.fresh(n, xs) == True{} : Bool}) -> {Wo.total(Con{Tar.Wf{n, b}, t}, xs) == Wo.total(t, xs) : U32}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      +hne = GL.nott(String.eq(n, x), Arr.BP.and.l(Bool.not(String.eq(n, x)), Wo.fresh(n, r), h))
      +ih = TS(n, b, t, r, Arr.BP.and.r(Bool.not(String.eq(n, x)), Wo.fresh(n, r), h))
      Equal.trans(U32, Tar.tot_add(Wo.total(Con{Tar.Wf{n, b}, t}, r), Wo.size_of(Con{Tar.Wf{n, b}, t}, x)), Tar.tot_add(Wo.total(t, r), Wo.size_of(Con{Tar.Wf{n, b}, t}, x)), Tar.tot_add(Wo.total(t, r), Wo.size_of(t, x)),
        Equal.cong(U32, U32, z => Tar.tot_add(z, Wo.size_of(Con{Tar.Wf{n, b}, t}, x)), Wo.total(Con{Tar.Wf{n, b}, t}, r), Wo.total(t, r), ih),
        Equal.cong(List<&2, U32>, U32, z => Tar.tot_add(Wo.total(t, r), Tar.fsize(z)), Tar.look(Con{Tar.Wf{n, b}, t}, x), Tar.look(t, x), GL.lk.sk(n, b, t, x, hne)))

# with distinct names, the check's total is the files'
def TW(V: List<&2, Tar.Wf>, +h: {Wo.distinct(V) == True{} : Bool}) -> {Wo.total(V, Wo.names(V)) == totW(V) : U32}:
  match V:
    case Nil{}:
      {==}
    case Con{Tar.Wf{+n, +b}, +t}:
      +hf = Arr.BP.and.l(Wo.fresh(n, Wo.names(t)), Wo.distinct(t), h)
      +hd = Arr.BP.and.r(Wo.fresh(n, Wo.names(t)), Wo.distinct(t), h)
      +e1 = Equal.trans(U32, Wo.total(Con{Tar.Wf{n, b}, t}, Wo.names(t)), Wo.total(t, Wo.names(t)), totW(t), TS(n, b, t, Wo.names(t), hf), TW(t, hd))
      Equal.trans(U32, Tar.tot_add(Wo.total(Con{Tar.Wf{n, b}, t}, Wo.names(t)), Wo.size_of(Con{Tar.Wf{n, b}, t}, n)), Tar.tot_add(totW(t), Wo.size_of(Con{Tar.Wf{n, b}, t}, n)), Tar.tot_add(totW(t), Tar.fsize(b)),
        Equal.cong(U32, U32, z => Tar.tot_add(z, Wo.size_of(Con{Tar.Wf{n, b}, t}, n)), Wo.total(Con{Tar.Wf{n, b}, t}, Wo.names(t)), totW(t), e1),
        Equal.cong(List<&2, U32>, U32, z => Tar.tot_add(totW(t), Tar.fsize(z)), Tar.look(Con{Tar.Wf{n, b}, t}, n), b, GL.lk.me(n, b, t)))

# a total at most 2^30 did not saturate: both parts at most 2^30
def XFc(+x: U32, +s: U32, c: Bool, +e: {Bool.or(U32.is_lt(1073741824, x), U32.is_lt(1073741824, s)) == c : Bool}, +hS: {U32.is_le(Tar.pick(c, 1073741825, (x + Tar.member_cost(s) : U32)), 1073741824) == True{} : Bool}) -> {Bool.or(U32.is_lt(1073741824, x), U32.is_lt(1073741824, s)) == False{} : Bool}:
  match c:
    case True{}:
      Arr.C1.Bool.clash.ft({Bool.or(U32.is_lt(1073741824, x), U32.is_lt(1073741824, s)) == False{} : Bool}, hS)
    case False{}:
      e

def XF(+x: U32, +s: U32, +hS: {U32.is_le(Tar.tot_add(x, s), 1073741824) == True{} : Bool}) -> {Bool.or(U32.is_lt(1073741824, x), U32.is_lt(1073741824, s)) == False{} : Bool}:
  XFc(x, s, Bool.or(U32.is_lt(1073741824, x), U32.is_lt(1073741824, s)), {==}, hS)

# not above y: at most y
def LEQg(+x: U32, +y: U32, +h: {U32.is_lt(y, x) == False{} : Bool}) -> {U32.is_le(x, y) == True{} : Bool}:
  Equal.trans(Bool, U32.is_le(x, y), Bool.not(Nat.is_lt(U32.to_nat(y), U32.to_nat(x))), True{}, Arr.BP.U.le(x, y),
    Equal.cong(Bool, Bool, z => Bool.not(z), Nat.is_lt(U32.to_nat(y), U32.to_nat(x)), False{}, Equal.trans(Bool, Nat.is_lt(U32.to_nat(y), U32.to_nat(x)), U32.is_lt(y, x), False{}, Lk.u.lt(y, x), h)))

def LEQ(+x: U32, +h: {U32.is_lt(1073741824, x) == False{} : Bool}) -> {U32.is_le(x, 1073741824) == True{} : Bool}:
  LEQg(x, 1073741824, h)

# a size at most 2^30: the file is at most 2^30 bytes
def UNb(+b: List<&2, U32>, u: Bool, +e: {Tar.under(b, 0) == u : Bool}, +hs: {U32.is_lt(1073741824, Tar.fsize(b)) == False{} : Bool}) -> {Tar.under(b, 0) == True{} : Bool}:
  match u:
    case True{}:
      e
    case False{}:
      Arr.C1.Bool.clash.tf({Tar.under(b, 0) == True{} : Bool}, Equal.trans(Bool, True{}, U32.is_lt(1073741824, Tar.fsize(b)), False{}, Equal.cong(U32, Bool, z => U32.is_lt(1073741824, z), 4294967295, Tar.fsize(b), Equal.sym(U32, Tar.fsize(b), 4294967295, Equal.cong(Bool, U32, c => Tar.pick(c, Tar.llen(b, 0), 4294967295), Tar.under(b, 0), False{}, e))), hs))

def UL(xs: List<&2, U32>, +n: U32) -> {Tar.under(xs, n) == R.large_go(xs, n) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{h, t}:
      Equal.cong(Bool, Bool, z => Bool.and(U32.is_lt(n, 1073741824), z), Tar.under(t, (n + 1 : U32)), R.large_go(t, (n + 1 : U32)), UL(t, (n + 1 : U32)))

# one member: the total's step is the member's bytes
def ARS(+n: String, +b: List<&2, U32>, +t: List<&2, Tar.Wf>, +hstr: {T.str_ok(n, 0) == True{} : Bool},
    +hS: {U32.is_le(Tar.tot_add(totW(t), Tar.fsize(b)), 1073741824) == True{} : Bool},
    +ih: {Nat.add(U32.to_nat(totW(t)), 1024n) == Pk.lenn(T.archive(Wo.members(t))) : Nat})
    -> {Nat.add(U32.to_nat(Tar.tot_add(totW(t), Tar.fsize(b))), 1024n) == Pk.lenn(T.archive(Wo.members(Con{Tar.Wf{n, b}, t}))) : Nat}:
  +x = totW(t)
  +s = Tar.fsize(b)
  +X = U32.to_nat(totW(t))
  +S = U32.to_nat(Tar.fsize(b))
  +L = Pk.lenn(b)
  +Pd = U32.to_nat(Ustar.padding(Tar.fsize(b)))
  +eo = XF(x, s, hS)
  +hx = ORF.l(U32.is_lt(1073741824, x), U32.is_lt(1073741824, s), eo)
  +hs = ORF.r(U32.is_lt(1073741824, x), U32.is_lt(1073741824, s), eo)
  +XN = LTN(x, hx)
  +SN = LTN(s, hs)
  +hu = UNb(b, Tar.under(b, 0), {==}, hs)
  +hl = Equal.trans(Bool, R.large_go(b, 0), Tar.under(b, 0), True{}, Equal.sym(Bool, Tar.under(b, 0), R.large_go(b, 0), UL(b, 0)), hu)
  +es = Equal.trans(U32, Tar.fsize(b), Tar.llen(b, 0), R.len(b), Equal.cong(Bool, U32, c => Tar.pick(c, Tar.llen(b, 0), 4294967295), Tar.under(b, 0), True{}, hu), GL.ll.len(b, 0))
  +SL = Equal.trans(Nat, S, U32.to_nat(R.len(b)), L, Equal.cong(U32, Nat, z => U32.to_nat(z), Tar.fsize(b), R.len(b), es), G3.OUT.n(b, hl))
  +hp = T2.d512.lt((512 - s % 512 : U32))
  +k1 = K1(Pd, hp)
  # the member's cost, then the sum
  +m1 = Arr.BP.U.add(512, s, UPS(U32.to_nat(512), S, Arr.BP.lt.trans(U32.to_nat(512), Arr.AR.P2(30n), Arr.AR.P2(31n), K512(), P31()), LT31(S, SN)))
  +a2 = Equal.trans(Nat, Nat.add(Nat.add(U32.to_nat(512), S), Pd), Nat.add(U32.to_nat(512), Nat.add(S, Pd)), Nat.add(Nat.add(U32.to_nat(512), Pd), S),
    Arr.C4.Nat.add_assoc(U32.to_nat(512), S, Pd),
    Equal.trans(Nat, Nat.add(U32.to_nat(512), Nat.add(S, Pd)), Nat.add(U32.to_nat(512), Nat.add(Pd, S)), Nat.add(Nat.add(U32.to_nat(512), Pd), S),
      Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(512), z), Nat.add(S, Pd), Nat.add(Pd, S), Arr.C4.Nat.add_comm(S, Pd)),
      Equal.sym(Nat, Nat.add(Nat.add(U32.to_nat(512), Pd), S), Nat.add(U32.to_nat(512), Nat.add(Pd, S)), Arr.C4.Nat.add_assoc(U32.to_nat(512), Pd, S))))
  +b2 = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat((512 + s : U32)), Pd), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(Nat.add(Nat.add(Nat.add(U32.to_nat(512), Pd), S), 0n), Arr.C4.Nat.up(32n, 1n)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(U32.to_nat((512 + s : U32)), Pd), Nat.add(Nat.add(Nat.add(U32.to_nat(512), Pd), S), 0n),
      Equal.trans(Nat, Nat.add(U32.to_nat((512 + s : U32)), Pd), Nat.add(Nat.add(U32.to_nat(512), Pd), S), Nat.add(Nat.add(Nat.add(U32.to_nat(512), Pd), S), 0n),
        Equal.trans(Nat, Nat.add(U32.to_nat((512 + s : U32)), Pd), Nat.add(Nat.add(U32.to_nat(512), S), Pd), Nat.add(Nat.add(U32.to_nat(512), Pd), S), Equal.cong(Nat, Nat, z => Nat.add(z, Pd), U32.to_nat((512 + s : U32)), Nat.add(U32.to_nat(512), S), m1), a2),
        Equal.sym(Nat, Nat.add(Nat.add(Nat.add(U32.to_nat(512), Pd), S), 0n), Nat.add(Nat.add(U32.to_nat(512), Pd), S), Arr.C4.Nat.add_zero(Nat.add(Nat.add(U32.to_nat(512), Pd), S))))),
    UPS(Nat.add(Nat.add(U32.to_nat(512), Pd), S), 0n, LTD(Nat.add(U32.to_nat(512), Pd), S, k1, SN), {==}))
  +m2 = Arr.BP.U.add((512 + s : U32), Ustar.padding(s), b2)
  +M = U32.to_nat(Tar.member_cost(s))
  +eM = Equal.trans(Nat, M, Nat.add(Nat.add(U32.to_nat(512), S), Pd), Nat.add(Nat.add(U32.to_nat(512), Pd), S),
    Equal.trans(Nat, M, Nat.add(U32.to_nat((512 + s : U32)), Pd), Nat.add(Nat.add(U32.to_nat(512), S), Pd), m2, Equal.cong(Nat, Nat, z => Nat.add(z, Pd), U32.to_nat((512 + s : U32)), Nat.add(U32.to_nat(512), S), m1)), a2)
  +hM = Equal.trans(Bool, Nat.is_lt(M, Arr.AR.P2(31n)), Nat.is_lt(Nat.add(Nat.add(U32.to_nat(512), Pd), S), Arr.AR.P2(31n)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(31n)), M, Nat.add(Nat.add(U32.to_nat(512), Pd), S), eM), LTD(Nat.add(U32.to_nat(512), Pd), S, k1, SN))
  +b3 = Equal.trans(Bool, Nat.is_lt(Nat.add(X, M), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(Nat.add(M, X), Arr.C4.Nat.up(32n, 1n)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(X, M), Nat.add(M, X), Arr.C4.Nat.add_comm(X, M)), UPS(M, X, hM, LT31(X, XN)))
  +m3 = Arr.BP.U.add(x, Tar.member_cost(s), b3)
  +eor = Equal.trans(Bool, Bool.or(U32.is_lt(1073741824, x), U32.is_lt(1073741824, s)), Bool.or(False{}, U32.is_lt(1073741824, s)), False{}, Equal.cong(Bool, Bool, z => Bool.or(z, U32.is_lt(1073741824, s)), U32.is_lt(1073741824, x), False{}, hx), hs)
  +ex = Equal.cong(Bool, U32, c => Tar.pick(c, 1073741825, (x + Tar.member_cost(s) : U32)), Bool.or(U32.is_lt(1073741824, x), U32.is_lt(1073741824, s)), False{}, eor)
  +er = Equal.trans(Nat, U32.to_nat(Tar.tot_add(x, s)), U32.to_nat((x + Tar.member_cost(s) : U32)), Nat.add(X, M), Equal.cong(U32, Nat, z => U32.to_nat(z), Tar.tot_add(x, s), (x + Tar.member_cost(s) : U32), ex), m3)
  # the member's bytes
  +Z = Pk.lenn(T.zeros(U32.to_nat(Ustar.padding(R.len(b)))))
  +eP = Equal.trans(Nat, Pd, U32.to_nat(Ustar.padding(R.len(b))), Z, Equal.cong(U32, Nat, z => U32.to_nat(Ustar.padding(z)), Tar.fsize(b), R.len(b), es), Equal.sym(Nat, Z, U32.to_nat(Ustar.padding(R.len(b))), T1.lenn.zeros(U32.to_nat(Ustar.padding(R.len(b))))))
  +MB = T.member_bytes(n, b)
  +AT = T.archive(Wo.members(t))
  +q1 = Equal.cong(Nat, Nat, z => Nat.add(z, 1024n), U32.to_nat(Tar.tot_add(x, s)), Nat.add(X, Nat.add(Nat.add(512n, L), Z)),
    Equal.trans(Nat, U32.to_nat(Tar.tot_add(x, s)), Nat.add(X, M), Nat.add(X, Nat.add(Nat.add(512n, L), Z)), er,
      Equal.cong(Nat, Nat, z => Nat.add(X, z), M, Nat.add(Nat.add(512n, L), Z),
        Equal.trans(Nat, M, Nat.add(Nat.add(U32.to_nat(512), S), Pd), Nat.add(Nat.add(512n, L), Z),
          Equal.trans(Nat, M, Nat.add(U32.to_nat((512 + s : U32)), Pd), Nat.add(Nat.add(U32.to_nat(512), S), Pd), m2, Equal.cong(Nat, Nat, z => Nat.add(z, Pd), U32.to_nat((512 + s : U32)), Nat.add(U32.to_nat(512), S), m1)),
          Equal.trans(Nat, Nat.add(Nat.add(U32.to_nat(512), S), Pd), Nat.add(Nat.add(512n, L), Pd), Nat.add(Nat.add(512n, L), Z),
            Equal.cong(Nat, Nat, z => Nat.add(Nat.add(512n, z), Pd), S, L, SL),
            Equal.cong(Nat, Nat, z => Nat.add(Nat.add(512n, L), z), Pd, Z, eP))))))
  +q2 = ALG(X, L, Z)
  +q3 = Equal.cong(Nat, Nat, z => Nat.add(z, Nat.add(X, 1024n)), Nat.add(512n, Nat.add(L, Z)), Pk.lenn(MB), Equal.sym(Nat, Pk.lenn(MB), Nat.add(512n, Nat.add(L, Z)), T5.LMB(n, b, T1.name.len(n, hstr))))
  +q4 = Equal.cong(Nat, Nat, z => Nat.add(Pk.lenn(MB), z), Nat.add(X, 1024n), Pk.lenn(AT), ih)
  +q5 = Equal.sym(Nat, Pk.lenn(T.app(MB, AT)), Nat.add(Pk.lenn(MB), Pk.lenn(AT)), T1.lenn.app(MB, AT))
  Equal.trans(Nat, Nat.add(U32.to_nat(Tar.tot_add(x, s)), 1024n), Nat.add(Nat.add(X, Nat.add(Nat.add(512n, L), Z)), 1024n), Pk.lenn(T.app(MB, AT)), q1,
    Equal.trans(Nat, Nat.add(Nat.add(X, Nat.add(Nat.add(512n, L), Z)), 1024n), Nat.add(Nat.add(512n, Nat.add(L, Z)), Nat.add(X, 1024n)), Pk.lenn(T.app(MB, AT)), q2,
      Equal.trans(Nat, Nat.add(Nat.add(512n, Nat.add(L, Z)), Nat.add(X, 1024n)), Nat.add(Pk.lenn(MB), Nat.add(X, 1024n)), Pk.lenn(T.app(MB, AT)), q3,
        Equal.trans(Nat, Nat.add(Pk.lenn(MB), Nat.add(X, 1024n)), Nat.add(Pk.lenn(MB), Pk.lenn(AT)), Pk.lenn(T.app(MB, AT)), q4, q5))))

# the total, unsaturated, plus the two zero blocks is the archive's length
def AR(V: List<&2, Tar.Wf>, +mo: {T.members_ok(Wo.members(V)) == True{} : Bool}, +hS: {U32.is_le(totW(V), 1073741824) == True{} : Bool})
    -> {Nat.add(U32.to_nat(totW(V)), 1024n) == Pk.lenn(T.archive(Wo.members(V))) : Nat}:
  match V:
    case Nil{}:
      {==}
    case Con{Tar.Wf{+n, +b}, +t}:
      +hm = Arr.BP.and.l(Bool.and(T.str_ok(n, 0), T.bytes_ok(b)), T.members_ok(Wo.members(t)), mo)
      +mt = Arr.BP.and.r(Bool.and(T.str_ok(n, 0), T.bytes_ok(b)), T.members_ok(Wo.members(t)), mo)
      +hstr = Arr.BP.and.l(T.str_ok(n, 0), T.bytes_ok(b), hm)
      +eo = XF(totW(t), Tar.fsize(b), hS)
      +XN = LEQ(totW(t), ORF.l(U32.is_lt(1073741824, totW(t)), U32.is_lt(1073741824, Tar.fsize(b)), eo))
      ARS(n, b, t, hstr, hS, AR(t, mt, XN))

def SB(+d: Nat, +N: Nat, +hN: {Nat.is_lt(N, Arr.AR.P2(1n+d)) == True{} : Bool}) -> {Nat.is_lt(1n+N, Lk.Bd(d)) == True{} : Bool}:
  Lk.lt.s.dbl(1n+N, Arr.AR.P2(1n+d), hN, Arr.AR.p2.pos(1n+d))

# xs fits below 2^30 from n on
def LG.hn(+L: Nat, +n: U32, +h: {Nat.is_lt(Arr.AR.P2(30n), 1n+Nat.add(L, U32.to_nat(n))) == False{} : Bool}) -> {Nat.is_lt(U32.to_nat(n), Arr.AR.P2(30n)) == True{} : Bool}:
  GP(L, U32.to_nat(n), Arr.AR.P2(30n), h)

def LG.hl(+n: U32, +hN: {Nat.is_lt(U32.to_nat(n), Arr.AR.P2(30n)) == True{} : Bool}) -> {U32.is_lt(n, R.pow2(30n)) == True{} : Bool}:
  Equal.trans(Bool, U32.is_lt(n, R.pow2(30n)), Nat.is_lt(U32.to_nat(n), U32.to_nat(R.pow2(30n))), True{}, Equal.sym(Bool, Nat.is_lt(U32.to_nat(n), U32.to_nat(R.pow2(30n))), U32.is_lt(n, R.pow2(30n)), Lk.u.lt(n, R.pow2(30n))),
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(n), U32.to_nat(R.pow2(30n))), Nat.is_lt(U32.to_nat(n), Arr.AR.P2(30n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(n), z), U32.to_nat(R.pow2(30n)), Arr.AR.P2(30n), ev30()), hN))

def LG.n1(+n: U32, +hN: {Nat.is_lt(U32.to_nat(n), Arr.AR.P2(30n)) == True{} : Bool}) -> {U32.to_nat((n + 1 : U32)) == 1n+U32.to_nat(n) : Nat}:
  Lk.succ.ok(29n, {==}, n, U32.to_nat(n), {==}, SB(29n, U32.to_nat(n), hN))

def LG.h1(+P: Nat, +L: Nat, +n: U32, +n1: {U32.to_nat((n + 1 : U32)) == 1n+U32.to_nat(n) : Nat}, +h: {Nat.is_lt(P, 1n+Nat.add(L, U32.to_nat(n))) == False{} : Bool}) -> {Nat.is_lt(P, Nat.add(L, U32.to_nat((n + 1 : U32)))) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(P, Nat.add(L, U32.to_nat((n + 1 : U32)))), Nat.is_lt(P, 1n+Nat.add(L, U32.to_nat(n))), False{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(P, z), Nat.add(L, U32.to_nat((n + 1 : U32))), 1n+Nat.add(L, U32.to_nat(n)),
      Equal.trans(Nat, Nat.add(L, U32.to_nat((n + 1 : U32))), Nat.add(L, 1n+U32.to_nat(n)), 1n+Nat.add(L, U32.to_nat(n)), Equal.cong(Nat, Nat, z => Nat.add(L, z), U32.to_nat((n + 1 : U32)), 1n+U32.to_nat(n), n1), Arr.C4.Nat.add_succ(L, U32.to_nat(n)))), h)

def LG.st(+n: U32, -t: List<&2, U32>, +hl: {U32.is_lt(n, R.pow2(30n)) == True{} : Bool}, +ih: {R.large_go(t, (n + 1 : U32)) == True{} : Bool}) -> {Bool.and(U32.is_lt(n, R.pow2(30n)), R.large_go(t, (n + 1 : U32))) == True{} : Bool}:
  Sf.amk(U32.is_lt(n, R.pow2(30n)), R.large_go(t, (n + 1 : U32)), hl, ih)

# xs fits below P = 2^30 from n on (P kept abstract: is_lt(P, _) is never unfolded)
def LGN(xs: List<&2, U32>, +P: Nat, +e: {Arr.AR.P2(30n) == P : Nat}, +n: U32, +h: {Nat.is_lt(P, Nat.add(Pk.lenn(xs), U32.to_nat(n))) == False{} : Bool}) -> {R.large_go(xs, n) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, +t}:
      +hN = GP(Pk.lenn(t), U32.to_nat(n), P, h)
      +hN2 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(n), Arr.AR.P2(30n)), Nat.is_lt(U32.to_nat(n), P), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(n), z), Arr.AR.P2(30n), P, e), hN)
      +n1 = LG.n1(n, hN2)
      +h1 = LG.h1(P, Pk.lenn(t), n, n1, h)
      LG.st(n, t, LG.hl(n, hN2), LGN(t, P, e, (n + 1 : U32), h1))

# Exported: a world that passes tar c's check has an archive of at most 2^30 bytes
def LARGE(+W: List<&2, Tar.Wf>, +h: {Wo.create_ok(W) == True{} : Bool}, +mo: {T.members_ok(Wo.members(W)) == True{} : Bool}) -> {R.large(T.archive(Wo.members(W))) == True{} : Bool}:
  +N = Wo.names(W)
  +h2 = Arr.BP.and.r(Wo.first_ok(N), Bool.and(Wo.good(W, N), Tar.room(Wo.total(W, N))), h)
  +hg = Arr.BP.and.l(Wo.good(W, N), Tar.room(Wo.total(W, N)), h2)
  +hr0 = Arr.BP.and.r(Wo.good(W, N), Tar.room(Wo.total(W, N)), h2)
  +et = TW(W, CK.DG(W, W, hg))
  +hr = Equal.trans(Bool, Tar.room(totW(W)), Tar.room(Wo.total(W, N)), True{}, Equal.cong(U32, Bool, z => Tar.room(z), totW(W), Wo.total(W, N), Equal.sym(U32, Wo.total(W, N), totW(W), et)), hr0)
  +r = totW(W)
  +r1 = Arr.BP.and.l(U32.is_le(r, 1073741824), U32.is_le((r + 1024 : U32), 1073741824), hr)
  +r2 = Arr.BP.and.r(U32.is_le(r, 1073741824), U32.is_le((r + 1024 : U32), 1073741824), hr)
  +TN = LEN(r, r1)
  +ar = AR(W, mo, r1)
  +R2 = LEN((r + 1024 : U32), r2)
  +m = Arr.BP.U.add(r, 1024, UPS(U32.to_nat(r), U32.to_nat(1024), Arr.BP.le.lt.trans(U32.to_nat(r), Arr.AR.P2(30n), Arr.AR.P2(31n), TN, P31()), Arr.V.Lt.succ(U32.to_nat(1024), Arr.AR.P2(31n), Arr.AR.p2.lt(10n, 31n, {==}))))
  +A = Pk.lenn(T.archive(Wo.members(W)))
  +eA = Equal.trans(Nat, U32.to_nat((r + 1024 : U32)), Nat.add(U32.to_nat(r), 1024n), A, m, ar)
  +hA = Equal.trans(Bool, Nat.is_lt(Arr.AR.P2(30n), Nat.add(A, U32.to_nat(0))), Nat.is_lt(Arr.AR.P2(30n), U32.to_nat((r + 1024 : U32))), False{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Arr.AR.P2(30n), z), Nat.add(A, U32.to_nat(0)), U32.to_nat((r + 1024 : U32)), Equal.trans(Nat, Nat.add(A, U32.to_nat(0)), A, U32.to_nat((r + 1024 : U32)), Arr.C4.Nat.add_zero(A), Equal.sym(Nat, U32.to_nat((r + 1024 : U32)), A, eA))), R2)
  LGN(T.archive(Wo.members(W)), Arr.AR.P2(30n), {==}, 0, hA)
