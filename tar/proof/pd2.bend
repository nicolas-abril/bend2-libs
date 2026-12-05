# tar c's plain batches from the world (pd.bend), part 2: the arithmetic.
# Big constants (2^19, 16384 512, 2^30, 2^32) are never computed: they
# are moved to 2^k x form (bign.bend) and compared there, or compared as
# U32s and bridged (cf.bend). PAY: every payload is at least 2^19 + 10240;
# PROGA/LEFT: a batch that is not the last consumes dl bytes of the
# stream, for any dl with dl + 10240 <= pay and 3 dl + 1537 <= 16384 512.
import Base
import ../../deflate/proof/array.bend as Arr
import ../../deflate/proof/packed.bend as Pk
import ../../deflate/proof/link.bend as Lk
import ../../deflate/proof/bytes.bend as By
import ../../deflate/proof/chunks2.bend as C2
import ../../deflate/proof/tar2.bend as T2
import ../../deflate/proof/bign.bend as Bn
import ../../deflate/proof/hft.bend as Hf
import ../core.bend as Tar
import ./fi.bend as I
import ./pl.bend as PL
import ./pc.bend as PC
import ./cf.bend as CF

# Small tools
# -----------

def p2u(+d: Nat) -> {Arr.AR.P2(d) == Arr.C4.Nat.up(d, 1n) : Nat}:
  {==}

def ltS(+a: Nat, +b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(1n+a, 1n+b) == True{} : Bool}:
  h

def mul1(x: Nat) -> {Nat.mul(x, 1n) == x : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => 1n+z, Nat.mul(p, 1n), p, mul1(p))

# x 2^n = 2^n x
def mup(+n: Nat, +x: Nat) -> {Nat.mul(x, Arr.C4.Nat.up(n, 1n)) == Arr.C4.Nat.up(n, x) : Nat}:
  Equal.trans(Nat, Nat.mul(x, Arr.C4.Nat.up(n, 1n)), Arr.C4.Nat.up(n, Nat.mul(x, 1n)), Arr.C4.Nat.up(n, x), Arr.V.Up.mul(n, x, 1n),
    Equal.cong(Nat, Nat, z => Arr.C4.Nat.up(n, z), Nat.mul(x, 1n), x, mul1(x)))

def up2(+Z: Nat) -> {Arr.C4.Nat.up(2n, Z) == Nat.double(Nat.double(Z)) : Nat}:
  {==}

# a + c < b + c is a < b
def rcancel(+a: Nat, +b: Nat, +c: Nat) -> {Nat.is_lt(Nat.add(a, c), Nat.add(b, c)) == Nat.is_lt(a, b) : Bool}:
  +e1 = Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.add(b, c)), Nat.add(a, c), Nat.add(c, a), Arr.C4.Nat.add_comm(a, c))
  +e2 = Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(c, a), z), Nat.add(b, c), Nat.add(c, b), Arr.C4.Nat.add_comm(b, c))
  Equal.trans(Bool, Nat.is_lt(Nat.add(a, c), Nat.add(b, c)), Nat.is_lt(Nat.add(c, a), Nat.add(b, c)), Nat.is_lt(a, b), e1,
    Equal.trans(Bool, Nat.is_lt(Nat.add(c, a), Nat.add(b, c)), Nat.is_lt(Nat.add(c, a), Nat.add(c, b)), Nat.is_lt(a, b), e2, Arr.V.Lt.sh(c, a, b)))

# 3 X < 3 Y gives X < Y
def c3(c: Bool, +X: Nat, +Y: Nat, +ec: {Nat.is_lt(X, Y) == c : Bool}, +h: {Nat.is_lt(Nat.mul(3n, X), Nat.mul(3n, Y)) == True{} : Bool}) -> {Nat.is_lt(X, Y) == True{} : Bool}:
  match c:
    case True{}:
      ec
    case False{}:
      +m = Bn.MR(3n, Y, X, C2.nlt.le(Y, X, ec))
      +bad = C2.lelt(Nat.mul(3n, Y), Nat.mul(3n, X), Nat.mul(3n, Y), m, h)
      Arr.C1.Bool.clash.ft({Nat.is_lt(X, Y) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(Nat.mul(3n, Y), Nat.mul(3n, Y)), True{}, Equal.sym(Bool, Nat.is_lt(Nat.mul(3n, Y), Nat.mul(3n, Y)), False{}, I.lerefl(Nat.mul(3n, Y))), bad))

# 1 < Y gives 3 < 2 Y
def d3(Y: Nat, h: {Nat.is_lt(1n, Y) == True{} : Bool}) -> {Nat.is_lt(3n, Nat.double(Y)) == True{} : Bool}:
  match Y:
    case 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(3n, Nat.double(0n)) == True{} : Bool}, h)
    case 1n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(3n, Nat.double(1n)) == True{} : Bool}, h)
    case 2n+q:
      {==}

# Progress, as arithmetic
# -----------------------

# a batch from A0 bytes to A1, its end L = A0 + PN: full (L < A1 + 10240)
# or 512 F + 3 A0 < 3 A1 + 1537; either way A1 >= A0 + dl
def PROGA(c: Bool, +A0: Nat, +A1: Nat, +L: Nat, +PN: Nat, +F: Nat, +dl: Nat, +eL: {L == Nat.add(A0, PN) : Nat},
    +hd1: {Nat.is_lt(Nat.add(dl, 10240n), 1n+PN) == True{} : Bool}, +hd2: {Nat.is_lt(Nat.add(Nat.mul(3n, dl), 1537n), 1n+F) == True{} : Bool},
    +ec: {Nat.is_lt(L, Nat.add(A1, 10240n)) == c : Bool},
    +h: {Bool.or(Nat.is_lt(L, Nat.add(A1, 10240n)), Nat.is_lt(Nat.add(F, Nat.mul(3n, A0)), Nat.add(Nat.mul(3n, A1), 1537n))) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(A0, dl), 1n+A1) == True{} : Bool}:
  match c:
    case True{}:
      +X = Nat.add(A0, dl)
      +a1 = C2.add.le.r(A0, Nat.add(dl, 10240n), PN, hd1)
      +a2 = I.ltL(L, Nat.add(A0, PN), Nat.add(A1, 10240n), True{}, eL, ec)
      +a3 = C2.lelt(Nat.add(A0, Nat.add(dl, 10240n)), Nat.add(A0, PN), Nat.add(A1, 10240n), a1, a2)
      +a4 = I.ltL(Nat.add(A0, Nat.add(dl, 10240n)), Nat.add(X, 10240n), Nat.add(A1, 10240n), True{}, Equal.sym(Nat, Nat.add(X, 10240n), Nat.add(A0, Nat.add(dl, 10240n)), Arr.C4.Nat.add_assoc(A0, dl, 10240n)), a3)
      +a5 = Equal.trans(Bool, Nat.is_lt(X, A1), Nat.is_lt(Nat.add(X, 10240n), Nat.add(A1, 10240n)), True{}, Equal.sym(Bool, Nat.is_lt(Nat.add(X, 10240n), Nat.add(A1, 10240n)), Nat.is_lt(X, A1), rcancel(X, A1, 10240n)), a4)
      C2.lt.le(X, A1, a5)
    case False{}:
      +X = Nat.add(A0, dl)
      +M0 = Nat.mul(3n, A0)
      +Md = Nat.mul(3n, dl)
      +M1 = Nat.mul(3n, A1)
      +h2 = PL.orf(Nat.is_lt(L, Nat.add(A1, 10240n)), Nat.is_lt(Nat.add(F, M0), Nat.add(M1, 1537n)), ec, h)
      +b1 = C2.add.le.l(Nat.add(Md, 1537n), F, M0, hd2)
      +b2 = C2.lelt(Nat.add(Nat.add(Md, 1537n), M0), Nat.add(F, M0), Nat.add(M1, 1537n), b1, h2)
      +e1 = Arr.C4.Nat.add_comm(Nat.add(Md, 1537n), M0)
      +e2 = Equal.sym(Nat, Nat.add(Nat.add(M0, Md), 1537n), Nat.add(M0, Nat.add(Md, 1537n)), Arr.C4.Nat.add_assoc(M0, Md, 1537n))
      +e3 = Equal.cong(Nat, Nat, z => Nat.add(z, 1537n), Nat.add(M0, Md), Nat.mul(3n, X), Equal.sym(Nat, Nat.mul(3n, X), Nat.add(M0, Md), Arr.V.Mul.add.r(3n, A0, dl)))
      +E = Equal.trans(Nat, Nat.add(Nat.add(Md, 1537n), M0), Nat.add(M0, Nat.add(Md, 1537n)), Nat.add(Nat.mul(3n, X), 1537n), e1,
        Equal.trans(Nat, Nat.add(M0, Nat.add(Md, 1537n)), Nat.add(Nat.add(M0, Md), 1537n), Nat.add(Nat.mul(3n, X), 1537n), e2, e3))
      +b3 = I.ltL(Nat.add(Nat.add(Md, 1537n), M0), Nat.add(Nat.mul(3n, X), 1537n), Nat.add(M1, 1537n), True{}, E, b2)
      +b4 = Equal.trans(Bool, Nat.is_lt(Nat.mul(3n, X), M1), Nat.is_lt(Nat.add(Nat.mul(3n, X), 1537n), Nat.add(M1, 1537n)), True{}, Equal.sym(Bool, Nat.is_lt(Nat.add(Nat.mul(3n, X), 1537n), Nat.add(M1, 1537n)), Nat.is_lt(Nat.mul(3n, X), M1), rcancel(Nat.mul(3n, X), M1, 1537n)), b3)
      C2.lt.le(X, A1, c3(Nat.is_lt(X, A1), X, A1, {==}, b4))

# the stream left: G + A0 = G1 + A1 and A1 >= A0 + dl give dl + G1 <= G
def LEFT(+G: Nat, +G1: Nat, +A0: Nat, +A1: Nat, +dl: Nat, +est: {Nat.add(G, A0) == Nat.add(G1, A1) : Nat}, +h: {Nat.is_lt(Nat.add(A0, dl), 1n+A1) == True{} : Bool}) -> {Nat.is_lt(Nat.add(dl, G1), 1n+G) == True{} : Bool}:
  +X = Nat.add(dl, G1)
  +s1 = C2.add.le.r(G1, Nat.add(A0, dl), A1, h)
  +e1 = Equal.trans(Nat, Nat.add(G1, Nat.add(A0, dl)), Nat.add(G1, Nat.add(dl, A0)), Nat.add(X, A0),
    Equal.cong(Nat, Nat, z => Nat.add(G1, z), Nat.add(A0, dl), Nat.add(dl, A0), Arr.C4.Nat.add_comm(A0, dl)),
    Equal.trans(Nat, Nat.add(G1, Nat.add(dl, A0)), Nat.add(dl, Nat.add(G1, A0)), Nat.add(X, A0), I.ADS(G1, dl, A0),
      Equal.sym(Nat, Nat.add(X, A0), Nat.add(dl, Nat.add(G1, A0)), Arr.C4.Nat.add_assoc(dl, G1, A0))))
  +s2 = I.ltL(Nat.add(G1, Nat.add(A0, dl)), Nat.add(X, A0), 1n+Nat.add(G1, A1), True{}, e1, s1)
  +s3 = I.ltR(Nat.add(X, A0), 1n+Nat.add(G1, A1), 1n+Nat.add(G, A0), True{}, Equal.cong(Nat, Nat, z => 1n+z, Nat.add(G1, A1), Nat.add(G, A0), Equal.sym(Nat, Nat.add(G, A0), Nat.add(G1, A1), est)), s2)
  Equal.trans(Bool, Nat.is_lt(X, 1n+G), Nat.is_lt(Nat.add(X, A0), Nat.add(1n+G, A0)), True{}, Equal.sym(Bool, Nat.is_lt(Nat.add(X, A0), Nat.add(1n+G, A0)), Nat.is_lt(X, 1n+G), rcancel(X, 1n+G, A0)), s3)

# The payload is at least 2^19 + 10240
# ------------------------------------

def p19(+p: U32) -> Bool:
  U32.is_le((Arr.AR.A.pow(19n) + 10240 : U32), p)

def TK(+th: U32, +k: U32, +e: {U32.to_nat(th) == U32.to_nat(k) : Nat}, +hk: {p19(PC.pay(k)) == True{} : Bool}) -> {p19(PC.pay(th)) == True{} : Bool}:
  +ek = Hf.uinj(th, k, e)
  Equal.trans(Bool, p19(PC.pay(th)), p19(PC.pay(k)), True{}, Equal.cong(U32, Bool, t => p19(PC.pay(t)), th, k, ek), hk)

def LO(n: Nat, +th: U32, +e: {U32.to_nat(th) == n : Nat}, +h: {Nat.is_lt(n, 16n) == True{} : Bool}) -> {p19(PC.pay(th)) == True{} : Bool}:
  match n:
    case 0n:
      TK(th, 0, e, {==})
    case 1n:
      TK(th, 1, e, {==})
    case 2n:
      TK(th, 2, e, {==})
    case 3n:
      TK(th, 3, e, {==})
    case 4n:
      TK(th, 4, e, {==})
    case 5n:
      TK(th, 5, e, {==})
    case 6n:
      TK(th, 6, e, {==})
    case 7n:
      TK(th, 7, e, {==})
    case 8n:
      TK(th, 8, e, {==})
    case 9n:
      TK(th, 9, e, {==})
    case 10n:
      TK(th, 10, e, {==})
    case 11n:
      TK(th, 11, e, {==})
    case 12n:
      TK(th, 12, e, {==})
    case 13n:
      TK(th, 13, e, {==})
    case 14n:
      TK(th, 14, e, {==})
    case 15n:
      TK(th, 15, e, {==})
    case 16n+x:
      Arr.C1.Bool.clash.ft({p19(PC.pay(th)) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(x, 0n), True{}, Equal.sym(Bool, Nat.is_lt(x, 0n), False{}, Arr.V.Lt.no0(x)), h))

def HI(+th: U32, +hb: {Nat.is_lt(U32.to_nat(th), 16n) == False{} : Bool}) -> {p19(PC.pay(th)) == True{} : Bool}:
  +e = Equal.cong(U32, Bool, c => p19((c * 253952 : U32)), Tar.batch_chunk_budget(th), 60, CF.B60(th, hb))
  Equal.trans(Bool, p19(PC.pay(th)), p19((60 * 253952 : U32)), True{}, e, {==})

def SP(b: Bool, +th: U32, +hb: {Nat.is_lt(U32.to_nat(th), 16n) == b : Bool}) -> {p19(PC.pay(th)) == True{} : Bool}:
  match b:
    case True{}:
      LO(U32.to_nat(th), th, {==}, hb)
    case False{}:
      HI(th, hb)

def OK19(+th: U32) -> {p19(PC.pay(th)) == True{} : Bool}:
  SP(Nat.is_lt(U32.to_nat(th), 16n), th, {==})

# 2^19 + 10240 <= pay, as Nats
def PAY(+th: U32) -> {Nat.is_lt(Nat.add(Arr.AR.P2(19n), 10240n), 1n+U32.to_nat(PC.pay(th))) == True{} : Bool}:
  +X = (Arr.AR.A.pow(19n) + 10240 : U32)
  +P = PC.pay(th)
  +h1 = Equal.trans(Bool, Bool.not(Nat.is_lt(U32.to_nat(P), U32.to_nat(X))), U32.is_le(X, P), True{}, Equal.sym(Bool, U32.is_le(X, P), Bool.not(Nat.is_lt(U32.to_nat(P), U32.to_nat(X))), Arr.BP.U.le(X, P)), OK19(th))
  +h2 = I.notT(Nat.is_lt(U32.to_nat(P), U32.to_nat(X)), h1)
  +h3 = C2.nlt.le(U32.to_nat(X), U32.to_nat(P), h2)
  +eX = CF.ADD24(Arr.AR.A.pow(19n), 10240, Arr.AR.P2(19n), 10240n, Arr.AR.pow.val(19n, {==}), {==}, {==}, {==})
  I.ltL(U32.to_nat(X), Nat.add(Arr.AR.P2(19n), 10240n), 1n+U32.to_nat(P), True{}, eX, h3)

# 512 <= pay
def P512(+th: U32) -> {Nat.is_lt(512n, 1n+U32.to_nat(PC.pay(th))) == True{} : Bool}:
  C2.le.trans(512n, Nat.add(Arr.AR.P2(19n), 10240n), U32.to_nat(PC.pay(th)), C2.le.trans(512n, 10240n, Nat.add(Arr.AR.P2(19n), 10240n), {==}, C2.le.addl(Arr.AR.P2(19n), 10240n)), PAY(th))

# The constants
# -------------

# 16384 512 = 2^19 16
def K1() -> {Nat.mul(16384n, 512n) == Arr.C4.Nat.up(19n, 16n) : Nat}:
  +e1 = Equal.cong(Nat, Nat, z => Nat.mul(16384n, z), 512n, Arr.C4.Nat.up(9n, 1n), {==})
  +e2 = mup(9n, 16384n)
  +e3 = Equal.cong(Nat, Nat, z => Arr.C4.Nat.up(9n, z), 16384n, Arr.C4.Nat.up(10n, 16n), Pk.eq.true(16384n, Arr.C4.Nat.up(10n, 16n), {==}))
  +e4 = Bn.upa(9n, 10n, 16n)
  +e5 = Equal.cong(Nat, Nat, z => Arr.C4.Nat.up(z, 16n), Nat.add(9n, 10n), 19n, {==})
  Equal.trans(Nat, Nat.mul(16384n, 512n), Nat.mul(16384n, Arr.C4.Nat.up(9n, 1n)), Arr.C4.Nat.up(19n, 16n), e1,
    Equal.trans(Nat, Nat.mul(16384n, Arr.C4.Nat.up(9n, 1n)), Arr.C4.Nat.up(9n, 16384n), Arr.C4.Nat.up(19n, 16n), e2,
      Equal.trans(Nat, Arr.C4.Nat.up(9n, 16384n), Arr.C4.Nat.up(9n, Arr.C4.Nat.up(10n, 16n)), Arr.C4.Nat.up(19n, 16n), e3,
        Equal.trans(Nat, Arr.C4.Nat.up(9n, Arr.C4.Nat.up(10n, 16n)), Arr.C4.Nat.up(Nat.add(9n, 10n), 16n), Arr.C4.Nat.up(19n, 16n), e4, e5))))

# 3 2^19 = 2^19 3
def K2() -> {Nat.mul(3n, Arr.AR.P2(19n)) == Arr.C4.Nat.up(19n, 3n) : Nat}:
  Equal.trans(Nat, Nat.mul(3n, Arr.AR.P2(19n)), Nat.mul(3n, Arr.C4.Nat.up(19n, 1n)), Arr.C4.Nat.up(19n, 3n),
    Equal.cong(Nat, Nat, z => Nat.mul(3n, z), Arr.AR.P2(19n), Arr.C4.Nat.up(19n, 1n), p2u(19n)), mup(19n, 3n))

# 3 2^19 + 1537 <= 16384 512 (dl = 2^19 meets the progress bound)
def K3() -> {Nat.is_lt(Nat.add(Nat.mul(3n, Arr.AR.P2(19n)), 1537n), 1n+Nat.mul(16384n, 512n)) == True{} : Bool}:
  +hr0 = Arr.BP.lt.trans(1537n, Arr.AR.P2(11n), Arr.AR.P2(19n), {==}, Arr.AR.p2.lt(11n, 19n, {==}))
  +hr = I.ltR(1537n, Arr.AR.P2(19n), Arr.C4.Nat.up(19n, 1n), True{}, p2u(19n), hr0)
  +hp = Bn.PLT(19n, 3n, 1537n, 16n, hr, {==})
  +h1 = I.ltL(Nat.add(Arr.C4.Nat.up(19n, 3n), 1537n), Nat.add(Nat.mul(3n, Arr.AR.P2(19n)), 1537n), Arr.C4.Nat.up(19n, 16n), True{},
    Equal.cong(Nat, Nat, z => Nat.add(z, 1537n), Arr.C4.Nat.up(19n, 3n), Nat.mul(3n, Arr.AR.P2(19n)), Equal.sym(Nat, Nat.mul(3n, Arr.AR.P2(19n)), Arr.C4.Nat.up(19n, 3n), K2())), hp)
  +h2 = I.ltR(Nat.add(Nat.mul(3n, Arr.AR.P2(19n)), 1537n), Arr.C4.Nat.up(19n, 16n), Nat.mul(16384n, 512n), True{}, Equal.sym(Nat, Nat.mul(16384n, 512n), Arr.C4.Nat.up(19n, 16n), K1()), h1)
  C2.lt.le(Nat.add(Nat.mul(3n, Arr.AR.P2(19n)), 1537n), Nat.mul(16384n, 512n), h2)

# 4096 2^19 = Bd(29) (2^31)
def K4() -> {Nat.mul(4096n, Arr.AR.P2(19n)) == Lk.Bd(29n) : Nat}:
  +e1 = Equal.cong(Nat, Nat, z => Nat.mul(4096n, z), Arr.AR.P2(19n), Arr.C4.Nat.up(19n, 1n), p2u(19n))
  +e2 = mup(19n, 4096n)
  +e3 = Equal.cong(Nat, Nat, z => Arr.C4.Nat.up(19n, z), 4096n, Arr.C4.Nat.up(10n, 4n), Pk.eq.true(4096n, Arr.C4.Nat.up(10n, 4n), {==}))
  +e4 = Bn.upa(19n, 10n, 4n)
  +e5 = Equal.cong(Nat, Nat, z => Arr.C4.Nat.up(z, 4n), Nat.add(19n, 10n), 29n, {==})
  +e6 = Equal.sym(Nat, Lk.Bd(29n), Arr.C4.Nat.up(29n, 4n), Bn.Bd4(29n))
  Equal.trans(Nat, Nat.mul(4096n, Arr.AR.P2(19n)), Nat.mul(4096n, Arr.C4.Nat.up(19n, 1n)), Lk.Bd(29n), e1,
    Equal.trans(Nat, Nat.mul(4096n, Arr.C4.Nat.up(19n, 1n)), Arr.C4.Nat.up(19n, 4096n), Lk.Bd(29n), e2,
      Equal.trans(Nat, Arr.C4.Nat.up(19n, 4096n), Arr.C4.Nat.up(19n, Arr.C4.Nat.up(10n, 4n)), Lk.Bd(29n), e3,
        Equal.trans(Nat, Arr.C4.Nat.up(19n, Arr.C4.Nat.up(10n, 4n)), Arr.C4.Nat.up(Nat.add(19n, 10n), 4n), Lk.Bd(29n), e4,
          Equal.trans(Nat, Arr.C4.Nat.up(Nat.add(19n, 10n), 4n), Arr.C4.Nat.up(29n, 4n), Lk.Bd(29n), e5, e6)))))

# 4096 (16384 + 1) <= 2^30 (the turns of 4096 batches)
def K5() -> {Nat.is_lt(Nat.mul(4096n, 1n+16384n), 1n+Arr.AR.P2(1n+29n)) == True{} : Bool}:
  +a1 = I.ltL(Arr.AR.P2(14n), 16384n, Arr.AR.P2(15n), True{}, Pk.eq.true(Arr.AR.P2(14n), 16384n, {==}), Arr.AR.p2.lt(14n, 15n, {==}))
  +a2 = ltS(16384n, Arr.C4.Nat.up(15n, 1n), I.ltR(16384n, Arr.AR.P2(15n), Arr.C4.Nat.up(15n, 1n), True{}, p2u(15n), a1))
  +a3 = Bn.MR(4096n, 1n+16384n, Arr.C4.Nat.up(15n, 1n), a2)
  +e = Equal.trans(Nat, Nat.mul(4096n, Arr.C4.Nat.up(15n, 1n)), Arr.C4.Nat.up(15n, 4096n), Arr.AR.P2(27n), mup(15n, 4096n),
    Equal.trans(Nat, Arr.C4.Nat.up(15n, 4096n), Arr.C4.Nat.up(15n, Arr.C4.Nat.up(12n, 1n)), Arr.AR.P2(27n), Equal.cong(Nat, Nat, z => Arr.C4.Nat.up(15n, z), 4096n, Arr.C4.Nat.up(12n, 1n), Pk.eq.true(4096n, Arr.C4.Nat.up(12n, 1n), {==})),
      Equal.trans(Nat, Arr.C4.Nat.up(15n, Arr.C4.Nat.up(12n, 1n)), Arr.C4.Nat.up(Nat.add(15n, 12n), 1n), Arr.AR.P2(27n), Bn.upa(15n, 12n, 1n),
        Equal.trans(Nat, Arr.C4.Nat.up(Nat.add(15n, 12n), 1n), Arr.C4.Nat.up(27n, 1n), Arr.AR.P2(27n), Equal.cong(Nat, Nat, z => Arr.C4.Nat.up(z, 1n), Nat.add(15n, 12n), 27n, {==}), Equal.sym(Nat, Arr.AR.P2(27n), Arr.C4.Nat.up(27n, 1n), p2u(27n))))))
  +a4 = I.ltR(Nat.mul(4096n, 1n+16384n), 1n+Nat.mul(4096n, Arr.C4.Nat.up(15n, 1n)), 1n+Arr.AR.P2(27n), True{}, Equal.cong(Nat, Nat, z => 1n+z, Nat.mul(4096n, Arr.C4.Nat.up(15n, 1n)), Arr.AR.P2(27n), e), a3)
  +a5 = C2.lt.le(Arr.AR.P2(27n), Arr.AR.P2(1n+29n), Arr.AR.p2.lt(27n, 1n+29n, {==}))
  C2.le.trans(Nat.mul(4096n, 1n+16384n), Arr.AR.P2(27n), Arr.AR.P2(1n+29n), a4, a5)

# 4 2^30 = 2^32
def E32() -> {Nat.double(Nat.double(Arr.AR.P2(1n+29n))) == Arr.C4.Nat.up(32n, 1n) : Nat}:
  +Y = Arr.AR.P2(1n+29n)
  +Yu = Arr.C4.Nat.up(1n+29n, 1n)
  +e1 = Equal.cong(Nat, Nat, z => Nat.double(Nat.double(z)), Y, Yu, p2u(1n+29n))
  +e2 = Equal.sym(Nat, Arr.C4.Nat.up(2n, Yu), Nat.double(Nat.double(Yu)), up2(Yu))
  +e3 = Bn.upa(2n, 1n+29n, 1n)
  +e4 = Equal.cong(Nat, Nat, z => Arr.C4.Nat.up(z, 1n), Nat.add(2n, 1n+29n), 32n, {==})
  Equal.trans(Nat, Nat.double(Nat.double(Y)), Nat.double(Nat.double(Yu)), Arr.C4.Nat.up(32n, 1n), e1,
    Equal.trans(Nat, Nat.double(Nat.double(Yu)), Arr.C4.Nat.up(2n, Yu), Arr.C4.Nat.up(32n, 1n), e2,
      Equal.trans(Nat, Arr.C4.Nat.up(2n, Yu), Arr.C4.Nat.up(Nat.add(2n, 1n+29n), 1n), Arr.C4.Nat.up(32n, 1n), e3, e4)))

# 1 < 2^30
def hY() -> {Nat.is_lt(1n, Arr.AR.P2(1n+29n)) == True{} : Bool}:
  I.ltL(Arr.AR.P2(0n), 1n, Arr.AR.P2(1n+29n), True{}, {==}, Arr.AR.p2.lt(0n, 1n+29n, {==}))

# The fuel
# --------

# NL, PT <= Y gives 3 + NL + PT < 4 Y
def FU2(+Y: Nat, +NL: Nat, +PT: Nat, +h1: {Nat.is_lt(NL, 1n+Y) == True{} : Bool}, +h2: {Nat.is_lt(PT, 1n+Y) == True{} : Bool}, +hy: {Nat.is_lt(1n, Y) == True{} : Bool})
    -> {Nat.is_lt(2n+Nat.add(NL, 1n+PT), Nat.double(Nat.double(Y))) == True{} : Bool}:
  +S = Nat.add(NL, 1n+PT)
  +X = Nat.double(Y)
  +b1 = C2.add.le(NL, 1n+PT, Y, 1n+Y, h1, ltS(PT, 1n+Y, h2))
  +e1 = Equal.trans(Nat, Nat.add(Y, 1n+Y), 1n+Nat.add(Y, Y), 1n+X, Arr.C4.Nat.add_succ(Y, Y), Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Y, Y), X, Equal.sym(Nat, X, Nat.add(Y, Y), C2.dbl.add(Y))))
  +b2 = I.ltR(S, 1n+Nat.add(Y, 1n+Y), 2n+X, True{}, Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Y, 1n+Y), 1n+X, e1), b1)
  +b3 = ltS(1n+S, 3n+X, ltS(S, 2n+X, b2))
  +hx = d3(Y, hy)
  +b4 = C2.add.le.l(4n, X, X, hx)
  +b5 = C2.le.rwb(Nat.add(4n, X), Nat.add(X, X), Nat.double(X), Equal.sym(Nat, Nat.double(X), Nat.add(X, X), C2.dbl.add(X)), b4)
  Bn.LTLE(2n+S, 4n+X, Nat.double(X), b3, b5)

# a < F when 1 + a < 2^32 = 1 + F
def FUS(+F: Nat, +a: Nat, +hU: {1n+F == Arr.C4.Nat.up(32n, 1n) : Nat}, +hf: {Nat.is_lt(1n+a, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {Nat.is_lt(a, F) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(1n+a, 1n+F), Nat.is_lt(1n+a, Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(1n+a, z), 1n+F, Arr.C4.Nat.up(32n, 1n), hU), hf)

def ONES(k: Nat) -> {1n+Word.to_nat(k, By.ones(k)) == Arr.C4.Nat.up(k, 1n) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => Nat.double(z), 1n+Word.to_nat(p, By.ones(p)), Arr.C4.Nat.up(p, 1n), ONES(p))

# 1 + 4294967295 is 2^32, with neither side computed
def ONEx(+x: U32, +h: {x == U32{By.ones(32n)} : U32}) -> {1n+U32.to_nat(x) == Arr.C4.Nat.up(32n, 1n) : Nat}:
  +w = By.ones(32n)
  Equal.trans(Nat, 1n+U32.to_nat(x), 1n+U32.to_nat(U32{w}), Arr.C4.Nat.up(32n, 1n), Equal.cong(U32, Nat, z => 1n+U32.to_nat(z), x, U32{w}, h),
    Equal.trans(Nat, 1n+U32.to_nat(U32{w}), 1n+Word.to_nat(32n, w), Arr.C4.Nat.up(32n, 1n), Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(U32{w}), Word.to_nat(32n, w), Equal.sym(Nat, Word.to_nat(32n, w), U32.to_nat(U32{w}), Arr.BP.U.word(w))), ONES(32n)))
