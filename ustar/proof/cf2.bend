# conforms, part 2: the numbers. Nat.mod by 512 (MODU: q·512 + r leaves
# r), so padding is pad512 (PADN); the archive's bytes are bytes (IB.*).
import Base
import ../SPEC.bend as U
import ../tar.bend as T
import ../ustar.bend as Ustar
import ../../byte-words/lists.bend as BL
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ./tar2.bend as T2
import ./dig.bend as DGT
import ../../u64/u64.bend as U64
import ../../u64/proof/nat.bend as Nx

# Nat.mod by 512
# --------------

# k steps of divmod's loop with no wrap: the count moves into r
def DMk(k: Nat, +n: Nat, +mm: Nat, +d: Nat, +r: Nat) -> {Nat.divmod.go(Nat.add(k, n), Nat.add(k, mm), d, r) == Nat.divmod.go(n, mm, d, Nat.add(k, r)) : Nat & Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Nat & Nat, Nat.divmod.go(Nat.add(p, n), Nat.add(p, mm), d, 1n+r), Nat.divmod.go(n, mm, d, Nat.add(p, 1n+r)), Nat.divmod.go(n, mm, d, 1n+Nat.add(p, r)), DMk(p, n, mm, d, 1n+r), Equal.cong(Nat, Nat & Nat, z => Nat.divmod.go(n, mm, d, z), Nat.add(p, 1n+r), 1n+Nat.add(p, r), Arr.C4.Nat.add_succ(p, r)))

# r below 512: the loop ends with r
def DMS(+r: Nat, +D: Nat, +hr: {Nat.is_lt(r, 512n) == True{} : Bool}) -> {Nat.divmod.go(r, 511n, D, 0n) == (D, r) : Nat & Nat}:
  +s = Nat.sub(511n, r)
  +e = Arr.V.Sub.back(511n, r, Nt.le.flip(r, 511n, hr))
  +e0 = Arr.C4.Nat.add_zero(r)
  +r0 = Nat.add(r, 0n)
  Equal.trans(Nat & Nat, Nat.divmod.go(r, 511n, D, 0n), Nat.divmod.go(r0, 511n, D, 0n), (D, r),
    Equal.cong(Nat, Nat & Nat, z => Nat.divmod.go(z, 511n, D, 0n), r, r0, Equal.sym(Nat, r0, r, e0)),
    Equal.trans(Nat & Nat, Nat.divmod.go(r0, 511n, D, 0n), Nat.divmod.go(r0, Nat.add(r, s), D, 0n), (D, r),
      Equal.cong(Nat, Nat & Nat, z => Nat.divmod.go(r0, z, D, 0n), 511n, Nat.add(r, s), Equal.sym(Nat, Nat.add(r, s), 511n, e)),
      Equal.trans(Nat & Nat, Nat.divmod.go(r0, Nat.add(r, s), D, 0n), (D, r0), (D, r), DMk(r, 0n, s, D, 0n),
        Equal.cong(Nat, Nat & Nat, z => (D, z), r0, r, e0))))

# a whole 512 more: one more in the quotient
def CYC(+Y: Nat, +D: Nat) -> {Nat.divmod.go(Nat.add(512n, Y), 511n, D, 0n) == Nat.divmod.go(Y, 511n, 1n+D, 0n) : Nat & Nat}:
  +ea = Arr.C4.Nat.add_succ(511n, Y)
  +eb = Arr.C4.Nat.add_zero(511n)
  Equal.trans(Nat & Nat, Nat.divmod.go(1n+Nat.add(511n, Y), 511n, D, 0n), Nat.divmod.go(Nat.add(511n, 1n+Y), Nat.add(511n, 0n), D, 0n), Nat.divmod.go(Y, 511n, 1n+D, 0n),
    Equal.trans(Nat & Nat, Nat.divmod.go(1n+Nat.add(511n, Y), 511n, D, 0n), Nat.divmod.go(Nat.add(511n, 1n+Y), 511n, D, 0n), Nat.divmod.go(Nat.add(511n, 1n+Y), Nat.add(511n, 0n), D, 0n),
      Equal.cong(Nat, Nat & Nat, z => Nat.divmod.go(z, 511n, D, 0n), 1n+Nat.add(511n, Y), Nat.add(511n, 1n+Y), Equal.sym(Nat, Nat.add(511n, 1n+Y), 1n+Nat.add(511n, Y), ea)),
      Equal.cong(Nat, Nat & Nat, z => Nat.divmod.go(Nat.add(511n, 1n+Y), z, D, 0n), 511n, Nat.add(511n, 0n), Equal.sym(Nat, Nat.add(511n, 0n), 511n, eb))),
    Equal.trans(Nat & Nat, Nat.divmod.go(Nat.add(511n, 1n+Y), Nat.add(511n, 0n), D, 0n), Nat.divmod.go(Y, Nat.add(511n, 0n), 1n+D, 0n), Nat.divmod.go(Y, 511n, 1n+D, 0n), DMk(511n, 1n+Y, 0n, D, 0n),
      Equal.cong(Nat, Nat & Nat, z => Nat.divmod.go(Y, z, 1n+D, 0n), Nat.add(511n, 0n), 511n, eb)))

def MODQ(q: Nat, +r: Nat, +D: Nat, +hr: {Nat.is_lt(r, 512n) == True{} : Bool}) -> {Nat.divmod.go(Nat.add(Nat.mul(q, 512n), r), 511n, D, 0n) == (Nat.add(q, D), r) : Nat & Nat}:
  match q:
    case 0n:
      DMS(r, D, hr)
    case 1n+(+p):
      +M = Nat.mul(p, 512n)
      Equal.trans(Nat & Nat, Nat.divmod.go(Nat.add(Nat.add(512n, M), r), 511n, D, 0n), Nat.divmod.go(Nat.add(512n, Nat.add(M, r)), 511n, D, 0n), (1n+Nat.add(p, D), r),
        Equal.cong(Nat, Nat & Nat, z => Nat.divmod.go(z, 511n, D, 0n), Nat.add(Nat.add(512n, M), r), Nat.add(512n, Nat.add(M, r)), Arr.C4.Nat.add_assoc(512n, M, r)),
        Equal.trans(Nat & Nat, Nat.divmod.go(Nat.add(512n, Nat.add(M, r)), 511n, D, 0n), Nat.divmod.go(Nat.add(M, r), 511n, 1n+D, 0n), (1n+Nat.add(p, D), r), CYC(Nat.add(M, r), D),
          Equal.trans(Nat & Nat, Nat.divmod.go(Nat.add(M, r), 511n, 1n+D, 0n), (Nat.add(p, 1n+D), r), (1n+Nat.add(p, D), r), MODQ(p, r, 1n+D, hr),
            Equal.cong(Nat, Nat & Nat, z => (z, r), Nat.add(p, 1n+D), 1n+Nat.add(p, D), Arr.C4.Nat.add_succ(p, D)))))

# q·512 + r, r below 512, leaves r
def MODU(+q: Nat, +r: Nat, +hr: {Nat.is_lt(r, 512n) == True{} : Bool}) -> {Nat.mod(Nat.add(Nat.mul(q, 512n), r), 512n) == r : Nat}:
  Equal.cong(Nat & Nat, Nat, p => Nat.mod.go(p), Nat.divmod.go(Nat.add(Nat.mul(q, 512n), r), 511n, 0n, 0n), (Nat.add(q, 0n), r), MODQ(q, r, 0n, hr))

# padding
# -------

def PADc(Rr: Nat, +n: U32, +eR: {U32.to_nat((n % 512 : U32)) == Rr : Nat}, +hM: {Nat.mod(U32.to_nat(n), 512n) == Rr : Nat}) -> {U32.to_nat(Ustar.pad32(n)) == U.pad512(U32.to_nat(n)) : Nat}:
  match Rr:
    case 0n:
      +ep = Equal.cong(U32, U32, z => ((512 - z) % 512 : U32), (n % 512 : U32), 0, Nt.uinj((n % 512 : U32), 0, eR))
      Equal.trans(Nat, U32.to_nat(Ustar.pad32(n)), U32.to_nat(((512 - 0) % 512 : U32)), U.pad512(U32.to_nat(n)), Equal.cong(U32, Nat, z => U32.to_nat(z), Ustar.pad32(n), ((512 - 0) % 512 : U32), ep),
        Equal.cong(Nat, Nat, z => Nat.mod(Nat.sub(512n, z), 512n), 0n, Nat.mod(U32.to_nat(n), 512n), Equal.sym(Nat, Nat.mod(U32.to_nat(n), 512n), 0n, hM)))
    case 1n+(+R1):
      +r = (n % 512 : U32)
      +S = Nat.sub(U32.to_nat(512), 1n+R1)
      +hR = Nt.lt.sub(1n+R1, U32.to_nat(r), U32.to_nat(512), Equal.sym(Nat, U32.to_nat(r), 1n+R1, eR), Nt.d512.lt(n))
      +nl = Arr.V.Lt.asym(1n+R1, U32.to_nat(512), hR)
      +h512 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(512), U32.to_nat(r)), Nat.is_lt(U32.to_nat(512), 1n+R1), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(512), z), U32.to_nat(r), 1n+R1, eR), nl)
      +et = Equal.trans(Nat, U32.to_nat((512 - r : U32)), Nat.sub(U32.to_nat(512), U32.to_nat(r)), S, Arr.BP.U.sub(512, r, h512), Equal.cong(Nat, Nat, z => Nat.sub(U32.to_nat(512), z), U32.to_nat(r), 1n+R1, eR))
      +ht = Equal.trans(Bool, Nat.is_lt(U32.to_nat((512 - r : U32)), U32.to_nat(512)), Nat.is_lt(S, U32.to_nat(512)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(512)), U32.to_nat((512 - r : U32)), S, et), T2.sub.lt512(R1))
      +ep = Equal.trans(Nat, U32.to_nat(Ustar.pad32(n)), U32.to_nat((512 - r : U32)), S, T2.mod512.small((512 - r : U32), ht), et)
      Equal.trans(Nat, U32.to_nat(Ustar.pad32(n)), S, U.pad512(U32.to_nat(n)), ep,
        Equal.trans(Nat, S, Nat.mod(S, 512n), U.pad512(U32.to_nat(n)), Equal.sym(Nat, Nat.mod(S, 512n), S, MODU(0n, S, T2.sub.lt512(R1))),
          Equal.cong(Nat, Nat, z => Nat.mod(Nat.sub(512n, z), 512n), 1n+R1, Nat.mod(U32.to_nat(n), 512n), Equal.sym(Nat, Nat.mod(U32.to_nat(n), 512n), 1n+R1, hM))))

# the tool's padding is SPEC's pad512
def PADN(+n: U32) -> {U32.to_nat(Ustar.pad32(n)) == U.pad512(U32.to_nat(n)) : Nat}:
  +N = U32.to_nat(n)
  +Qn = U32.to_nat((n / 512 : U32))
  +Rr = U32.to_nat((n % 512 : U32))
  +hM = Equal.trans(Nat, Nat.mod(N, 512n), Nat.mod(Nat.add(Nat.mul(Qn, 512n), Rr), 512n), Rr, Equal.cong(Nat, Nat, z => Nat.mod(z, 512n), N, Nat.add(Nat.mul(Qn, 512n), Rr), Equal.sym(Nat, Nat.add(Nat.mul(Qn, 512n), Rr), N, Nt.d512.eq(n))), MODU(Qn, Rr, Nt.d512.lt(n)))
  PADc(Rr, n, {==}, hM)

# a U64 size's padding: 2^32 is a whole number of 512s, so the low word's
# padding is pad512 of the whole size
# ------------------------------------

# X·512 more: X more in the quotient
def CYCk(X: Nat, +Y: Nat, +D: Nat) -> {Nat.divmod.go(Nat.add(U64.up(9n, X), Y), 511n, D, 0n) == Nat.divmod.go(Y, 511n, Nat.add(X, D), 0n) : Nat & Nat}:
  match X:
    case 0n:
      {==}
    case 1n+(+p):
      +U = U64.up(9n, p)
      Equal.trans(Nat & Nat, Nat.divmod.go(Nat.add(U64.up(9n, 1n+p), Y), 511n, D, 0n), Nat.divmod.go(Nat.add(Nat.add(512n, U), Y), 511n, D, 0n), Nat.divmod.go(Y, 511n, 1n+Nat.add(p, D), 0n),
        Equal.cong(Nat, Nat & Nat, z => Nat.divmod.go(Nat.add(z, Y), 511n, D, 0n), U64.up(9n, 1n+p), Nat.add(512n, U), Nx.up1(9n, p)),
        Equal.trans(Nat & Nat, Nat.divmod.go(Nat.add(Nat.add(512n, U), Y), 511n, D, 0n), Nat.divmod.go(Nat.add(512n, Nat.add(U, Y)), 511n, D, 0n), Nat.divmod.go(Y, 511n, 1n+Nat.add(p, D), 0n),
          Equal.cong(Nat, Nat & Nat, z => Nat.divmod.go(z, 511n, D, 0n), Nat.add(Nat.add(512n, U), Y), Nat.add(512n, Nat.add(U, Y)), Arr.C4.Nat.add_assoc(512n, U, Y)),
          Equal.trans(Nat & Nat, Nat.divmod.go(Nat.add(512n, Nat.add(U, Y)), 511n, D, 0n), Nat.divmod.go(Nat.add(U, Y), 511n, 1n+D, 0n), Nat.divmod.go(Y, 511n, 1n+Nat.add(p, D), 0n), CYC(Nat.add(U, Y), D),
            Equal.trans(Nat & Nat, Nat.divmod.go(Nat.add(U, Y), 511n, 1n+D, 0n), Nat.divmod.go(Y, 511n, Nat.add(p, 1n+D), 0n), Nat.divmod.go(Y, 511n, 1n+Nat.add(p, D), 0n), CYCk(p, Y, 1n+D),
              Equal.cong(Nat, Nat & Nat, z => Nat.divmod.go(Y, 511n, z, 0n), Nat.add(p, 1n+D), 1n+Nat.add(p, D), Arr.C4.Nat.add_succ(p, D))))))

# H·2^32 + L leaves what L leaves
def MOD32(+H: Nat, +L: Nat) -> {Nat.mod(Nat.add(U64.up(32n, H), L), 512n) == Nat.mod(L, 512n) : Nat}:
  +U = U64.up(23n, H)
  +q = Nat.div(L, 512n)
  +r = Nat.mod(L, 512n)
  +eL = DGT.DMg(512n, L, {==})
  +hr = DGT.DMr(512n, L, {==})
  +D = Nat.add(U, 0n)
  Equal.trans(Nat, Nat.mod.go(Nat.divmod.go(Nat.add(U64.up(32n, H), L), 511n, 0n, 0n)), Nat.mod.go(Nat.divmod.go(Nat.add(U64.up(9n, U), L), 511n, 0n, 0n)), r,
    Equal.cong(Nat, Nat, z => Nat.mod.go(Nat.divmod.go(Nat.add(z, L), 511n, 0n, 0n)), U64.up(32n, H), U64.up(9n, U), Equal.sym(Nat, U64.up(9n, U), U64.up(32n, H), Nx.upa(9n, 23n, H))),
    Equal.trans(Nat, Nat.mod.go(Nat.divmod.go(Nat.add(U64.up(9n, U), L), 511n, 0n, 0n)), Nat.mod.go(Nat.divmod.go(L, 511n, D, 0n)), r,
      Equal.cong(Nat & Nat, Nat, p => Nat.mod.go(p), Nat.divmod.go(Nat.add(U64.up(9n, U), L), 511n, 0n, 0n), Nat.divmod.go(L, 511n, D, 0n), CYCk(U, L, 0n)),
      Equal.trans(Nat, Nat.mod.go(Nat.divmod.go(L, 511n, D, 0n)), Nat.mod.go(Nat.divmod.go(Nat.add(Nat.mul(q, 512n), r), 511n, D, 0n)), r,
        Equal.cong(Nat, Nat, z => Nat.mod.go(Nat.divmod.go(z, 511n, D, 0n)), L, Nat.add(Nat.mul(q, 512n), r), Equal.sym(Nat, Nat.add(Nat.mul(q, 512n), r), L, eL)),
        Equal.cong(Nat & Nat, Nat, p => Nat.mod.go(p), Nat.divmod.go(Nat.add(Nat.mul(q, 512n), r), 511n, D, 0n), (Nat.add(q, D), r), MODQ(q, r, D, hr)))))

# the tool's padding of a U64 size is SPEC's pad512 of its value
def PAD64(+size: U64.U64) -> {U32.to_nat(Ustar.padding(size)) == U.pad512(U64.to_nat(size)) : Nat}:
  match size:
    case U64.U64{+hi, +lo}:
      +H = U32.to_nat(hi)
      +L = U32.to_nat(lo)
      Equal.trans(Nat, U32.to_nat(Ustar.pad32(lo)), U.pad512(L), U.pad512(Nat.add(U64.up(32n, H), L)), PADN(lo),
        Equal.cong(Nat, Nat, z => Nat.mod(Nat.sub(512n, z), 512n), Nat.mod(L, 512n), Nat.mod(Nat.add(U64.up(32n, H), L), 512n), Equal.sym(Nat, Nat.mod(Nat.add(U64.up(32n, H), L), 512n), Nat.mod(L, 512n), MOD32(H, L))))

# Bytes
# -----

def IB.app(xs: List<&2, U32>, +ys: List<&2, U32>, +hx: {U.is_bytes(xs) == True{} : Bool}, +hy: {U.is_bytes(ys) == True{} : Bool}) -> {U.is_bytes(BL.app(xs, ys)) == True{} : Bool}:
  match xs:
    case Nil{}:
      hy
    case Con{+h, +t}:
      Arr.BP.and.mk(U32.is_lt(h, 256), U.is_bytes(BL.app(t, ys)), Arr.BP.and.l(U32.is_lt(h, 256), U.is_bytes(t), hx), IB.app(t, ys, Arr.BP.and.r(U32.is_lt(h, 256), U.is_bytes(t), hx), hy))

def IB.ok(xs: List<&2, U32>, +h: {BL.bytes_ok(xs) == True{} : Bool}) -> {U.is_bytes(xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Arr.BP.and.mk(U32.is_lt(x, 256), U.is_bytes(t), Arr.BP.and.l(U32.is_lt(x, 256), BL.bytes_ok(t), h), IB.ok(t, Arr.BP.and.r(U32.is_lt(x, 256), BL.bytes_ok(t), h)))

def IB.sb(s: String, +h: {BL.chars_ok(s) == True{} : Bool}) -> {U.is_bytes(BL.str_bytes(s)) == True{} : Bool}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      Arr.BP.and.mk(U32.is_lt(c, 256), U.is_bytes(BL.str_bytes(t)), Arr.BP.and.l(U32.is_lt(c, 256), BL.chars_ok(t), h), IB.sb(t, Arr.BP.and.r(U32.is_lt(c, 256), BL.chars_ok(t), h)))

def IB.zeros(n: Nat) -> {U.is_bytes(BL.zeros(n)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      IB.zeros(p)
