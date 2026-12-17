# The first view's key from the hit (PAR-PLAN.md 10, the rest's item 2:
# the first region's glue). ch_at's hit is is_eq(q, key) with q = 8 (bp +
# inb) - cnt (mod 2^32), the chain's position; with no wrap (hX) and
# ck_q + cnt = 8 bp (hQC) the key is 8 inb + ck_q (KEYQ: lrun4's FIRST's
# hkey), and when the key is 8 inb + k, the region found at bit k of the
# chain's own view, k is the reader's own ck_q (KEYH: lkey's KN at sw = 0).
import Base
import ../../../deflate/proof/reader.bend as Rd
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/nat.bend as Nt
import ../../chk.bend as CK
import ./lkey.bend as Lky
import ./lrun4.bend as Lrn4

def SUB0(+r: Nat) -> {Nat.sub(r, 0n) == r : Nat}:
  match r:
    case 0n:
      {==}
    case 1n+(+p):
      {==}

# Exported: at a hit, the key's bits are the reader's ck_q
def KEY0(+inb: U32, +k: U32, +bp: U32, +cnt: U32, +e32: Nat, +h32e: {e32 == 32n : Nat},
    +hk: {U32.is_eq(((inb << 3n) + k : U32), (((bp + inb) << 3n) - cnt : U32)) == True{} : Bool},
    +hX: {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(bp), U32.to_nat(inb))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hQC: {Nat.add(U32.to_nat(CK.ck_q(bp, cnt)), U32.to_nat(cnt)) == Rd.e8(U32.to_nat(bp)) : Nat})
    -> {k == CK.ck_q(bp, cnt) : U32}:
  +Bn = U32.to_nat(bp)
  +In = U32.to_nat(inb)
  +b = U32.to_nat(CK.ck_b(bp, cnt))
  +j = U32.to_nat(CK.ck_j(bp, cnt))
  +hI2 = Equal.sym(Nat, Nat.add(In, 0n), In, Arr.C4.Nat.add_zero(In))
  +eA = Equal.trans(Nat, Rd.e8(Nat.add(Bn, In)), Nat.add(Rd.e8(Bn), Rd.e8(In)), Nat.add(Rd.e8(In), Rd.e8(Bn)), Lky.E8A(Bn, In), Nt.add.comm(Rd.e8(Bn), Rd.e8(In)))
  +hX2 = Equal.trans(Bool, Nat.is_lt(Nat.add(Rd.e8(In), Rd.e8(Bn)), Arr.C4.Nat.up(e32, 1n)), Nat.is_lt(Rd.e8(Nat.add(Bn, In)), Arr.C4.Nat.up(e32, 1n)), True{},
    Equal.cong(Nat, Bool, v => Nat.is_lt(v, Arr.C4.Nat.up(e32, 1n)), Nat.add(Rd.e8(In), Rd.e8(Bn)), Rd.e8(Nat.add(Bn, In)), Equal.sym(Nat, Rd.e8(Nat.add(Bn, In)), Nat.add(Rd.e8(In), Rd.e8(Bn)), eA)), hX)
  +hI8 = Arr.V.Lt.mono(Rd.e8(In), Rd.e8(Bn), Arr.C4.Nat.up(e32, 1n), hX2)
  +e = Lky.KN(inb, inb, 0, k, bp, cnt, e32, h32e, hk, hI2, hX, hI8, hQC, Nt.lt0(b))
  +e2 = Equal.trans(Nat, U32.to_nat(k), Nat.add(j, Rd.e8(Nat.sub(b, 0n))), Nat.add(j, Rd.e8(b)), Equal.sym(Nat, Nat.add(j, Rd.e8(Nat.sub(b, 0n))), U32.to_nat(k), e),
    Equal.cong(Nat, Nat, v => Nat.add(j, Rd.e8(v)), Nat.sub(b, 0n), b, SUB0(b)))
  Nt.uinj(k, CK.ck_q(bp, cnt), Equal.trans(Nat, U32.to_nat(k), Nat.add(j, Rd.e8(b)), U32.to_nat(CK.ck_q(bp, cnt)), e2, Equal.sym(Nat, U32.to_nat(CK.ck_q(bp, cnt)), Nat.add(j, Rd.e8(b)), Lky.DEC8(CK.ck_q(bp, cnt)))))

def EQS(+a: U32, +b: U32, +h: {U32.is_eq(a, b) == True{} : Bool}) -> {U32.is_eq(b, a) == True{} : Bool}:
  %Nt.ueq(a, b, h) : {U32.is_eq(_, a) == True{} : Bool}
  Nt.ueqr(a)

# Exported: the same from ch_at's hit, is_eq(position, key) with the key
# 8 inb + k of the view's region
def KEYH(+inb: U32, +k: U32, +bp: U32, +cnt: U32, +e32: Nat, +h32e: {e32 == 32n : Nat},
    +hit: {U32.is_eq((((bp + inb) << 3n) - cnt : U32), ((inb << 3n) + k : U32)) == True{} : Bool},
    +hX: {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(bp), U32.to_nat(inb))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hQC: {Nat.add(U32.to_nat(CK.ck_q(bp, cnt)), U32.to_nat(cnt)) == Rd.e8(U32.to_nat(bp)) : Nat})
    -> {k == CK.ck_q(bp, cnt) : U32}:
  KEY0(inb, k, bp, cnt, e32, h32e, EQS((((bp + inb) << 3n) - cnt : U32), ((inb << 3n) + k : U32), hit), hX, hQC)

# Exported: lrun4's hkey from ch_at's hit
def KEYQ(+inb: U32, +key: U32, +bp: U32, +bc: U32, +e32: Nat, +h32e: {e32 == 32n : Nat},
    +hit: {U32.is_eq((((bp + inb) << 3n) - bc : U32), key) == True{} : Bool},
    +hX: {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(bp), U32.to_nat(inb))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hQC: {Nat.add(U32.to_nat(CK.ck_q(bp, bc)), U32.to_nat(bc)) == Rd.e8(U32.to_nat(bp)) : Nat})
    -> {key == (U32.shln(inb, 3n) + CK.ck_q(bp, bc) : U32) : U32}:
  Equal.trans(U32, key, (((bp + inb) << 3n) - bc : U32), (U32.shln(inb, 3n) + CK.ck_q(bp, bc) : U32),
    Equal.sym(U32, (((bp + inb) << 3n) - bc : U32), key, Nt.ueq((((bp + inb) << 3n) - bc : U32), key, hit)),
    Equal.sym(U32, (U32.shln(inb, 3n) + CK.ck_q(bp, bc) : U32), (((bp + inb) << 3n) - bc : U32), Lrn4.KQS(inb, bp, bc, e32, h32e, hX, hQC)))
