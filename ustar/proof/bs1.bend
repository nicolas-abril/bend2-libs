# head_spec, part 1: numbers. Nat.divmod by any 1 + b of q·(1 + b) + r,
# r below 1 + b, is (q, r) (DIVU; cf2's MODQ for 512, general); a U32's
# quotient and remainder by 8 are its Nat's (U8D, U8M); Ustar.octal's
# digits are SPEC's odig of the value (ODIG).
import Base
import ../SPEC.bend as U
import ../ustar.bend as Ustar
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ./tar2.bend as T2
import ./cf2.bend as C2

# Nat.divmod
# ----------

# r below 1 + b: the loop ends with r
def DMS(+r: Nat, +b: Nat, +D: Nat, +hr: {Nat.is_lt(r, 1n+b) == True{} : Bool}) -> {Nat.divmod.go(r, b, D, 0n) == (D, r) : Nat & Nat}:
  +s = Nat.sub(b, r)
  +e = Arr.V.Sub.back(b, r, Nt.le.flip(r, b, hr))
  +e0 = Arr.C4.Nat.add_zero(r)
  +r0 = Nat.add(r, 0n)
  Equal.trans(Nat & Nat, Nat.divmod.go(r, b, D, 0n), Nat.divmod.go(r0, b, D, 0n), (D, r),
    Equal.cong(Nat, Nat & Nat, z => Nat.divmod.go(z, b, D, 0n), r, r0, Equal.sym(Nat, r0, r, e0)),
    Equal.trans(Nat & Nat, Nat.divmod.go(r0, b, D, 0n), Nat.divmod.go(r0, Nat.add(r, s), D, 0n), (D, r),
      Equal.cong(Nat, Nat & Nat, z => Nat.divmod.go(r0, z, D, 0n), b, Nat.add(r, s), Equal.sym(Nat, Nat.add(r, s), b, e)),
      Equal.trans(Nat & Nat, Nat.divmod.go(r0, Nat.add(r, s), D, 0n), (D, r0), (D, r), C2.DMk(r, 0n, s, D, 0n),
        Equal.cong(Nat, Nat & Nat, z => (D, z), r0, r, e0))))

# a whole 1 + b more: one more in the quotient
def CYC(+b: Nat, +Y: Nat, +D: Nat) -> {Nat.divmod.go(Nat.add(1n+b, Y), b, D, 0n) == Nat.divmod.go(Y, b, 1n+D, 0n) : Nat & Nat}:
  +ea = Arr.C4.Nat.add_succ(b, Y)
  +eb = Arr.C4.Nat.add_zero(b)
  Equal.trans(Nat & Nat, Nat.divmod.go(1n+Nat.add(b, Y), b, D, 0n), Nat.divmod.go(Nat.add(b, 1n+Y), Nat.add(b, 0n), D, 0n), Nat.divmod.go(Y, b, 1n+D, 0n),
    Equal.trans(Nat & Nat, Nat.divmod.go(1n+Nat.add(b, Y), b, D, 0n), Nat.divmod.go(Nat.add(b, 1n+Y), b, D, 0n), Nat.divmod.go(Nat.add(b, 1n+Y), Nat.add(b, 0n), D, 0n),
      Equal.cong(Nat, Nat & Nat, z => Nat.divmod.go(z, b, D, 0n), 1n+Nat.add(b, Y), Nat.add(b, 1n+Y), Equal.sym(Nat, Nat.add(b, 1n+Y), 1n+Nat.add(b, Y), ea)),
      Equal.cong(Nat, Nat & Nat, z => Nat.divmod.go(Nat.add(b, 1n+Y), z, D, 0n), b, Nat.add(b, 0n), Equal.sym(Nat, Nat.add(b, 0n), b, eb))),
    Equal.trans(Nat & Nat, Nat.divmod.go(Nat.add(b, 1n+Y), Nat.add(b, 0n), D, 0n), Nat.divmod.go(Y, Nat.add(b, 0n), 1n+D, 0n), Nat.divmod.go(Y, b, 1n+D, 0n), C2.DMk(b, 1n+Y, 0n, D, 0n),
      Equal.cong(Nat, Nat & Nat, z => Nat.divmod.go(Y, z, 1n+D, 0n), Nat.add(b, 0n), b, eb)))

def MODQ(q: Nat, +b: Nat, +r: Nat, +D: Nat, +hr: {Nat.is_lt(r, 1n+b) == True{} : Bool}) -> {Nat.divmod.go(Nat.add(Nat.mul(q, 1n+b), r), b, D, 0n) == (Nat.add(q, D), r) : Nat & Nat}:
  match q:
    case 0n:
      DMS(r, b, D, hr)
    case 1n+(+p):
      +M = Nat.mul(p, 1n+b)
      Equal.trans(Nat & Nat, Nat.divmod.go(Nat.add(Nat.add(1n+b, M), r), b, D, 0n), Nat.divmod.go(Nat.add(1n+b, Nat.add(M, r)), b, D, 0n), (1n+Nat.add(p, D), r),
        Equal.cong(Nat, Nat & Nat, z => Nat.divmod.go(z, b, D, 0n), Nat.add(Nat.add(1n+b, M), r), Nat.add(1n+b, Nat.add(M, r)), Arr.C4.Nat.add_assoc(1n+b, M, r)),
        Equal.trans(Nat & Nat, Nat.divmod.go(Nat.add(1n+b, Nat.add(M, r)), b, D, 0n), Nat.divmod.go(Nat.add(M, r), b, 1n+D, 0n), (1n+Nat.add(p, D), r), CYC(b, Nat.add(M, r), D),
          Equal.trans(Nat & Nat, Nat.divmod.go(Nat.add(M, r), b, 1n+D, 0n), (Nat.add(p, 1n+D), r), (1n+Nat.add(p, D), r), MODQ(p, b, r, 1n+D, hr),
            Equal.cong(Nat, Nat & Nat, z => (z, r), Nat.add(p, 1n+D), 1n+Nat.add(p, D), Arr.C4.Nat.add_succ(p, D)))))

# q·(1 + b) + r, r below 1 + b, divides into (q, r)
def DIVU(+q: Nat, +b: Nat, +r: Nat, +hr: {Nat.is_lt(r, 1n+b) == True{} : Bool}) -> {Nat.divmod(Nat.add(Nat.mul(q, 1n+b), r), 1n+b) == (q, r) : Nat & Nat}:
  Equal.trans(Nat & Nat, Nat.divmod.go(Nat.add(Nat.mul(q, 1n+b), r), b, 0n, 0n), (Nat.add(q, 0n), r), (q, r), MODQ(q, b, r, 0n, hr),
    Equal.cong(Nat, Nat & Nat, z => (z, r), Nat.add(q, 0n), q, Arr.C4.Nat.add_zero(q)))

# A U32 by 8
# ----------

def U8(+v: U32) -> {Nat.divmod(U32.to_nat(v), 8n) == (U32.to_nat((v / 8 : U32)), U32.to_nat((v % 8 : U32))) : Nat & Nat}:
  +Q = U32.to_nat((v / 8 : U32))
  +R = U32.to_nat((v % 8 : U32))
  Equal.trans(Nat & Nat, Nat.divmod(U32.to_nat(v), 8n), Nat.divmod(Nat.add(Nat.mul(Q, 8n), R), 8n), (Q, R),
    Equal.cong(Nat, Nat & Nat, z => Nat.divmod(z, 8n), U32.to_nat(v), Nat.add(Nat.mul(Q, 8n), R), Equal.sym(Nat, Nat.add(Nat.mul(Q, 8n), R), U32.to_nat(v), T2.d8.eq(v))),
    DIVU(Q, 7n, R, T2.d8.lt(v)))

def U8D(+v: U32) -> {Nat.div(U32.to_nat(v), 8n) == U32.to_nat((v / 8 : U32)) : Nat}:
  Equal.cong(Nat & Nat, Nat, p => Nat.div.go(p), Nat.divmod(U32.to_nat(v), 8n), (U32.to_nat((v / 8 : U32)), U32.to_nat((v % 8 : U32))), U8(v))

def U8M(+v: U32) -> {Nat.mod(U32.to_nat(v), 8n) == U32.to_nat((v % 8 : U32)) : Nat}:
  Equal.cong(Nat & Nat, Nat, p => Nat.mod.go(p), Nat.divmod(U32.to_nat(v), 8n), (U32.to_nat((v / 8 : U32)), U32.to_nat((v % 8 : U32))), U8(v))

# the digit: 48 + v % 8 is SPEC's of the Nat
def U8G(+v: U32) -> {(48 + U32.from_nat(Nat.mod(U32.to_nat(v), 8n)) : U32) == (48 + v % 8 : U32) : U32}:
  Equal.cong(U32, U32, z => (48 + z : U32), U32.from_nat(Nat.mod(U32.to_nat(v), 8n)), (v % 8 : U32),
    Equal.trans(U32, U32.from_nat(Nat.mod(U32.to_nat(v), 8n)), U32.from_nat(U32.to_nat((v % 8 : U32))), (v % 8 : U32),
      Equal.cong(Nat, U32, z => U32.from_nat(z), Nat.mod(U32.to_nat(v), 8n), U32.to_nat((v % 8 : U32)), U8M(v)),
      Nt.fn.tn((v % 8 : U32))))

# Octal digits
# ------------

# Ustar.octal's n digits of v are SPEC's odig of v's Nat
def ODIG(n: Nat, +v: U32, +tail: String) -> {BL.str_bytes(Ustar.octal(n, v, tail)) == U.odig(n, U32.to_nat(v), BL.str_bytes(tail)) : List<&2, U32>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +c = (48 + v % 8 : U32)
      +ih = ODIG(p, (v / 8 : U32), SCon{Chr{c}, tail})
      +eq = Equal.sym(Nat, Nat.div(U32.to_nat(v), 8n), U32.to_nat((v / 8 : U32)), U8D(v))
      +eg = U8G(v)
      %Equal.sym(U32, (48 + U32.from_nat(Nat.mod(U32.to_nat(v), 8n)) : U32), c, eg) : {BL.str_bytes(Ustar.octal(p, (v / 8 : U32), SCon{Chr{c}, tail})) == U.odig(p, Nat.div(U32.to_nat(v), 8n), (_ <> BL.str_bytes(tail))) : List<&2, U32>}
      %eq : {BL.str_bytes(Ustar.octal(p, (v / 8 : U32), SCon{Chr{c}, tail})) == U.odig(p, _, (c <> BL.str_bytes(tail))) : List<&2, U32>}
      ih
