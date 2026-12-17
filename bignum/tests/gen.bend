# The test numbers: a xorshift generator that tests/ref.py runs too.
import Base
import ../nat.bend as N

def next(+x: U32) -> U32:
  +a = (x .^. (x << 13n) : U32)
  +b = (a .^. (a >> 17n) : U32)
  (b .^. (b << 5n) : U32)

# a limb from a draw: 0 and 2^32 - 1 often, for the carries
def limb.pick(+v: U32, +t: U32) -> U32:
  (((v .&. (0 - Bool.to_u32((1 < t : U32)))) : U32) .|. (0 - Bool.to_u32(U32.is_eq(t, 1))) : U32)

def limb(+v: U32) -> U32:
  limb.pick(v, (v .&. 7 : U32))

type Gen is Type:
  Gen{s: U32, x: N.Big}

type GenL is Type:
  GenL{s: U32, l: List<&2, U32>}

def limbs(n: Nat, +s: U32, acc: List<&2, U32>) -> GenL:
  match n:
    case 0n:
      GenL{s, acc}
    case 1n+p:
      limbs(p, next(s), limb(next(s)) <> acc)

def big.fin(r: GenL) -> Gen:
  GenL{+s, +l} = r
  Gen{s, N.from_list(l)}

# a number of up to m limbs
def big(+s: U32, +m: U32) -> Gen:
  +t = next(s)
  big.fin(limbs(U32.to_nat((t % (m + 1) : U32)), t, []))

def gen.x(r: Gen) -> N.Big:
  Gen{s, x} = r
  x

def gen.s(r: Gen) -> U32:
  Gen{+s, x} = r
  s

# the number drawn from s, and the state after it
def num(+s: U32, +m: U32) -> N.Big:
  gen.x(big(s, m))

def after(+s: U32, +m: U32) -> U32:
  gen.s(big(s, m))
