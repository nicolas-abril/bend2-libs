# The shared specification the layers are proven against (PROOF-PLAN.md):
# bit lists, the bits of bytes, and canonical Huffman codes (RFC 1951
# 3.2.2). Everything here is Data, so lemmas state equations on it.
import Base

# Bit lists
# ---------

def app(+xs: List<&2, Bool>, +ys: List<&2, Bool>) -> List<&2, Bool>:
  match xs:
    case Nil{}:
      ys
    case Con{+h, +t}:
      Con{h, app(t, ys)}

# the low k bits of v, least significant first (how DEFLATE packs every
# field but Huffman codes)
def bitsn(+k: Nat, +v: U32) -> List<&2, Bool>:
  match k:
    case 0n:
      []
    case 1n+(+p):
      Con{U32.is_eq(U32.and(v, 1), 1), bitsn(p, U32.shrn(v, 1n))}

# the value of a bit list read least significant first
def val(+bs: List<&2, Bool>) -> Nat:
  match bs:
    case Nil{}:
      0n
    case Con{+b, +t}:
      match b:
        case False{}:
          Nat.double(val(t))
        case True{}:
          1n+Nat.double(val(t))

# the bits of bytes, each byte's eight bits least significant first
def bbits(+bs: List<&2, U32>) -> List<&2, Bool>:
  match bs:
    case Nil{}:
      []
    case Con{+b, +t}:
      app(bitsn(8n, b), bbits(t))

def zeros(+k: Nat) -> List<&2, Bool>:
  match k:
    case 0n:
      []
    case 1n+(+p):
      Con{False{}, zeros(p)}

def blen(+bs: List<&2, Bool>) -> Nat:
  match bs:
    case Nil{}:
      0n
    case Con{+b, +t}:
      1n+blen(t)

# Canonical Huffman codes
# -----------------------
# lens[s] is the code length of symbol s (0: no code), as Nats. A code is
# a list of bits, most significant first, as the stream carries it.

def nth(+xs: List<&2, Nat>, +k: Nat) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{+h, +t}:
      match k:
        case 0n:
          h
        case 1n+(+j):
          nth(t, j)

def lenl(+xs: List<&2, Nat>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{+h, +t}:
      1n+lenl(t)

# how many of the first k symbols have length l
def hcnt(+xs: List<&2, Nat>, +k: Nat, +l: Nat) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{+h, +t}:
      match k:
        case 0n:
          0n
        case 1n+(+j):
          Nat.add(Bool.pick(Nat, Nat.is_eq(h, l), 1n, 0n), hcnt(t, j, l))

# how many symbols have length l (length 0 counts none)
def hcount(+xs: List<&2, Nat>, +l: Nat) -> Nat:
  match l:
    case 0n:
      0n
    case 1n+(+m):
      hcnt(xs, lenl(xs), 1n+m)

# the first code of length l: next_code[l] of RFC 1951
def hfirst(+xs: List<&2, Nat>, +l: Nat) -> Nat:
  match l:
    case 0n:
      0n
    case 1n+(+m):
      Nat.double(Nat.add(hfirst(xs, m), hcount(xs, m)))

# symbol s's code as a number (its length is nth(lens, s))
def hcode(+xs: List<&2, Nat>, +s: Nat) -> Nat:
  Nat.add(hfirst(xs, nth(xs, s)), hcnt(xs, s, nth(xs, s)))

# 2^k
def p2(+k: Nat) -> Nat:
  match k:
    case 0n:
      1n
    case 1n+(+p):
      Nat.double(p2(p))

# the k bits of c (below 2^k), most significant first
def msb(+k: Nat, +c: Nat) -> List<&2, Bool>:
  match k:
    case 0n:
      []
    case 1n+(+p):
      Bool.pick(List<&2, Bool>, Nat.is_lt(c, p2(p)), Con{False{}, msb(p, c)}, Con{True{}, msb(p, Nat.sub(c, p2(p)))})

def hbits(+xs: List<&2, Nat>, +s: Nat) -> List<&2, Bool>:
  msb(nth(xs, s), hcode(xs, s))

# the Kraft sum in units of 2^-15: sum of 2^(15 - l) over live lengths
def kraft_go(+xs: List<&2, Nat>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{+h, +t}:
      match h:
        case 0n:
          kraft_go(t)
        case 1n+(+m):
          Nat.add(p2(Nat.sub(15n, 1n+m)), kraft_go(t))

def all_le15(+xs: List<&2, Nat>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+h, +t}:
      Bool.and(Nat.is_le(h, 15n), all_le15(t))

# a prefix code DEFLATE can carry: lengths at most 15, Kraft sum at most
# P, where P is 2^15 (p2(15n)). P is a parameter because a closed 2^15 in a
# definition the checker unfolds gets built as a unary number and
# overflows its stack: proofs take P with {S.p2(15n) == P} and stay
# generic in it; only the top level passes S.p2(15n).
def hvalid(+xs: List<&2, Nat>, +P: Nat) -> Bool:
  Bool.and(all_le15(xs), Nat.is_le(kraft_go(xs), P))

# RFC 1951's example: lengths (3, 3, 3, 3, 3, 2, 4, 4) give A = 010,
# F = 00, G = 1110, H = 1111
def rfc.A() -> {hbits([3n, 3n, 3n, 3n, 3n, 2n, 4n, 4n], 0n) == [False{}, True{}, False{}] : List<&2, Bool>}:
  {==}

def rfc.F() -> {hbits([3n, 3n, 3n, 3n, 3n, 2n, 4n, 4n], 5n) == [False{}, False{}] : List<&2, Bool>}:
  {==}

def rfc.G() -> {hbits([3n, 3n, 3n, 3n, 3n, 2n, 4n, 4n], 6n) == [True{}, True{}, True{}, False{}] : List<&2, Bool>}:
  {==}

def rfc.H() -> {hbits([3n, 3n, 3n, 3n, 3n, 2n, 4n, 4n], 7n) == [True{}, True{}, True{}, True{}] : List<&2, Bool>}:
  {==}

def rfc.valid() -> {hvalid([3n, 3n, 3n, 3n, 3n, 2n, 4n, 4n], p2(15n)) == True{} : Bool}:
  {==}
