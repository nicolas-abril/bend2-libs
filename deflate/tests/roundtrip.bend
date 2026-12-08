# LAWS.bend's round trip on edge cases: empty and tiny inputs, lengths
# around a match, a block and a chunk, and four shapes of data (random,
# zeros, a small alphabet, runs), at every level; prints ok per size.
import Base
import ../roundtrip.bend as R
import ../../byte-words/lists.bend as BL

def lcg(+s: U32) -> U32:
  (s * 1103515245 + 12345 : U32)

def pick(c: Bool, +a: U32, +b: U32) -> U32:
  match c:
    case True{}:
      a
    case False{}:
      b

# the k-th byte of a shape, from the generator's state s
def shape(+kind: U32, +k: U32, +s: U32) -> U32:
  pick(U32.is_eq(kind, 0), ((s >> 16n) .&. 255 : U32), pick(U32.is_eq(kind, 1), 0, pick(U32.is_eq(kind, 2), (97 + ((s >> 20n) % 5) : U32), ((k / 37) % 7 : U32))))

# n bytes of a shape, built from the last (k counts down)
def gen(n: Nat, +kind: U32, +k: U32, +s: U32, acc: List<&2, U32>) -> List<&2, U32>:
  match n:
    case 0n:
      acc
    case 1n+p:
      gen(p, kind, (k - 1 : U32), lcg(s), shape(kind, k, s) <> acc)

def eq_go(xs: List<&2, U32>, ys: List<&2, U32>, ok: Bool) -> Bool:
  match xs, ys, ok:
    case k1, k2, False{}:
      False{}
    case Nil{}, Nil{}, True{}:
      True{}
    case Con{x, xt}, Con{y, yt}, True{}:
      eq_go(xt, yt, U32.is_eq(x, y))
    case Nil{}, Con{y, yt}, True{}:
      False{}
    case Con{x, xt}, Nil{}, True{}:
      False{}

def eq(xs: List<&2, U32>, ys: List<&2, U32>) -> Bool:
  eq_go(xs, ys, True{})

# the bytes are bytes already, so BL.bytes would give them back unchanged
def one(+level: U32, +kind: U32, +n: U32) -> Bool:
  +xs = gen(U32.to_nat(n), kind, (n - 1 : U32), (n * 7 + kind : U32), [])
  eq(R.inflate_bytes(R.deflate_bytes(level, xs), BL.len(xs)), xs)

def levels(n: Nat, +level: U32, +kind: U32, +size: U32) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+p:
      one(level, kind, size) && levels(p, (level + 1 : U32), kind, size)

def kinds(n: Nat, +kind: U32, +size: U32) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+p:
      levels(10n, 0, kind, size) && kinds(p, (kind + 1 : U32), size)

def say(+size: U32, ok: Bool) -> IO(Unit):
  match ok:
    case True{}:
      IO.print("ok " ++ U32.show(size))
    case False{}:
      IO.print("BAD " ++ U32.show(size))

def sizes(l: List<&2, U32>) -> IO(Unit):
  match l:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case Con{h, t}:
      +s = h
      do IO<Unit>:
        Unit <- say(s, kinds(4n, 0, s))
        sizes(t)

def main() -> IO(Unit):
  sizes([0, 1, 2, 3, 4, 5, 8, 258, 259, 4096, 10000, 65535, 65536, 100003, 253952, 253953, 600000])
