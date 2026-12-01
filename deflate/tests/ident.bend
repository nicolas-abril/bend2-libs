# Identity of the compressed output (a hash per size, shape and level), to
# compare two versions of the codec; from roundtrip.bend's generator.
# was: LAWS.bend's round trip on edge cases: empty and tiny inputs, lengths
# around a match, a block and a chunk, and four shapes of data (random,
# zeros, a small alphabet, runs), at every level; prints ok per size.
import Base
import ../roundtrip.bend as R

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

def hash(xs: List<&2, U32>, +h: U32) -> U32:
  match xs:
    case Nil{}:
      h
    case Con{x, t}:
      hash(t, (h * 31 + x : U32))

def one(+level: U32, +kind: U32, +n: U32) -> U32:
  +xs = gen(U32.to_nat(n), kind, (n - 1 : U32), (n * 7 + kind : U32), [])
  hash(R.deflate_bytes(level, xs), 7)

def levels(n: Nat, +level: U32, +kind: U32, +size: U32) -> IO(Unit):
  match n:
    case 0n:
      IO.pure(Unit, Unit{})
    case 1n+p:
      do IO<Unit>:
        Unit <- IO.print(U32.show(size) ++ " " ++ U32.show(kind) ++ " " ++ U32.show(level) ++ " " ++ U32.show(one(level, kind, size)))
        levels(p, (level + 1 : U32), kind, size)

def kinds(n: Nat, +kind: U32, +size: U32) -> IO(Unit):
  match n:
    case 0n:
      IO.pure(Unit, Unit{})
    case 1n+p:
      do IO<Unit>:
        Unit <- levels(10n, 0, kind, size)
        kinds(p, (kind + 1 : U32), size)

def sizes(l: List<&2, U32>) -> IO(Unit):
  match l:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case Con{h, t}:
      +s = h
      do IO<Unit>:
        Unit <- kinds(4n, 0, s)
        sizes(t)

def main() -> IO(Unit):
  sizes([0, 1, 5, 259, 4096, 70000, 300000])
