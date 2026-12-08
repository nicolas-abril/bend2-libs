# LAWS.bend's round trip on edge cases: empty and tiny inputs, lengths
# around a match, a block and a chunk, and four shapes of data (random,
# zeros, a small alphabet, runs), at every level; prints ok per size.
import Base
import ../roundtrip.bend as R
import ../../gzip-frame/roundtrip.bend as GR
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
# a layout: batch sizes, each batch generated from its own seed
def batches(l: List<&2, U32>, +kind: U32, +seed: U32) -> List<&1, List<&2, U32>>:
  match l:
    case Nil{}:
      []
    case Con{h, t}:
      +n = h
      Con{gen(U32.to_nat(n), kind, (n - 1 : U32), (seed + n : U32), []), batches(t, kind, (seed + 977 : U32))}

def one(+level: U32, +kind: U32, +ll: List<&2, U32>) -> Bool:
  +all = R.all_bytes(batches(ll, kind, (level * 13 + kind : U32)))
  eq(R.inflate_stream(R.stream_bytes(level, batches(ll, kind, (level * 13 + kind : U32))), BL.len(all)), all) && eq(GR.gunzip(GR.gz_stream(level, 12345, batches(ll, kind, (level * 13 + kind : U32)), BL.len(all))), all)

def levels(n: Nat, +level: U32, +kind: U32, +ll: List<&2, U32>) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+p:
      one(level, kind, ll) && levels(p, (level + 1 : U32), kind, ll)

def kinds(n: Nat, +kind: U32, +ll: List<&2, U32>) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+p:
      levels(10n, 0, kind, ll) && kinds(p, (kind + 1 : U32), ll)

def say(+name: String, ok: Bool) -> IO(Unit):
  match ok:
    case True{}:
      IO.print("ok " ++ name)
    case False{}:
      IO.print("BAD " ++ name)

def main() -> IO(Unit):
  do IO<Unit>:
    Unit <- say("one empty batch", kinds(4n, 0, [0]))
    Unit <- say("one batch 1000", kinds(4n, 0, [1000]))
    Unit <- say("two batches 300000+5", kinds(4n, 0, [300000, 5]))
    Unit <- say("three batches 40000+40000+40000", kinds(4n, 0, [40000, 40000, 40000]))
    Unit <- say("full batch then empty", kinds(4n, 0, [253952, 0]))
    say("small first batch 1000+70000", kinds(4n, 0, [1000, 70000]))
