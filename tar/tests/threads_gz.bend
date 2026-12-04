# threads.bend's round trip at threads = 2^30, gzip'd (a worker count whose
# 4x wrapped made the batch budget 0 chunks and create looped on empty
# batches). Prints [1] when it passes.
import Base
import ../core.bend as Tar

def world() -> List<&2, Tar.Wf>:
  [Tar.Wf{"a", [7]}, Tar.Wf{"b.txt", [104, 105, 10]}]

def names() -> List<&2, String>:
  ["a", "b.txt"]

def big() -> U32:
  1073741824

def leq(xs: List<&2, U32>, ys: List<&2, U32>, ok: Bool) -> Bool:
  match xs, ys:
    case Nil{}, Nil{}:
      ok
    case Con{x, xt}, Con{y, yt}:
      leq(xt, yt, ok && U32.is_eq(x, y))
    case a, b:
      False{}

def same(xs: List<&2, Tar.Wf>, ys: List<&2, Tar.Wf>, ok: Bool) -> Bool:
  match xs, ys:
    case Nil{}, Nil{}:
      ok
    case Con{Tar.Wf{n, b}, xt}, Con{Tar.Wf{m, c}, yt}:
      same(xt, yt, ok && String.eq(n, m) && leq(b, c, True{}))
    case a, b:
      False{}

def b2u(b: Bool) -> U32:
  match b:
    case True{}:
      1
    case False{}:
      0

def rt(+gz: Bool) -> U32:
  b2u(same(Tar.run_extract(Tar.run_create(world(), names(), gz, 6, big()), gz), world(), True{}))

def main() -> List<&2, U32>:
  [rt(True{})]
