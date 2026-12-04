# Regression tests for two create bugs, as pure runs of the core:
#
# 1. A worker count whose 4x wraps (threads = 2^30) made the batch budget
#    0 chunks, and create looped on empty batches until its fuel was spent
#    (run_create([a: [7]], [a], ..) was the first header alone). The budget
#    now clamps the worker count before multiplying.
# 2. A header was written whole even when it passed the batch's limit: a
#    batch ended by its fill fuel mid-member shifts the next batch's
#    headers off the 512 grid, and a pad ending at limit - 1 was followed
#    by a header to limit + 511 (a 60-chunk batch went past 60 chunks). A
#    pad now goes on only when the header after it fits. Reaching that
#    through run_create takes over 11000 members (two batches ended by the
#    16384-step fuel); fill_go is run directly at the shifted position.
#
# Prints a list of 1s (one per check) when all pass:
#   the 2^30 budget is 60 chunks; threads 2^30 round-trips (plain; gzip'd
#   is threads_gz.bend: a 60-chunk batch is a 2^22-word array, slow in the
#   interpreter) and gives the same archive as threads 15; the pad to 1023
#   with limit 1024 ends the batch there, not done, with the next member
#   still to go.
import Base
import ../../byte-words/words.bend as Words
import ../../ustar/ustar.bend as Ustar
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

def as15(+gz: Bool) -> U32:
  b2u(leq(Tar.run_create(world(), names(), gz, 6, big()), Tar.run_create(world(), names(), gz, 6, 15), True{}))

# the fill's end: 1 if at 1023, not done, member b still to go
def fs_end(fs: Tar.Fs) -> U32:
  match fs:
    case Tar.FFull{Ustar.Bt{Ustar.GFiles{Con{m, t}}, Words.Sink{a, cap, pos}, False{}}}:
      b2u(U32.is_eq(pos, 1023))
    case _:
      0

def shifted() -> U32:
  fs_end(Tar.fill_go(10n, True{}, Ustar.GPad{[Ustar.Tm{"b", 0}], 1}, Words.Sink{Array.new(U32, 9n, 0), 512, 1022}, 1024))

def main() -> List<&2, U32>:
  [b2u(U32.is_eq(Tar.batch_chunk_budget(big()), 60)), rt(False{}), as15(False{}), shifted()]
