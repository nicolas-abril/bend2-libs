# A worker count whose 4x wraps to 0 (threads = 2^30) gives batches of no
# payload: the first batch holds the first header only, and every batch
# after it fills 0 bytes of the first member's data and is not done, so
# create loops on empty batches until the run's fuel is spent. Prints, for
# world [a: [7]]:
#   batch_chunk_budget(2^30),
#   the archive's length at 200 and 2000 requests (threads 2^30),
#   the length of run_create at threads 1, and
#   the extracted files' count, then a's extracted bytes, from the
#   200-request archive (an [a: [0]], not [a: [7]]).
import Base
import ../core.bend as Tar

def world() -> List<&2, Tar.Wf>:
  [Tar.Wf{"a", [7]}]

def big() -> U32:
  1073741824

def partial(n: Nat, +threads: U32) -> List<&2, U32>:
  Tar.wc_go(n, Tar.wc_turn(Tar.create_start(["a"], False{}, False{}, "out", 6), [], world(), threads), world(), threads)

def count(fs: List<&2, Tar.Wf>, +k: U32) -> U32:
  match fs:
    case Nil{}:
      k
    case Con{f, t}:
      count(t, (k + 1 : U32))

def first(fs: List<&2, Tar.Wf>) -> List<&2, U32>:
  match fs:
    case Nil{}:
      []
    case Con{Tar.Wf{n, b}, t}:
      b

def files_info(+fs: List<&2, Tar.Wf>) -> List<&2, U32>:
  count(fs, 0) <> first(fs)

def main() -> List<&2, U32>:
  +a = partial(200n, big())
  Tar.batch_chunk_budget(big()) <> Tar.llen(a, 0) <> Tar.llen(partial(2000n, big()), 0) <> Tar.llen(Tar.run_create(world(), ["a"], False{}, 6, 1), 0) <> files_info(Tar.run_extract(a, False{}))
