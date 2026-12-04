# run_create and run_extract against the real tar. Reads a.txt, b.bin and
# c.txt from the current directory as a pure world, runs the core's step
# machine on it (one worker: 1015808-byte batches, so a world over 1 MB
# spans two gzip batches), writes pure.tgz and pure.tar for compare.sh to
# cmp against the binary's archives, and checks that run_extract gives
# the world back from both.
import Base
import ../../byte-words/words.bend as Words
import ../../byte-words/io.bend as WIO
import ../core.bend as Tar

def rb_list(r: Tar.Rb) -> List<&2, U32>:
  match r:
    case Tar.Rb{a, o}:
      List.reverse(&2, U32, o)

# a packed array's n bytes as a list
def to_list(r: Array<U32> & U32) -> List<&2, U32>:
  (a, n) = r
  +nn = n
  rb_list(Tar.rb_go(U32.to_nat(nn), Tar.Rb{a, []}, 0))

def load(names: List<&2, String>) -> IO(List<&2, Tar.Wf>):
  match names:
    case Nil{}:
      IO.pure(List<&2, Tar.Wf>, [])
    case Con{h, t}:
      +name = h
      do IO<List<&2, Tar.Wf>>:
        r : Array<U32> & U32 <- WIO.read(name)
        rest : List<&2, Tar.Wf> <- load(t)
        return Tar.Wf{name, to_list(r)} <> rest

def save(+path: String, +bytes: List<&2, U32>) -> IO(Unit):
  +n = Tar.llen(bytes, 0)
  do IO<Unit>:
    a : Array<U32> <- WIO.write(path, Tar.wb_go(bytes, Array.new(U32, Words.depth_for(((n >> 2n) + 4 : U32)), 0), 0), 0, n)
    WIO.drop(a)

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

def report(+world: List<&2, Tar.Wf>, +tgz: List<&2, U32>, +tar: List<&2, U32>) -> IO(Unit):
  do IO<Unit>:
    Unit <- save("pure.tgz", tgz)
    Unit <- save("pure.tar", tar)
    IO.print("run_create: tgz " ++ U32.show(Tar.llen(tgz, 0)) ++ " bytes, tar " ++ U32.show(Tar.llen(tar, 0)) ++ " bytes")
    IO.print("run_extract(tgz) == world: " ++ Bool.show(same(Tar.run_extract(tgz, True{}), world, True{})))
    IO.print("run_extract(tar) == world: " ++ Bool.show(same(Tar.run_extract(tar, False{}), world, True{})))

def check(+world: List<&2, Tar.Wf>) -> IO(Unit):
  +names : List<&2, String> = ["a.txt", "b.bin", "c.txt"]
  report(world, Tar.run_create(world, names, True{}, 6, 1), Tar.run_create(world, names, False{}, 6, 1))

def main() -> IO(Unit):
  do IO<Unit>:
    world : List<&2, Tar.Wf> <- load(["a.txt", "b.bin", "c.txt"])
    check(world)
