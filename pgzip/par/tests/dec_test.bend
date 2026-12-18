# dec.bend against gzip -dc: IN read whole as a byte list, decoded by dec
# with a target of TOUT KiB a region and K regions a batch; its bytes go to
# OUT and its status is printed (done, or what stopped it).
# Usage: dec_test IN OUT TOUT K
import Base
import ../../../byte-words/io.bend as WIO
import ../../../byte-words/lists.bend as BL
import ../../../deflate/wdrive.bend as Wd
import ../../../gzip-frame/reader.bend as Rr
import ../dec.bend as Dc

def status(st: Rr.Rs) -> String:
  match st:
    case Rr.RDone{}:
      "done"
    case Rr.RGo{}:
      "out of fuel"
    case Rr.RBadCrc{}:
      "bad crc"
    case Rr.RBadSize{}:
      "bad size"
    case Rr.RBadData{}:
      "bad data"
    case _:
      "stopped"

def listed(r: Array<U32> & U32) -> List<&2, U32>:
  (a, n) = r
  BL.unpack(a, n)

# the depth of an array with room for n bytes
def dep(+n: U32, +d: Nat) -> Nat:
  match d:
    case 0n:
      0n
    case 1n+e:
      Bool.pick(Nat, U32.is_lt(U32.shln(4, e), n), 1n+e, dep(n, e))

def put(r: List<&2, U32> & Rr.Rs, +o: String) -> IO(Unit):
  (+xs, st) = r
  +n = BL.len(xs)
  IO.bind(Array<U32>, Unit, WIO.write(o, Wd.put_bytes(xs, Array.new(U32, dep(n, 28n), 0), 0), 0, n), a => IO.print(status(st) ++ " " ++ U32.show(n)))

def num(m: Maybe<&2, U32>) -> U32:
  match m:
    case None{}:
      0
    case Some{x}:
      x

def main_args(args: List<String>) -> IO(Unit):
  match args:
    case Con{p, Con{+i, Con{+o, Con{+t, Con{+k, rest}}}}}:
      IO.bind(Array<U32> & U32, Unit, WIO.read(i), r => put(Dc.dec(listed(r), (num(U32.read(t)) << 10n : U32), num(U32.read(k))), o))
    case _:
      IO.print("usage: dec_test IN OUT TOUT K")

def main() -> IO(Unit):
  IO.bind(List<String>, Unit, IO.args(), args => main_args(args))
