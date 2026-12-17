# wdrive.bend on many raw DEFLATE inputs (wdrive_cut.py writes them: valid
# streams cut short at every byte and bit, and the streams whole), for
# whether the drive says the stream ended. CASES is a file of records, each
# a 4-byte little-endian length and that many bytes. Prints a line per
# record: the done flags of three drives (whole in memory; 4 KiB input
# windows; a file read in 1 MiB windows) and the end byte of the first (after a first line "start").
# Usage: bend wdrive_cut.bend -- CASES
import Base
import ../../byte-words/io.bend as WIO
import ../../byte-words/lists.bend as BL
import ../../byte-words/words.bend as Words
import ../wdrive.bend as Wd
import ../../u64/u64.bend as U64

def b2u(b: Bool) -> U32:
  match b:
    case True{}:
      1
    case False{}:
      0

def listed(r: Array<U32> & U32) -> List<&2, U32>:
  (a, n) = r
  BL.unpack(a, n)

def dn(v: Wd.Dv) -> String:
  match v:
    case Wd.Dv{wins, done, at}:
      U32.show(b2u(done))

def dat(v: Wd.Dv) -> String:
  match v:
    case Wd.Dv{wins, done, at}:
      +a = at
      U32.show(U64.low(a))

def one(+z: List<&2, U32>) -> String:
  +fuel = Nat.add(Nat.mul(4n, U32.to_nat(BL.len(z))), 1048576n)
  +dw = Words.depth_for(((BL.len(z) >> 2n) + 5 : U32))
  dn(Wd.run(fuel, z, [], dw, 0)) ++ " " ++ dn(Wd.run(fuel, z, [], 10n, 4096)) ++ " " ++ dn(Wd.run(fuel, z, [], 18n, 1048576)) ++ " " ++ dat(Wd.run(fuel, z, [], dw, 0))

# the record's bytes split off: (k bytes taken, the rest)
type Tk is Type:
  Tk{got: List<&2, U32>, rest: List<&2, U32>}

def take(k: Nat, xs: List<&2, U32>, acc: List<&2, U32>) -> Tk:
  match k, xs:
    case 0n, r:
      Tk{List.reverse(&2, U32, acc), r}
    case 1n+p, Nil{}:
      Tk{List.reverse(&2, U32, acc), []}
    case 1n+p, Con{h, t}:
      take(p, t, h <> acc)

# a record's length (4 bytes, little-endian) and what follows, or the end
type L4 is Type:
  L4At{n: U32, rest: List<&2, U32>}
  L4End{}

def len4(xs: List<&2, U32>) -> L4:
  match xs:
    case Con{a, Con{b, Con{c, Con{d, t}}}}:
      L4At{(((a .|. (b << 8n)) .|. (c << 16n)) .|. (d << 24n) : U32), t}
    case _:
      L4End{}

# a record's verdict line and the records after it
type Rx is Type:
  Rx{s: String, l: L4}

def step(tk: Tk) -> Rx:
  match tk:
    case Tk{got, more}:
      +g = got
      Rx{one(g), len4(more)}

# prints the line, then the next record's (the first line is "start")
def recs(fuel: Nat, r: Rx) -> IO(Unit):
  match fuel, r:
    case 0n, x:
      IO.print("fuel")
    case 1n+p, Rx{s, L4End{}}:
      IO.bind(Unit, Unit, IO.print(s), u => IO.print("end"))
    case 1n+p, Rx{s, L4At{n, rest}}:
      +nn = n
      IO.bind(Unit, Unit, IO.print(s), u => recs(p, step(take(U32.to_nat(nn), rest, []))))

def main_args(args: List<String>) -> IO(Unit):
  match args:
    case Con{p, Con{+i, t}}:
      IO.bind(Array<U32> & U32, Unit, WIO.read(i), r => recs(100000000n, Rx{"start", len4(listed(r))}))
    case _:
      IO.print("usage: wdrive_cut CASES")

def main() -> IO(Unit):
  IO.bind(List<String>, Unit, IO.args(), args => main_args(args))
