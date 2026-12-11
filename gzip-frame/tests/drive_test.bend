# drive.bend against gzip -dc: IN's drive (as a file read window by window,
# and whole in memory; dropping all it may, and 40000 bytes at a time)
# against REF, the bytes gzip -dc gives. Prints, for each drive, ok (out's
# bytes, every member checked), bad (damage) and the window count.
# Usage: bend drive_test.bend -- IN REF
import Base
import ../../byte-words/io.bend as WIO
import ../../byte-words/lists.bend as BL
import ../../byte-words/words.bend as Words
import ../drive.bend as Dr
import ../reader.bend as Rr

def b2u(b: Bool) -> U32:
  match b:
    case True{}:
      1
    case False{}:
      0

def listed(r: Array<U32> & U32) -> List<&2, U32>:
  (a, n) = r
  BL.unpack(a, n)

def wlen(ws: List<&2, Dr.Wv>, +n: U32) -> U32:
  match ws:
    case Nil{}:
      n
    case Con{w, t}:
      wlen(t, (n + 1 : U32))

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
      "other"

def show(+name: String, +out: List<&2, U32>, v: Dr.Dv) -> String:
  match v:
    case Dr.Dv{wins, end}:
      +ws = wins
      name ++ ": " ++ status(end) ++ ", windows " ++ U32.show(wlen(ws, 0)) ++ ", all out's bytes " ++ U32.show(b2u(Dr.wins_ok(ws, out)))

def reps(n: Nat, +x: U32) -> List<&2, U32>:
  match n:
    case 0n:
      []
    case 1n+p:
      x <> reps(p, x)

def go(+z: List<&2, U32>, +out: List<&2, U32>) -> IO(Unit):
  +fuel = Nat.add(Nat.mul(4n, U32.to_nat(BL.len(z))), 1048576n)
  do IO<Unit>:
    Unit <- IO.print("inputs_ok: " ++ U32.show(b2u(Dr.inputs_ok(z, 18n, 1048576, 18n))) ++ " " ++ U32.show(b2u(Dr.inputs_ok(z, 10n, 4096, 10n))) ++ " " ++ U32.show(b2u(Dr.inputs_ok(z, Words.depth_for(((BL.len(z) >> 2n) + 4 : U32)), 0, 0n))))
    Unit <- IO.print(show("file, drop all", out, Dr.run(fuel, z, [], 18n, 1048576, 18n)))
    Unit <- IO.print(show("file, drop 40000", out, Dr.run(fuel, z, reps(100000n, 40000), 18n, 1048576, 18n)))
    Unit <- IO.print(show("file, 4 KiB input windows", out, Dr.run(fuel, z, [], 10n, 4096, 10n)))
    IO.print(show("whole", out, Dr.run(fuel, z, [], Words.depth_for(((BL.len(z) >> 2n) + 4 : U32)), 0, 0n)))

def main_args(args: List<String>) -> IO(Unit):
  match args:
    case Con{p, Con{+i, Con{+o, t}}}:
      IO.bind(Array<U32> & U32, Unit, WIO.read(i), r => IO.bind(Array<U32> & U32, Unit, WIO.read(o), s => go(listed(r), listed(s))))
    case _:
      IO.print("usage: drive_test IN REF")

def main() -> IO(Unit):
  IO.bind(List<String>, Unit, IO.args(), args => main_args(args))
