# wdrive.bend against gzip -dc: IN, a raw DEFLATE stream followed by any
# 8-byte tail (a gzip -n file with its 10 header bytes cut off: the tail
# is the trailer), driven as a file read window by window and whole in
# memory, dropping all it may and 40000 bytes at a time, against REF, the
# bytes it decodes to. Prints, for each drive, whether the stream ended,
# where (the input byte after it), the window count, and Wd.ok against
# REF with the end byte 8 before IN's end.
# Usage: bend wdrive_test.bend -- IN REF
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

def wlen(ws: List<&2, Wd.Wv>, +n: U32) -> U32:
  match ws:
    case Nil{}:
      n
    case Con{w, t}:
      wlen(t, (n + 1 : U32))

def show(+name: String, +out: List<&2, U32>, +e: Nat, v: Wd.Dv) -> String:
  match v:
    case Wd.Dv{wins, done, at}:
      +ws = wins
      +a = at
      +dn = done
      name ++ ": done " ++ U32.show(b2u(dn)) ++ ", at " ++ U32.show(U64.high(a)) ++ ":" ++ U32.show(U64.low(a)) ++ ", windows " ++ U32.show(wlen(ws, 0)) ++ ", ok " ++ U32.show(b2u(Wd.ok(out, e, Wd.Dv{ws, dn, a})))

def reps(n: Nat, +x: U32) -> List<&2, U32>:
  match n:
    case 0n:
      []
    case 1n+p:
      x <> reps(p, x)

def go(+z: List<&2, U32>, +out: List<&2, U32>, +e: Nat) -> IO(Unit):
  +fuel = Nat.add(Nat.mul(4n, U32.to_nat(BL.len(z))), 1048576n)
  +dw = Words.depth_for(((BL.len(z) >> 2n) + 5 : U32))
  do IO<Unit>:
    Unit <- IO.print("inputs_ok: " ++ U32.show(b2u(Wd.inputs_ok(z, 18n, 1048576))) ++ " " ++ U32.show(b2u(Wd.inputs_ok(z, 10n, 4096))) ++ " " ++ U32.show(b2u(Wd.inputs_ok(z, dw, 0))))
    Unit <- IO.print(show("file, drop all", out, e, Wd.run(fuel, z, [], 18n, 1048576)))
    Unit <- IO.print(show("file, drop 40000", out, e, Wd.run(fuel, z, reps(100000n, 40000), 18n, 1048576)))
    Unit <- IO.print(show("file, 4 KiB input windows", out, e, Wd.run(fuel, z, [], 10n, 4096)))
    IO.print(show("whole", out, e, Wd.run(fuel, z, [], dw, 0)))

def go2(+z: List<&2, U32>, +out: List<&2, U32>) -> IO(Unit):
  go(z, out, Nat.sub(List.length(&2, U32, z), 8n))

def main_args(args: List<String>) -> IO(Unit):
  match args:
    case Con{p, Con{+i, Con{+o, t}}}:
      IO.bind(Array<U32> & U32, Unit, WIO.read(i), r => IO.bind(Array<U32> & U32, Unit, WIO.read(o), s => go2(listed(r), listed(s))))
    case _:
      IO.print("usage: wdrive_test IN REF")

def main() -> IO(Unit):
  IO.bind(List<String>, Unit, IO.args(), args => main_args(args))
