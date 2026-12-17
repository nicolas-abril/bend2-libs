# seg.bend against gzip -dc: IN, a raw DEFLATE stream (a gzip -n file with
# its 10 header bytes cut off), decoded whole in memory as segments of at
# least STEP input bytes: each starts at the block boundary where the one
# before stopped (start_at at its bit), after the last 32 KiB of the
# output so far, and runs to the first block boundary at or past its stop.
# Prints the segments and whether their output, joined, is REF.
# Usage: seg_test IN REF STEP
import Base
import ../../byte-words/io.bend as WIO
import ../../byte-words/lists.bend as BL
import ../../deflate/window.bend as W
import ../../deflate/deflate.bend as D
import ../../deflate/wdrive.bend as Wd
import ../seg.bend as SG

def b2u(b: Bool) -> U32:
  match b:
    case True{}:
      1
    case False{}:
      0

def listed(r: Array<U32> & U32) -> List<&2, U32>:
  (a, n) = r
  BL.unpack(a, n)

def rev(xs: List<&2, U32>, acc: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      acc
    case Con{x, t}:
      rev(t, x <> acc)

def eqs(a: List<&2, U32>, b: List<&2, U32>) -> Bool:
  match a b:
    case Nil{} Nil{}:
      True{}
    case Con{x, t} Con{y, u}:
      Bool.and(U32.is_eq(x, y), eqs(t, u))
    case Nil{} Con{y, u}:
      False{}
    case Con{x, t} Nil{}:
      False{}

# what a segment left: its input array, the reader's bit position, the
# output window's bytes, how it stopped (0 stop, 1 end, 2 full, 3 short)
type Left is Type:
  Left{a: Array<U32>, bit: U32, os: List<&2, U32>, how: U32}

def how(ph: W.Ph) -> U32:
  match ph:
    case W.PEnd{}:
      1
    case W.PFull{q}:
      match q:
        case W.PHead{}:
          0
        case W.PHuf{hs}:
          2
        case W.PSto{l}:
          2
        case W.PEnd{}:
          2
        case W.PFull{r}:
          2
        case W.PIn{r}:
          2
    case W.PIn{q}:
      3
    case W.PHead{}:
      4
    case W.PHuf{hs}:
      4
    case W.PSto{l}:
      4

def left(z: W.Wz) -> Left:
  match z:
    case W.Wz{br, out, pos, ph, last}:
      match br:
        case D.Br{a, bp, n, buf, cnt}:
          Left{a, ((bp << 3n) - cnt : U32), BL.unpack(out, pos), how(ph)}

def take(n: Nat, xs: List<&2, U32>) -> List<&2, U32>:
  match n xs:
    case 0n xs:
      Nil{}
    case 1n+p Nil{}:
      Nil{}
    case 1n+p Con{x, t}:
      x <> take(p, t)

def drop(n: Nat, xs: List<&2, U32>) -> List<&2, U32>:
  match n xs:
    case 0n xs:
      xs
    case 1n+p Nil{}:
      Nil{}
    case 1n+p Con{x, t}:
      drop(p, t)

def go_on(c: Bool, f: U32 -> IO(Unit), e: IO(Unit)) -> IO(Unit):
  match c:
    case True{}:
      f(0)
    case False{}:
      e

# a segment's result printed, then k from its end (its input array, bit,
# the output so far), or the end
def after(l: Left, +pos: U32, +bit: U32, +segs: U32, ac: List<&2, U32>, +ref: List<&2, U32>, k: Array<U32> -> U32 -> List<&2, U32> -> IO(Unit)) -> IO(Unit):
  match l:
    case Left{a2, b2, os, how}:
      +b = b2
      +h = how
      +ys = drop(U32.to_nat(pos), os)
      +acc2 = rev(ys, ac)
      IO.bind(Unit, Unit, IO.print("segment " ++ U32.show(segs) ++ ": bits " ++ U32.show(bit) ++ ".." ++ U32.show(b) ++ ", out " ++ U32.show(BL.len(ys)) ++ ", stop " ++ U32.show(h)), u =>
        go_on(U32.is_eq(h, 0), v => k(a2)(b)(acc2), IO.print("end " ++ U32.show(h) ++ ", same " ++ U32.show(b2u(eqs(rev(acc2, []), ref))))))

def loop(fuel: Nat, a: Array<U32>, +n: U32, +bit: U32, acc: List<&2, U32>, +step: U32, +ref: List<&2, U32>, +segs: U32) -> IO(Unit):
  match fuel:
    case 0n:
      IO.print("out of fuel")
    case 1n+p:
      +ac = acc
      +hist = rev(take(32768n, ac), [])
      +pos = BL.len(hist)
      after(left(SG.seg(Wd.wfuel(n, Wd.out_lim()), SG.start_at(a, (bit >> 3n : U32), (bit .&. 7 : U32), n, Wd.put_bytes(hist, Array.new(U32, 18n, 0), 0), pos), Wd.out_lim(), True{}, (bit + (step << 3n) : U32), 0)), pos, bit, segs, ac, ref,
        a2 => b => acc2 => loop(p, a2, n, b, acc2, step, ref, (segs + 1 : U32)))

def num(m: Maybe<&2, U32>) -> U32:
  match m:
    case None{}:
      65536
    case Some{x}:
      x

def start(r: Array<U32> & U32, +ref: List<&2, U32>, +step: U32) -> IO(Unit):
  (a, n) = r
  +m = n
  loop(100000n, a, m, 0, [], step, ref, 0)

def main_args(args: List<String>) -> IO(Unit):
  match args:
    case Con{p, Con{+i, Con{+o, Con{+s, t}}}}:
      IO.bind(Array<U32> & U32, Unit, WIO.read(o), s0 =>
        IO.bind(Array<U32> & U32, Unit, WIO.read(i), r => start(r, listed(s0), num(U32.read(s)))))
    case _:
      IO.print("usage: seg_test IN REF STEP")

def main() -> IO(Unit):
  IO.bind(List<String>, Unit, IO.args(), args => main_args(args))
