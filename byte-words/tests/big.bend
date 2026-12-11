# The 64-bit effects on a file past 4 GiB (sparse): file_size64 gives its
# size as (hi, lo), and fill_at64 reads 8 bytes at 4 GiB + k. Prints the
# size words and the two little-endian words read; the plain fill_at at k
# (32-bit) is printed too, to show the two offsets are told apart.
# Usage: bend big.bend -- PATH (k = 100)
import Base
import ../io.bend as WIO
import ../words.bend as Words

def words3(+x: U32, s: Array<U32> & U32) -> IO(Unit):
  (a, w1) = s
  IO.print(U32.show(x) ++ " " ++ U32.show(w1))

def words2(r: Array<U32> & U32) -> IO(Unit):
  (a, w0) = r
  +x = w0
  words3(x, Words.le32_at(a, 4))

def show8(a: Array<U32>) -> IO(Unit):
  words2(Words.le32_at(a, 0))

def go(+path: String, +k: U32, sz: U32 & U32) -> IO(Unit):
  (hi, lo) = sz
  do IO<Unit>:
    Unit <- IO.print("size " ++ U32.show(hi) ++ " " ++ U32.show(lo))
    a : Array<U32> <- WIO.fill_at64(path, 1, k, Array.new(U32, 4n, 0), 0, 8)
    Unit <- show8(a)
    b : Array<U32> <- WIO.fill_at(path, k, Array.new(U32, 4n, 0), 0, 8)
    show8(b)

def main_args(args: List<String>) -> IO(Unit):
  match args:
    case Con{p, Con{+i, t}}:
      IO.bind(U32 & U32, Unit, WIO.file_size64(i), sz => go(i, 100, sz))
    case _:
      IO.print("usage: big PATH")

def main() -> IO(Unit):
  IO.bind(List<String>, Unit, IO.args(), args => main_args(args))
