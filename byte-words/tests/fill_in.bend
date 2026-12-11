# fill_in: the standard input read in order, 7 bytes at a time (a pipe
# hands them over in whatever pieces it has). Four reads, each printed as
# its count and the little-endian word of its first four bytes:
# `printf 'hello, world, again' | prog` prints (C, node and bun alike,
# also when the pipe hands the bytes over in pieces)
#   7 1819043176 / 7 1819438967 / 5 1767991137 / 0 1767991137
# (the last read finds the input's end and leaves the words as they were).
# Usage: bend fill_in.bend (reads the standard input)
import Base
import ../io.bend as WIO
import ../words.bend as Words

def show(r: Array<U32> & U32, +n: U32) -> IO(Array<U32>):
  (a, w) = r
  do IO<Array<U32>>:
    Unit <- IO.print(U32.show(n) ++ " " ++ U32.show(w))
    return a

def got(r: Array<U32> & U32) -> IO(Array<U32>):
  (a, n) = r
  +nn = n
  show(Words.le32_at(a, 0), nn)

def one(a: Array<U32>) -> IO(Array<U32>):
  IO.bind(Array<U32> & U32, Array<U32>, WIO.fill_in(a, 0, 7), r => got(r))

def main() -> IO(Unit):
  do IO<Unit>:
    a : Array<U32> <- one(Array.new(U32, 3n, 0))
    b : Array<U32> <- one(a)
    c : Array<U32> <- one(b)
    d : Array<U32> <- one(c)
    return Unit{}
