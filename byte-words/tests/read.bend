# read: a whole file into packed words, then its byte count, the FNV-1a
# (32-bit) of its bytes, and whether the bytes past them up to the third
# word after the last whole one are zero
# (a regular file's words are sized from fstat, a pipe's grow as it fills).
# `bend tests/read.bend FILE` prints `<count> <fnv> pad ok`; tests/read.sh
# compares it with the file's own count and hash: regular files of odd
# sizes and ones that fill their words exactly, and a pipe of a few MB.
import Base
import ../io.bend as WIO
import ../words.bend as Words

def fnv(k: Nat, +h: U32, +i: U32, r: Array<U32> & U32) -> Array<U32> & U32:
  match k:
    case 0n:
      (a, c) = r
      (a, h)
    case 1n+q:
      (a, +c) = r
      fnv(q, ((h .^. c) * 16777619 : U32), (i + 1 : U32), Words.byte_at(a, (i + 1 : U32)))

def pad(k: Nat, ok: Bool, +i: U32, r: Array<U32> & U32) -> Bool:
  match k:
    case 0n:
      (a, c) = r
      ok
    case 1n+q:
      (a, +c) = r
      pad(q, ok && U32.is_eq(c, 0), (i + 1 : U32), Words.byte_at(a, (i + 1 : U32)))

def say(ok: Bool, +n: U32, +h: U32) -> IO(Unit):
  match ok:
    case True{}:
      IO.print(U32.show(n) ++ " " ++ U32.show(h) ++ " pad ok")
    case False{}:
      IO.print(U32.show(n) ++ " " ++ U32.show(h) ++ " pad BAD")

def report(+n: U32, r: Array<U32> & U32) -> IO(Unit):
  (a, +h) = r
  say(pad(U32.to_nat((12 - (n .&. 3) : U32)), True{}, n, Words.byte_at(a, n)), n, h)

def got(r: Array<U32> & U32) -> IO(Unit):
  (a, n) = r
  +nn = n
  report(nn, fnv(U32.to_nat(nn), 2166136261, 0, Words.byte_at(a, 0)))

# argv[1]: IO.args() starts with the program's own path
def arg1(args: List<String>) -> String:
  match args:
    case _ <> x <> t:
      x
    case _:
      ""

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    r : Array<U32> & U32 <- WIO.read(arg1(args))
    got(r)
