# resw.bend's res_w (by words) against acc.bend's acc_res (by bytes): two
# planes of 1000 bytes, some words equal in both (literals), some not,
# through a 32 KiB window.
import Base
import ../acc.bend as Ac
import ../pair.bend as P2
import ../resw.bend as Rw
import ../../deflate/deflate.bend as D
import ../../deflate/window.bend as W

# words i, i + 1, ... of a set to a mix of i and the seed k
def fill(n: Nat, a: Array<U32>, +i: U32, +k: U32) -> Array<U32>:
  match n:
    case 0n:
      a
    case 1n+m:
      fill(m, Array.set(U32, a, i, ((i + 1 : U32) * k : U32)), (i + 1 : U32), k)

# the second plane: the first's words, but every third one mixed again
def fill2(n: Nat, a: Array<U32>, +i: U32, +k: U32) -> Array<U32>:
  match n:
    case 0n:
      a
    case 1n+m:
      +v = ((i + 1 : U32) * k : U32)
      fill2(m, Array.set(U32, a, i, D.pick(U32.is_eq((i % 3 : U32), 0), (v .^. (i * 2654435761 : U32) : U32), v)), (i + 1 : U32), k)

def input() -> P2.Wz2:
  P2.Wz2{D.Br{Array.new(U32, 0n, 0), 0, 0, 0, 0}, fill(250n, Array.new(U32, 8n, 0), 0, 2246822519), fill2(250n, Array.new(U32, 8n, 0), 0, 2246822519), 1000, W.PEnd{}, True{}}

def win() -> Array<U32>:
  fill(U32.to_nat(8192), Array.new(U32, 13n, 0), 0, 3266489917)

def out(z: W.Wz) -> Array<U32>:
  match z:
    case W.Wz{br, o, pos, ph, last}:
      o

# how many of the words i, i + 1, ... differ, and their sum
type Df is Type:
  Df{a: Array<U32>, b: Array<U32>, d: U32, s: U32}

def df_b(r: Array<U32> & U32, a: Array<U32>, +x: U32, +d: U32, +s: U32) -> Df:
  (b, y) = r
  Df{a, b, (d + D.pick(U32.is_eq(x, y), 0, 1) : U32), (s + x : U32)}

def df_a(r: Array<U32> & U32, b: Array<U32>, +i: U32, +d: U32, +s: U32) -> Df:
  (a, +x) = r
  df_b(Array.get(U32, b, i), a, x, d, s)

def diff(n: Nat, t: Df, +i: U32) -> String:
  match n, t:
    case 0n, Df{a, b, d, s}:
      "differ " ++ U32.show(d) ++ " sum " ++ U32.show(s)
    case 1n+m, Df{a, b, d, s}:
      diff(m, df_a(Array.get(U32, a, i), b, i, d, s), (i + 1 : U32))

def main() -> String:
  diff(256n, Df{out(Ac.acc_res(input(), win(), 8n)), out(Rw.res_w(input(), win(), 8n)), 0, 0}, 0)
