# decode_verified's window step over a good file: a window that holds
# out's bytes from its base (win_ok) passes the 2^30 check and leaves the
# output array out's first max(pe, e) bytes, packed at the grown depth.
import Base
import ../gzip.bend as Gz
import ../reader.bend as Rr
import ../drive.bend as Dr
import ../../u64/u64.bend as U64
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL
import ./gy0.bend as Y0
import ./gy2.bend as Y2
import ./gy3.bend as Y3
import ./gy7.bend as Y7
import ./gy8.bend as Y8
import ./gy9.bend as Y9
import ./gy10.bend as Y10
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt

def LTA(+a: Nat, +b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(b, a) == False{} : Bool}:
  match a b:
    case 0n 0n:
      Nt.clash.ft({Nat.is_lt(0n, 0n) == False{} : Bool}, h)
    case 0n 1n+(+y):
      {==}
    case 1n+(+x) 0n:
      Nt.clash.ft({Nat.is_lt(0n, 1n+x) == False{} : Bool}, h)
    case 1n+(+x) 1n+(+y):
      LTA(x, y, h)

def ANTI(+a: Nat, +b: Nat, +h1: {Nat.is_lt(a, b) == False{} : Bool}, +h2: {Nat.is_lt(b, a) == False{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+(+y):
      Nt.clash.ft({0n == 1n+y : Nat}, Equal.sym(Bool, True{}, False{}, h1))
    case 1n+(+x) 0n:
      Nt.clash.ft({1n+x == 0n : Nat}, Equal.sym(Bool, True{}, False{}, h2))
    case 1n+(+x) 1n+(+y):
      Equal.cong(Nat, Nat, k => 1n+k, x, y, ANTI(x, y, h1, h2))

# a < b <= c
def LTGE(+a: Nat, +b: Nat, +c: Nat, +h1: {Nat.is_lt(a, b) == True{} : Bool}, +h2: {Nat.is_lt(c, b) == False{} : Bool}) -> {Nat.is_lt(a, c) == True{} : Bool}:
  Nt.lt.le(b, a, c, h1, Nt.ge.lt(c, b, h2))

def DMd(c: Bool, +d: Nat, +d2: Nat, +h: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(d2, 32n) == True{} : Bool}) -> {Nat.is_lt(Y10.dm(c, d, d2), 32n) == True{} : Bool}:
  match c:
    case True{}:
      h2
    case False{}:
      h

def DM2(c: Bool, +d: Nat, +d2: Nat, +h: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d2, 32n) == True{} : Bool}) -> {Nat.is_lt(2n+Y10.dm(c, d, d2), 32n) == True{} : Bool}:
  match c:
    case True{}:
      h2
    case False{}:
      h

# x below Bd(d) stays below the grown depth's
def DMP(c: Bool, +d: Nat, +d2: Nat, +hc: {Nat.is_lt(d, d2) == c : Bool}, +x: Nat, +h: {Nat.is_lt(x, Lk.Bd(d)) == True{} : Bool}) -> {Nat.is_lt(x, Lk.Bd(Y10.dm(c, d, d2))) == True{} : Bool}:
  match c:
    case True{}:
      LTGE(x, Lk.Bd(d), Lk.Bd(d2), h, Y9.BDM(d2, d, LTA(d, d2, hc)))
    case False{}:
      h

# x below Bd(d2) stays below the depth kept
def DME(c: Bool, +d: Nat, +d2: Nat, +hc: {Nat.is_lt(d, d2) == c : Bool}, +x: Nat, +h: {Nat.is_lt(x, Lk.Bd(d2)) == True{} : Bool}) -> {Nat.is_lt(x, Lk.Bd(Y10.dm(c, d, d2))) == True{} : Bool}:
  match c:
    case True{}:
      h
    case False{}:
      LTGE(x, Lk.Bd(d2), Lk.Bd(d), h, Y9.BDM(d, d2, hc))

# the grown depth is at most TT
def DMT(c: Bool, +d: Nat, +d2: Nat, +T: Nat, +h1: {Nat.is_lt(T, d) == False{} : Bool}, +h2: {Nat.is_lt(T, d2) == False{} : Bool}) -> {Nat.is_lt(T, Y10.dm(c, d, d2)) == False{} : Bool}:
  match c:
    case True{}:
      h2
    case False{}:
      h1

def TTo(+out: List<&2, U32>, +ok: {BL.large(out) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(out), Lk.Bd(Words.depth_for(((BL.len(out) >> 2n) + 3 : U32)))) == True{} : Bool}:
  Nt.lt.addr(1n, Pk.lenn(out), Lk.Bd(Words.depth_for(((BL.len(out) >> 2n) + 3 : U32))), Lk.OUT.room(out, ok))
