# The effect, the bit-at-a-time pure and the table-driven fast agree on
# the check value of "123456789" (0xCBF43926), whole and in pieces
# (fast's second piece starts off a word boundary and ends inside one).
import Base
import ../crc32.bend as Crc32
import ../io.bend as CrcIO

def nine() -> Array<U32>:
  a = [0 : U32*4n]
  a[0] <- 875770417
  a[1] <- 943142453
  a[2] <- 57
  a

def show(+w: U32, +p: U32, +e: U32, +f: U32, +g: U32) -> String:
  U32.show(w) ++ " " ++ U32.show(p) ++ " " ++ U32.show(e) ++ " " ++ U32.show(f) ++ " " ++ U32.show(g) ++ " " ++ Bool.show(U32.is_eq(w, 3421780262) && U32.is_eq(p, w) && U32.is_eq(e, w) && U32.is_eq(f, w) && U32.is_eq(g, w))

def fast_b(r: Array<U32> & U32, +w: U32, +p: U32, +e: U32, +f: U32) -> IO(Unit):
  (a, g) = r
  IO.print(show(w, p, e, f, g))

def fast_piece(r: Array<U32> & U32, +w: U32, +p: U32, +e: U32, +f: U32) -> IO(Unit):
  (a, h) = r
  +hh = h
  fast_b(Crc32.fast(a, 6, 3, hh), w, p, e, f)

def fast_a(r: Array<U32> & U32, +w: U32, +p: U32, +e: U32) -> IO(Unit):
  (a, f) = r
  +ff = f
  fast_piece(Crc32.fast(a, 0, 6, 0), w, p, e, ff)

def effect(r: Array<U32> & U32, +w: U32, +p: U32) -> IO(Unit):
  (a, e) = r
  +ee = e
  fast_a(Crc32.fast(a, 0, 9, 0), w, p, ee)

def run(r: Array<U32> & U32, +w: U32) -> IO(Unit):
  (a, p) = r
  do IO<Unit>:
    e : Array<U32> & U32 <- CrcIO.update("crc", a, 0, 9, 0)
    effect(e, w, p)

def piece(r: Array<U32> & U32, +w: U32) -> IO(Unit):
  (a, h) = r
  +hh = h
  run(Crc32.pure(a, 4, 5, hh), w)

def whole(r: Array<U32> & U32) -> IO(Unit):
  (a, w) = r
  +ww = w
  piece(Crc32.pure(a, 0, 4, 0), ww)

# fast against pure on 256 pseudo-random bytes, at starts and lengths that
# cover every alignment and the four-stream split (with leftover words)
def lcg(n: Nat, a: Array<U32>, +i: U32, +x: U32) -> Array<U32>:
  match n:
    case 0n:
      a
    case 1n+p:
      +y = (x * 1664525 + 1013904223 : U32)
      lcg(p, Array.set(U32, a, i, y), (i + 1 : U32), y)

def agree_b(r: Array<U32> & U32, +f: U32) -> Bool:
  (a, p) = r
  U32.is_eq(p, f)

def agree_a(r: Array<U32> & U32, +s: U32, +n: U32) -> Bool:
  (a, f) = r
  +ff = f
  agree_b(Crc32.pure(a, s, n, 7), ff)

def agree(+s: U32, +n: U32) -> Bool:
  agree_a(Crc32.fast(lcg(70n, Array.new(U32, 7n, 0), 0, 12345), s, n, 7), s, n)

# each case is start * 65536 + length
def cases(xs: List<&2, U32>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{k, t}:
      +kk = k
      agree((kk >> 16n : U32), (kk .&. 65535 : U32)) && cases(t)

def main() -> IO(Unit):
  do IO<Unit>:
    Unit <- whole(Crc32.pure(nine(), 0, 9, 0))
    IO.print("fast = pure: " ++ Bool.show(cases([0, 131075, 15, 16, 65555, 196685, 327744, 256, 65791, 393466, 131205])))
