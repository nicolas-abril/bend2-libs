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

def main() -> IO(Unit):
  whole(Crc32.pure(nine(), 0, 9, 0))
