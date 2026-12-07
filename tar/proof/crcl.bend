# CRC-32, the algebra. The bit step is linear over GF(2): bit(a ^ b) ==
# bit(a) ^ bit(b) (BIT), so bits(n) is too (BITS). A register x is its
# high part (x's low byte cleared) plus its low byte; eight steps shift
# the high part out (x >> 8) and leave bits(8) of the low byte alone
# (K8): one lookup in a table of bits(8, i), i < 256, does the work of
# eight bit steps.
import Base
import ../../deflate/proof/array.bend as Arr
import ../../crc32/crc32.bend as Crc32
import ./gget.bend as G
import ./crc.bend as Crc

# Bools
# -----

def b.xa(+x: Bool, +y: Bool, +z: Bool) -> {Bool.xor(Bool.xor(x, y), z) == Bool.xor(x, Bool.xor(y, z)) : Bool}:
  match x y z:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} False{} True{}:
      {==}
    case True{} False{} False{}:
      {==}
    case False{} True{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

def b.xp(+x: Bool, +y: Bool, +z: Bool) -> {Bool.xor(Bool.xor(x, z), y) == Bool.xor(Bool.xor(x, y), z) : Bool}:
  match x y z:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} False{} True{}:
      {==}
    case True{} False{} False{}:
      {==}
    case False{} True{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

def b.xc(+x: Bool, +y: Bool, +z: Bool) -> {Bool.xor(x, y) == Bool.xor(Bool.xor(x, z), Bool.xor(y, z)) : Bool}:
  match x y z:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} False{} True{}:
      {==}
    case True{} False{} False{}:
      {==}
    case False{} True{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

def b.x0(+x: Bool) -> {Bool.xor(x, False{}) == x : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

def b.a0(+x: Bool) -> {Bool.and(x, False{}) == False{} : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

def b.a1(+x: Bool) -> {Bool.and(x, True{}) == x : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

# Words
# -----

def wcons(-p: Nat, +h1: Bool, +h2: Bool, +t1: Word(p), +t2: Word(p), eh: {h1 == h2 : Bool}, et: {t1 == t2 : Word(p)}) -> {WCon{h1, t1} == WCon{h2, t2} : Word(1n+p)}:
  Equal.trans(Word(1n+p), WCon{h1, t1}, WCon{h2, t1}, WCon{h2, t2},
    Equal.cong(Bool, Word(1n+p), v => WCon{v, t1}, h1, h2, eh),
    Equal.cong(Word(p), Word(1n+p), v => WCon{h2, v}, t1, t2, et))

def w.xa(n: Nat, a: Word(n), b: Word(n), c: Word(n)) -> {Word.xor(n, Word.xor(n, a, b), c) == Word.xor(n, a, Word.xor(n, b, c)) : Word(n)}:
  match n a b c:
    case 0n WNil{} WNil{} WNil{}:
      {==}
    case 1n+(+p) WCon{+x, +s} WCon{+y, +t} WCon{+z, +u}:
      wcons(p, Bool.xor(Bool.xor(x, y), z), Bool.xor(x, Bool.xor(y, z)), Word.xor(p, Word.xor(p, s, t), u), Word.xor(p, s, Word.xor(p, t, u)), b.xa(x, y, z), w.xa(p, s, t, u))

def w.xp(n: Nat, a: Word(n), b: Word(n), c: Word(n)) -> {Word.xor(n, Word.xor(n, a, c), b) == Word.xor(n, Word.xor(n, a, b), c) : Word(n)}:
  match n a b c:
    case 0n WNil{} WNil{} WNil{}:
      {==}
    case 1n+(+p) WCon{+x, +s} WCon{+y, +t} WCon{+z, +u}:
      wcons(p, Bool.xor(Bool.xor(x, z), y), Bool.xor(Bool.xor(x, y), z), Word.xor(p, Word.xor(p, s, u), t), Word.xor(p, Word.xor(p, s, t), u), b.xp(x, y, z), w.xp(p, s, t, u))

def w.xc(n: Nat, a: Word(n), b: Word(n), c: Word(n)) -> {Word.xor(n, a, b) == Word.xor(n, Word.xor(n, a, c), Word.xor(n, b, c)) : Word(n)}:
  match n a b c:
    case 0n WNil{} WNil{} WNil{}:
      {==}
    case 1n+(+p) WCon{+x, +s} WCon{+y, +t} WCon{+z, +u}:
      wcons(p, Bool.xor(x, y), Bool.xor(Bool.xor(x, z), Bool.xor(y, z)), Word.xor(p, s, t), Word.xor(p, Word.xor(p, s, u), Word.xor(p, t, u)), b.xc(x, y, z), w.xc(p, s, t, u))

def w.x0(n: Nat, a: Word(n)) -> {Word.xor(n, a, Word.zero(n)) == a : Word(n)}:
  match n a:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{+x, +s}:
      wcons(p, Bool.xor(x, False{}), x, Word.xor(p, s, Word.zero(p)), s, b.x0(x), w.x0(p, s))

def w.a0(n: Nat, a: Word(n)) -> {Word.and(n, a, Word.zero(n)) == Word.zero(n) : Word(n)}:
  match n a:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{+x, +s}:
      wcons(p, Bool.and(x, False{}), False{}, Word.and(p, s, Word.zero(p)), Word.zero(p), b.a0(x), w.a0(p, s))

# a shift splits over xor
def w.sx(n: Nat, a: Word(n), b: Word(n)) -> {Word.xor(1n+n, Word.shr.pad(n, a), Word.shr.pad(n, b)) == Word.shr.pad(n, Word.xor(n, a, b)) : Word(1n+n)}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n+(+p) WCon{+x, +s} WCon{+y, +t}:
      Equal.cong(Word(1n+p), Word(2n+p), v => WCon{Bool.xor(x, y), v}, Word.xor(1n+p, Word.shr.pad(p, s), Word.shr.pad(p, t)), Word.shr.pad(p, Word.xor(p, s, t)), w.sx(p, s, t))

# U32
# ---

def u.xa(+a: U32, +b: U32, +c: U32) -> {U32.xor(U32.xor(a, b), c) == U32.xor(a, U32.xor(b, c)) : U32}:
  match a b c:
    case U32{+x} U32{+y} U32{+z}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.xor(32n, Word.xor(32n, x, y), z), Word.xor(32n, x, Word.xor(32n, y, z)), w.xa(32n, x, y, z))

def u.x0(+a: U32) -> {U32.xor(a, 0) == a : U32}:
  match a:
    case U32{+x}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.xor(32n, x, Word.zero(32n)), x, w.x0(32n, x))

# the low bit, as bit tests it
def low(+t: Word(31n), +b: Bool) -> {U32.is_eq(U32.and(U32{WCon{b, t}}, 1), 1) == b : Bool}:
  match b:
    case True{}:
      %Equal.sym(Word(31n), Word.and(31n, t, Word.zero(31n)), Word.zero(31n), w.a0(31n, t)) : {U32.is_eq(U32{WCon{True{}, _}}, 1) == True{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Word(31n), Word.and(31n, t, Word.zero(31n)), Word.zero(31n), w.a0(31n, t)) : {U32.is_eq(U32{WCon{False{}, _}}, 1) == False{} : Bool}
      {==}

# a step from a known low bit
def bit.at(+t: Word(31n), +b: Bool) -> {Crc32.bit(U32{WCon{b, t}}) == Crc32.bit_odd(U32{WCon{b, t}}, b) : U32}:
  Equal.cong(Bool, U32, z => Crc32.bit_odd(U32{WCon{b, t}}, z), U32.is_eq(U32.and(U32{WCon{b, t}}, 1), 1), b, low(t, b))

# The step is linear
# ------------------

def uw(a: U32) -> Word(32n):
  match a:
    case U32{w}:
      w

def P() -> Word(32n):
  uw(3988292384)

def BIT.w(+x: Bool, +s: Word(31n), +y: Bool, +t: Word(31n)) -> {Crc32.bit_odd(U32{WCon{Bool.xor(x, y), Word.xor(31n, s, t)}}, Bool.xor(x, y)) == U32.xor(Crc32.bit_odd(U32{WCon{x, s}}, x), Crc32.bit_odd(U32{WCon{y, t}}, y)) : U32}:
  match x y:
    case False{} False{}:
      +S = Word.shr.pad(31n, s)
      +T = Word.shr.pad(31n, t)
      +e = Equal.sym(Word(32n), Word.xor(32n, S, T), Word.shr.pad(31n, Word.xor(31n, s, t)), w.sx(31n, s, t))
      Equal.cong(Word(32n), U32, w => U32{w}, Word.shr.pad(31n, Word.xor(31n, s, t)), Word.xor(32n, S, T), e)
    case True{} False{}:
      +S = Word.shr.pad(31n, s)
      +T = Word.shr.pad(31n, t)
      +e = Equal.sym(Word(32n), Word.xor(32n, S, T), Word.shr.pad(31n, Word.xor(31n, s, t)), w.sx(31n, s, t))
      Equal.cong(Word(32n), U32, w => U32{w}, Word.xor(32n, Word.shr.pad(31n, Word.xor(31n, s, t)), P()), Word.xor(32n, Word.xor(32n, S, P()), T),
        Equal.trans(Word(32n), Word.xor(32n, Word.shr.pad(31n, Word.xor(31n, s, t)), P()), Word.xor(32n, Word.xor(32n, S, T), P()), Word.xor(32n, Word.xor(32n, S, P()), T),
          Equal.cong(Word(32n), Word(32n), v => Word.xor(32n, v, P()), Word.shr.pad(31n, Word.xor(31n, s, t)), Word.xor(32n, S, T), e),
          Equal.sym(Word(32n), Word.xor(32n, Word.xor(32n, S, P()), T), Word.xor(32n, Word.xor(32n, S, T), P()), w.xp(32n, S, T, P()))))
    case False{} True{}:
      +S = Word.shr.pad(31n, s)
      +T = Word.shr.pad(31n, t)
      +e = Equal.sym(Word(32n), Word.xor(32n, S, T), Word.shr.pad(31n, Word.xor(31n, s, t)), w.sx(31n, s, t))
      Equal.cong(Word(32n), U32, w => U32{w}, Word.xor(32n, Word.shr.pad(31n, Word.xor(31n, s, t)), P()), Word.xor(32n, S, Word.xor(32n, T, P())),
        Equal.trans(Word(32n), Word.xor(32n, Word.shr.pad(31n, Word.xor(31n, s, t)), P()), Word.xor(32n, Word.xor(32n, S, T), P()), Word.xor(32n, S, Word.xor(32n, T, P())),
          Equal.cong(Word(32n), Word(32n), v => Word.xor(32n, v, P()), Word.shr.pad(31n, Word.xor(31n, s, t)), Word.xor(32n, S, T), e),
          w.xa(32n, S, T, P())))
    case True{} True{}:
      +S = Word.shr.pad(31n, s)
      +T = Word.shr.pad(31n, t)
      +e = Equal.sym(Word(32n), Word.xor(32n, S, T), Word.shr.pad(31n, Word.xor(31n, s, t)), w.sx(31n, s, t))
      Equal.cong(Word(32n), U32, w => U32{w}, Word.shr.pad(31n, Word.xor(31n, s, t)), Word.xor(32n, Word.xor(32n, S, P()), Word.xor(32n, T, P())),
        Equal.trans(Word(32n), Word.shr.pad(31n, Word.xor(31n, s, t)), Word.xor(32n, S, T), Word.xor(32n, Word.xor(32n, S, P()), Word.xor(32n, T, P())), e, w.xc(32n, S, T, P())))

def BIT.u(u: Word(32n), v: Word(32n)) -> {Crc32.bit(U32.xor(U32{u}, U32{v})) == U32.xor(Crc32.bit(U32{u}), Crc32.bit(U32{v})) : U32}:
  match u v:
    case WCon{+x, +s} WCon{+y, +t}:
      +ea = bit.at(s, x)
      +eb = bit.at(t, y)
      Equal.trans(U32, Crc32.bit(U32{WCon{Bool.xor(x, y), Word.xor(31n, s, t)}}), Crc32.bit_odd(U32{WCon{Bool.xor(x, y), Word.xor(31n, s, t)}}, Bool.xor(x, y)), U32.xor(Crc32.bit(U32{WCon{x, s}}), Crc32.bit(U32{WCon{y, t}})),
        bit.at(Word.xor(31n, s, t), Bool.xor(x, y)),
        Equal.trans(U32, Crc32.bit_odd(U32{WCon{Bool.xor(x, y), Word.xor(31n, s, t)}}, Bool.xor(x, y)), U32.xor(Crc32.bit_odd(U32{WCon{x, s}}, x), Crc32.bit_odd(U32{WCon{y, t}}, y)), U32.xor(Crc32.bit(U32{WCon{x, s}}), Crc32.bit(U32{WCon{y, t}})),
          BIT.w(x, s, y, t),
          Equal.trans(U32, U32.xor(Crc32.bit_odd(U32{WCon{x, s}}, x), Crc32.bit_odd(U32{WCon{y, t}}, y)), U32.xor(Crc32.bit(U32{WCon{x, s}}), Crc32.bit_odd(U32{WCon{y, t}}, y)), U32.xor(Crc32.bit(U32{WCon{x, s}}), Crc32.bit(U32{WCon{y, t}})),
            Equal.cong(U32, U32, z => U32.xor(z, Crc32.bit_odd(U32{WCon{y, t}}, y)), Crc32.bit_odd(U32{WCon{x, s}}, x), Crc32.bit(U32{WCon{x, s}}), Equal.sym(U32, Crc32.bit(U32{WCon{x, s}}), Crc32.bit_odd(U32{WCon{x, s}}, x), ea)),
            Equal.cong(U32, U32, z => U32.xor(Crc32.bit(U32{WCon{x, s}}), z), Crc32.bit_odd(U32{WCon{y, t}}, y), Crc32.bit(U32{WCon{y, t}}), Equal.sym(U32, Crc32.bit(U32{WCon{y, t}}), Crc32.bit_odd(U32{WCon{y, t}}, y), eb)))))

def BIT(+a: U32, +b: U32) -> {Crc32.bit(U32.xor(a, b)) == U32.xor(Crc32.bit(a), Crc32.bit(b)) : U32}:
  match a b:
    case U32{u} U32{v}:
      BIT.u(u, v)

def BITS(n: Nat, +a: U32, +b: U32) -> {Crc32.bits(n, U32.xor(a, b)) == U32.xor(Crc32.bits(n, a), Crc32.bits(n, b)) : U32}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.trans(U32, Crc32.bits(p, Crc32.bit(U32.xor(a, b))), Crc32.bits(p, U32.xor(Crc32.bit(a), Crc32.bit(b))), U32.xor(Crc32.bits(p, Crc32.bit(a)), Crc32.bits(p, Crc32.bit(b))),
        Equal.cong(U32, U32, z => Crc32.bits(p, z), Crc32.bit(U32.xor(a, b)), U32.xor(Crc32.bit(a), Crc32.bit(b)), BIT(a, b)),
        BITS(p, Crc32.bit(a), Crc32.bit(b)))

# The byte table
# --------------
# Crc.TT's first 256 entries are bits(8, i) (TABL, each computed)

# the table at a byte: 256 cases, each computed
def TABL(+b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +b6: Bool, +b7: Bool) -> {Arr.D.bt.get(Crc.TT(), U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, Word.zero(24n)}}}}}}}}}) == Crc32.bits(8n, U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, Word.zero(24n)}}}}}}}}}) : U32}:
  match b0 b1 b2 b3 b4 b5 b6 b7:
    case True{} True{} True{} True{} True{} True{} True{} True{}:
      {==}
    case True{} True{} True{} True{} True{} True{} True{} False{}:
      {==}
    case True{} True{} True{} True{} True{} True{} False{} True{}:
      {==}
    case True{} True{} True{} True{} True{} True{} False{} False{}:
      {==}
    case True{} True{} True{} True{} True{} False{} True{} True{}:
      {==}
    case True{} True{} True{} True{} True{} False{} True{} False{}:
      {==}
    case True{} True{} True{} True{} True{} False{} False{} True{}:
      {==}
    case True{} True{} True{} True{} True{} False{} False{} False{}:
      {==}
    case True{} True{} True{} True{} False{} True{} True{} True{}:
      {==}
    case True{} True{} True{} True{} False{} True{} True{} False{}:
      {==}
    case True{} True{} True{} True{} False{} True{} False{} True{}:
      {==}
    case True{} True{} True{} True{} False{} True{} False{} False{}:
      {==}
    case True{} True{} True{} True{} False{} False{} True{} True{}:
      {==}
    case True{} True{} True{} True{} False{} False{} True{} False{}:
      {==}
    case True{} True{} True{} True{} False{} False{} False{} True{}:
      {==}
    case True{} True{} True{} True{} False{} False{} False{} False{}:
      {==}
    case True{} True{} True{} False{} True{} True{} True{} True{}:
      {==}
    case True{} True{} True{} False{} True{} True{} True{} False{}:
      {==}
    case True{} True{} True{} False{} True{} True{} False{} True{}:
      {==}
    case True{} True{} True{} False{} True{} True{} False{} False{}:
      {==}
    case True{} True{} True{} False{} True{} False{} True{} True{}:
      {==}
    case True{} True{} True{} False{} True{} False{} True{} False{}:
      {==}
    case True{} True{} True{} False{} True{} False{} False{} True{}:
      {==}
    case True{} True{} True{} False{} True{} False{} False{} False{}:
      {==}
    case True{} True{} True{} False{} False{} True{} True{} True{}:
      {==}
    case True{} True{} True{} False{} False{} True{} True{} False{}:
      {==}
    case True{} True{} True{} False{} False{} True{} False{} True{}:
      {==}
    case True{} True{} True{} False{} False{} True{} False{} False{}:
      {==}
    case True{} True{} True{} False{} False{} False{} True{} True{}:
      {==}
    case True{} True{} True{} False{} False{} False{} True{} False{}:
      {==}
    case True{} True{} True{} False{} False{} False{} False{} True{}:
      {==}
    case True{} True{} True{} False{} False{} False{} False{} False{}:
      {==}
    case True{} True{} False{} True{} True{} True{} True{} True{}:
      {==}
    case True{} True{} False{} True{} True{} True{} True{} False{}:
      {==}
    case True{} True{} False{} True{} True{} True{} False{} True{}:
      {==}
    case True{} True{} False{} True{} True{} True{} False{} False{}:
      {==}
    case True{} True{} False{} True{} True{} False{} True{} True{}:
      {==}
    case True{} True{} False{} True{} True{} False{} True{} False{}:
      {==}
    case True{} True{} False{} True{} True{} False{} False{} True{}:
      {==}
    case True{} True{} False{} True{} True{} False{} False{} False{}:
      {==}
    case True{} True{} False{} True{} False{} True{} True{} True{}:
      {==}
    case True{} True{} False{} True{} False{} True{} True{} False{}:
      {==}
    case True{} True{} False{} True{} False{} True{} False{} True{}:
      {==}
    case True{} True{} False{} True{} False{} True{} False{} False{}:
      {==}
    case True{} True{} False{} True{} False{} False{} True{} True{}:
      {==}
    case True{} True{} False{} True{} False{} False{} True{} False{}:
      {==}
    case True{} True{} False{} True{} False{} False{} False{} True{}:
      {==}
    case True{} True{} False{} True{} False{} False{} False{} False{}:
      {==}
    case True{} True{} False{} False{} True{} True{} True{} True{}:
      {==}
    case True{} True{} False{} False{} True{} True{} True{} False{}:
      {==}
    case True{} True{} False{} False{} True{} True{} False{} True{}:
      {==}
    case True{} True{} False{} False{} True{} True{} False{} False{}:
      {==}
    case True{} True{} False{} False{} True{} False{} True{} True{}:
      {==}
    case True{} True{} False{} False{} True{} False{} True{} False{}:
      {==}
    case True{} True{} False{} False{} True{} False{} False{} True{}:
      {==}
    case True{} True{} False{} False{} True{} False{} False{} False{}:
      {==}
    case True{} True{} False{} False{} False{} True{} True{} True{}:
      {==}
    case True{} True{} False{} False{} False{} True{} True{} False{}:
      {==}
    case True{} True{} False{} False{} False{} True{} False{} True{}:
      {==}
    case True{} True{} False{} False{} False{} True{} False{} False{}:
      {==}
    case True{} True{} False{} False{} False{} False{} True{} True{}:
      {==}
    case True{} True{} False{} False{} False{} False{} True{} False{}:
      {==}
    case True{} True{} False{} False{} False{} False{} False{} True{}:
      {==}
    case True{} True{} False{} False{} False{} False{} False{} False{}:
      {==}
    case True{} False{} True{} True{} True{} True{} True{} True{}:
      {==}
    case True{} False{} True{} True{} True{} True{} True{} False{}:
      {==}
    case True{} False{} True{} True{} True{} True{} False{} True{}:
      {==}
    case True{} False{} True{} True{} True{} True{} False{} False{}:
      {==}
    case True{} False{} True{} True{} True{} False{} True{} True{}:
      {==}
    case True{} False{} True{} True{} True{} False{} True{} False{}:
      {==}
    case True{} False{} True{} True{} True{} False{} False{} True{}:
      {==}
    case True{} False{} True{} True{} True{} False{} False{} False{}:
      {==}
    case True{} False{} True{} True{} False{} True{} True{} True{}:
      {==}
    case True{} False{} True{} True{} False{} True{} True{} False{}:
      {==}
    case True{} False{} True{} True{} False{} True{} False{} True{}:
      {==}
    case True{} False{} True{} True{} False{} True{} False{} False{}:
      {==}
    case True{} False{} True{} True{} False{} False{} True{} True{}:
      {==}
    case True{} False{} True{} True{} False{} False{} True{} False{}:
      {==}
    case True{} False{} True{} True{} False{} False{} False{} True{}:
      {==}
    case True{} False{} True{} True{} False{} False{} False{} False{}:
      {==}
    case True{} False{} True{} False{} True{} True{} True{} True{}:
      {==}
    case True{} False{} True{} False{} True{} True{} True{} False{}:
      {==}
    case True{} False{} True{} False{} True{} True{} False{} True{}:
      {==}
    case True{} False{} True{} False{} True{} True{} False{} False{}:
      {==}
    case True{} False{} True{} False{} True{} False{} True{} True{}:
      {==}
    case True{} False{} True{} False{} True{} False{} True{} False{}:
      {==}
    case True{} False{} True{} False{} True{} False{} False{} True{}:
      {==}
    case True{} False{} True{} False{} True{} False{} False{} False{}:
      {==}
    case True{} False{} True{} False{} False{} True{} True{} True{}:
      {==}
    case True{} False{} True{} False{} False{} True{} True{} False{}:
      {==}
    case True{} False{} True{} False{} False{} True{} False{} True{}:
      {==}
    case True{} False{} True{} False{} False{} True{} False{} False{}:
      {==}
    case True{} False{} True{} False{} False{} False{} True{} True{}:
      {==}
    case True{} False{} True{} False{} False{} False{} True{} False{}:
      {==}
    case True{} False{} True{} False{} False{} False{} False{} True{}:
      {==}
    case True{} False{} True{} False{} False{} False{} False{} False{}:
      {==}
    case True{} False{} False{} True{} True{} True{} True{} True{}:
      {==}
    case True{} False{} False{} True{} True{} True{} True{} False{}:
      {==}
    case True{} False{} False{} True{} True{} True{} False{} True{}:
      {==}
    case True{} False{} False{} True{} True{} True{} False{} False{}:
      {==}
    case True{} False{} False{} True{} True{} False{} True{} True{}:
      {==}
    case True{} False{} False{} True{} True{} False{} True{} False{}:
      {==}
    case True{} False{} False{} True{} True{} False{} False{} True{}:
      {==}
    case True{} False{} False{} True{} True{} False{} False{} False{}:
      {==}
    case True{} False{} False{} True{} False{} True{} True{} True{}:
      {==}
    case True{} False{} False{} True{} False{} True{} True{} False{}:
      {==}
    case True{} False{} False{} True{} False{} True{} False{} True{}:
      {==}
    case True{} False{} False{} True{} False{} True{} False{} False{}:
      {==}
    case True{} False{} False{} True{} False{} False{} True{} True{}:
      {==}
    case True{} False{} False{} True{} False{} False{} True{} False{}:
      {==}
    case True{} False{} False{} True{} False{} False{} False{} True{}:
      {==}
    case True{} False{} False{} True{} False{} False{} False{} False{}:
      {==}
    case True{} False{} False{} False{} True{} True{} True{} True{}:
      {==}
    case True{} False{} False{} False{} True{} True{} True{} False{}:
      {==}
    case True{} False{} False{} False{} True{} True{} False{} True{}:
      {==}
    case True{} False{} False{} False{} True{} True{} False{} False{}:
      {==}
    case True{} False{} False{} False{} True{} False{} True{} True{}:
      {==}
    case True{} False{} False{} False{} True{} False{} True{} False{}:
      {==}
    case True{} False{} False{} False{} True{} False{} False{} True{}:
      {==}
    case True{} False{} False{} False{} True{} False{} False{} False{}:
      {==}
    case True{} False{} False{} False{} False{} True{} True{} True{}:
      {==}
    case True{} False{} False{} False{} False{} True{} True{} False{}:
      {==}
    case True{} False{} False{} False{} False{} True{} False{} True{}:
      {==}
    case True{} False{} False{} False{} False{} True{} False{} False{}:
      {==}
    case True{} False{} False{} False{} False{} False{} True{} True{}:
      {==}
    case True{} False{} False{} False{} False{} False{} True{} False{}:
      {==}
    case True{} False{} False{} False{} False{} False{} False{} True{}:
      {==}
    case True{} False{} False{} False{} False{} False{} False{} False{}:
      {==}
    case False{} True{} True{} True{} True{} True{} True{} True{}:
      {==}
    case False{} True{} True{} True{} True{} True{} True{} False{}:
      {==}
    case False{} True{} True{} True{} True{} True{} False{} True{}:
      {==}
    case False{} True{} True{} True{} True{} True{} False{} False{}:
      {==}
    case False{} True{} True{} True{} True{} False{} True{} True{}:
      {==}
    case False{} True{} True{} True{} True{} False{} True{} False{}:
      {==}
    case False{} True{} True{} True{} True{} False{} False{} True{}:
      {==}
    case False{} True{} True{} True{} True{} False{} False{} False{}:
      {==}
    case False{} True{} True{} True{} False{} True{} True{} True{}:
      {==}
    case False{} True{} True{} True{} False{} True{} True{} False{}:
      {==}
    case False{} True{} True{} True{} False{} True{} False{} True{}:
      {==}
    case False{} True{} True{} True{} False{} True{} False{} False{}:
      {==}
    case False{} True{} True{} True{} False{} False{} True{} True{}:
      {==}
    case False{} True{} True{} True{} False{} False{} True{} False{}:
      {==}
    case False{} True{} True{} True{} False{} False{} False{} True{}:
      {==}
    case False{} True{} True{} True{} False{} False{} False{} False{}:
      {==}
    case False{} True{} True{} False{} True{} True{} True{} True{}:
      {==}
    case False{} True{} True{} False{} True{} True{} True{} False{}:
      {==}
    case False{} True{} True{} False{} True{} True{} False{} True{}:
      {==}
    case False{} True{} True{} False{} True{} True{} False{} False{}:
      {==}
    case False{} True{} True{} False{} True{} False{} True{} True{}:
      {==}
    case False{} True{} True{} False{} True{} False{} True{} False{}:
      {==}
    case False{} True{} True{} False{} True{} False{} False{} True{}:
      {==}
    case False{} True{} True{} False{} True{} False{} False{} False{}:
      {==}
    case False{} True{} True{} False{} False{} True{} True{} True{}:
      {==}
    case False{} True{} True{} False{} False{} True{} True{} False{}:
      {==}
    case False{} True{} True{} False{} False{} True{} False{} True{}:
      {==}
    case False{} True{} True{} False{} False{} True{} False{} False{}:
      {==}
    case False{} True{} True{} False{} False{} False{} True{} True{}:
      {==}
    case False{} True{} True{} False{} False{} False{} True{} False{}:
      {==}
    case False{} True{} True{} False{} False{} False{} False{} True{}:
      {==}
    case False{} True{} True{} False{} False{} False{} False{} False{}:
      {==}
    case False{} True{} False{} True{} True{} True{} True{} True{}:
      {==}
    case False{} True{} False{} True{} True{} True{} True{} False{}:
      {==}
    case False{} True{} False{} True{} True{} True{} False{} True{}:
      {==}
    case False{} True{} False{} True{} True{} True{} False{} False{}:
      {==}
    case False{} True{} False{} True{} True{} False{} True{} True{}:
      {==}
    case False{} True{} False{} True{} True{} False{} True{} False{}:
      {==}
    case False{} True{} False{} True{} True{} False{} False{} True{}:
      {==}
    case False{} True{} False{} True{} True{} False{} False{} False{}:
      {==}
    case False{} True{} False{} True{} False{} True{} True{} True{}:
      {==}
    case False{} True{} False{} True{} False{} True{} True{} False{}:
      {==}
    case False{} True{} False{} True{} False{} True{} False{} True{}:
      {==}
    case False{} True{} False{} True{} False{} True{} False{} False{}:
      {==}
    case False{} True{} False{} True{} False{} False{} True{} True{}:
      {==}
    case False{} True{} False{} True{} False{} False{} True{} False{}:
      {==}
    case False{} True{} False{} True{} False{} False{} False{} True{}:
      {==}
    case False{} True{} False{} True{} False{} False{} False{} False{}:
      {==}
    case False{} True{} False{} False{} True{} True{} True{} True{}:
      {==}
    case False{} True{} False{} False{} True{} True{} True{} False{}:
      {==}
    case False{} True{} False{} False{} True{} True{} False{} True{}:
      {==}
    case False{} True{} False{} False{} True{} True{} False{} False{}:
      {==}
    case False{} True{} False{} False{} True{} False{} True{} True{}:
      {==}
    case False{} True{} False{} False{} True{} False{} True{} False{}:
      {==}
    case False{} True{} False{} False{} True{} False{} False{} True{}:
      {==}
    case False{} True{} False{} False{} True{} False{} False{} False{}:
      {==}
    case False{} True{} False{} False{} False{} True{} True{} True{}:
      {==}
    case False{} True{} False{} False{} False{} True{} True{} False{}:
      {==}
    case False{} True{} False{} False{} False{} True{} False{} True{}:
      {==}
    case False{} True{} False{} False{} False{} True{} False{} False{}:
      {==}
    case False{} True{} False{} False{} False{} False{} True{} True{}:
      {==}
    case False{} True{} False{} False{} False{} False{} True{} False{}:
      {==}
    case False{} True{} False{} False{} False{} False{} False{} True{}:
      {==}
    case False{} True{} False{} False{} False{} False{} False{} False{}:
      {==}
    case False{} False{} True{} True{} True{} True{} True{} True{}:
      {==}
    case False{} False{} True{} True{} True{} True{} True{} False{}:
      {==}
    case False{} False{} True{} True{} True{} True{} False{} True{}:
      {==}
    case False{} False{} True{} True{} True{} True{} False{} False{}:
      {==}
    case False{} False{} True{} True{} True{} False{} True{} True{}:
      {==}
    case False{} False{} True{} True{} True{} False{} True{} False{}:
      {==}
    case False{} False{} True{} True{} True{} False{} False{} True{}:
      {==}
    case False{} False{} True{} True{} True{} False{} False{} False{}:
      {==}
    case False{} False{} True{} True{} False{} True{} True{} True{}:
      {==}
    case False{} False{} True{} True{} False{} True{} True{} False{}:
      {==}
    case False{} False{} True{} True{} False{} True{} False{} True{}:
      {==}
    case False{} False{} True{} True{} False{} True{} False{} False{}:
      {==}
    case False{} False{} True{} True{} False{} False{} True{} True{}:
      {==}
    case False{} False{} True{} True{} False{} False{} True{} False{}:
      {==}
    case False{} False{} True{} True{} False{} False{} False{} True{}:
      {==}
    case False{} False{} True{} True{} False{} False{} False{} False{}:
      {==}
    case False{} False{} True{} False{} True{} True{} True{} True{}:
      {==}
    case False{} False{} True{} False{} True{} True{} True{} False{}:
      {==}
    case False{} False{} True{} False{} True{} True{} False{} True{}:
      {==}
    case False{} False{} True{} False{} True{} True{} False{} False{}:
      {==}
    case False{} False{} True{} False{} True{} False{} True{} True{}:
      {==}
    case False{} False{} True{} False{} True{} False{} True{} False{}:
      {==}
    case False{} False{} True{} False{} True{} False{} False{} True{}:
      {==}
    case False{} False{} True{} False{} True{} False{} False{} False{}:
      {==}
    case False{} False{} True{} False{} False{} True{} True{} True{}:
      {==}
    case False{} False{} True{} False{} False{} True{} True{} False{}:
      {==}
    case False{} False{} True{} False{} False{} True{} False{} True{}:
      {==}
    case False{} False{} True{} False{} False{} True{} False{} False{}:
      {==}
    case False{} False{} True{} False{} False{} False{} True{} True{}:
      {==}
    case False{} False{} True{} False{} False{} False{} True{} False{}:
      {==}
    case False{} False{} True{} False{} False{} False{} False{} True{}:
      {==}
    case False{} False{} True{} False{} False{} False{} False{} False{}:
      {==}
    case False{} False{} False{} True{} True{} True{} True{} True{}:
      {==}
    case False{} False{} False{} True{} True{} True{} True{} False{}:
      {==}
    case False{} False{} False{} True{} True{} True{} False{} True{}:
      {==}
    case False{} False{} False{} True{} True{} True{} False{} False{}:
      {==}
    case False{} False{} False{} True{} True{} False{} True{} True{}:
      {==}
    case False{} False{} False{} True{} True{} False{} True{} False{}:
      {==}
    case False{} False{} False{} True{} True{} False{} False{} True{}:
      {==}
    case False{} False{} False{} True{} True{} False{} False{} False{}:
      {==}
    case False{} False{} False{} True{} False{} True{} True{} True{}:
      {==}
    case False{} False{} False{} True{} False{} True{} True{} False{}:
      {==}
    case False{} False{} False{} True{} False{} True{} False{} True{}:
      {==}
    case False{} False{} False{} True{} False{} True{} False{} False{}:
      {==}
    case False{} False{} False{} True{} False{} False{} True{} True{}:
      {==}
    case False{} False{} False{} True{} False{} False{} True{} False{}:
      {==}
    case False{} False{} False{} True{} False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} True{} False{} False{} False{} False{}:
      {==}
    case False{} False{} False{} False{} True{} True{} True{} True{}:
      {==}
    case False{} False{} False{} False{} True{} True{} True{} False{}:
      {==}
    case False{} False{} False{} False{} True{} True{} False{} True{}:
      {==}
    case False{} False{} False{} False{} True{} True{} False{} False{}:
      {==}
    case False{} False{} False{} False{} True{} False{} True{} True{}:
      {==}
    case False{} False{} False{} False{} True{} False{} True{} False{}:
      {==}
    case False{} False{} False{} False{} True{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{} True{} False{} False{} False{}:
      {==}
    case False{} False{} False{} False{} False{} True{} True{} True{}:
      {==}
    case False{} False{} False{} False{} False{} True{} True{} False{}:
      {==}
    case False{} False{} False{} False{} False{} True{} False{} True{}:
      {==}
    case False{} False{} False{} False{} False{} True{} False{} False{}:
      {==}
    case False{} False{} False{} False{} False{} False{} True{} True{}:
      {==}
    case False{} False{} False{} False{} False{} False{} True{} False{}:
      {==}
    case False{} False{} False{} False{} False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{} False{} False{} False{} False{}:
      {==}

# a register's low byte
def LOW8(+b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +b6: Bool, +b7: Bool, +u: Word(24n)) -> {U32.and(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, u}}}}}}}}}, 255) == U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, Word.zero(24n)}}}}}}}}} : U32}:
  Equal.cong(Word(32n), U32, w => U32{w}, WCon{Bool.and(b0, True{}), WCon{Bool.and(b1, True{}), WCon{Bool.and(b2, True{}), WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), Word.and(24n, u, Word.zero(24n))}}}}}}}}, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, Word.zero(24n)}}}}}}}},
    wcons(31n, Bool.and(b0, True{}), b0, WCon{Bool.and(b1, True{}), WCon{Bool.and(b2, True{}), WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), Word.and(24n, u, Word.zero(24n))}}}}}}}, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, Word.zero(24n)}}}}}}}, b.a1(b0), wcons(30n, Bool.and(b1, True{}), b1, WCon{Bool.and(b2, True{}), WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), Word.and(24n, u, Word.zero(24n))}}}}}}, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, Word.zero(24n)}}}}}}, b.a1(b1), wcons(29n, Bool.and(b2, True{}), b2, WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), Word.and(24n, u, Word.zero(24n))}}}}}, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, Word.zero(24n)}}}}}, b.a1(b2), wcons(28n, Bool.and(b3, True{}), b3, WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), Word.and(24n, u, Word.zero(24n))}}}}, WCon{b4, WCon{b5, WCon{b6, WCon{b7, Word.zero(24n)}}}}, b.a1(b3), wcons(27n, Bool.and(b4, True{}), b4, WCon{Bool.and(b5, True{}), WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), Word.and(24n, u, Word.zero(24n))}}}, WCon{b5, WCon{b6, WCon{b7, Word.zero(24n)}}}, b.a1(b4), wcons(26n, Bool.and(b5, True{}), b5, WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), Word.and(24n, u, Word.zero(24n))}}, WCon{b6, WCon{b7, Word.zero(24n)}}, b.a1(b5), wcons(25n, Bool.and(b6, True{}), b6, WCon{Bool.and(b7, True{}), Word.and(24n, u, Word.zero(24n))}, WCon{b7, Word.zero(24n)}, b.a1(b6), wcons(24n, Bool.and(b7, True{}), b7, Word.and(24n, u, Word.zero(24n)), Word.zero(24n), b.a1(b7), w.a0(24n, u))))))))))

# a register is its high part plus its low byte
def SPLIT(+b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +b6: Bool, +b7: Bool, +u: Word(24n)) -> {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, u}}}}}}}}} == U32.xor(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, u}}}}}}}}}, U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, Word.zero(24n)}}}}}}}}}) : U32}:
  Equal.cong(Word(24n), U32, v => U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, v}}}}}}}}}, u, Word.xor(24n, u, Word.zero(24n)), Equal.sym(Word(24n), Word.xor(24n, u, Word.zero(24n)), u, w.x0(24n, u)))

# the high part shifts out
def HI8(+u: Word(24n)) -> {Crc32.bits(8n, U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, u}}}}}}}}}) == U32{Word.shr.pad(31n, Word.shr.pad(30n, Word.shr.pad(29n, Word.shr.pad(28n, Word.shr.pad(27n, Word.shr.pad(26n, Word.shr.pad(25n, Word.shr.pad(24n, u))))))))} : U32}:
  Equal.trans(U32, Crc32.bits(8n, U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, u}}}}}}}}}), Crc32.bits(7n, U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Word.shr.pad(24n, u)}}}}}}}}), U32{Word.shr.pad(31n, Word.shr.pad(30n, Word.shr.pad(29n, Word.shr.pad(28n, Word.shr.pad(27n, Word.shr.pad(26n, Word.shr.pad(25n, Word.shr.pad(24n, u))))))))},
    Equal.cong(U32, U32, z => Crc32.bits(7n, z), Crc32.bit(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, u}}}}}}}}}), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Word.shr.pad(24n, u)}}}}}}}}, bit.at(WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, u}}}}}}}, False{})),
    Equal.trans(U32, Crc32.bits(7n, U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Word.shr.pad(24n, u)}}}}}}}}), Crc32.bits(6n, U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Word.shr.pad(25n, Word.shr.pad(24n, u))}}}}}}}), U32{Word.shr.pad(31n, Word.shr.pad(30n, Word.shr.pad(29n, Word.shr.pad(28n, Word.shr.pad(27n, Word.shr.pad(26n, Word.shr.pad(25n, Word.shr.pad(24n, u))))))))},
    Equal.cong(U32, U32, z => Crc32.bits(6n, z), Crc32.bit(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Word.shr.pad(24n, u)}}}}}}}}), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Word.shr.pad(25n, Word.shr.pad(24n, u))}}}}}}}, bit.at(WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Word.shr.pad(24n, u)}}}}}}, False{})),
    Equal.trans(U32, Crc32.bits(6n, U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Word.shr.pad(25n, Word.shr.pad(24n, u))}}}}}}}), Crc32.bits(5n, U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Word.shr.pad(26n, Word.shr.pad(25n, Word.shr.pad(24n, u)))}}}}}}), U32{Word.shr.pad(31n, Word.shr.pad(30n, Word.shr.pad(29n, Word.shr.pad(28n, Word.shr.pad(27n, Word.shr.pad(26n, Word.shr.pad(25n, Word.shr.pad(24n, u))))))))},
    Equal.cong(U32, U32, z => Crc32.bits(5n, z), Crc32.bit(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Word.shr.pad(25n, Word.shr.pad(24n, u))}}}}}}}), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Word.shr.pad(26n, Word.shr.pad(25n, Word.shr.pad(24n, u)))}}}}}}, bit.at(WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Word.shr.pad(25n, Word.shr.pad(24n, u))}}}}}, False{})),
    Equal.trans(U32, Crc32.bits(5n, U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Word.shr.pad(26n, Word.shr.pad(25n, Word.shr.pad(24n, u)))}}}}}}), Crc32.bits(4n, U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Word.shr.pad(27n, Word.shr.pad(26n, Word.shr.pad(25n, Word.shr.pad(24n, u))))}}}}}), U32{Word.shr.pad(31n, Word.shr.pad(30n, Word.shr.pad(29n, Word.shr.pad(28n, Word.shr.pad(27n, Word.shr.pad(26n, Word.shr.pad(25n, Word.shr.pad(24n, u))))))))},
    Equal.cong(U32, U32, z => Crc32.bits(4n, z), Crc32.bit(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Word.shr.pad(26n, Word.shr.pad(25n, Word.shr.pad(24n, u)))}}}}}}), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Word.shr.pad(27n, Word.shr.pad(26n, Word.shr.pad(25n, Word.shr.pad(24n, u))))}}}}}, bit.at(WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Word.shr.pad(26n, Word.shr.pad(25n, Word.shr.pad(24n, u)))}}}}, False{})),
    Equal.trans(U32, Crc32.bits(4n, U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Word.shr.pad(27n, Word.shr.pad(26n, Word.shr.pad(25n, Word.shr.pad(24n, u))))}}}}}), Crc32.bits(3n, U32{WCon{False{}, WCon{False{}, WCon{False{}, Word.shr.pad(28n, Word.shr.pad(27n, Word.shr.pad(26n, Word.shr.pad(25n, Word.shr.pad(24n, u)))))}}}}), U32{Word.shr.pad(31n, Word.shr.pad(30n, Word.shr.pad(29n, Word.shr.pad(28n, Word.shr.pad(27n, Word.shr.pad(26n, Word.shr.pad(25n, Word.shr.pad(24n, u))))))))},
    Equal.cong(U32, U32, z => Crc32.bits(3n, z), Crc32.bit(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Word.shr.pad(27n, Word.shr.pad(26n, Word.shr.pad(25n, Word.shr.pad(24n, u))))}}}}}), U32{WCon{False{}, WCon{False{}, WCon{False{}, Word.shr.pad(28n, Word.shr.pad(27n, Word.shr.pad(26n, Word.shr.pad(25n, Word.shr.pad(24n, u)))))}}}}, bit.at(WCon{False{}, WCon{False{}, WCon{False{}, Word.shr.pad(27n, Word.shr.pad(26n, Word.shr.pad(25n, Word.shr.pad(24n, u))))}}}, False{})),
    Equal.trans(U32, Crc32.bits(3n, U32{WCon{False{}, WCon{False{}, WCon{False{}, Word.shr.pad(28n, Word.shr.pad(27n, Word.shr.pad(26n, Word.shr.pad(25n, Word.shr.pad(24n, u)))))}}}}), Crc32.bits(2n, U32{WCon{False{}, WCon{False{}, Word.shr.pad(29n, Word.shr.pad(28n, Word.shr.pad(27n, Word.shr.pad(26n, Word.shr.pad(25n, Word.shr.pad(24n, u))))))}}}), U32{Word.shr.pad(31n, Word.shr.pad(30n, Word.shr.pad(29n, Word.shr.pad(28n, Word.shr.pad(27n, Word.shr.pad(26n, Word.shr.pad(25n, Word.shr.pad(24n, u))))))))},
    Equal.cong(U32, U32, z => Crc32.bits(2n, z), Crc32.bit(U32{WCon{False{}, WCon{False{}, WCon{False{}, Word.shr.pad(28n, Word.shr.pad(27n, Word.shr.pad(26n, Word.shr.pad(25n, Word.shr.pad(24n, u)))))}}}}), U32{WCon{False{}, WCon{False{}, Word.shr.pad(29n, Word.shr.pad(28n, Word.shr.pad(27n, Word.shr.pad(26n, Word.shr.pad(25n, Word.shr.pad(24n, u))))))}}}, bit.at(WCon{False{}, WCon{False{}, Word.shr.pad(28n, Word.shr.pad(27n, Word.shr.pad(26n, Word.shr.pad(25n, Word.shr.pad(24n, u)))))}}, False{})),
    Equal.trans(U32, Crc32.bits(2n, U32{WCon{False{}, WCon{False{}, Word.shr.pad(29n, Word.shr.pad(28n, Word.shr.pad(27n, Word.shr.pad(26n, Word.shr.pad(25n, Word.shr.pad(24n, u))))))}}}), Crc32.bits(1n, U32{WCon{False{}, Word.shr.pad(30n, Word.shr.pad(29n, Word.shr.pad(28n, Word.shr.pad(27n, Word.shr.pad(26n, Word.shr.pad(25n, Word.shr.pad(24n, u)))))))}}), U32{Word.shr.pad(31n, Word.shr.pad(30n, Word.shr.pad(29n, Word.shr.pad(28n, Word.shr.pad(27n, Word.shr.pad(26n, Word.shr.pad(25n, Word.shr.pad(24n, u))))))))},
    Equal.cong(U32, U32, z => Crc32.bits(1n, z), Crc32.bit(U32{WCon{False{}, WCon{False{}, Word.shr.pad(29n, Word.shr.pad(28n, Word.shr.pad(27n, Word.shr.pad(26n, Word.shr.pad(25n, Word.shr.pad(24n, u))))))}}}), U32{WCon{False{}, Word.shr.pad(30n, Word.shr.pad(29n, Word.shr.pad(28n, Word.shr.pad(27n, Word.shr.pad(26n, Word.shr.pad(25n, Word.shr.pad(24n, u)))))))}}, bit.at(WCon{False{}, Word.shr.pad(29n, Word.shr.pad(28n, Word.shr.pad(27n, Word.shr.pad(26n, Word.shr.pad(25n, Word.shr.pad(24n, u))))))}, False{})),
    Equal.cong(U32, U32, z => Crc32.bits(0n, z), Crc32.bit(U32{WCon{False{}, Word.shr.pad(30n, Word.shr.pad(29n, Word.shr.pad(28n, Word.shr.pad(27n, Word.shr.pad(26n, Word.shr.pad(25n, Word.shr.pad(24n, u)))))))}}), U32{Word.shr.pad(31n, Word.shr.pad(30n, Word.shr.pad(29n, Word.shr.pad(28n, Word.shr.pad(27n, Word.shr.pad(26n, Word.shr.pad(25n, Word.shr.pad(24n, u))))))))}, bit.at(Word.shr.pad(30n, Word.shr.pad(29n, Word.shr.pad(28n, Word.shr.pad(27n, Word.shr.pad(26n, Word.shr.pad(25n, Word.shr.pad(24n, u))))))), False{})))))))))

# a byte's eight steps: the high part shifted, the low byte's table entry
def K8.b(+b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +b6: Bool, +b7: Bool, +u: Word(24n)) -> {Crc32.bits(8n, U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, u}}}}}}}}}) == U32.xor(U32.shrn(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, u}}}}}}}}}, 8n), Arr.D.bt.get(Crc.TT(), U32.and(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, u}}}}}}}}}, 255))) : U32}:
  +eg = Equal.trans(U32, Arr.D.bt.get(Crc.TT(), U32.and(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, u}}}}}}}}}, 255)), Arr.D.bt.get(Crc.TT(), U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, Word.zero(24n)}}}}}}}}}), Crc32.bits(8n, U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, Word.zero(24n)}}}}}}}}}), Equal.cong(U32, U32, z => Arr.D.bt.get(Crc.TT(), z), U32.and(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, u}}}}}}}}}, 255), U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, Word.zero(24n)}}}}}}}}}, LOW8(b0, b1, b2, b3, b4, b5, b6, b7, u)), TABL(b0, b1, b2, b3, b4, b5, b6, b7))
  Equal.trans(U32, Crc32.bits(8n, U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, u}}}}}}}}}), Crc32.bits(8n, U32.xor(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, u}}}}}}}}}, U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, Word.zero(24n)}}}}}}}}})), U32.xor(U32.shrn(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, u}}}}}}}}}, 8n), Arr.D.bt.get(Crc.TT(), U32.and(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, u}}}}}}}}}, 255))),
    Equal.cong(U32, U32, z => Crc32.bits(8n, z), U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, u}}}}}}}}}, U32.xor(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, u}}}}}}}}}, U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, Word.zero(24n)}}}}}}}}}), SPLIT(b0, b1, b2, b3, b4, b5, b6, b7, u)),
    Equal.trans(U32, Crc32.bits(8n, U32.xor(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, u}}}}}}}}}, U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, Word.zero(24n)}}}}}}}}})), U32.xor(Crc32.bits(8n, U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, u}}}}}}}}}), Crc32.bits(8n, U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, Word.zero(24n)}}}}}}}}})), U32.xor(U32.shrn(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, u}}}}}}}}}, 8n), Arr.D.bt.get(Crc.TT(), U32.and(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, u}}}}}}}}}, 255))), BITS(8n, U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, u}}}}}}}}}, U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, Word.zero(24n)}}}}}}}}}),
      Equal.trans(U32, U32.xor(Crc32.bits(8n, U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, u}}}}}}}}}), Crc32.bits(8n, U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, Word.zero(24n)}}}}}}}}})), U32.xor(U32{Word.shr.pad(31n, Word.shr.pad(30n, Word.shr.pad(29n, Word.shr.pad(28n, Word.shr.pad(27n, Word.shr.pad(26n, Word.shr.pad(25n, Word.shr.pad(24n, u))))))))}, Crc32.bits(8n, U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, Word.zero(24n)}}}}}}}}})), U32.xor(U32.shrn(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, u}}}}}}}}}, 8n), Arr.D.bt.get(Crc.TT(), U32.and(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, u}}}}}}}}}, 255))),
        Equal.cong(U32, U32, z => U32.xor(z, Crc32.bits(8n, U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, Word.zero(24n)}}}}}}}}})), Crc32.bits(8n, U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, u}}}}}}}}}), U32{Word.shr.pad(31n, Word.shr.pad(30n, Word.shr.pad(29n, Word.shr.pad(28n, Word.shr.pad(27n, Word.shr.pad(26n, Word.shr.pad(25n, Word.shr.pad(24n, u))))))))}, HI8(u)),
        Equal.cong(U32, U32, z => U32.xor(U32{Word.shr.pad(31n, Word.shr.pad(30n, Word.shr.pad(29n, Word.shr.pad(28n, Word.shr.pad(27n, Word.shr.pad(26n, Word.shr.pad(25n, Word.shr.pad(24n, u))))))))}, z), Crc32.bits(8n, U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, Word.zero(24n)}}}}}}}}}), Arr.D.bt.get(Crc.TT(), U32.and(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, u}}}}}}}}}, 255)), Equal.sym(U32, Arr.D.bt.get(Crc.TT(), U32.and(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, u}}}}}}}}}, 255)), Crc32.bits(8n, U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, Word.zero(24n)}}}}}}}}}), eg)))))

def K8.w(w: Word(32n)) -> {Crc32.bits(8n, U32{w}) == U32.xor(U32.shrn(U32{w}, 8n), Arr.D.bt.get(Crc.TT(), U32.and(U32{w}, 255))) : U32}:
  match w:
    case WCon{b0, w1}:
      match w1:
        case WCon{b1, w2}:
          match w2:
            case WCon{b2, w3}:
              match w3:
                case WCon{b3, w4}:
                  match w4:
                    case WCon{b4, w5}:
                      match w5:
                        case WCon{b5, w6}:
                          match w6:
                            case WCon{b6, w7}:
                              match w7:
                                case WCon{b7, u}:
                                  K8.b(b0, b1, b2, b3, b4, b5, b6, b7, u)

def K8(+x: U32) -> {Crc32.bits(8n, x) == U32.xor(U32.shrn(x, 8n), Arr.D.bt.get(Crc.TT(), U32.and(x, 255))) : U32}:
  match x:
    case U32{w}:
      K8.w(w)

# The folds
# ---------
# pure and fast read the same bytes (pB, byte j of the tree's array):
# pm is pure on the trees, the register and the next position; byte by
# byte it is fast's byte steps (PF, by K8).

def pB(+a: Arr.D.BT, +j: U32) -> U32:
  U32.and(U32.shrn(Arr.D.bt.get(a, (j >> 2n : U32)), U32.to_nat(((j .&. 3) << 3n : U32))), 255)

def pm(n: Nat, +a: Arr.D.BT, m: Crc.M2) -> Crc.M2:
  match n m:
    case 0n Crc.M2{c, j}:
      Crc.M2{c, j}
    case 1n+p Crc.M2{+c, +j}:
      pm(p, a, Crc.mm(Crc32.byte(c, pB(a, j)), (j + 1 : U32)))

def PF(n: Nat, +a: Arr.D.BT, m: Crc.M2) -> {pm(n, a, m) == Crc.m_bytes(n, a, Crc.TT(), m) : Crc.M2}:
  match n m:
    case 0n Crc.M2{c, j}:
      {==}
    case 1n+p Crc.M2{+c, +j}:
      +b = pB(a, j)
      +f = Crc.m_byte(Arr.D.bt.get(a, (j >> 2n : U32)), Crc.TT(), c, j)
      Equal.trans(Crc.M2, pm(p, a, Crc.mm(Crc32.byte(c, b), (j + 1 : U32))), pm(p, a, Crc.mm(f, (j + 1 : U32))), Crc.m_bytes(p, a, Crc.TT(), Crc.mm(f, (j + 1 : U32))),
        Equal.cong(U32, Crc.M2, z => pm(p, a, Crc.mm(z, (j + 1 : U32))), Crc32.byte(c, b), f, K8(U32.xor(c, b))),
        PF(p, a, Crc.mm(f, (j + 1 : U32))))

# pure_go on a tree's array is pm
def LP(n: Nat, +a: Arr.D.BT, +c: U32, +j: U32) -> {Crc32.pure_go(n, Crc32.St{Arr.AR.toArr(a), c}, j) == Crc32.St{Arr.AR.toArr(a), Crc.m2.c(pm(n, a, Crc.mm(c, j)))} : Crc32.St}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      +Q = (j >> 2n : U32)
      +S = ((j .&. 3) << 3n : U32)
      +j1 = (j + 1 : U32)
      +c2 = Crc32.byte(c, pB(a, j))
      Equal.trans(Crc32.St, Crc32.pure_go(p, Crc32.pure_at(Array.get(U32, Arr.AR.toArr(a), Q), c, S), j1), Crc32.pure_go(p, Crc32.St{Arr.AR.toArr(a), c2}, j1), Crc32.St{Arr.AR.toArr(a), Crc.m2.c(pm(p, a, Crc.mm(c2, j1)))},
        Equal.cong(Array<U32> & U32, Crc32.St, r => Crc32.pure_go(p, Crc32.pure_at(r, c, S), j1), Array.get(U32, Arr.AR.toArr(a), Q), (Arr.AR.toArr(a), Arr.D.bt.get(a, Q)), G.gget(a, Q)),
        LP(p, a, c2, j1))
