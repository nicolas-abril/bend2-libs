# CRC-32 over a concatenation (PAR-PLAN.md, lemma 8): the register step is
# linear over GF(2) (crc32's BITS), so the register after ys from c xor d
# is the one from c xored with d moved over |ys| zero bytes (LGL). Hence
# the CRC of xs ++ ys is crc_shift(|ys|) of the CRC of xs, xored with the
# CRC of ys alone (COMB): pieces decoded in parallel can be checked
# separately and combined.
import Base
import ../../crc32/crc32.bend as Crc32
import ../../crc32/proof/crcl.bend as L
import ../../crc32/proof/crcp.bend as Cp
import ../specx.bend as X

def b.xc(+x: Bool, +y: Bool) -> {Bool.xor(x, y) == Bool.xor(y, x) : Bool}:
  match x y:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def w.xc(n: Nat, a: Word(n), b: Word(n)) -> {Word.xor(n, a, b) == Word.xor(n, b, a) : Word(n)}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n+(+p) WCon{+x, +s} WCon{+y, +t}:
      L.wcons(p, Bool.xor(x, y), Bool.xor(y, x), Word.xor(p, s, t), Word.xor(p, t, s), b.xc(x, y), w.xc(p, s, t))

def u.xc(+a: U32, +b: U32) -> {U32.xor(a, b) == U32.xor(b, a) : U32}:
  match a b:
    case U32{+x} U32{+y}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.xor(32n, x, y), Word.xor(32n, y, x), w.xc(32n, x, y))

def u.xp(+a: U32, +b: U32, +c: U32) -> {U32.xor(U32.xor(a, c), b) == U32.xor(U32.xor(a, b), c) : U32}:
  match a b c:
    case U32{+x} U32{+y} U32{+z}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.xor(32n, Word.xor(32n, x, z), y), Word.xor(32n, Word.xor(32n, x, y), z), L.w.xp(32n, x, y, z))

# a byte step from c xor d is the step from c, xored with d's eight bit steps
def BYTE(+c: U32, +d: U32, +b: U32) -> {Crc32.byte(U32.xor(c, d), b) == U32.xor(Crc32.byte(c, b), Crc32.bits(8n, d)) : U32}:
  Equal.trans(U32, Crc32.bits(8n, U32.xor(U32.xor(c, d), b)), Crc32.bits(8n, U32.xor(U32.xor(c, b), d)), U32.xor(Crc32.bits(8n, U32.xor(c, b)), Crc32.bits(8n, d)),
    Equal.cong(U32, U32, z => Crc32.bits(8n, z), U32.xor(U32.xor(c, d), b), U32.xor(U32.xor(c, b), d), u.xp(c, b, d)),
    L.BITS(8n, U32.xor(c, b), d))

# the register over ys, from c xor d
def LGL(ys: List<&2, U32>, +c: U32, +d: U32) -> {Crc32.list_go(ys, U32.xor(c, d)) == U32.xor(Crc32.list_go(ys, c), X.crc_shift(List.length(&2, U32, ys), d)) : U32}:
  match ys:
    case Nil{}:
      {==}
    case Con{+y, +t}:
      +b = U32.and(y, 255)
      Equal.trans(U32, Crc32.list_go(t, Crc32.byte(U32.xor(c, d), b)), Crc32.list_go(t, U32.xor(Crc32.byte(c, b), Crc32.bits(8n, d))), U32.xor(Crc32.list_go(t, Crc32.byte(c, b)), X.crc_shift(List.length(&2, U32, t), Crc32.bits(8n, d))),
        Equal.cong(U32, U32, z => Crc32.list_go(t, z), Crc32.byte(U32.xor(c, d), b), U32.xor(Crc32.byte(c, b), Crc32.bits(8n, d)), BYTE(c, d, b)),
        LGL(t, Crc32.byte(c, b), Crc32.bits(8n, d)))

# the CRC of xs ++ ys from the CRCs of xs and of ys
def COMB(+prior: U32, +xs: List<&2, U32>, +ys: List<&2, U32>) -> {Crc32.list(prior, List.append(&2, U32, xs, ys)) == U32.xor(X.crc_shift(List.length(&2, U32, ys), Crc32.list(prior, xs)), Crc32.list(0, ys)) : U32}:
  +c1 = Crc32.list(prior, xs)
  +G = Crc32.list_go(ys, 4294967295)
  +Sh = X.crc_shift(List.length(&2, U32, ys), c1)
  +e1 = Equal.trans(U32, Crc32.list_go(ys, U32.xor(c1, 4294967295)), Crc32.list_go(ys, U32.xor(4294967295, c1)), U32.xor(G, Sh),
    Equal.cong(U32, U32, z => Crc32.list_go(ys, z), U32.xor(c1, 4294967295), U32.xor(4294967295, c1), u.xc(c1, 4294967295)),
    LGL(ys, 4294967295, c1))
  +e2 = Equal.trans(U32, U32.xor(U32.xor(G, Sh), 4294967295), U32.xor(U32.xor(Sh, G), 4294967295), U32.xor(Sh, U32.xor(G, 4294967295)),
    Equal.cong(U32, U32, z => U32.xor(z, 4294967295), U32.xor(G, Sh), U32.xor(Sh, G), u.xc(G, Sh)),
    L.u.xa(Sh, G, 4294967295))
  Equal.trans(U32, Crc32.list(prior, List.append(&2, U32, xs, ys)), Crc32.list(c1, ys), U32.xor(Sh, U32.xor(G, 4294967295)),
    Cp.APP(prior, xs, ys),
    Equal.trans(U32, U32.xor(Crc32.list_go(ys, U32.xor(c1, 4294967295)), 4294967295), U32.xor(U32.xor(G, Sh), 4294967295), U32.xor(Sh, U32.xor(G, 4294967295)),
      Equal.cong(U32, U32, z => U32.xor(z, 4294967295), Crc32.list_go(ys, U32.xor(c1, 4294967295)), U32.xor(G, Sh), e1),
      e2))
