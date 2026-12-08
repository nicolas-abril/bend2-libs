# The gzip law, part 2 (PROOF-PLAN.md, "Gzip law"): gzip-frame's header
# and trailer Sinks, written on a new Sink, read back as their bytes: the
# header's ten (FLG, byte 3, is 0), the trailer's eight (the CRC's and the
# size's four little-endian bytes); HI reads the size back from them.
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/bytes.bend as By
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../deflate/proof/sink.bend as Sk
import ./gzt.bend as Gt
import ../../deflate/proof/gzc.bend as Gc
import ./gzs.bend as Gs
import ../gzip.bend as Gz
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL
import ../../proof-kit/nat.bend as Nt

# the XFL byte is a byte
def XE(c1: Bool, c2: Bool) -> {Sk.bv(By.byte0(Gz.pick(c1, 2, Gz.pick(c2, 4, 0)))) == Gz.pick(c1, 2, Gz.pick(c2, 4, 0)) : U32}:
  match c1:
    case True{}:
      {==}
    case False{}:
      match c2:
        case True{}:
          {==}
        case False{}:
          {==}

# the top byte of a word is a byte
def s24(+v: U32) -> {Sk.bv(By.byte0(U32.shrn(v, 24n))) == U32.shrn(v, 24n) : U32}:
  match v:
    case U32{WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WCon{+x8, WCon{+x9, WCon{+x10, WCon{+x11, WCon{+x12, WCon{+x13, WCon{+x14, WCon{+x15, WCon{+x16, WCon{+x17, WCon{+x18, WCon{+x19, WCon{+x20, WCon{+x21, WCon{+x22, WCon{+x23, WCon{+x24, WCon{+x25, WCon{+x26, WCon{+x27, WCon{+x28, WCon{+x29, WCon{+x30, WCon{+x31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def b0e(+v: U32) -> {Sk.bv(By.byte0(v)) == U32.and(v, 255) : U32}:
  Equal.sym(U32, U32.and(v, 255), Sk.bv(By.byte0(v)), Pk.mask.b4(v))

# put_le32 adds v's four bytes
def LE32.H(-ob: Words.Sink, +d0: Nat, +dm: Nat, +L: List<&2, U32>, +v: U32, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(16n, 3n+Pk.lenn(L)), Lk.Bd(dm)) == True{} : Bool}, hold: Gs.HOLD(ob, d0, dm, L)) -> Gs.HOLD(Words.put_le32(ob, v), d0, dm, Con{U32.shrn(v, 24n), Con{U32.and(U32.shrn(v, 16n), 255), Con{U32.and(U32.shrn(v, 8n), 255), Con{U32.and(v, 255), L}}}}):
  +b1 = Gs.PB.H(ob, d0, dm, L, U32.and(v, 255), By.byte0(v), b0e(v), hdm30, Nt.lt.k(3n, Nat.add(16n, Pk.lenn(L)), Lk.Bd(dm), hB), hold)
  +b2 = Gs.PB.H(Words.put_byte(ob, U32.and(v, 255)), d0, dm, Con{U32.and(v, 255), L}, U32.and(U32.shrn(v, 8n), 255), By.byte0(U32.shrn(v, 8n)), b0e(U32.shrn(v, 8n)), hdm30, Nt.lt.k(2n, Nat.add(16n, Pk.lenn(Con{U32.and(v, 255), L})), Lk.Bd(dm), hB), b1)
  +b3 = Gs.PB.H(Words.put_byte(Words.put_byte(ob, U32.and(v, 255)), U32.and(U32.shrn(v, 8n), 255)), d0, dm, Con{U32.and(U32.shrn(v, 8n), 255), Con{U32.and(v, 255), L}}, U32.and(U32.shrn(v, 16n), 255), By.byte0(U32.shrn(v, 16n)), b0e(U32.shrn(v, 16n)), hdm30, Nt.lt.k(1n, Nat.add(16n, Pk.lenn(Con{U32.and(U32.shrn(v, 8n), 255), Con{U32.and(v, 255), L}})), Lk.Bd(dm), hB), b2)
  Gs.PB.H(Words.put_byte(Words.put_byte(Words.put_byte(ob, U32.and(v, 255)), U32.and(U32.shrn(v, 8n), 255)), U32.and(U32.shrn(v, 16n), 255)), d0, dm, Con{U32.and(U32.shrn(v, 16n), 255), Con{U32.and(U32.shrn(v, 8n), 255), Con{U32.and(v, 255), L}}}, U32.shrn(v, 24n), By.byte0(U32.shrn(v, 24n)), s24(v), hdm30, hB, b3)

# Exported: the header from a Sink holding nothing holds its ten bytes
def HDR(-ob: Words.Sink, +level: U32, +d0: Nat, +dm: Nat, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(26n, Lk.Bd(dm)) == True{} : Bool}, hold: Gs.HOLD(ob, d0, dm, [])) -> Gs.HOLD(Gz.header(ob, level), d0, dm, Con{3, Con{Gz.pick(U32.is_eq(level, 9), 2, Gz.pick(U32.is_eq(level, 1), 4, 0)), Con{0, Con{0, Con{0, Con{0, Con{0, Con{8, Con{139, Con{31, []}}}}}}}}}}):
  +h1 = Gs.PB.H(ob, d0, dm, [], 31, By.byte0(31), {==}, hdm30, Nt.lt.k(10n, Nat.add(16n, Pk.lenn([])), Lk.Bd(dm), hB), hold)
  +h2 = Gs.PB.H(Words.put_byte(ob, 31), d0, dm, Con{31, []}, 139, By.byte0(139), {==}, hdm30, Nt.lt.k(9n, Nat.add(16n, Pk.lenn(Con{31, []})), Lk.Bd(dm), hB), h1)
  +h3 = Gs.PB.H(Words.put_byte(Words.put_byte(ob, 31), 139), d0, dm, Con{139, Con{31, []}}, 8, By.byte0(8), {==}, hdm30, Nt.lt.k(8n, Nat.add(16n, Pk.lenn(Con{139, Con{31, []}})), Lk.Bd(dm), hB), h2)
  +h4 = Gs.PZ.H(Words.put_byte(Words.put_byte(Words.put_byte(ob, 31), 139), 8), d0, dm, Con{8, Con{139, Con{31, []}}}, hdm30, Nt.lt.k(2n, Nat.add(16n, 5n+Pk.lenn(Con{8, Con{139, Con{31, []}}})), Lk.Bd(dm), hB), h3)
  +h5 = Gs.PB.H(Words.put_zeros(Words.put_byte(Words.put_byte(Words.put_byte(ob, 31), 139), 8), 5), d0, dm, Con{0, Con{0, Con{0, Con{0, Con{0, Con{8, Con{139, Con{31, []}}}}}}}}, Gz.pick(U32.is_eq(level, 9), 2, Gz.pick(U32.is_eq(level, 1), 4, 0)), By.byte0(Gz.pick(U32.is_eq(level, 9), 2, Gz.pick(U32.is_eq(level, 1), 4, 0))), XE(U32.is_eq(level, 9), U32.is_eq(level, 1)), hdm30, Nt.lt.k(2n, Nat.add(16n, Pk.lenn(Con{0, Con{0, Con{0, Con{0, Con{0, Con{8, Con{139, Con{31, []}}}}}}}})), Lk.Bd(dm), hB), h4)
  Gs.PB.H(Words.put_byte(Words.put_zeros(Words.put_byte(Words.put_byte(Words.put_byte(ob, 31), 139), 8), 5), Gz.pick(U32.is_eq(level, 9), 2, Gz.pick(U32.is_eq(level, 1), 4, 0))), d0, dm, Con{Gz.pick(U32.is_eq(level, 9), 2, Gz.pick(U32.is_eq(level, 1), 4, 0)), Con{0, Con{0, Con{0, Con{0, Con{0, Con{8, Con{139, Con{31, []}}}}}}}}}, 3, By.byte0(3), {==}, hdm30, Nt.lt.k(1n, Nat.add(16n, Pk.lenn(Con{Gz.pick(U32.is_eq(level, 9), 2, Gz.pick(U32.is_eq(level, 1), 4, 0)), Con{0, Con{0, Con{0, Con{0, Con{0, Con{8, Con{139, Con{31, []}}}}}}}}})), Lk.Bd(dm), hB), h5)

# Exported: the trailer from a Sink holding nothing holds its eight bytes
def TRL(-ob: Words.Sink, +crc: U32, +size: U32, +d0: Nat, +dm: Nat, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(26n, Lk.Bd(dm)) == True{} : Bool}, hold: Gs.HOLD(ob, d0, dm, [])) -> Gs.HOLD(Gz.trailer(ob, crc, size), d0, dm, Con{U32.shrn(size, 24n), Con{U32.and(U32.shrn(size, 16n), 255), Con{U32.and(U32.shrn(size, 8n), 255), Con{U32.and(size, 255), Con{U32.shrn(crc, 24n), Con{U32.and(U32.shrn(crc, 16n), 255), Con{U32.and(U32.shrn(crc, 8n), 255), Con{U32.and(crc, 255), []}}}}}}}}):
  LE32.H(Words.put_le32(ob, crc), d0, dm, Con{U32.shrn(crc, 24n), Con{U32.and(U32.shrn(crc, 16n), 255), Con{U32.and(U32.shrn(crc, 8n), 255), Con{U32.and(crc, 255), []}}}}, size, hdm30, Nt.lt.k(3n, Nat.add(16n, 3n+Pk.lenn(Con{U32.shrn(crc, 24n), Con{U32.and(U32.shrn(crc, 16n), 255), Con{U32.and(U32.shrn(crc, 8n), 255), Con{U32.and(crc, 255), []}}}})), Lk.Bd(dm), hB), LE32.H(ob, d0, dm, [], crc, hdm30, Nt.lt.k(7n, Nat.add(16n, 3n+Pk.lenn([])), Lk.Bd(dm), hB), hold))

# Exported: the header and trailer Sinks tar writes, read back (the model at
# depth bound dm = 3 + 13, room for 26 bytes by B26)
def HDRB(+level: U32) -> {BL.sink_onto(Gz.header(Words.sink_new(), level), []) == Lk.RM(Con{3, Con{Gz.pick(U32.is_eq(level, 9), 2, Gz.pick(U32.is_eq(level, 1), 4, 0)), Con{0, Con{0, Con{0, Con{0, Con{0, Con{8, Con{139, Con{31, []}}}}}}}}}}, []) : List<&2, U32>}:
  Gs.READ.H(Gz.header(Words.sink_new(), level), 16n, 3n+13n, Con{3, Con{Gz.pick(U32.is_eq(level, 9), 2, Gz.pick(U32.is_eq(level, 1), 4, 0)), Con{0, Con{0, Con{0, Con{0, Con{0, Con{8, Con{139, Con{31, []}}}}}}}}}}, {==}, HDR(Words.sink_new(), level, 16n, 3n+13n, {==}, Gs.B26(13n), Gs.NEW.H(3n+13n, {==})))

def TRLB(+crc: U32, +size: U32) -> {BL.sink_onto(Gz.trailer(Words.sink_new(), crc, size), []) == Lk.RM(Con{U32.shrn(size, 24n), Con{U32.and(U32.shrn(size, 16n), 255), Con{U32.and(U32.shrn(size, 8n), 255), Con{U32.and(size, 255), Con{U32.shrn(crc, 24n), Con{U32.and(U32.shrn(crc, 16n), 255), Con{U32.and(U32.shrn(crc, 8n), 255), Con{U32.and(crc, 255), []}}}}}}}}, []) : List<&2, U32>}:
  Gs.READ.H(Gz.trailer(Words.sink_new(), crc, size), 16n, 3n+13n, Con{U32.shrn(size, 24n), Con{U32.and(U32.shrn(size, 16n), 255), Con{U32.and(U32.shrn(size, 8n), 255), Con{U32.and(size, 255), Con{U32.shrn(crc, 24n), Con{U32.and(U32.shrn(crc, 16n), 255), Con{U32.and(U32.shrn(crc, 8n), 255), Con{U32.and(crc, 255), []}}}}}}}}, {==}, TRL(Words.sink_new(), crc, size, 16n, 3n+13n, {==}, Gs.B26(13n), Gs.NEW.H(3n+13n, {==})))

# Exported: the trailer's last four bytes, as RM reads them, are n
def HI(+n: U32) -> {By.b4(By.byte0(U32.and(U32.and(n, 255), 255)), By.byte0(U32.and(U32.and(U32.shrn(n, 8n), 255), 255)), By.byte0(U32.and(U32.and(U32.shrn(n, 16n), 255), 255)), By.byte0(U32.and(U32.shrn(n, 24n), 255))) == n : U32}:
  Equal.trans(U32, By.b4(By.byte0(U32.and(U32.and(n, 255), 255)), By.byte0(U32.and(U32.and(U32.shrn(n, 8n), 255), 255)), By.byte0(U32.and(U32.and(U32.shrn(n, 16n), 255), 255)), By.byte0(U32.and(U32.shrn(n, 24n), 255))), By.b4(By.byte0(n), By.byte0(U32.shrn(n, 8n)), By.byte0(U32.shrn(n, 16n)), By.byte0(U32.shrn(n, 24n))), n,
    Gt.b4c(By.byte0(U32.and(U32.and(n, 255), 255)), By.byte0(U32.and(U32.and(U32.shrn(n, 8n), 255), 255)), By.byte0(U32.and(U32.and(U32.shrn(n, 16n), 255), 255)), By.byte0(U32.and(U32.shrn(n, 24n), 255)), By.byte0(n), By.byte0(U32.shrn(n, 8n)), By.byte0(U32.shrn(n, 16n)), By.byte0(U32.shrn(n, 24n)), Equal.trans(Word(8n), By.byte0(U32.and(U32.and(n, 255), 255)), By.byte0(U32.and(n, 255)), By.byte0(n), Gt.b0m(U32.and(n, 255)), Gt.b0m(n)), Equal.trans(Word(8n), By.byte0(U32.and(U32.and(U32.shrn(n, 8n), 255), 255)), By.byte0(U32.and(U32.shrn(n, 8n), 255)), By.byte0(U32.shrn(n, 8n)), Gt.b0m(U32.and(U32.shrn(n, 8n), 255)), Gt.b0m(U32.shrn(n, 8n))), Equal.trans(Word(8n), By.byte0(U32.and(U32.and(U32.shrn(n, 16n), 255), 255)), By.byte0(U32.and(U32.shrn(n, 16n), 255)), By.byte0(U32.shrn(n, 16n)), Gt.b0m(U32.and(U32.shrn(n, 16n), 255)), Gt.b0m(U32.shrn(n, 16n))), Gt.b0m(U32.shrn(n, 24n))),
    Gc.le4.w(n))
