# The streaming reader's trailer step (law source_complete / source_rejected;
# gralha-deflate's PROOF-PLAN.md, "Streaming"): reader.bend's st_trl with
# the reader at byte p of the input window a (empty bit buffer, ATrl).
# With the trailer's 8 bytes in the window (or the input's end), ISIZE at
# p + 4 against the member's count and the CRC32 at p against its CRC:
# both equal, the reader goes on at p + 8 where a member may start (STR.ok);
# ISIZE differs: RBadSize (STR.bs); ISIZE equal, the CRC differs: RBadCrc
# (STR.bc); fewer than 8 bytes before the input's end: RIn, unmoved
# (STR.in). The values come from the window's bytes by gch2's LE.
import Base
import ../reader.bend as Rr
import ../../byte-words/words.bend as Words

# the trailer's 8 bytes in the window, or the input's end
def TOK(+p: U32, +n: U32, +eof: Bool) -> Bool:
  eof || U32.is_le((p + 8 : U32), n) && U32.is_le(p, (p + 8 : U32))

def T0(a: Array<U32>, +p: U32, +n: U32, out: Array<U32>, +pos: U32, +crc: U32, +cnt: U32, +total: U32, +eof: Bool) -> Rr.Rd:
  Rr.st_trl(Rr.at_byte(a, p, n, out, pos), crc, cnt, total, eof)

def SZ(-a: Array<U32>, +p: U32, +n: U32, -out: Array<U32>, +pos: U32, +crc: U32, +cnt: U32, +total: U32, +eof: Bool, +isize: U32, +hok: {TOK(p, n, eof) == True{} : Bool}, +hI: {Words.le32_at(a, (p + 4 : U32)) == (a, isize) : Array<U32> & U32}) -> {T0(a, p, n, out, pos, crc, cnt, total, eof) == Rr.tr_size_ok(U32.is_eq(isize, cnt), a, out, crc, p, pos, n, total, eof) : Rr.Rd}:
  Equal.trans(Rr.Rd, Rr.tr_at(TOK(p, n, eof), a, out, crc, cnt, p, pos, n, total, eof), Rr.tr_size(Words.le32_at(a, (p + 4 : U32)), out, crc, cnt, p, pos, n, total, eof), Rr.tr_size_ok(U32.is_eq(isize, cnt), a, out, crc, p, pos, n, total, eof),
    Equal.cong(Bool, Rr.Rd, b => Rr.tr_at(b, a, out, crc, cnt, p, pos, n, total, eof), TOK(p, n, eof), True{}, hok),
    Equal.cong(Array<U32> & U32, Rr.Rd, r => Rr.tr_size(r, out, crc, cnt, p, pos, n, total, eof), Words.le32_at(a, (p + 4 : U32)), (a, isize), hI))

# Exported: both equal, the reader at p + 8, where a member may start
def STR.ok(-a: Array<U32>, +p: U32, +n: U32, -out: Array<U32>, +pos: U32, +crc: U32, +cnt: U32, +total: U32, +eof: Bool, +isize: U32, +c: U32, +hok: {TOK(p, n, eof) == True{} : Bool}, +hI: {Words.le32_at(a, (p + 4 : U32)) == (a, isize) : Array<U32> & U32}, +hs: {U32.is_eq(isize, cnt) == True{} : Bool}, +hc: {Words.le32_at(a, p) == (a, c) : Array<U32> & U32}, +hcc: {U32.is_eq(c, crc) == True{} : Bool}) -> {T0(a, p, n, out, pos, crc, cnt, total, eof) == Rr.Rd{Rr.at_byte(a, (p + 8 : U32), n, out, pos), 0, 0, total, pos, Rr.AHdr{}, eof, Rr.RGo{}} : Rr.Rd}:
  Equal.trans(Rr.Rd, T0(a, p, n, out, pos, crc, cnt, total, eof), Rr.tr_size_ok(U32.is_eq(isize, cnt), a, out, crc, p, pos, n, total, eof), Rr.Rd{Rr.at_byte(a, (p + 8 : U32), n, out, pos), 0, 0, total, pos, Rr.AHdr{}, eof, Rr.RGo{}},
    SZ(a, p, n, out, pos, crc, cnt, total, eof, isize, hok, hI),
    Equal.trans(Rr.Rd, Rr.tr_size_ok(U32.is_eq(isize, cnt), a, out, crc, p, pos, n, total, eof), Rr.tr_crc(Words.le32_at(a, p), out, crc, p, pos, n, total, eof), Rr.Rd{Rr.at_byte(a, (p + 8 : U32), n, out, pos), 0, 0, total, pos, Rr.AHdr{}, eof, Rr.RGo{}},
      Equal.cong(Bool, Rr.Rd, b => Rr.tr_size_ok(b, a, out, crc, p, pos, n, total, eof), U32.is_eq(isize, cnt), True{}, hs),
      Equal.trans(Rr.Rd, Rr.tr_crc(Words.le32_at(a, p), out, crc, p, pos, n, total, eof), Rr.tr_crc_ok(U32.is_eq(c, crc), a, out, p, pos, n, total, eof), Rr.Rd{Rr.at_byte(a, (p + 8 : U32), n, out, pos), 0, 0, total, pos, Rr.AHdr{}, eof, Rr.RGo{}},
        Equal.cong(Array<U32> & U32, Rr.Rd, r => Rr.tr_crc(r, out, crc, p, pos, n, total, eof), Words.le32_at(a, p), (a, c), hc),
        Equal.cong(Bool, Rr.Rd, b => Rr.tr_crc_ok(b, a, out, p, pos, n, total, eof), U32.is_eq(c, crc), True{}, hcc))))

# Exported: ISIZE differs from the count: RBadSize
def STR.bs(-a: Array<U32>, +p: U32, +n: U32, -out: Array<U32>, +pos: U32, +crc: U32, +cnt: U32, +total: U32, +eof: Bool, +isize: U32, +hok: {TOK(p, n, eof) == True{} : Bool}, +hI: {Words.le32_at(a, (p + 4 : U32)) == (a, isize) : Array<U32> & U32}, +hs: {U32.is_eq(isize, cnt) == False{} : Bool}) -> {T0(a, p, n, out, pos, crc, cnt, total, eof) == Rr.Rd{Rr.at_byte(a, p, n, out, pos), 0, 0, total, pos, Rr.ATrl{}, eof, Rr.RBadSize{}} : Rr.Rd}:
  Equal.trans(Rr.Rd, T0(a, p, n, out, pos, crc, cnt, total, eof), Rr.tr_size_ok(U32.is_eq(isize, cnt), a, out, crc, p, pos, n, total, eof), Rr.Rd{Rr.at_byte(a, p, n, out, pos), 0, 0, total, pos, Rr.ATrl{}, eof, Rr.RBadSize{}},
    SZ(a, p, n, out, pos, crc, cnt, total, eof, isize, hok, hI),
    Equal.cong(Bool, Rr.Rd, b => Rr.tr_size_ok(b, a, out, crc, p, pos, n, total, eof), U32.is_eq(isize, cnt), False{}, hs))

# Exported: ISIZE equal, the CRC32 differs: RBadCrc
def STR.bc(-a: Array<U32>, +p: U32, +n: U32, -out: Array<U32>, +pos: U32, +crc: U32, +cnt: U32, +total: U32, +eof: Bool, +isize: U32, +c: U32, +hok: {TOK(p, n, eof) == True{} : Bool}, +hI: {Words.le32_at(a, (p + 4 : U32)) == (a, isize) : Array<U32> & U32}, +hs: {U32.is_eq(isize, cnt) == True{} : Bool}, +hc: {Words.le32_at(a, p) == (a, c) : Array<U32> & U32}, +hcc: {U32.is_eq(c, crc) == False{} : Bool}) -> {T0(a, p, n, out, pos, crc, cnt, total, eof) == Rr.Rd{Rr.at_byte(a, p, n, out, pos), 0, 0, total, pos, Rr.ATrl{}, eof, Rr.RBadCrc{}} : Rr.Rd}:
  Equal.trans(Rr.Rd, T0(a, p, n, out, pos, crc, cnt, total, eof), Rr.tr_size_ok(U32.is_eq(isize, cnt), a, out, crc, p, pos, n, total, eof), Rr.Rd{Rr.at_byte(a, p, n, out, pos), 0, 0, total, pos, Rr.ATrl{}, eof, Rr.RBadCrc{}},
    SZ(a, p, n, out, pos, crc, cnt, total, eof, isize, hok, hI),
    Equal.trans(Rr.Rd, Rr.tr_size_ok(U32.is_eq(isize, cnt), a, out, crc, p, pos, n, total, eof), Rr.tr_crc(Words.le32_at(a, p), out, crc, p, pos, n, total, eof), Rr.Rd{Rr.at_byte(a, p, n, out, pos), 0, 0, total, pos, Rr.ATrl{}, eof, Rr.RBadCrc{}},
      Equal.cong(Bool, Rr.Rd, b => Rr.tr_size_ok(b, a, out, crc, p, pos, n, total, eof), U32.is_eq(isize, cnt), True{}, hs),
      Equal.trans(Rr.Rd, Rr.tr_crc(Words.le32_at(a, p), out, crc, p, pos, n, total, eof), Rr.tr_crc_ok(U32.is_eq(c, crc), a, out, p, pos, n, total, eof), Rr.Rd{Rr.at_byte(a, p, n, out, pos), 0, 0, total, pos, Rr.ATrl{}, eof, Rr.RBadCrc{}},
        Equal.cong(Array<U32> & U32, Rr.Rd, r => Rr.tr_crc(r, out, crc, p, pos, n, total, eof), Words.le32_at(a, p), (a, c), hc),
        Equal.cong(Bool, Rr.Rd, b => Rr.tr_crc_ok(b, a, out, p, pos, n, total, eof), U32.is_eq(c, crc), False{}, hcc))))

# Exported: fewer than 8 bytes before the input's end: RIn, unmoved
def STR.in(-a: Array<U32>, +p: U32, +n: U32, -out: Array<U32>, +pos: U32, +crc: U32, +cnt: U32, +total: U32, +eof: Bool, +hok: {TOK(p, n, eof) == False{} : Bool}) -> {T0(a, p, n, out, pos, crc, cnt, total, eof) == Rr.Rd{Rr.at_byte(a, p, n, out, pos), crc, cnt, total, pos, Rr.ATrl{}, eof, Rr.RIn{}} : Rr.Rd}:
  Equal.cong(Bool, Rr.Rd, b => Rr.tr_at(b, a, out, crc, cnt, p, pos, n, total, eof), TOK(p, n, eof), False{}, hok)
