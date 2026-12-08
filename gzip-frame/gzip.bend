# gralha-gzip-frame: the RFC 1952 gzip container around gralha-deflate.
# is_gzip checks the magic, decode inflates a whole member (sized by its
# ISIZE trailer), header and trailer frame a stream that is written in
# pieces, and write compresses a whole packed buffer into an open file.
import Base
import ../byte-words/words.bend as Words
import ../deflate/deflate.bend as Deflate
import ../crc32/crc32.bend as Crc32

def pick(c: Bool, a: U32, b: U32) -> U32:
  match c:
    case True{}:
      a
    case False{}:
      b

# past a NUL-terminated field from pos
type Sk is Type:
  Sk{a: Array<U32>, pos: U32, more: Bool}

def sk_at(r: Array<U32> & U32, +pos: U32, +n: U32) -> Sk:
  (a, b) = r
  Sk{a, (pos + 1 : U32), U32.is_ne(b, 0) && U32.is_lt((pos + 1 : U32), n)}

def sk_loop(fuel: Nat, st: Sk, +n: U32) -> Sk:
  match fuel, st:
    case 0n, r:
      r
    case 1n+p, Sk{a, pos, more}:
      match more:
        case False{}:
          Sk{a, pos, False{}}
        case True{}:
          +pp = pos
          sk_loop(p, sk_at(Words.byte_at(a, pp), pp, n), n)

def sk_of(st: Sk) -> Array<U32> & U32:
  match st:
    case Sk{a, pos, more}:
      (a, pos)

def skip_nul_go(a: Array<U32>, +pos: U32, +n: U32, on: Bool) -> Array<U32> & U32:
  match on:
    case True{}:
      sk_of(sk_loop(U32.to_nat(n), Sk{a, pos, U32.is_lt(pos, n)}, n))
    case False{}:
      (a, pos)

def skip_nul(r: Array<U32> & U32, +n: U32, on: Bool) -> Array<U32> & U32:
  (a, pos) = r
  +p = pos
  skip_nul_go(a, p, n, on)

def skip_n(r: Array<U32> & U32, +k: U32, on: Bool) -> Array<U32> & U32:
  (a, pos) = r
  (a, (pos + pick(on, k, 0) : U32))

def skip_xlen(r: Array<U32> & U32, +pos: U32) -> Array<U32> & U32:
  (a, w) = r
  (a, (pos + 2 + (w .&. 65535) : U32))

def skip_extra_go(a: Array<U32>, +pos: U32, on: Bool) -> Array<U32> & U32:
  match on:
    case True{}:
      skip_xlen(Words.le32_at(a, pos), pos)
    case False{}:
      (a, pos)

def skip_extra(r: Array<U32> & U32, on: Bool) -> Array<U32> & U32:
  (a, pos) = r
  +p = pos
  skip_extra_go(a, p, on)

# the deflate stream's offset from the flags byte
def gz_body(r: Array<U32> & U32, +n: U32) -> Array<U32> & U32:
  (a, flg) = r
  +f = flg
  skip_n(skip_nul(skip_nul(skip_extra((a, 10), U32.is_ne((f .&. 4 : U32), 0)), n, U32.is_ne((f .&. 8 : U32), 0)), n, U32.is_ne((f .&. 16 : U32), 0)), 2, U32.is_ne((f .&. 2 : U32), 0))

def gz_start(r: Array<U32> & U32, +n: U32, +out_n: U32) -> Array<U32> & U32:
  (a, pos) = r
  Deflate.inflate(a, pos, n, out_n)

def gz_sized(r: Array<U32> & U32, +n: U32) -> Array<U32> & U32:
  (a, out_n) = r
  gz_start(gz_body(Words.byte_at(a, 3), n), n, out_n)

def decode(a: Array<U32>, +n: U32) -> Array<U32> & U32:
  gz_sized(Words.le32_at(a, (n - 4 : U32)), n)

# decode, keeping the trailer: the decoded bytes and their count, and
# the trailer's CRC32 and ISIZE, for the caller to check
type Dc is Type:
  Dc{a: Array<U32>, n: U32, crc: U32, isize: U32}

def dc_fin(r: Array<U32> & U32, +crc: U32, +isize: U32) -> Dc:
  (b, m) = r
  Dc{b, m, crc, isize}

def dc_crc(r: Array<U32> & U32, +isize: U32, +n: U32) -> Dc:
  (a, crc) = r
  +c = crc
  dc_fin(gz_sized((a, isize), n), c, isize)

def dc_size(r: Array<U32> & U32, +n: U32) -> Dc:
  (a, isize) = r
  +s = isize
  dc_crc(Words.le32_at(a, (n - 8 : U32)), s, n)

def decode_checked(a: Array<U32>, +n: U32) -> Dc:
  dc_size(Words.le32_at(a, (n - 4 : U32)), n)

# decode, verified against the trailer: the decoded bytes and their count
# when their CRC-32 is the trailer's CRC32 and their count (mod 2^32) its
# ISIZE; otherwise which check failed (the CRC is checked first)
type Gv is Type:
  GzOk{a: Array<U32>, n: U32}
  GzBadCrc{}
  GzBadSize{}

def gv_ok(cok: Bool, lok: Bool, a: Array<U32>, +m: U32) -> Gv:
  match cok, lok:
    case False{}, l:
      GzBadCrc{}
    case True{}, False{}:
      GzBadSize{}
    case True{}, True{}:
      GzOk{a, m}

def gv_crc(r: Array<U32> & U32, +m: U32, +crc: U32, +isize: U32) -> Gv:
  (a, c) = r
  +cc = c
  gv_ok(U32.is_eq(cc, crc), U32.is_eq(m, isize), a, m)

# a decode_checked result checked: the output's CRC-32 (Crc32.fast, the
# table-driven CRC, equal to the textbook Crc32.pure by gralha-crc32's law
# fast0) and count against the trailer's
def verify(d: Dc) -> Gv:
  match d:
    case Dc{a, m, crc, isize}:
      +mm = m
      gv_crc(Crc32.fast(a, 0, mm, 0), mm, crc, isize)

def decode_verified(a: Array<U32>, +n: U32) -> Gv:
  verify(decode_checked(a, n))

# whether the check passed
def passed(g: Gv) -> Bool:
  match g:
    case GzOk{a, n}:
      True{}
    case GzBadCrc{}:
      False{}
    case GzBadSize{}:
      False{}

# the magic 1f 8b
def gz_magic(r: Array<U32> & U32) -> Array<U32> & Bool:
  (a, w) = r
  (a, U32.is_eq((w .&. 65535 : U32), 35615))

def is_gzip(a: Array<U32>) -> Array<U32> & Bool:
  gz_magic(Words.le32_at(a, 0))

def decode_if(a: Array<U32>, +n: U32, gz: Bool) -> Array<U32> & U32:
  match gz:
    case True{}:
      decode(a, n)
    case False{}:
      (a, n)

# XFL says 2 for the slowest level and 4 for the fastest
def header(ob: Words.Sink, +level: U32) -> Words.Sink:
  Words.put_byte(Words.put_byte(Words.put_zeros(Words.put_byte(Words.put_byte(Words.put_byte(ob, 31), 139), 8), 5), pick(U32.is_eq(level, 9), 2, pick(U32.is_eq(level, 1), 4, 0))), 3)

# CRC32 and ISIZE (the size mod 2^32), each little-endian
def trailer(ob: Words.Sink, +crc: U32, +size: U32) -> Words.Sink:
  Words.put_le32(Words.put_le32(ob, crc), size)
