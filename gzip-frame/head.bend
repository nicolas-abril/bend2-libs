# gralha-gzip-frame: a gzip member's header, read from a packed array: its
# start (magic_at: the magic, CM 8, FLG's reserved bits clear), where its
# deflate data starts (gz_body_at: past FEXTRA, FNAME, FCOMMENT, FHCRC as
# FLG says) and its CRC16 (hcrc_at; hc_run, a header read in pieces).
# gzip.bend (the whole-file decoders) and reader.bend (the one-pass
# reader) both use them.
import Base
import ../byte-words/words.bend as Words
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

# a member's first four bytes, as zlib and gzip(1) check them: the magic
# 1f 8b, CM 8 (deflate), and FLG's reserved bits 5 - 7 clear
def gz_head(r: Array<U32> & U32) -> Array<U32> & Bool:
  (a, w) = r
  +v = w
  (a, Bool.and(U32.is_eq((v .&. 65535 : U32), 35615), Bool.and(U32.is_eq(((v >> 16n : U32) .&. 255 : U32), 8), U32.is_lt(((v >> 24n : U32) .&. 255 : U32), 32))))

# a member's start at byte p: its magic, CM and reserved flags (gz_head;
# is_gzip, the format's detection, looks at the magic only)
def magic_at(a: Array<U32>, +p: U32) -> Array<U32> & Bool:
  gz_head(Words.le32_at(a, p))

# the deflate stream's offset, for the member at byte p
def gz_body_from(r: Array<U32> & U32, +p: U32, +n: U32) -> Array<U32> & U32:
  (a, flg) = r
  +f = flg
  skip_n(skip_nul(skip_nul(skip_extra((a, (p + 10 : U32)), U32.is_ne((f .&. 4 : U32), 0)), n, U32.is_ne((f .&. 8 : U32), 0)), n, U32.is_ne((f .&. 16 : U32), 0)), 2, U32.is_ne((f .&. 2 : U32), 0))

def gz_body_at(a: Array<U32>, +p: U32, +n: U32) -> Array<U32> & U32:
  gz_body_from(Words.byte_at(a, (p + 3 : U32)), p, n)

# FHCRC (RFC 1952 2.3.1): the CRC16 is the two low bytes of the CRC-32 of
# the header's bytes before it, least significant first. hc_ne: b is not
# byte j (0 or 1) of le16(crc & 65535)
def hc_ne(+b: U32, +j: U32, +crc: U32) -> Bool:
  +e = (crc .&. 65535 : U32)
  U32.is_ne(b, pick(U32.is_eq(j, 0), (e .&. 255 : U32), ((e >> 8n : U32) .&. 255 : U32)))

# a header's CRC so far and whether a CRC16 byte read disagreed with it
# (bad: 0 none, else 1)
type Hc is Type:
  Hc{a: Array<U32>, crc: U32, bad: U32}

def hc_byte(r: Array<U32> & U32, +j: U32, +crc: U32, +bad: U32) -> Hc:
  (a, b) = r
  +bb = b
  Hc{a, crc, pick(hc_ne(bb, j, crc), 1, bad)}

# k of the CRC16's bytes from byte j of it, at s, checked
def hc_chk(k: Nat, h: Hc, +s: U32, +j: U32) -> Hc:
  match k, h:
    case 0n, r:
      r
    case 1n+i, Hc{a, crc, bad}:
      hc_chk(i, hc_byte(Words.byte_at(a, s), j, crc, bad), (s + 1 : U32), (j + 1 : U32))

def hc_crc(r: Array<U32> & U32, +s: U32, +g0: U32, +g1: U32, +bad: U32) -> Hc:
  (a, c) = r
  +cc = c
  hc_chk(U32.to_nat((g1 - g0 : U32)), Hc{a, cc, bad}, s, g0)

# a header read in pieces: its hb bytes from p into the CRC (after crc),
# then the CRC16's bytes g0 .. g1 - 1 at p + hb checked against it
def hc_run(a: Array<U32>, +p: U32, +hb: U32, +g0: U32, +g1: U32, +crc: U32, +bad: U32) -> Hc:
  hc_crc(Crc32.fast(a, p, hb, crc), (p + hb : U32), g0, g1, bad)

def hc_ok(h: Hc) -> Array<U32> & Bool:
  match h:
    case Hc{a, crc, bad}:
      (a, U32.is_eq(bad, 0))

def hc_if(on: Bool, a: Array<U32>, +p: U32, +q: U32) -> Array<U32> & Bool:
  match on:
    case True{}:
      hc_ok(hc_run(a, p, ((q - 2 : U32) - p : U32), 0, 2, 0, 0))
    case False{}:
      (a, True{})

def hc_flg(r: Array<U32> & U32, +p: U32, +q: U32) -> Array<U32> & Bool:
  (a, f) = r
  +ff = f
  hc_if(U32.is_ne((ff .&. 2 : U32), 0), a, p, q)

# the member at byte p whose deflate data starts at q (gz_body_at): its
# header's CRC16 right, or no FHCRC
def hcrc_at(a: Array<U32>, +p: U32, +q: U32) -> Array<U32> & Bool:
  hc_flg(Words.byte_at(a, (p + 3 : U32)), p, q)
