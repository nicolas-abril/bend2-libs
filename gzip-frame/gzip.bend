# gralha-gzip-frame: the RFC 1952 gzip container around gralha-deflate.
# is_gzip checks the magic, decode inflates a whole member (sized by its
# ISIZE trailer), header and trailer frame a stream that is written in
# pieces, and write compresses a whole packed buffer into an open file.
# decode_verified reads a whole file of one or more members, each checked
# against its own CRC32 and ISIZE.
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

# decode, verified: the decoded bytes of every member and their count,
# when each member's CRC-32 is its trailer's CRC32 and its count (mod 2^32)
# its ISIZE; otherwise which check failed (a member's CRC is checked
# before its size), or GzBadData: no gzip member where one must start
type Gv is Type:
  GzOk{a: Array<U32>, n: U32}
  GzBadCrc{}
  GzBadSize{}
  GzBadData{}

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


# whether the check passed
def passed(g: Gv) -> Bool:
  match g:
    case GzOk{a, n}:
      True{}
    case GzBadCrc{}:
      False{}
    case GzBadSize{}:
      False{}
    case GzBadData{}:
      False{}

# the magic 1f 8b
def gz_magic(r: Array<U32> & U32) -> Array<U32> & Bool:
  (a, w) = r
  (a, U32.is_eq((w .&. 65535 : U32), 35615))

def is_gzip(a: Array<U32>) -> Array<U32> & Bool:
  gz_magic(Words.le32_at(a, 0))

# Members
# -------
# A gzip file is one or more members end to end (RFC 1952 2.2), read as
# gzip, pigz, bsdtar and GNU tar read them: every member's bytes, in order.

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

# the deflate stream at byte pos of the n bytes of a, inflated into out
# from its byte at; the fuel bounds a block's symbols by cap + 1024 =
# 2^32 - 1, past any member's
def gz_inf(a: Array<U32>, +pos: U32, +n: U32, out: Array<U32>, +at: U32) -> Deflate.Inf:
  Deflate.blocks(1n+U32.to_nat(n), Deflate.Inf{Deflate.Br{a, pos, n, 0, 0}, out, 4294966271, at, False{}})

# an inflate's end: the input, the output and its count, and the byte
# where the deflate stream ended (the reader's byte, less the whole bytes
# its bit buffer holds)
type Fin is Type:
  Fin{a: Array<U32>, out: Array<U32>, at: U32, end: U32}

def fin_br(br: Deflate.Br, out: Array<U32>, +at: U32) -> Fin:
  match br:
    case Deflate.Br{a, pos, n, buf, cnt}:
      +p = pos
      +c = cnt
      Fin{a, out, at, (p - (c >> 3n) : U32)}

def fin(st: Deflate.Inf) -> Fin:
  match st:
    case Deflate.Inf{br, out, cap, at, last}:
      +t = at
      fin_br(br, out, t)

# Member by member: a walk over the members from byte 0, each inflated
# from its deflate data into out at the count so far, its ISIZE checked
# against its size, the sizes' sum against 2^30, and (chk) its CRC32
# against its bytes; the walk ends where the input does. It runs twice:
# first into a one-word array, which changes neither where a stream ends
# nor how much it writes, for the total; then into one array of that
# size, every member at its offset, checking the CRCs.
type Wk is Type:
  Wgo{a: Array<U32>, out: Array<U32>, pos: U32, at: U32}
  Wend{a: Array<U32>, out: Array<U32>, at: U32}
  WbadCrc{}
  WbadSize{}
  WbadData{}

def wk_crc_ok(ok: Bool, a: Array<U32>, out: Array<U32>, +e: U32, +t: U32) -> Wk:
  match ok:
    case True{}:
      Wgo{a, out, (e + 8 : U32), t}
    case False{}:
      WbadCrc{}

def wk_crc(r: Array<U32> & U32, r2: Array<U32> & U32, +e: U32, +t: U32) -> Wk:
  (a, crc) = r
  (out, c) = r2
  +cc = c
  +cr = crc
  wk_crc_ok(U32.is_eq(cc, cr), a, out, e, t)

def wk_chk(chk: Bool, a: Array<U32>, out: Array<U32>, +at: U32, +m: U32, +e: U32, +t: U32) -> Wk:
  match chk:
    case False{}:
      Wgo{a, out, (e + 8 : U32), t}
    case True{}:
      wk_crc(Words.le32_at(a, e), Crc32.fast(out, at, m, 0), e, t)

def wk_fits(sz: Bool, fits: Bool, chk: Bool, a: Array<U32>, out: Array<U32>, +at: U32, +m: U32, +e: U32, +t: U32) -> Wk:
  match sz, fits:
    case False{}, k:
      WbadSize{}
    case True{}, False{}:
      WbadData{}
    case True{}, True{}:
      wk_chk(chk, a, out, at, m, e, t)

def wk_trl(r: Array<U32> & U32, out: Array<U32>, +at: U32, +m: U32, +e: U32, chk: Bool) -> Wk:
  (a, isize) = r
  +s = isize
  +t = (at + m : U32)
  wk_fits(U32.is_eq(s, m), U32.is_le(m, 1073741824) && U32.is_le(t, 1073741824), chk, a, out, at, m, e, t)

def wk_fin(fi: Fin, +at: U32, chk: Bool) -> Wk:
  match fi:
    case Fin{a, out, k, e}:
      +kk = k
      +ee = e
      wk_trl(Words.le32_at(a, (ee + 4 : U32)), out, at, (kk - at : U32), ee, chk)

def wk_body(r: Array<U32> & U32, out: Array<U32>, +at: U32, +n: U32, chk: Bool) -> Wk:
  (a, q) = r
  +qq = q
  wk_fin(fin(gz_inf(a, qq, n, out, at)), at, chk)

def wk_hcv(r: Array<U32> & Bool, out: Array<U32>, +q: U32, +at: U32, +n: U32, chk: Bool) -> Wk:
  (a, ok) = r
  match ok:
    case True{}:
      wk_body((a, q), out, at, n, chk)
    case False{}:
      WbadData{}

def wk_hdr(r: Array<U32> & U32, out: Array<U32>, +pos: U32, +at: U32, +n: U32, chk: Bool) -> Wk:
  (a, q) = r
  +qq = q
  wk_hcv(hcrc_at(a, pos, qq), out, qq, at, n, chk)

def wk_magic(r: Array<U32> & Bool, out: Array<U32>, +pos: U32, +at: U32, +n: U32, chk: Bool) -> Wk:
  (a, ok) = r
  match ok:
    case True{}:
      wk_hdr(gz_body_at(a, pos, n), out, pos, at, n, chk)
    case False{}:
      WbadData{}

def wk_at(done: Bool, a: Array<U32>, out: Array<U32>, +pos: U32, +at: U32, +n: U32, chk: Bool) -> Wk:
  match done:
    case True{}:
      Wend{a, out, at}
    case False{}:
      wk_magic(magic_at(a, pos), out, pos, at, n, chk)

def walk(fuel: Nat, st: Wk, +n: U32, +chk: Bool) -> Wk:
  match fuel:
    case 0n:
      st
    case 1n+f:
      match st:
        case Wgo{a, out, pos, at}:
          +p = pos
          +t = at
          walk(f, wk_at(U32.is_eq(p, n), a, out, p, t, n, chk), n, chk)
        case Wend{a, out, at}:
          Wend{a, out, at}
        case WbadCrc{}:
          WbadCrc{}
        case WbadSize{}:
          WbadSize{}
        case WbadData{}:
          WbadData{}

def dm_two(st: Wk) -> Gv:
  match st:
    case Wgo{a, out, pos, at}:
      GzBadData{}
    case Wend{a, out, at}:
      GzOk{out, at}
    case WbadCrc{}:
      GzBadCrc{}
    case WbadSize{}:
      GzBadSize{}
    case WbadData{}:
      GzBadData{}

def dm_one(st: Wk, +n: U32) -> Gv:
  match st:
    case Wgo{a, out, pos, at}:
      GzBadData{}
    case Wend{a, out, at}:
      +t = at
      dm_two(walk(1n+U32.to_nat(n), Wgo{a, Array.new(U32, Words.depth_for(((t >> 2n) + 3 : U32)), 0), 0, 0}, n, True{}))
    case WbadCrc{}:
      GzBadCrc{}
    case WbadSize{}:
      GzBadSize{}
    case WbadData{}:
      GzBadData{}

def dm(a: Array<U32>, +n: U32) -> Gv:
  dm_one(walk(1n+U32.to_nat(n), Wgo{a, Array.new(U32, 0n, 0), 0, 0}, n, False{}), n)

# One member: the deflate data inflated into an array sized by the last
# ISIZE; the stream ending 8 bytes before the end, the file is that one
# member, checked against its trailer. Otherwise member by member (dm).

def dv_check(r: Array<U32> & U32, out: Array<U32>, +m: U32, +isize: U32) -> Gv:
  (a, crc) = r
  +c = crc
  gv_crc(Crc32.fast(out, 0, m, 0), m, c, isize)

def dv_one(one: Bool, a: Array<U32>, out: Array<U32>, +m: U32, +n: U32, +isize: U32) -> Gv:
  match one:
    case True{}:
      dv_check(Words.le32_at(a, (n - 8 : U32)), out, m, isize)
    case False{}:
      dm(a, n)

def dv_fin(f: Fin, +n: U32, +isize: U32) -> Gv:
  match f:
    case Fin{a, out, m, e}:
      +mm = m
      +ee = e
      dv_one(U32.is_eq(ee, (n - 8 : U32)), a, out, mm, n, isize)

def dv_body(r: Array<U32> & U32, +n: U32, +isize: U32) -> Gv:
  (a, q) = r
  +qq = q
  dv_fin(fin(gz_inf(a, qq, n, Array.new(U32, Words.depth_for(((isize >> 2n) + 3 : U32)), 0), 0)), n, isize)

# an ISIZE past 2^30 is no output this decoder accepts (the walk refuses
# it): the walk then, not an array of that size (bytes after the last
# member, read as its ISIZE, could ask for 4 GiB)
def dv_hcv(r: Array<U32> & Bool, +q: U32, +n: U32, +isize: U32) -> Gv:
  (a, ok) = r
  match ok:
    case True{}:
      dv_body((a, q), n, isize)
    case False{}:
      GzBadData{}

def dv_hdr(r: Array<U32> & U32, +n: U32, +isize: U32) -> Gv:
  (a, q) = r
  +qq = q
  dv_hcv(hcrc_at(a, 0, qq), qq, n, isize)

def dv_sized(ok: Bool, a: Array<U32>, +n: U32, +isize: U32) -> Gv:
  match ok:
    case True{}:
      dv_hdr(gz_body_at(a, 0, n), n, isize)
    case False{}:
      dm(a, n)

def dv_size(r: Array<U32> & U32, +n: U32) -> Gv:
  (a, isize) = r
  +s = isize
  dv_sized(U32.is_le(s, 1073741824), a, n, s)

def dv_magic(r: Array<U32> & Bool, +n: U32) -> Gv:
  (a, ok) = r
  match ok:
    case True{}:
      dv_size(Words.le32_at(a, (n - 4 : U32)), n)
    case False{}:
      GzBadData{}

def decode_verified(a: Array<U32>, +n: U32) -> Gv:
  dv_magic(magic_at(a, 0), n)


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
