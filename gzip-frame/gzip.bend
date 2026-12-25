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
import ./head.bend as Gzh
import ./reader.bend as Rr
import ./drive.bend as Dr
import ../u64/u64.bend as U64

def pick(c: Bool, a: U32, b: U32) -> U32:
  match c:
    case True{}:
      a
    case False{}:
      b

# the deflate stream's offset from the flags byte
def gz_body(r: Array<U32> & U32, +n: U32) -> Array<U32> & U32:
  (a, flg) = r
  +f = flg
  Gzh.skip_n(Gzh.skip_nul(Gzh.skip_nul(Gzh.skip_extra((a, 10), U32.is_ne((f .&. 4 : U32), 0)), n, U32.is_ne((f .&. 8 : U32), 0)), n, U32.is_ne((f .&. 16 : U32), 0)), 2, U32.is_ne((f .&. 2 : U32), 0))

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
  wk_hcv(Gzh.hcrc_at(a, pos, qq), out, qq, at, n, chk)

def wk_magic(r: Array<U32> & Bool, out: Array<U32>, +pos: U32, +at: U32, +n: U32, chk: Bool) -> Wk:
  (a, ok) = r
  match ok:
    case True{}:
      wk_hdr(Gzh.gz_body_at(a, pos, n), out, pos, at, n, chk)
    case False{}:
      WbadData{}

def wk_at(done: Bool, a: Array<U32>, out: Array<U32>, +pos: U32, +at: U32, +n: U32, chk: Bool) -> Wk:
  match done:
    case True{}:
      Wend{a, out, at}
    case False{}:
      wk_magic(Gzh.magic_at(a, pos), out, pos, at, n, chk)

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

# Over the one-pass reader
# ------------------------
# decode_verified runs the reader (reader.bend's source, gs_*) over the
# file as drive.bend's Dr.run(4 n + 2^20, z, [], 18n, 2^20, 18n) drives it:
# input windows of 2^20 bytes (cin = 2^20, din = d = 18), each fill
# answered from the file's array, every output window handed back with all
# but its last 32 KiB dropped. So every check the reader makes applies
# (RFC 1952 per member: header, CRC16, deflate data, CRC32, ISIZE). The
# output windows' new bytes are copied, at their offsets, into one array:
# sized at first by the last ISIZE when that can be the whole output (at
# most 2^30, and at most 1032 n + 258: a gzip file of n bytes decodes to
# no more), grown when a window would pass its end. Output past 2^30 bytes
# is GzBadData, as before.

# a copy from one array to another, as Dr.put_bytes writes bytes
type Cp is Type:
  Cp{src: Array<U32>, dst: Array<U32>}

def cb_put(r: Array<U32> & U32, dst: Array<U32>, +j: U32) -> Cp:
  (src, b) = r
  +bb = b
  Cp{src, Dr.put_byte(Array.get(U32, dst, (j >> 2n : U32)), (j >> 2n : U32), ((j .&. 3) << 3n : U32), bb)}

# k bytes of src from byte i into dst from byte j, one at a time
def cp_bytes(k: Nat, c: Cp, +i: U32, +j: U32) -> Cp:
  match k, c:
    case 0n, r:
      r
    case 1n+p, Cp{src, dst}:
      cp_bytes(p, cb_put(Words.byte_at(src, i), dst, j), (i + 1 : U32), (j + 1 : U32))

# Dr.put_byte's word w with byte sh / 8 of x (as Words.byte_at reads it)
# put in at bit sh
def pbv(+w: U32, +sh: U32, +x: U32) -> U32:
  ((w .&. (U32.shln(255, U32.to_nat(sh)) .^. 4294967295)) .|. U32.shln(((U32.shrn(x, U32.to_nat(sh)) .&. 255 : U32) .&. 255 : U32), U32.to_nat(sh)) : U32)

# a word of dst whose four bytes all come from the word x: what four
# put_bytes leave, with one read and one write
def cw_val(+w: U32, +x: U32) -> U32:
  pbv(pbv(pbv(pbv(w, 0, x), 8, x), 16, x), 24, x)

def cw_put(r: Array<U32> & U32, src: Array<U32>, +q: U32, +x: U32) -> Cp:
  (dst, w) = r
  +ww = w
  Cp{src, Array.set(U32, dst, q, cw_val(ww, x))}

def cw_got(r: Array<U32> & U32, dst: Array<U32>, +j: U32) -> Cp:
  (src, x) = r
  +xx = x
  cw_put(Array.get(U32, dst, (j >> 2n : U32)), src, (j >> 2n : U32), xx)

# k words: bytes i .. i + 4k - 1 into j .. j + 4k - 1, i and j words
def cp_words(k: Nat, c: Cp, +i: U32, +j: U32) -> Cp:
  match k, c:
    case 0n, r:
      r
    case 1n+p, Cp{src, dst}:
      cp_words(p, cw_got(Array.get(U32, src, (i >> 2n : U32)), dst, j), (i + 4 : U32), (j + 4 : U32))

# i and j alike mod 4: h bytes to j's next word, words, the bytes left
def cp_al(c: Cp, +i: U32, +j: U32, +k: U32, +h: U32) -> Cp:
  +w = ((k - h : U32) >> 2n : U32)
  +i2 = (i + h : U32)
  +j2 = (j + h : U32)
  cp_bytes(U32.to_nat(((k - h : U32) .&. 3 : U32)), cp_words(U32.to_nat(w), cp_bytes(U32.to_nat(h), c, i, j), i2, j2), (i2 + (w << 2n) : U32), (j2 + (w << 2n) : U32))

def copy_if(al: Bool, c: Cp, +i: U32, +j: U32, +k: U32) -> Cp:
  match al:
    case True{}:
      +g = ((4 - (j .&. 3) : U32) .&. 3 : U32)
      cp_al(c, i, j, k, pick(U32.is_lt(k, g), k, g))
    case False{}:
      cp_bytes(U32.to_nat(k), c, i, j)

# k bytes of src from byte i into dst from byte j (Dr.put_bytes of them)
def copy(c: Cp, +i: U32, +j: U32, +k: U32) -> Cp:
  copy_if(U32.is_eq((i .&. 3 : U32), (j .&. 3 : U32)), c, i, j, k)

def cp_dst(c: Cp) -> Array<U32>:
  match c:
    case Cp{src, dst}:
      dst

# the output array and its depth
type Og is Type:
  Og{a: Array<U32>, d: Nat}

# the output array grown, when a window ends at byte e: to depth
# depth_for(e / 4 + 3), its first pe bytes copied, if that is deeper
def dv_grow(less: Bool, out: Array<U32>, +d: Nat, +d2: Nat, +pe: U32) -> Og:
  match less:
    case True{}:
      Og{cp_dst(copy(Cp{out, Array.new(U32, d2, 0)}, 0, 0, pe)), d2}
    case False{}:
      Og{out, d}

# between the reader's requests: the request, the file's array, the output
# array (of depth d), the next window's offset in the output, the bytes of
# the output copied so far (pe); or the result
type Dvs is Type:
  DvQ{q: Rr.Gq, inp: Array<U32>, out: Array<U32>, d: Nat, base: U64.U64, pe: U32}
  DvEnd{g: Gv}

def dv_bad(st: Rr.Rs) -> Dvs:
  match st:
    case Rr.RBadCrc{}:
      DvEnd{GzBadCrc{}}
    case Rr.RBadSize{}:
      DvEnd{GzBadSize{}}
    case _:
      DvEnd{GzBadData{}}

# a window's new bytes copied: the end (the last window, eof: the output
# is its e bytes), or the window back with all but its last 32 KiB dropped
def dv_next(eof: Bool, c: Cp, s: Rr.Gs, inp: Array<U32>, +d: Nat, +base: U64.U64, +m: U32, +e: U32, +pe: U32) -> Dvs:
  match eof, c:
    case True{}, Cp{w, out}:
      DvEnd{GzOk{out, e}}
    case False{}, Cp{w, out}:
      +dr = Rr.drop_for(m, 4294967295)
      DvQ{Rr.gs_next(w, s, dr), inp, out, d, U64.add_u32(base, dr), pe}

# the window's m bytes at base b (ending at e) copied from the byte pe
# copied so far (the bytes before are in already)
def dv_put(g: Og, w: Array<U32>, +m: U32, eof: Bool, s: Rr.Gs, inp: Array<U32>, +base: U64.U64, +b: U32, +e: U32, +pe: U32) -> Dvs:
  match g:
    case Og{out, d}:
      +k = pick(U32.is_le(pe, e), (e - pe : U32), 0)
      dv_next(eof, copy(Cp{w, out}, (pe - b : U32), pe, k), s, inp, d, base, m, e, (pe + k : U32))

# a window of m bytes at base; refused past 2^30 bytes of output
def dv_win(ok: Bool, w: Array<U32>, +m: U32, eof: Bool, s: Rr.Gs, inp: Array<U32>, out: Array<U32>, +d: Nat, +base: U64.U64, +pe: U32) -> Dvs:
  match ok:
    case True{}:
      +b = U64.low(base)
      +e = (b + m : U32)
      +d2 = Words.depth_for(((e >> 2n) + 3 : U32))
      dv_put(dv_grow(Nat.is_lt(d, d2), out, d, d2, pe), w, m, eof, s, inp, base, b, e, pe)
    case False{}:
      DvEnd{GzBadData{}}

def dv_fed(c: Cp, s: Rr.Gs, +start: U32, +k: U32, out: Array<U32>, +d: Nat, +base: U64.U64, +pe: U32) -> Dvs:
  match c:
    case Cp{inp, w}:
      DvQ{Rr.gs_fed(w, start, k, s), inp, out, d, base, pe}

# one request answered: a window copied out, a fill from the file (of n
# bytes: the bytes it has from off, up to k), a yield, or damage
def dv_step(q: Rr.Gq, inp: Array<U32>, out: Array<U32>, +d: Nat, +base: U64.U64, +pe: U32, +n: U32) -> Dvs:
  match q:
    case Rr.GWin{w, m, eof, s}:
      +mm = m
      dv_win(U64.le(U64.add_u32(base, mm), U64.from_u32(1073741824)), w, mm, eof, s, inp, out, d, base, pe)
    case Rr.GFill{w, off, start, k, s}:
      +st = start
      +kk = k
      +o = off
      dv_fed(copy(Cp{inp, w}, U64.low(o), st, U64.clamp(U64.sub_sat(U64.from_u32(n), o), kk)), s, st, kk, out, d, base, pe)
    case Rr.GYield{s}:
      DvQ{Rr.gs_go(s), inp, out, d, base, pe}
    case Rr.GBad{st}:
      dv_bad(st)

def dv_go(fuel: Nat, st: Dvs, +n: U32) -> Gv:
  match fuel, st:
    case k, DvEnd{g}:
      g
    case 0n, DvQ{q, inp, out, d, base, pe}:
      GzBadData{}
    case 1n+f, DvQ{q, inp, out, d, base, pe}:
      +dd = d
      +b = base
      +p = pe
      dv_go(f, dv_step(q, inp, out, dd, b, p, n), n)

# 2^k
def p2(k: Nat) -> Nat:
  match k:
    case 0n:
      1n
    case 1n+j:
      Nat.double(p2(j))

# 4x + 2^k; the split on x keeps it folded while x is unknown, so a proof
# never unfolds 2^20
def dv_fuel_at(x: Nat, +k: Nat) -> Nat:
  match x:
    case 0n:
      p2(k)
    case 1n+p:
      Nat.add(Nat.mul(4n, 1n+p), p2(k))

# the drive's fuel: 4 steps a byte of input and 2^20 more
def dv_fuel(+n: U32) -> Nat:
  dv_fuel_at(U32.to_nat(n), 20n)

def dv_begin(c: Cp, +n: U32, +k0: U32, +d: Nat) -> Gv:
  match c:
    case Cp{a, w}:
      dv_go(dv_fuel(n), DvQ{Rr.gs_start(w, k0, U64.from_u32(n), 1048576), a, Array.new(U32, d, 0), d, U64.zero(), 0}, n)

# the first input window: the file's first k0 bytes (all of it, or
# 2^20 - 16); the output array sized by the last ISIZE when that can be
# the output's size
def dv_start(r: Array<U32> & U32, +n: U32) -> Gv:
  (a, isize) = r
  +s = isize
  +cap = pick(U32.is_lt(n, 1040000), ((n * 1032) + 258 : U32), 1073741824)
  +d = Words.depth_for(((pick(U32.is_le(s, 1073741824) && U32.is_le(s, cap), s, 0) >> 2n) + 3 : U32))
  +k0 = U64.clamp(U64.from_u32(n), (1048576 - 16 : U32))
  dv_begin(copy(Cp{a, Array.new(U32, 18n, 0)}, 0, 0, k0), n, k0, d)

def decode_verified(a: Array<U32>, +n: U32) -> Gv:
  dv_start(Words.le32_at(a, (n - 4 : U32)), n)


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
