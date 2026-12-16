# gralha-ustar: POSIX ustar archives over gralha-byte-words. header builds
# a member's 512-byte header; Tm, Gsrc and Bt describe the archive as a
# source of bounded batches (for a compressor, or a writer); header_at
# reads the header at an offset of an archive held in memory. This file
# does no IO: io.bend adds the file effects (manifest, fill,
# create_stream, walk, list_file). Regular files only: mode 0644, uid and
# gid 0, mtime 0. A member's size is a U64 (gralha-u64): any size below
# 2^64, with a pax size record past the ustar field's 8 GiB.
import Base
import ../byte-words/words.bend as Words
import ../u64/u64.bend as U64

# Bytes and strings
# -----------------

def b2u(b: Bool) -> U32:
  match b:
    case False{}:
      0
    case True{}:
      1

def pick(c: Bool, a: U32, b: U32) -> U32:
  match c:
    case True{}:
      a
    case False{}:
      b

def slen(s: String, +acc: U32) -> U32:
  match s:
    case SNil{}:
      acc
    case SCon{h, t}:
      slen(t, (acc + 1 : U32))

# reverse onto acc
def srev(s: String, acc: String) -> String:
  match s:
    case SNil{}:
      acc
    case SCon{h, t}:
      srev(t, SCon{h, acc})

def sdrop(n: Nat, s: String) -> String:
  match n, s:
    case 0n, rest:
      rest
    case 1n+p, SNil{}:
      SNil{}
    case 1n+p, SCon{h, t}:
      sdrop(p, t)

# the first n bytes, reversed onto acc
def stake_rev(n: Nat, s: String, acc: String) -> String:
  match n, s:
    case 0n, rest:
      acc
    case 1n+p, SNil{}:
      acc
    case 1n+p, SCon{h, t}:
      stake_rev(p, t, SCon{h, acc})

def stake(n: Nat, s: String) -> String:
  srev(stake_rev(n, s, ""), "")

# the first n bytes and the rest
def split_at(n: Nat, s: String, acc: String) -> String & String:
  match n, s:
    case 0n, rest:
      (srev(acc, ""), rest)
    case 1n+p, SNil{}:
      (srev(acc, ""), "")
    case 1n+p, SCon{h, t}:
      split_at(p, t, SCon{h, acc})

# reverse onto acc, counting
def srev_len(s: String, acc: String, +n: U32) -> String & U32:
  match s:
    case SNil{}:
      (acc, n)
    case SCon{h, t}:
      srev_len(t, SCon{h, acc}, (n + 1 : U32))

# n copies of byte c in front of s
def sfill(n: Nat, +c: U32, s: String) -> String:
  match n:
    case 0n:
      s
    case 1n+p:
      sfill(p, c, SCon{Chr{c}, s})

# s's byte count, counted up to k at most: a count that cannot wrap (slen
# wraps at 2^32 bytes), for the tests that decide a header's layout
def scap(k: Nat, s: String, +acc: U32) -> U32:
  match k, s:
    case 0n, r:
      acc
    case 1n+p, SNil{}:
      acc
    case 1n+p, SCon{h, t}:
      scap(p, t, (acc + 1 : U32))

# s cut or NUL-padded to exactly n bytes
def field(+n: U32, +s: String) -> String:
  +len = scap(U32.to_nat(n), s, 0)
  stake(U32.to_nat(n), s) ++ sfill(U32.to_nat((n - pick(U32.is_lt(len, n), len, n) : U32)), 0, "")

# the head byte, 0 on empty
def head(s: String) -> U32:
  match s:
    case SNil{}:
      0
    case SCon{Chr{c}, t}:
      c

def head_is(s: String, +c: U32) -> Bool:
  U32.is_eq(head(s), c)

def head_digit(s: String) -> Bool:
  +c = head(s)
  (c >= 48 : U32) && (c <= 55 : U32)

# the bytes of s up to the first NUL; nul says whether s starts with one
def cstr(s: String, acc: String, nul: Bool) -> String:
  match s, nul:
    case rest, True{}:
      srev(acc, "")
    case SNil{}, False{}:
      srev(acc, "")
    case SCon{h, t}, False{}:
      +t2 = t
      cstr(t2, SCon{h, acc}, head_is(t2, 0))

# the byte at position i, 0 past the end
def sat(s: String, i: Nat) -> U32:
  match s, i:
    case SNil{}, k:
      0
    case SCon{Chr{c}, t}, 0n:
      c
    case SCon{h, t}, 1n+p:
      sat(t, p)

# n digits of v in octal, least significant first, in front of tail
def octal(n: Nat, +v: U32, tail: String) -> String:
  match n:
    case 0n:
      tail
    case 1n+p:
      octal(p, (v / 8 : U32), SCon{Chr{(48 + v % 8 : U32)}, tail})

# an octal field read while digits last; digit says whether s starts with one
def unoctal(s: String, +acc: U32, digit: Bool) -> U32:
  match s, digit:
    case rest, False{}:
      acc
    case SNil{}, True{}:
      acc
    case SCon{Chr{c}, t}, True{}:
      +t2 = t
      unoctal(t2, (acc * 8 + (c - 48) : U32), head_digit(t2))

def ssum(s: String, +acc: U32) -> U32:
  match s:
    case SNil{}:
      acc
    case SCon{Chr{c}, t}:
      ssum(t, (acc + c : U32))

def all_zero(s: String, ok: Bool) -> Bool:
  match s:
    case SNil{}:
      ok
    case SCon{Chr{c}, t}:
      all_zero(t, ok && U32.is_eq(c, 0))

def le32(+v: U32) -> String:
  SCon{Chr{(v .&. 255 : U32)}, SCon{Chr{((v >> 8n) .&. 255 : U32)}, SCon{Chr{((v >> 16n) .&. 255 : U32)}, SCon{Chr{(v >> 24n : U32)}, ""}}}}

# Tar
# ---
# ustar: a 512-byte header, the data, NUL padding to 512, and two zero
# blocks at the end. Regular files only: mode 0644, uid and gid 0, mtime 0.
# Every entry starts at a multiple of 512, so a member's words go into
# the archive aligned.

# the padding after n bytes (a U32 count)
def pad32(+n: U32) -> U32:
  ((512 - n % 512) % 512 : U32)

# the padding after a member of size n: 512 divides 2^32, so the low word
# decides
def padding(+n: U64.U64) -> U32:
  pad32(U64.low(n))

# Sizes
# -----
# A size field is 12 bytes. bsdtar's pax format writes, and so does this
# file: below 8 GiB (2^33) 11 octal digits and a NUL; below 64 GiB (2^36)
# 12 octal digits and no terminator; past that base-256 (byte 0x80, then
# the size in 11 bytes, most significant first). From 8 GiB on, a pax
# record "size=" (decimal) gives the size too, and readers read that.

# x / d and x % d, for d from 1 to 2^16: the high word divided by d, then
# its remainder and the low word, one Nat below d * 2^32 (so below 2^48: a
# Nat at run time), divided by d
def divt(+hi: U32, +lo: U32, +d: U32) -> Nat:
  Nat.add(U64.up(32n, U32.to_nat((hi % d : U32))), U32.to_nat(lo))

def divq(x: U64.U64, +d: U32) -> U64.U64:
  match x:
    case U64.U64{+hi, +lo}:
      U64.U64{(hi / d : U32), U32.from_nat(Nat.div(divt(hi, lo, d), U32.to_nat(d)))}

def divr(x: U64.U64, +d: U32) -> U32:
  match x:
    case U64.U64{+hi, +lo}:
      U32.from_nat(Nat.mod(divt(hi, lo, d), U32.to_nat(d)))

# k digits of v in base b (8 or 10), least significant first, in front of
# tail
def digs(k: Nat, +v: U64.U64, +b: U32, tail: String) -> String:
  match k:
    case 0n:
      tail
    case 1n+p:
      digs(p, divq(v, b), b, SCon{Chr{(48 + divr(v, b) : U32)}, tail})

# v in decimal, in front of tail, a digit a step until the quotient is 0
# (stop; 64 steps reach it: each at least halves v, below 2^64)
def decs(fuel: Nat, stop: Bool, +v: U64.U64, tail: String) -> String:
  match fuel, stop:
    case f, True{}:
      tail
    case 0n, False{}:
      tail
    case 1n+p, False{}:
      +q = divq(v, 10)
      decs(p, U64.is_zero(q), q, SCon{Chr{(48 + divr(v, 10) : U32)}, tail})

def dec64(+v: U64.U64) -> String:
  decs(64n, False{}, v, "")

# a word's four bytes, most significant first, in front of tail
def be32(+v: U32, tail: String) -> String:
  SCon{Chr{(v / 16777216 % 256 : U32)}, SCon{Chr{(v / 65536 % 256 : U32)}, SCon{Chr{(v / 256 % 256 : U32)}, SCon{Chr{(v % 256 : U32)}, tail}}}}

# below 2^32 the 11 digits are U32's octal; then below 2^33 the U64's;
# then 12 digits; then base-256
def size_if(w: Bool, small: Bool, mid: Bool, +size: U64.U64) -> String:
  match w, small, mid:
    case True{}, s, m:
      octal(11n, U64.low(size), "\0")
    case False{}, True{}, m:
      digs(11n, size, 8, "\0")
    case False{}, False{}, True{}:
      digs(12n, size, 8, "")
    case False{}, False{}, False{}:
      SCon{Chr{128}, SCon{Chr{0}, SCon{Chr{0}, SCon{Chr{0}, be32(U64.high(size), be32(U64.low(size), ""))}}}}

# the size field (12 bytes)
def size_field(+size: U64.U64) -> String:
  +h = U64.high(size)
  size_if(U32.is_zero(h), U32.is_lt(h, 2), U32.is_lt(h, 16), size)

# a size the ustar field cannot hold (8 GiB or more): it goes in a pax
# record
def big_size(+size: U64.U64) -> Bool:
  Bool.not(U32.is_lt(U64.high(size), 2))

# a header of type t ("0" a regular file, "x" a pax extended header)
def header_t(+t: String, name: String, +size: U64.U64) -> String:
  +h = field(100, name) ++ "0000644" ++ "\0" ++ "0000000" ++ "\0" ++ "0000000" ++ "\0"
    ++ size_field(size) ++ octal(11n, 0, "\0") ++ "        " ++ t ++ field(100, "")
    ++ "ustar" ++ "\0" ++ "00" ++ field(32, "") ++ field(32, "") ++ "0000000" ++ "\0" ++ "0000000" ++ "\0"
    ++ field(155, "") ++ field(12, "")
  stake(148n, h) ++ octal(6n, ssum(h, 0), "\0 ") ++ sdrop(156n, h)

def header(name: String, +size: U64.U64) -> String:
  header_t("0", name, size)

# Pax records
# -----------
# A name over 100 bytes, or one that starts with gzip's magic 1f 8b (so an
# archive never starts with it), goes in a pax extended header (type 'x')
# just before its member: a record "L path=NAME\n", where L, in decimal,
# counts the whole record, its own digits included. The member's own
# header keeps the name cut to 100 bytes. A size of 8 GiB or more goes
# there too, in a record "L size=SIZE\n" (after the path's, as bsdtar
# orders them).

# v's last n decimal digits, in front of tail
def decw(n: Nat, +v: U32, tail: String) -> String:
  match n:
    case 0n:
      tail
    case 1n+p:
      decw(p, (v / 10 : U32), SCon{Chr{(48 + v % 10 : U32)}, tail})

def pick_s(c: Bool, a: String, b: String) -> String:
  match c:
    case True{}:
      a
    case False{}:
      b

# how many decimal digits v has
def ndigits(+v: U32) -> U32:
  pick(U32.is_lt(v, 10), 1, pick(U32.is_lt(v, 100), 2, pick(U32.is_lt(v, 1000), 3, pick(U32.is_lt(v, 10000), 4, pick(U32.is_lt(v, 100000), 5, pick(U32.is_lt(v, 1000000), 6, pick(U32.is_lt(v, 10000000), 7, pick(U32.is_lt(v, 100000000), 8, pick(U32.is_lt(v, 1000000000), 9, 10)))))))))

# v in decimal
def dec(+v: U32, tail: String) -> String:
  decw(U32.to_nat(ndigits(v)), v, tail)

# the record's length: the rest (base bytes) and its own digits
def rec_len(+base: U32) -> U32:
  +d = ndigits(base)
  +l = (base + d : U32)
  pick(U32.is_eq(ndigits(l), d), l, (l + 1 : U32))

def starts_magic(s: String) -> Bool:
  match s:
    case SCon{Chr{a}, SCon{Chr{b}, t}}:
      U32.is_eq(a, 31) && U32.is_eq(b, 139)
    case _:
      False{}

def needs_pax(+name: String) -> Bool:
  U32.is_lt(100, scap(101n, name, 0)) || starts_magic(name)

# (slen may wrap here, for a name of 4 GiB or more; the record then holds
# the whole name, so the archive passes the 1 GiB (BL.large) the laws
# cover, and their proofs rely on that)
def pax_record(+name: String) -> String:
  +l = rec_len((slen(name, 0) + 7 : U32))
  dec(l, "") ++ " path=" ++ name ++ "\n"

# the size's record
def size_record(+size: U64.U64) -> String:
  +d = dec64(size)
  +l = rec_len((slen(d, 0) + 7 : U32))
  dec(l, "") ++ " size=" ++ d ++ "\n"

# the records of a member's pax block: np, the name needs one; nb, the size
def pax_recs_if(np: Bool, nb: Bool, +name: String, +size: U64.U64) -> String:
  match np, nb:
    case True{}, False{}:
      pax_record(name)
    case True{}, True{}:
      pax_record(name) ++ size_record(size)
    case False{}, True{}:
      size_record(size)
    case False{}, False{}:
      ""

def pax_recs(+name: String, +size: U64.U64) -> String:
  pax_recs_if(needs_pax(name), big_size(size), name, size)

# whether a member has a pax block: for its name, or its size
def needs_x(+name: String, +size: U64.U64) -> Bool:
  needs_pax(name) || big_size(size)

# the first n bytes of s
def cut(n: Nat, s: String) -> String:
  match n, s:
    case 0n, r:
      SNil{}
    case 1n+p, SNil{}:
      SNil{}
    case 1n+p, SCon{h, t}:
      SCon{h, cut(p, t)}

# the pax header and its records, padded to 512
def pax_block(+name: String, +size: U64.U64) -> String:
  +r = pax_recs(name, size)
  +n = slen(r, 0)
  header_t("x", "PaxHeader", U64.from_u32(n)) ++ r ++ sfill(U32.to_nat(pad32(n)), 0, "")

def entry_if(need: Bool, +name: String, +size: U64.U64) -> String:
  match need:
    case False{}:
      header(name, size)
    case True{}:
      pax_block(name, size) ++ header(cut(100n, name), size)

# what goes before a member's data: its header, after a pax block when
# the name or the size needs one (the header then keeps the name's first
# 100 bytes)
def entry_head(+name: String, +size: U64.U64) -> String:
  entry_if(needs_x(name, size), name, size)

def entry_len_if(need: Bool, +name: String, +size: U64.U64) -> U32:
  match need:
    case False{}:
      512
    case True{}:
      +n = slen(pax_recs(name, size), 0)
      (1024 + n + pad32(n) : U32)

# the bytes head takes
def entry_len(+name: String, +size: U64.U64) -> U32:
  entry_len_if(needs_x(name, size), name, size)

def head_digit_dec(s: String) -> Bool:
  +c = head(s)
  (c >= 48 : U32) && (c <= 57 : U32)

def unoctal_dec(s: String, +acc: U32, digit: Bool) -> U32:
  match s, digit:
    case rest, False{}:
      acc
    case SNil{}, True{}:
      acc
    case SCon{Chr{c}, t}, True{}:
      +t2 = t
      unoctal_dec(t2, (acc * 10 + (c - 48) : U32), head_digit_dec(t2))

def sdrop_digits(s: String, digit: Bool) -> String:
  match s, digit:
    case rest, False{}:
      rest
    case SNil{}, True{}:
      ""
    case SCon{Chr{c}, t}, True{}:
      +t2 = t
      sdrop_digits(t2, head_digit_dec(t2))

def starts_path(s: String) -> Bool:
  String.eq(stake(5n, s), "path=")

# the value: past "path=", without the closing newline
def path_value(s: String) -> String:
  +v = sdrop(5n, s)
  stake(U32.to_nat((slen(v, 0) - 1 : U32)), v)

# A pax record set read back: the value of the last path= record, or "".
# Each record is "L key=value\n"; a malformed one (no length, or one past
# the records' end) ends the scan: what is left is "", so the steps after
# it cost nothing. Each step costs its record, not what follows it, so a
# header of many records reads in linear time.
def pax_path(n: Nat, +s: String, +found: String) -> String:
  match n:
    case 0n:
      found
    case 1n+p:
      +l = unoctal_dec(s, 0, head_digit_dec(s))
      +ld = U32.to_nat(l)
      +rec = stake(ld, s)
      +rest = sdrop(ld, s)
      +bad = U32.is_eq(l, 0) || U32.is_lt(slen(rec, 0), l)
      +body = sdrop(1n, sdrop_digits(rec, head_digit_dec(rec)))
      pax_path(p, pick_s(bad, "", rest), pick_s(bad, found, pick_s(starts_path(body), path_value(body), found)))

def starts_size(s: String) -> Bool:
  String.eq(stake(5n, s), "size=")

# the same for size= records: the last one's value, or ""
def pax_size(n: Nat, +s: String, +found: String) -> String:
  match n:
    case 0n:
      found
    case 1n+p:
      +l = unoctal_dec(s, 0, head_digit_dec(s))
      +ld = U32.to_nat(l)
      +rec = stake(ld, s)
      +rest = sdrop(ld, s)
      +bad = U32.is_eq(l, 0) || U32.is_lt(slen(rec, 0), l)
      +body = sdrop(1n, sdrop_digits(rec, head_digit_dec(rec)))
      pax_size(p, pick_s(bad, "", rest), pick_s(bad, found, pick_s(starts_size(body), path_value(body), found)))

# a size= value's leading digits, in decimal, as a U64 (mod 2^64), and
# whether it passed 2^64 (ov): 10 acc + d as 2 acc, 4 acc, 8 acc, 10 acc,
# then + d, with the carries
def undec(s: String, +acc: U64.U64, +ov: Bool, digit: Bool) -> U64.U64 & Bool:
  match s, digit:
    case rest, False{}:
      (acc, ov)
    case SNil{}, True{}:
      (acc, ov)
    case SCon{Chr{c}, t}, True{}:
      +t2 = t
      +x2 = U64.add(acc, acc)
      +x4 = U64.add(x2, x2)
      +x8 = U64.add(x4, x4)
      +x10 = U64.add(x8, x2)
      +d = U64.from_u32((c - 48 : U32))
      +o2 = ov || U64.carry(acc, acc) || U64.carry(x2, x2) || U64.carry(x4, x4) || U64.carry(x8, x2) || U64.carry(x10, d)
      undec(t2, U64.add(x10, d), o2, head_digit_dec(t2))

# Create
# ------

# The bounded batch source. Metadata is collected once (a Tm per member),
# then the logical tar stream is produced into fixed batches without
# constructing a whole archive: Gsrc says where the stream stands.
type Tm is Type:
  Tm{name: String, size: U64.U64}

type Gsrc is Type:
  GFiles{members: List<&1, Tm>}
  GData{name: String, size: U64.U64, at: U64.U64, rest: List<&1, Tm>}
  GPad{rest: List<&1, Tm>, left: U32}
  GZero{left: U32}
  GDone{}

type Bt is Type:
  Bt{src: Gsrc, ob: Words.Sink, done: Bool}

def gs_data_next(+name: String, +size: U64.U64, +at: U64.U64, rest: List<&1, Tm>, done: Bool) -> Gsrc:
  match done:
    case True{}:
      GPad{rest, padding(size)}
    case False{}:
      GData{name, size, at, rest}

def gs_pad_next(rest: List<&1, Tm>, +left: U32, done: Bool) -> Gsrc:
  match done:
    case True{}:
      GFiles{rest}
    case False{}:
      GPad{rest, left}

def gs_zero_next(+left: U32, done: Bool) -> Gsrc:
  match done:
    case True{}:
      GDone{}
    case False{}:
      GZero{left}

# List and extract
# ----------------
# the header at off: name, size, type, and whether the archive has
# ended (a zero block, or nothing left)

type Hdr is Type:
  Hdr{a: Array<U32>, name: String, size: U64.U64, kind: U32, off: U32, end: Bool}

# the bytes [off, off+n) as a string, reversed onto acc
type Hs2 is Type:
  Hs2{a: Array<U32>, s: String}

def hs_cons(r: Array<U32> & U32, acc: String) -> Hs2:
  (a, b) = r
  Hs2{a, SCon{Chr{b}, acc}}

def hs_loop(n: Nat, st: Hs2, +j: U32) -> Hs2:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Hs2{a, acc}:
      hs_loop(p, hs_cons(Words.byte_at(a, j), acc), (j + 1 : U32))

def hs_of(st: Hs2) -> Array<U32> & String:
  match st:
    case Hs2{a, s}:
      (a, srev(s, ""))

def bytes_str(a: Array<U32>, +off: U32, +n: U32) -> Array<U32> & String:
  hs_of(hs_loop(U32.to_nat(n), Hs2{a, ""}, off))

# whether the 128 words at off are zero
type Hz is Type:
  Hz{a: Array<U32>, zero: Bool}

def hz_at(r: Array<U32> & U32, zero: Bool) -> Hz:
  (a, w) = r
  Hz{a, zero && U32.is_eq(w, 0)}

def hz_loop(n: Nat, st: Hz, +q: U32) -> Hz:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Hz{a, zero}:
      hz_loop(p, hz_at(Array.get(U32, a, q), zero), (q + 1 : U32))

def hz_of(st: Hz) -> Array<U32> & Bool:
  match st:
    case Hz{a, zero}:
      (a, zero)

def hdr_kind(r: Array<U32> & U32, name: String, +size: U64.U64, +off: U32) -> Hdr:
  (a, kind) = r
  Hdr{a, name, size, kind, off, False{}}

# a size field's octal digits as a Nat (12 bytes: at most 12 digits,
# below 2^36, a Nat at run time)
def unoctn(s: String, +acc: Nat, digit: Bool) -> Nat:
  match s, digit:
    case rest, False{}:
      acc
    case SNil{}, True{}:
      acc
    case SCon{Chr{c}, t}, True{}:
      +t2 = t
      unoctn(t2, Nat.add(Nat.mul(acc, 8n), U32.to_nat((c - 48 : U32))), head_digit(t2))

# an octal field: leading spaces, then digits
def skip_sp_go(s: String, sp: Bool) -> String:
  match s, sp:
    case SCon{h, t}, True{}:
      +t2 = t
      skip_sp_go(t2, head_is(t2, 32))
    case SNil{}, True{}:
      SNil{}
    case r, False{}:
      r

def skip_sp(+s: String) -> String:
  skip_sp_go(s, head_is(s, 32))

# a base-256 size field (GNU tar's, from 8 GiB; bsdtar's from 64 GiB): the
# first byte 128, then big-endian bytes, of which the last 8 are the size.
# A negative field (first byte 255) or one past 2^64 reads as 2^64 - 1,
# a size no archive holds: the walk then stops at the input's end.
def be_word(+d: String, +i: Nat) -> U32:
  (sat(d, i) * 16777216 + sat(d, Nat.add(i, 1n)) * 65536 + sat(d, Nat.add(i, 2n)) * 256 + sat(d, Nat.add(i, 3n)) : U32)

def b256(+d: String) -> U64.U64:
  +ok = U32.is_eq(sat(d, 0n), 128) && U32.is_eq(sat(d, 1n), 0) && U32.is_eq(sat(d, 2n), 0) && U32.is_eq(sat(d, 3n), 0)
  Bool.pick(U64.U64, ok, U64.U64{be_word(d, 4n), be_word(d, 8n)}, U64.U64{4294967295, 4294967295})

# a size field that does not start with an octal digit: base-256 (its
# first byte's high bit set), or octal digits after leading spaces (as GNU
# tar and bsdtar read them); no digits at all read as 0
def size_other(b256f: Bool, +d: String) -> U64.U64:
  match b256f:
    case True{}:
      b256(d)
    case False{}:
      +e = skip_sp(d)
      U64.from_nat(unoctn(e, 0n, head_digit(e)))

# a size field: octal digits (up to the first byte that is not one), or
# size_other's forms
def size_num(digit: Bool, +d: String) -> U64.U64:
  match digit:
    case True{}:
      U64.from_nat(unoctn(d, 0n, head_digit(d)))
    case False{}:
      size_other(U32.is_le(128, head(d)), d)

def hdr_size(r: Array<U32> & String, name: String, +off: U32) -> Hdr:
  (a, digits) = r
  +d = digits
  hdr_kind(Words.byte_at(a, (off + 156 : U32)), name, size_num(head_digit(d), d), off)

# the path: prefix "/" name, or name when the prefix field (bytes
# 345..499) is empty
def hdr_path(+name: String, +pre: String) -> String:
  pick_s(String.eq(pre, ""), name, pre ++ SCon{Chr{47}, name})

def hdr_pre(r: Array<U32> & String, +name: String, +off: U32) -> Hdr:
  (a, raw) = r
  +p = raw
  hdr_size(bytes_str(a, (off + 124 : U32), 12), hdr_path(name, cstr(p, "", head_is(p, 0))), off)

# an empty prefix field (its first byte NUL) is not read: the name stands
def hdr_pre0(z: Bool, a: Array<U32>, +name: String, +off: U32) -> Hdr:
  match z:
    case True{}:
      hdr_size(bytes_str(a, (off + 124 : U32), 12), name, off)
    case False{}:
      hdr_pre(bytes_str(a, (off + 345 : U32), 155), name, off)

def hdr_pfx(r: Array<U32> & U32, +name: String, +off: U32) -> Hdr:
  (a, b) = r
  hdr_pre0(U32.is_eq(b, 0), a, name, off)

def hdr_name(r: Array<U32> & String, +off: U32) -> Hdr:
  (a, raw) = r
  +s = raw
  hdr_pfx(Words.byte_at(a, (off + 345 : U32)), cstr(s, "", head_is(s, 0)), off)

# Header checksums
# ----------------
# A header's checksum field (bytes 148..155) holds, in octal, the sum of
# its 512 bytes with the field itself counted as eight spaces. A header
# whose field disagrees reads as kind bad_kind (no type byte is that
# large), at its offset, and tar x and tar t stop there.

def bad_kind() -> U32:
  4294967295

type Hk is Type:
  Hk{a: Array<U32>, sum: U32}

def hk_add(r: Array<U32> & U32, +sum: U32) -> Hk:
  (a, b) = r
  Hk{a, (sum + b : U32)}

# n bytes from j added to the sum
def hk_loop(n: Nat, st: Hk, +j: U32) -> Hk:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Hk{a, sum}:
      +s = sum
      hk_loop(p, hk_add(Words.byte_at(a, j), s), (j + 1 : U32))

# the field as eight spaces
def hk_field(st: Hk) -> Hk:
  match st:
    case Hk{a, sum}:
      Hk{a, ssum("        ", sum)}

def hk_of(st: Hk) -> Array<U32> & U32:
  match st:
    case Hk{a, sum}:
      (a, sum)

def hdr_ok(ok: Bool, a: Array<U32>, +off: U32) -> Hdr:
  match ok:
    case True{}:
      hdr_name(bytes_str(a, off, 100), off)
    case False{}:
      Hdr{a, "", U64.zero(), bad_kind(), off, False{}}

# the field agrees with the sum: read as our own field reads (six digits,
# NUL, space; the sum of 512 bytes fits in six) or as a number
def sum_ok(+f: String, +sum: U32) -> Bool:
  +d = skip_sp(f)
  String.eq(f, octal(6n, sum, "\0 ")) || U32.is_eq(unoctal(d, 0, head_digit(d)), sum)

def hdr_cmp(r: Array<U32> & String, +sum: U32, +off: U32) -> Hdr:
  (a, f) = r
  hdr_ok(sum_ok(f, sum), a, off)

def hdr_sum(r: Array<U32> & U32, +off: U32) -> Hdr:
  (a, sum) = r
  hdr_cmp(bytes_str(a, (off + 148 : U32), 8), sum, off)

def hdr_live(r: Array<U32> & Bool, +off: U32) -> Hdr:
  (a, zero) = r
  match zero:
    case True{}:
      Hdr{a, "", U64.zero(), 0, off, True{}}
    case False{}:
      hdr_sum(hk_of(hk_loop(356n, hk_field(hk_loop(148n, Hk{a, 0}, off)), (off + 156 : U32))), off)

def hdr_go(a: Array<U32>, +off: U32, past: Bool) -> Hdr:
  match past:
    case True{}:
      Hdr{a, "", U64.zero(), 0, off, True{}}
    case False{}:
      hdr_live(hz_of(hz_loop(128n, Hz{a, True{}}, (off >> 2n : U32))), off)

def header_at(a: Array<U32>, +off: U32, +n: U32) -> Hdr:
  hdr_go(a, off, U32.is_ge((off + 512 : U32), (n + 1 : U32)))

def hx_rename(+p: String, h: Hdr) -> Hdr:
  match h:
    case Hdr{a, name, size, kind, off, end}:
      Hdr{a, pick_s(String.eq(p, ""), name, p), size, kind, off, end}

# a size= record's value as read (undec): the size, unless it passed 2^64
# (ov): then the header is a bad one (bad_kind), so tar stops
def hx_resize(v: U64.U64 & Bool, h: Hdr) -> Hdr:
  (z, ov) = v
  match ov, h:
    case False{}, Hdr{a, name, size, kind, off, end}:
      Hdr{a, name, z, kind, off, end}
    case True{}, Hdr{a, name, size, kind, off, end}:
      Hdr{a, "", U64.zero(), bad_kind(), off, False{}}

# the last size= record's value z, "" when none (or an empty one)
def hx_size_if(empty: Bool, +z: String, h: Hdr) -> Hdr:
  match empty:
    case True{}:
      h
    case False{}:
      hx_resize(undec(z, U64.zero(), False{}, head_digit_dec(z)), h)

def hx_size(+z: String, h: Hdr) -> Hdr:
  hx_size_if(String.eq(z, ""), z, h)

# the records (every one: each is at least one byte, so |s| steps do)
def hx_name(r: Array<U32> & String, +next: U32, +n: U32) -> Hdr:
  (a, raw) = r
  +s = raw
  hx_size(pax_size(String.length(s), s, ""), hx_rename(pax_path(String.length(s), s, ""), header_at(a, next, n)))

# a header with its kind's tests: x (a pax extended header), g (global)
type Hx is Type:
  Hx{x: Bool, g: Bool, a: Array<U32>, name: String, size: U64.U64, kind: U32, off: U32, end: Bool}

def hx_class(h: Hdr) -> Hx:
  match h:
    case Hdr{a, name, size, kind, off, end}:
      +k = kind
      Hx{U32.is_eq(k, 120), U32.is_eq(k, 103), a, name, size, k, off, end}

# the next header's offset, past s bytes of data at off
def hx_next(+off: U32, +s: U32) -> U32:
  (off + 512 + s + pad32(s) : U32)

# a pax or GNU header the window does not hold whole with the member it
# names: read at off by the caller, as a stream (no type byte is this)
def more_kind() -> U32:
  4294967294

def hx_more(a: Array<U32>, +off: U32) -> Hdr:
  Hdr{a, "", U64.zero(), more_kind(), off, False{}}

# what an x header names: the window's end (the archive's end read past
# the window), or another x or g header after it, means the member is not
# in the window whole: more_kind at the x header
def hx_cut(c: Bool, a: Array<U32>, +name: String, +size: U64.U64, +kind: U32, +off: U32, end: Bool, +xoff: U32) -> Hdr:
  match c:
    case True{}:
      hx_more(a, xoff)
    case False{}:
      Hdr{a, name, size, kind, off, end}

def hx_post(+xoff: U32, h: Hdr) -> Hdr:
  match h:
    case Hdr{a, name, size, kind, off, end}:
      +k = kind
      +e = end
      hx_cut(e || U32.is_eq(k, 120) || U32.is_eq(k, 103), a, name, size, k, off, e, xoff)

# the header after a g header at off: past the window, more_kind at off
def hx_gnext(past: Bool, a: Array<U32>, +nx: U32, +off: U32, +n: U32) -> Hx:
  match past:
    case True{}:
      Hx{False{}, False{}, a, "", U64.zero(), more_kind(), off, False{}}
    case False{}:
      hx_class(header_at(a, nx, n))

# x: the records name the header after it; g: skipped, and what follows
# read the same way (a fuel step each); else the header as it is. Their
# data's size in the window, s: the size when it fits (the next header is
# after it), else the window's (the next is past the end). An x header's
# records are read only when the window holds them whole, its n - (off +
# 512) bytes after the header: past it they are other bytes. (A header
# was read at off, so off + 512 <= n: no wrap. A larger size reads none.)
# Past the window, the x or g header reads as more_kind (hx_post,
# hx_gnext), never as the archive's end.
def hx_kind(fuel: Nat, c: Hx, +n: U32) -> Hdr:
  match fuel, c:
    case 0n, Hx{x, g, a, name, size, kind, off, end}:
      Hdr{a, name, size, kind, off, end}
    case 1n+p, Hx{x, g, a, name, +size, kind, +off, end}:
      match x, g:
        case True{}, g2:
          hx_post(off, hx_name(bytes_str(a, (off + 512 : U32), pick(U64.le(size, U64.from_u32((n - (off + 512) : U32))), U64.clamp(size, n), 0)), hx_next(off, U64.clamp(size, n)), n))
        case False{}, True{}:
          +nx = hx_next(off, U64.clamp(size, n))
          hx_kind(p, hx_gnext(U32.is_ge((nx + 512 : U32), (n + 1 : U32)), a, nx, off, n), n)
        case False{}, False{}:
          Hdr{a, name, size, kind, off, end}

# fuel for every g header the archive can hold, and the x after them
def hx_go(h: Hdr, +n: U32) -> Hdr:
  hx_kind(1n+U32.to_nat((n / 512 : U32)), hx_class(h), n)

# The header at off, pax-aware: a pax extended header ('x') names the
# member after it (its last path= record, when it has one that is not
# empty), and a global one ('g') is skipped, with what follows it read the
# same way. The header returned is the member's own, at its own offset,
# its size from a pax size= record when there is one. A pax header's
# records are read when its size is within the archive's. When the window
# (n bytes) does not hold an x or g header's data and the header after it
# whole, or an x header is followed by another x or g header, the result
# is that header with kind more_kind (a caller that streams, as the tar
# tool does, reads it on from there); GNU long names ('L', 'K') are left
# to the caller.
def header_at_x(a: Array<U32>, +off: U32, +n: U32) -> Hdr:
  hx_go(header_at(a, off, n), n)
