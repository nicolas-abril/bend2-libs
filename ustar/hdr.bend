# bsdtar's headers: a member's ustar header, and the pax extended header
# before it when one is needed, byte for byte as libarchive 3.7's
# "restricted pax" writer formats them (bsdtar's default format):
# archive_write_set_format_pax.c and archive_write_set_format_ustar.c.
# Pure; strings here are byte strings (a character per byte).
#
# Fields (non-strict, as libarchive's main entries): mode, uid, gid,
# devmajor, devminor: 6 octal digits, a space and a NUL; values past them
# take 7 then 8 digits (over the terminator), then base-256. size: 11
# digits and a space, then 12 digits, then base-256. mtime: 11 digits and a
# space; negative or past 8^11 - 1, base-256. checksum: 6 digits, NUL,
# space. A pax header ('x', strict fields, clipped values) comes first when
# the path is not ASCII or does not fit ustar's name and prefix, the link
# is over 100 bytes or not ASCII, uid or gid >= 2^18, uname or gname over
# 31 bytes or not ASCII, a device number >= 2^18, mtime < 0 or >= 8^11, or
# the size >= 2^33; once there is one, it also carries mtime when that has
# nanoseconds (or is out of range). Its name is dirname/PaxHeader/basename.
#
# Copied unchanged from bend2-tar-demo's hdr.bend (branch meta, 1fcf9f4),
# without its UTF-8 and sorting helpers, which stay in the tool.
import Base
import ./ustar.bend as Ustar
import ../u64/u64.bend as U64

def pick(c: Bool, a: U32, b: U32) -> U32:
  match c:
    case True{}:
      a
    case False{}:
      b

def pick_s(c: Bool, a: String, b: String) -> String:
  match c:
    case True{}:
      a
    case False{}:
      b

# A member's header data. kind is the type byte: 48 '0' a regular file, 49
# '1' a hard link (to link), 50 '2' a symlink (to link), 51 '3' a char
# device, 52 '4' a block device, 53 '5' a directory (path ends in '/'), 54
# '6' a FIFO. mode is the 12 permission bits; mtime is the seconds (an
# int64, two's complement), ns its nanoseconds; uname, gname "" for none.
type Mh is Data:
  Mh{path: String, kind: U32, mode: U32, uid: U32, gid: U32, size: U64.U64, mtime: U64.U64, ns: U32, uname: String, gname: String, link: String, maj: U32, min: U32}

def slen(+s: String) -> U32:
  Ustar.slen(s, 0)

# Strings
# -------

# whether s has a byte of 128 or more
def nonascii(s: String) -> Bool:
  match s:
    case SNil{}:
      False{}
    case SCon{Chr{c}, t}:
      U32.is_le(128, c) || nonascii(t)

# bytes [a, b) of s
def sub(+s: String, +a: U32, +b: U32) -> String:
  Ustar.stake(U32.to_nat(pick(U32.is_lt(a, b), (b - a : U32), 0)), Ustar.sdrop(U32.to_nat(a), s))

def at(+s: String, +i: U32) -> U32:
  Ustar.sat(s, U32.to_nat(i))

# the first index j >= k (from i on) with s[j] = '/', or 2^32 - 1
def slash_from(s: String, +i: U32, +k: U32, hit: Bool) -> U32:
  match s, hit:
    case r, True{}:
      (i - 1 : U32)
    case SNil{}, False{}:
      4294967295
    case SCon{Chr{c}, t}, False{}:
      slash_from(t, (i + 1 : U32), k, U32.is_le(k, i) && U32.is_eq(c, 47))

# the last index j in [1, k] with s[j] = '/', else 0 (s from index i)
def slash_back(s: String, +i: U32, +k: U32, +best: U32) -> U32:
  match s:
    case SNil{}:
      best
    case SCon{Chr{c}, t}:
      slash_back(t, (i + 1 : U32), k, pick(U32.is_lt(0, i) && U32.is_le(i, k) && U32.is_eq(c, 47), i, best))

# s's trailing '/' and "/." dropped, s reversed (r): the count dropped and
# whether any was
type Tr is Data:
  Tr{r: String, n: U32, slash: Bool}

# k: 1 r starts with '/', 2 with "./", 0 neither
def trail_k(+r: String) -> U32:
  pick(Ustar.head_is(r, 47), 1, pick(Ustar.head_is(r, 46) && U32.is_eq(Ustar.sat(r, 1n), 47), 2, 0))

def trail(fuel: Nat, +r: String, +n: U32, +sl: Bool, +k: U32, stop: Bool) -> Tr:
  match fuel, stop:
    case f, True{}:
      Tr{r, n, sl}
    case 0n, False{}:
      Tr{r, n, sl}
    case 1n+p, False{}:
      +r2 = Ustar.sdrop(U32.to_nat(k), r)
      +k2 = trail_k(r2)
      trail(p, r2, (n + k : U32), True{}, k2, U32.is_eq(k2, 0))

def trail_s(+len: U32, +r: String) -> Tr:
  +k = trail_k(r)
  trail(U32.to_nat(len), r, 0, False{}, k, U32.is_eq(k, 0))

# the length of the last component of a reversed string (up to its '/')
def comp_len(r: String, +n: U32, stop: Bool) -> U32:
  match r, stop:
    case k, True{}:
      n
    case SNil{}, False{}:
      n
    case SCon{h, t}, False{}:
      +t2 = t
      comp_len(t2, (n + 1 : U32), Ustar.head_is(t2, 47))

# libarchive's build_ustar_entry_name: a name of at most 255 bytes that
# ustar holds (prefix, '/', name), from src's first len bytes, the
# PaxHeader directory inserted before the file name if ins. (The suffix
# budget is 98 bytes, one less than libarchive 3.7.4's source says: that is
# what this Mac's bsdtar 3.5.3 writes, checked on dir/, file and nested
# cases.)
def entry_name_go(+src: String, +len: U32, +ins: Bool, tr: Tr) -> String:
  match tr:
    case Tr{+r, +dropped, +ns}:
      +fe = (len - dropped : U32)
      +cl = comp_len(r, 0, Ustar.head_is(r, 47))
      +fn = (fe - cl : U32)
      +sl0 = (pick(ns, 97, 98) - pick(ins, 11, 0) : U32)
      +fe2 = pick(U32.is_lt((fn + sl0 : U32), fe), (fn + sl0 : U32), fe)
      +sl = (sl0 - (fe2 - fn) : U32)
      +k = pick(U32.is_lt(155, fn), 155, fn)
      +w = Ustar.stake(300n, src)
      +pe0 = slash_back(w, 0, k, 0)
      +pe = pick(U32.is_lt(pe0, fn) && U32.is_eq(at(w, pe0), 47), (pe0 + 1 : U32), pe0)
      +se0 = pick(U32.is_lt(fn, (pe + sl : U32)), fn, (pe + sl : U32))
      +se1 = slash_back(Ustar.sdrop(U32.to_nat(pe), w), pe, se0, pe)
      +se1b = Bool.pick(U32, U32.is_eq(at(w, se0), 47) || U32.is_eq(se0, pe), se0, se1)
      +se = pick(U32.is_lt(se1b, fn) && U32.is_eq(at(w, se1b), 47), (se1b + 1 : U32), se1b)
      sub(w, 0, pe) ++ sub(w, pe, se) ++ pick_s(ins, "PaxHeader/", "") ++ sub(src, fn, fe2) ++ pick_s(ns, "/", "")

def entry_name_if(short: Bool, +src: String, +len: U32, +ins: Bool) -> String:
  match short:
    case True{}:
      Ustar.stake(U32.to_nat(len), src)
    case False{}:
      entry_name_go(src, len, ins, trail_s(len, Ustar.srev(Ustar.stake(U32.to_nat(len), src), "")))

def entry_name(+src: String, +len: U32, +ins: Bool) -> String:
  entry_name_if(U32.is_lt(len, 100) && Bool.not(ins), src, len, ins)

# libarchive's build_pax_attribute_name: dirname/PaxHeader/basename
def pax_name_go(+src: String, tr: Tr) -> String:
  match tr:
    case Tr{r, dropped, ns}:
      +p = (slen(src) - dropped : U32)
      Bool.pick(String, U32.is_eq(p, 0), "/PaxHeader/rootdir", Bool.pick(String, U32.is_eq(p, 1) && Ustar.head_is(src, 46), "PaxHeader/currentdir", entry_name(src, p, True{})))

def pax_name_if(empty: Bool, +src: String) -> String:
  match empty:
    case True{}:
      "PaxHeader/blank"
    case False{}:
      pax_name_go(src, trail_s(slen(src), Ustar.srev(src, "")))

def pax_name(+src: String) -> String:
  pax_name_if(U32.is_eq(slen(src), 0), src)

# ustar's split of a name into (prefix, name): the first '/' at or after
# len - 101 (not the first byte), with a name after it and a prefix of at
# most 155 bytes; fits says whether one exists (or the name is at most 100)
type Sp is Data:
  Sp{fits: Bool, prefix: String, name: String}

def split_at_slash(+s: String, +len: U32, +p: U32) -> Sp:
  Bool.pick(Sp, U32.is_eq(p, 4294967295) || U32.is_eq((p + 1 : U32), len) || U32.is_lt(155, p), Sp{False{}, "", Ustar.stake(100n, s)}, Sp{True{}, sub(s, 0, p), sub(s, (p + 1 : U32), len)})

def split_p(+s: String, +len: U32, +p0: U32) -> Sp:
  split_at_slash(s, len, Bool.pick(U32, U32.is_eq(p0, 0), slash_from(Ustar.sdrop(1n, s), 1, 1, False{}), p0))

def split_if(short: Bool, +s: String, +len: U32) -> Sp:
  match short:
    case True{}:
      Sp{True{}, "", s}
    case False{}:
      split_p(s, len, slash_from(s, 0, (len - 101 : U32), False{}))

def split(+s: String) -> Sp:
  +len = slen(s)
  split_if(U32.is_le(len, 100), s, len)

def sp_fits(+p: Sp) -> Bool:
  match p:
    case Sp{fits, prefix, name}:
      fits

# Numbers
# -------

# 4 bytes, most significant first
def be32(+v: U32, tail: String) -> String:
  Ustar.be32(v, tail)

# a U32 field of 8 bytes: 6 digits " \0", 7 digits "\0", 8 digits, base-256
def f_id(+v: U32) -> String:
  Bool.pick(String, U32.is_lt(v, 262144), Ustar.octal(6n, v, " \0"), Bool.pick(String, U32.is_lt(v, 2097152), Ustar.octal(7n, v, "\0"), Bool.pick(String, U32.is_lt(v, 16777216), Ustar.octal(8n, v, ""), SCon{Chr{128}, SCon{Chr{0}, SCon{Chr{0}, SCon{Chr{0}, be32(v, "")}}}})))

# the strict field: 6 digits " \0" (clipped values; 7s past them)
def f_id_strict(+v: U32) -> String:
  Bool.pick(String, U32.is_lt(v, 262144), Ustar.octal(6n, v, " \0"), "777777 \0")

# size (12 bytes)
def f_size(+v: U64.U64) -> String:
  +h = U64.high(v)
  Bool.pick(String, U32.is_lt(h, 2), Ustar.digs(11n, v, 8, " "), Bool.pick(String, U32.is_lt(h, 16), Ustar.digs(12n, v, 8, ""), SCon{Chr{128}, SCon{Chr{0}, SCon{Chr{0}, SCon{Chr{0}, be32(h, be32(U64.low(v), ""))}}}}))

# mtime (12 bytes: 11 of them the number): negative or past 8^11 - 1 in
# base-256 (11 bytes, two's complement, first byte | 0x80), then a space
def f_mtime(+v: U64.U64) -> String:
  +h = U64.high(v)
  +s = pick(U32.is_le(2147483648, h), 255, 0)
  Bool.pick(String, U32.is_lt(h, 2), Ustar.digs(11n, v, 8, " "), SCon{Chr{(s .|. 128 : U32)}, SCon{Chr{s}, SCon{Chr{s}, be32(h, be32(U64.low(v), " "))}}})

# the 'x' header's mtime: clipped to [0, 8^11 - 1]
def f_mtime_strict(+v: U64.U64) -> String:
  +h = U64.high(v)
  Bool.pick(String, U32.is_lt(h, 2), Ustar.digs(11n, v, 8, " "), Bool.pick(String, U32.is_le(2147483648, h), "00000000000 ", "77777777777 "))

# Pax records
# -----------

# "LEN key=value\n", LEN counting the whole record
def rec(+key: String, +val: String) -> String:
  +l = Ustar.rec_len((slen(key) + slen(val) + 3 : U32))
  Ustar.dec(l, "") ++ " " ++ key ++ "=" ++ val ++ "\n"

# a signed 64-bit value in decimal
def dec_s(+v: U64.U64) -> String:
  Bool.pick(String, U32.is_le(2147483648, U64.high(v)), "-" ++ Ustar.dec64(U64.sub(U64.zero(), v)), Ustar.dec64(v))

# nanoseconds as ".ddddddddd" without trailing zeros ("" for 0)
def frac_d(skip: Bool, +d: U32, tail: String) -> String:
  match skip:
    case True{}:
      tail
    case False{}:
      SCon{Chr{(48 + d : U32)}, tail}

def frac_go(n: Nat, +v: U32, +strip: Bool, tail: String) -> String:
  match n:
    case 0n:
      tail
    case 1n+p:
      +d = (v % 10 : U32)
      +st = strip && U32.is_eq(d, 0)
      frac_go(p, (v / 10 : U32), st, frac_d(st, d, tail))

def frac(+ns: U32) -> String:
  Bool.pick(String, U32.is_eq(ns, 0), "", "." ++ frac_go(9n, ns, True{}, ""))

# whether a device number is in the header (char and block devices)
def is_dev(+k: U32) -> Bool:
  U32.is_eq(k, 51) || U32.is_eq(k, 52)

# 8^11 seconds and on, or negative: out of the ustar field
def mt_out(+v: U64.U64) -> Bool:
  Bool.not(U32.is_lt(U64.high(v), 2))

def size_big(+v: U64.U64) -> Bool:
  Bool.not(U32.is_lt(U64.high(v), 2))

# the link field's text: over 100 bytes, libarchive's marker
def link_field(+k: U32, +l: String) -> String:
  Bool.pick(String, U32.is_lt(100, slen(l)), pick_s(U32.is_eq(k, 49), "././@LongHardLink", "././@LongSymLink"), l)

def path_pax(+p: String) -> Bool:
  nonascii(p) || Bool.not(sp_fits(split(p)))

def link_pax(+l: String) -> Bool:
  U32.is_lt(100, slen(l)) || nonascii(l)

def name_pax(+n: String) -> Bool:
  U32.is_lt(31, slen(n)) || nonascii(n)

# Strict UTF-8 (RFC 3629: no overlongs, surrogates or code points past
# U+10FFFF), as libarchive checks a name it converts: need continuation
# bytes are due, the next within [lo, hi]
def u8_need(+c: U32) -> U32:
  pick(U32.is_lt(c, 128), 0, pick(U32.is_lt(c, 194), 99, pick(U32.is_lt(c, 224), 1, pick(U32.is_lt(c, 240), 2, pick(U32.is_lt(c, 245), 3, 99)))))

def u8_lo(+c: U32) -> U32:
  pick(U32.is_eq(c, 224), 160, pick(U32.is_eq(c, 240), 144, 128))

def u8_hi(+c: U32) -> U32:
  pick(U32.is_eq(c, 237), 159, pick(U32.is_eq(c, 244), 143, 191))

def u8_go(s: String, +need: U32, +lo: U32, +hi: U32, ok: Bool) -> Bool:
  match s, ok:
    case r, False{}:
      False{}
    case SNil{}, True{}:
      U32.is_eq(need, 0)
    case SCon{Chr{c}, t}, True{}:
      +cc = c
      +cont = U32.is_lt(0, need)
      +n = u8_need(cc)
      u8_go(t, pick(cont, (need - 1 : U32), pick(U32.is_eq(n, 99), 0, n)), pick(cont, 128, u8_lo(cc)), pick(cont, 191, u8_hi(cc)), Bool.pick(Bool, cont, U32.is_le(lo, cc) && U32.is_le(cc, hi), Bool.not(U32.is_eq(n, 99))))

def utf8_ok(+s: String) -> Bool:
  u8_go(s, 0, 128, 191, True{})

# bsdtar 3.5.3 (libarchive's pax writer) puts "hdrcharset=BINARY" first
# when the path, link, uname or gname is not valid UTF-8 (it cannot
# translate it); the values then go as they are
def binary(+m: Mh) -> Bool:
  match m:
    case Mh{+path, +kind, +mode, +uid, +gid, +size, +mtime, +ns, +uname, +gname, +link, +maj, +min}:
      Bool.not(utf8_ok(path) && utf8_ok(link) && utf8_ok(uname) && utf8_ok(gname))

# The value records, in libarchive's order
def recs_v(+m: Mh) -> String:
  match m:
    case Mh{+path, +kind, +mode, +uid, +gid, +size, +mtime, +ns, +uname, +gname, +link, +maj, +min}:
      +pp = path_pax(path)
      +lp = link_pax(link)
      +dv = is_dev(kind)
      +dmaj = dv && U32.is_le(262144, maj)
      +dmin = dv && U32.is_le(262144, min)
      # (a size record alone adds no mtime record: bsdtar 3.5.3 decides the
      # mtime record before the size one)
      +need = pp || lp || U32.is_le(262144, gid) || name_pax(gname) || U32.is_le(262144, uid) || name_pax(uname) || dmaj || dmin || mt_out(mtime)
      pick_s(pp, rec("path", path), "") ++ pick_s(lp, rec("linkpath", link), "") ++ pick_s(U32.is_le(262144, gid), rec("gid", Ustar.dec(gid, "")), "") ++ pick_s(name_pax(gname), rec("gname", gname), "") ++ pick_s(U32.is_le(262144, uid), rec("uid", Ustar.dec(uid, "")), "") ++ pick_s(name_pax(uname), rec("uname", uname), "") ++ pick_s(dmaj, rec("SCHILY.devmajor", Ustar.dec(maj, "")), "") ++ pick_s(dmin, rec("SCHILY.devminor", Ustar.dec(min, "")), "") ++ pick_s(need && (mt_out(mtime) || Bool.not(U32.is_eq(ns, 0))), rec("mtime", dec_s(mtime) ++ frac(ns)), "") ++ pick_s(size_big(size), rec("size", Ustar.dec64(size)), "")

# The records: hdrcharset (if binary), then the values
def recs(+m: Mh) -> String:
  pick_s(binary(m), rec("hdrcharset", "BINARY"), "") ++ recs_v(m)

# Headers
# -------

# a header block from its fields (checksum filled)
def block(+sp: Sp, +mode: String, +uid: String, +gid: String, +size: String, +mtime: String, +t: U32, +link: String, +uname: String, +gname: String, +maj: String, +min: String) -> String:
  match sp:
    case Sp{fits, prefix, name}:
      +h = Ustar.field(100, name) ++ mode ++ uid ++ gid ++ size ++ mtime ++ "        " ++ SCon{Chr{t}, Ustar.field(100, link)} ++ "ustar" ++ "\0" ++ "00" ++ Ustar.field(32, uname) ++ Ustar.field(32, gname) ++ maj ++ min ++ Ustar.field(155, prefix) ++ Ustar.field(12, "")
      Ustar.stake(148n, h) ++ Ustar.octal(6n, Ustar.ssum(h, 0), "\0 ") ++ Ustar.sdrop(156n, h)

def zdev() -> String:
  "000000 \0"

# whether a header's name field would start with gzip's magic (31, 139):
# then the archive would read as gzip'd to a reader that detects it
def gz_head(+sp: Sp) -> Bool:
  match sp:
    case Sp{fits, prefix, name}:
      +n = name
      Ustar.head_is(n, 31) && Ustar.head_is(Ustar.sdrop(1n, n), 139)

# the 'x' header's name split: bsdtar's, unless its name field starts with
# gzip's magic (a first component starting with bytes 31, 139); then
# "./" and the name (a constant past 98 bytes) - our only departure from
# bsdtar's bytes
def x_split_if(bad: Bool, +sp: Sp, +pn: String) -> Sp:
  match bad:
    case False{}:
      sp
    case True{}:
      split(pick_s(U32.is_le(slen(pn), 98), "./" ++ pn, "./PaxHeader/gzip-magic"))

def x_split(+pn: String) -> Sp:
  +sp = split(pn)
  x_split_if(gz_head(sp), sp, pn)

# the 'x' header for records r of a member
def x_block(+m: Mh, +r: String) -> String:
  match m:
    case Mh{+path, +kind, +mode, +uid, +gid, +size, +mtime, +ns, +uname, +gname, +link, +maj, +min}:
      block(x_split(pax_name(path)), f_id_strict((mode .&. 511 : U32)), f_id_strict(pick(U32.is_lt(uid, 262144), uid, 262143)), f_id_strict(pick(U32.is_lt(gid, 262144), gid, 262143)), Ustar.digs(11n, U64.from_u32(slen(r)), 8, " "), f_mtime_strict(mtime), 120, "", uname, gname, zdev(), zdev())

def m_name(pp: Bool, +path: String) -> String:
  match pp:
    case True{}:
      entry_name(path, slen(path), False{})
    case False{}:
      path

# the member's own header
def m_block(+m: Mh) -> String:
  match m:
    case Mh{+path, +kind, +mode, +uid, +gid, +size, +mtime, +ns, +uname, +gname, +link, +maj, +min}:
      +dv = is_dev(kind)
      +nm = m_name(path_pax(path), path)
      block(split(nm), f_id(mode), f_id(uid), f_id(gid), f_size(size), f_mtime(mtime), kind, link_field(kind, link), uname, gname, pick_s(dv, f_id(maj), zdev()), pick_s(dv, f_id(min), zdev()))

# padding of n bytes to a block
def pad(+n: U32) -> String:
  Ustar.sfill(U32.to_nat(((512 - n % 512 : U32) % 512 : U32)), 0, "")

# a member's whole head: the pax header and its records (padded), if any,
# then its header
def head_if(none: Bool, +m: Mh, +r: String) -> String:
  match none:
    case True{}:
      m_block(m)
    case False{}:
      x_block(m, r) ++ r ++ pad(slen(r)) ++ m_block(m)

def head(+m: Mh) -> String:
  +r = recs(m)
  head_if(U32.is_eq(slen(r), 0), m, r)

# the head's length: the header, after the 'x' header, the records and
# their padding when there are records (not in the tool's hdr.bend: the
# laws' measure of head)
def head_len(+m: Mh) -> U32:
  +r = slen(recs(m))
  pick(U32.is_eq(r, 0), 512, (1024 + r + Ustar.pad32(r) : U32))
