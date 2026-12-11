# gzip, RFC 1952, as a relation: `Gzip<bytes, out>` holds when bytes is a
# gzip file whose members decompress, in order, to out. Like
# gralha-deflate's SPEC.bend (whose `Inflate` is the compressed data
# here), this file is the specification the code is proved against, meant
# to be read beside the RFC, and has no decoder in it.
#
# Where the RFC leaves something open, this file decides, and says so:
# - the RFC lets a decompressor skip checking the CRCs; a valid file here
#   has them right: CRC32 and ISIZE, and the header CRC16 when FHCRC is set;
# - FNAME and FCOMMENT are any bytes but 0, then a 0 (the RFC asks for
#   ISO 8859-1, which every such byte is);
# - nothing may follow the last member (gzip(1) tolerates trailing zeros
#   with a warning; this is not a valid file).
import Base
import ../deflate/SPEC.bend as D

# 8: the CRC-32 of the sample code
# --------------------------------

def crc_entry.step(+c: U32, odd: Bool) -> U32:
  match odd:
    case True{}:
      U32.xor(3988292384, (c >> 1n : U32))
    case False{}:
      (c >> 1n : U32)

# make_crc_table's entry n: n, shifted 8 times, xored with 0xedb88320 each
# time a 1 is shifted out
def crc_entry(k: Nat, +c: U32) -> U32:
  match k:
    case 0n:
      c
    case 1n+j:
      crc_entry(j, crc_entry.step(c, U32.is_eq((c .&. 1 : U32), 1)))

def crc_table(+n: U32) -> U32:
  crc_entry(8n, n)

# update_crc over buf, from c xored with 0xffffffff: each byte n is
# c = crc_table[(c ^ buf[n]) & 0xff] ^ (c >> 8)
def update_crc(buf: List<&2, U32>, +c: U32) -> U32:
  match buf:
    case Nil{}:
      c
    case b <> t:
      update_crc(t, U32.xor(crc_table((U32.xor(c, b) .&. 255 : U32)), (c >> 8n : U32)))

# crc(buf): update_crc(0, buf), with the xors at both ends
def crc32(buf: List<&2, U32>) -> U32:
  U32.xor(update_crc(buf, U32.xor(0, 4294967295)), 4294967295)

# 2.1: numbers are stored least significant byte first
# --------------------------------------------------

def le16(+v: U32) -> List<&2, U32>:
  [(v .&. 255 : U32), ((v >> 8n : U32) .&. 255 : U32)]

def le32(+v: U32) -> List<&2, U32>:
  [(v .&. 255 : U32), ((v >> 8n : U32) .&. 255 : U32), ((v >> 16n : U32) .&. 255 : U32), (v >> 24n : U32)]

# 2.3.1: the header's optional fields
# -----------------------------------

# FLG bit i (0: FTEXT, 1: FHCRC, 2: FEXTRA, 3: FNAME, 4: FCOMMENT)
def flag(+flg: U32, i: Nat) -> Bool:
  U32.is_eq((U32.shrn(flg, i) .&. 1 : U32), 1)

def bytes_eq(xs: List<&2, U32>, ys: List<&2, U32>) -> Bool:
  match xs ys:
    case Nil{} Nil{}:
      True{}
    case x <> xt y <> yt:
      Bool.and(U32.is_eq(x, y), bytes_eq(xt, yt))
    case _ _:
      False{}

def all_nonzero(s: List<&2, U32>) -> Bool:
  match s:
    case Nil{}:
      True{}
    case b <> t:
      Bool.and(U32.is_ne(b, 0), all_nonzero(t))

def extra_ok.go(m: List<&2, U32>) -> Bool:
  match m:
    case x0 <> mm:
      match mm:
        case x1 <> data:
          Nat.is_eq(List.length(&2, U32, data), U32.to_nat((x0 + 256 * x1 : U32)))
        case Nil{}:
          False{}
    case Nil{}:
      False{}

def extra_ok.if(+xs: List<&2, U32>, set: Bool) -> Bool:
  match set:
    case False{}:
      List.is_empty(&2, U32, xs)
    case True{}:
      extra_ok.go(xs)

# FEXTRA: when set, XLEN (2 bytes) then XLEN bytes; else nothing
def extra_ok(+flg: U32, +xs: List<&2, U32>) -> Bool:
  extra_ok.if(xs, flag(flg, 2n))

def zstr_ok.go(+s: List<&2, U32>) -> Bool:
  +k = Nat.sub(List.length(&2, U32, s), 1n)
  Bool.and(bytes_eq(List.drop(&2, U32, s, k), [0]), all_nonzero(List.take(&2, U32, s, k)))

def zstr_ok.if(s: List<&2, U32>, set: Bool) -> Bool:
  match set:
    case False{}:
      List.is_empty(&2, U32, s)
    case True{}:
      zstr_ok.go(s)

# FNAME, FCOMMENT: when set, bytes other than 0, then a 0; else nothing
def zstr_ok(+flg: U32, i: Nat, s: List<&2, U32>) -> Bool:
  zstr_ok.if(s, flag(flg, i))

def hcrc_ok.if(+hdr: List<&2, U32>, c16: List<&2, U32>, set: Bool) -> Bool:
  match set:
    case False{}:
      List.is_empty(&2, U32, c16)
    case True{}:
      bytes_eq(c16, le16((crc32(hdr) .&. 65535 : U32)))

# FHCRC: when set, the two least significant bytes of the CRC32 of every
# header byte before them; else nothing
def hcrc_ok(+flg: U32, +hdr: List<&2, U32>, c16: List<&2, U32>) -> Bool:
  hcrc_ok.if(hdr, c16, flag(flg, 1n))

# the header up to the CRC16: ID1 = 31, ID2 = 139, CM = 8, FLG, MTIME,
# XFL, OS, then the optional fields
def header(+flg: U32, mtime: List<&2, U32>, xfl: U32, os: U32, ex: List<&2, U32>, nm: List<&2, U32>, cm: List<&2, U32>) -> List<&2, U32>:
  List.append(&2, U32, [31, 139, 8, flg], List.append(&2, U32, mtime, xfl <> os <> List.append(&2, U32, ex, List.append(&2, U32, nm, cm))))

# The relations
# -------------

# 2.3: `Member<bytes, out, tail>`: bytes begins with one member that
# decompresses to out, then tail. Its header: FLG's reserved bits 5 - 7
# are 0, MTIME is 4 bytes, the optional fields are as FLG says, every
# header byte is a byte. Then the compressed blocks (an `Inflate`), then
# CRC32, the CRC-32 of out, and ISIZE, out's length modulo 2^32.
type Member<-bytes: List<&2, U32>, -out: List<&2, U32>, -tail: List<&2, U32>> is Data:
  Member{flg: U32, hf: {U32.is_lt(flg, 32) == True{} : Bool}, mtime: List<&2, U32>, hm: {List.length(&2, U32, mtime) == 4n : Nat}, xfl: U32, os: U32, ex: List<&2, U32>, hx: {extra_ok(flg, ex) == True{} : Bool}, nm: List<&2, U32>, hn: {zstr_ok(flg, 3n, nm) == True{} : Bool}, cm: List<&2, U32>, hc: {zstr_ok(flg, 4n, cm) == True{} : Bool}, hby: {D.is_bytes(header(flg, mtime, xfl, os, ex, nm, cm)) == True{} : Bool}, c16: List<&2, U32>, h16: {hcrc_ok(flg, header(flg, mtime, xfl, os, ex, nm, cm), c16) == True{} : Bool}, rest: List<&2, U32>, hb: {bytes == List.append(&2, U32, header(flg, mtime, xfl, os, ex, nm, cm), List.append(&2, U32, c16, rest)) : List<&2, U32>}, after: List<&2, U32>, inf: D.Inflate<rest, out, after>, ht: {after == List.append(&2, U32, le32(crc32(out)), List.append(&2, U32, le32(U32.from_nat(List.length(&2, U32, out))), tail)) : List<&2, U32>}}

# 2.2: `Gzip<bytes, out>`: bytes is one or more members, and nothing after
# them; out is what they decompress to, one after the other
type Gzip<-bytes: List<&2, U32>, -out: List<&2, U32>> is Data:
  One{m: Member<bytes, out, []>}
  Many{o1: List<&2, U32>, rest: List<&2, U32>, m: Member<bytes, o1, rest>, o2: List<&2, U32>, k: Gzip<rest, o2>, ho: {out == List.append(&2, U32, o1, o2) : List<&2, U32>}}

# What a reader must reject
# -------------------------
# Not every way bytes can fail to be a gzip file: the ones a reader notices
# without having to tell bad compressed data from good (LAWS.bend's law
# rejected). A member whose CRC32 or ISIZE is not its data's; bytes after
# the members that cannot begin a member; a member's header that says
# another compression method than deflate or sets a reserved flag, or
# whose header CRC16 is not its header's; no bytes at all.

# `Members<bytes, out, tail>`: bytes begins with zero or more members that
# decompress, in order, to out, then tail
type Members<-bytes: List<&2, U32>, -out: List<&2, U32>, -tail: List<&2, U32>> is Data:
  Nomore{hb: {bytes == tail : List<&2, U32>}, ho: {out == [] : List<&2, U32>}}
  More{o1: List<&2, U32>, rest: List<&2, U32>, m: Member<bytes, o1, rest>, o2: List<&2, U32>, k: Members<rest, o2, tail>, ho: {out == List.append(&2, U32, o1, o2) : List<&2, U32>}}

# whether bytes begin with ID1 = 31, ID2 = 139, as every member does
def ids_ok(bs: List<&2, U32>) -> Bool:
  match bs:
    case x <> r:
      match r:
        case y <> s:
          Bool.and(U32.is_eq(x, 31), U32.is_eq(y, 139))
        case Nil{}:
          False{}
    case Nil{}:
      False{}

# `Damaged<bytes, out>`: bytes is not a gzip file; out is what its members
# up to the damage decompress to.
# - NoBytes: no bytes;
# - Stray: valid members (perhaps none), then bytes that do not begin with
#   ID1 ID2 (gzip(1) decompresses a file with trailing zeros, warns
#   "trailing garbage ignored" and exits 2; here they are damage);
# - BadCheck: valid members (perhaps none), then a member as `good` has
#   it, but whose 8 trailer bytes say le32(crc) le32(isize) instead, crc
#   not the CRC-32 of its data or isize not its length mod 2^32; then any
#   bytes;
# - BadHeader: valid members (perhaps none), then ID1 ID2, then a CM other
#   than 8 or a FLG with one of its reserved bits 5 - 7 set (as zlib and
#   gzip(1) reject them), then any bytes;
# - BadHcrc: valid members (perhaps none), then a member's header as
#   `Member` has it, FHCRC set, but its two CRC16 bytes c0 c1 are not the
#   low bytes of its CRC-32 (as zlib rejects it), then any bytes.
type Damaged<-bytes: List<&2, U32>, -out: List<&2, U32>> is Data:
  NoBytes{hb: {bytes == [] : List<&2, U32>}, ho: {out == [] : List<&2, U32>}}
  Stray{t: List<&2, U32>, k: Members<bytes, out, t>, hne: {List.is_empty(&2, U32, t) == False{} : Bool}, hid: {ids_ok(t) == False{} : Bool}}
  BadCheck{o1: List<&2, U32>, rest: List<&2, U32>, k: Members<bytes, o1, rest>, body: List<&2, U32>, o2: List<&2, U32>, tail: List<&2, U32>, good: Member<List.append(&2, U32, body, List.append(&2, U32, le32(crc32(o2)), List.append(&2, U32, le32(U32.from_nat(List.length(&2, U32, o2))), tail))), o2, tail>, crc: U32, isize: U32, hr: {rest == List.append(&2, U32, body, List.append(&2, U32, le32(crc), List.append(&2, U32, le32(isize), tail))) : List<&2, U32>}, bad: {Bool.and(U32.is_eq(crc, crc32(o2)), U32.is_eq(isize, U32.from_nat(List.length(&2, U32, o2)))) == False{} : Bool}, ho: {out == List.append(&2, U32, o1, o2) : List<&2, U32>}}
  BadHeader{t: List<&2, U32>, k: Members<bytes, out, t>, cm: U32, flg: U32, rest: List<&2, U32>, ht: {t == List.append(&2, U32, [31, 139, cm, flg], rest) : List<&2, U32>}, bad: {Bool.and(U32.is_eq(cm, 8), U32.is_lt(flg, 32)) == False{} : Bool}}
  BadHcrc{t: List<&2, U32>, k: Members<bytes, out, t>, flg: U32, hf: {U32.is_lt(flg, 32) == True{} : Bool}, mtime: List<&2, U32>, hm: {List.length(&2, U32, mtime) == 4n : Nat}, xfl: U32, os: U32, ex: List<&2, U32>, hx: {extra_ok(flg, ex) == True{} : Bool}, nm: List<&2, U32>, hn: {zstr_ok(flg, 3n, nm) == True{} : Bool}, cm: List<&2, U32>, hc: {zstr_ok(flg, 4n, cm) == True{} : Bool}, hby: {D.is_bytes(header(flg, mtime, xfl, os, ex, nm, cm)) == True{} : Bool}, hs: {flag(flg, 1n) == True{} : Bool}, c0: U32, c1: U32, bad: {hcrc_ok(flg, header(flg, mtime, xfl, os, ex, nm, cm), [c0, c1]) == False{} : Bool}, rest: List<&2, U32>, ht: {t == List.append(&2, U32, header(flg, mtime, xfl, os, ex, nm, cm), c0 <> c1 <> rest) : List<&2, U32>}}
