# ustar and pax archives (POSIX.1-2008, pax: "ustar Interchange Format"
# and "pax Interchange Format"), as a relation: `Archive<bytes, es>` holds
# when bytes is an archive whose entries are es, each with its type flag,
# its path and its data. Like gralha-deflate's SPEC.bend, this file is the
# specification the code is proved against, meant to be read beside the
# standard, and has no reader in it.
#
# What it covers, and where it decides:
# - a header must have the magic "ustar\0", the version "00" and a right
#   checksum (its 8 bytes counted as spaces); the fields besides name,
#   size, checksum, typeflag, magic, version and prefix are not read;
# - a numeric field is octal digits (at least one), then one or more
#   spaces or NULs, filling the field;
# - a name or prefix field ends at its first NUL (or fills the field); the
#   path is prefix "/" name, or name when prefix is empty;
# - every entry's data is size bytes, then padding to a multiple of 512
#   (any bytes); the type flag is kept as it is (0 or NUL: a regular file);
# - typeflag x (a pax extended header): its records are "len key=value\n",
#   len counting the whole record; the last path record, if any, is the
#   next entry's path, and the last size record, if any, its size, in
#   decimal digits (an empty value deletes either: the header's own field
#   stands); the entry's header's size field is then not read (bsdtar
#   writes 12 octal digits there from 8 GiB, base-256 from 64 GiB); at most
#   one x before an entry, and an entry must follow it; other keys are
#   ignored. A size is any Nat: the archives are of any size;
# - typeflag g (pax global records) is skipped;
# - the archive ends with two or more zero blocks, and nothing else.
import Base

# Bytes and fields
# ----------------

def is_bytes(bs: List<&2, U32>) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case b <> t:
      Bool.and(U32.is_lt(b, 256), is_bytes(t))

def bytes_eq(xs: List<&2, U32>, ys: List<&2, U32>) -> Bool:
  match xs ys:
    case Nil{} Nil{}:
      True{}
    case x <> xt y <> yt:
      Bool.and(U32.is_eq(x, y), bytes_eq(xt, yt))
    case _ _:
      False{}

def at(xs: List<&2, U32>, i: Nat) -> U32:
  Maybe.default(&2, U32, List.get(&2, U32, xs, i), 0)

# the len bytes of a header from offset off
def field(blk: List<&2, U32>, off: Nat, len: Nat) -> List<&2, U32>:
  List.take(&2, U32, List.drop(&2, U32, blk, off), len)

def nul_at.if(z: Bool, later: Nat) -> Nat:
  match z:
    case True{}:
      0n
    case False{}:
      1n+later

# the index of a field's first NUL (its length if none)
def nul_at(f: List<&2, U32>) -> Nat:
  match f:
    case Nil{}:
      0n
    case b <> t:
      nul_at.if(U32.is_eq(b, 0), nul_at(t))

# a name field's bytes up to its first NUL (all of them if none)
def cstr(+f: List<&2, U32>) -> List<&2, U32>:
  List.take(&2, U32, f, nul_at(f))

def sum(bs: List<&2, U32>) -> U32:
  match bs:
    case Nil{}:
      0
    case b <> t:
      (b + sum(t) : U32)

# Numbers
# -------

def is_odigit(+b: U32) -> Bool:
  Bool.and(U32.is_le(48, b), U32.is_le(b, 55))

def odigits(ds: List<&2, U32>) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case d <> t:
      Bool.and(is_odigit(d), odigits(t))

def is_ddigit(+b: U32) -> Bool:
  Bool.and(U32.is_le(48, b), U32.is_le(b, 57))

def ddigits(ds: List<&2, U32>) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case d <> t:
      Bool.and(is_ddigit(d), ddigits(t))

def terms(ts: List<&2, U32>) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case +t <> u:
      Bool.and(Bool.or(U32.is_eq(t, 32), U32.is_eq(t, 0)), terms(u))

# the value of octal digits, most significant first, as a Nat (a size
# field's 11 digits may pass 2^32)
def octn.go(ds: List<&2, U32>, acc: Nat) -> Nat:
  match ds:
    case Nil{}:
      acc
    case d <> t:
      octn.go(t, Nat.add(Nat.mul(acc, 8n), U32.to_nat((d - 48 : U32))))

def octn(ds: List<&2, U32>) -> Nat:
  octn.go(ds, 0n)

# the same in U32, for the checksum field (at most 7 digits: no overflow)
def oct32.go(ds: List<&2, U32>, acc: U32) -> U32:
  match ds:
    case Nil{}:
      acc
    case d <> t:
      oct32.go(t, (acc * 8 + (d - 48) : U32))

def oct32(ds: List<&2, U32>) -> U32:
  oct32.go(ds, 0)

# decimal digits, most significant first (a pax record's length)
def decn.go(ds: List<&2, U32>, acc: Nat) -> Nat:
  match ds:
    case Nil{}:
      acc
    case d <> t:
      decn.go(t, Nat.add(Nat.mul(acc, 10n), U32.to_nat((d - 48 : U32))))

def decn(ds: List<&2, U32>) -> Nat:
  decn.go(ds, 0n)

# `Octal<f, ds>`: the numeric field f is the octal digits ds (at least
# one), then one or more spaces or NULs
type Octal<-f: List<&2, U32>, -ds: List<&2, U32>> is Data:
  Octal{ts: List<&2, U32>, hf: {f == List.append(&2, U32, ds, ts) : List<&2, U32>}, hd: {Bool.and(Bool.not(List.is_empty(&2, U32, ds)), odigits(ds)) == True{} : Bool}, ht: {Bool.and(Bool.not(List.is_empty(&2, U32, ts)), terms(ts)) == True{} : Bool}}

# Headers
# -------

# "ustar\0" and "00"
def MAGIC() -> List<&2, U32>:
  [117, 115, 116, 97, 114, 0]

def VERSION() -> List<&2, U32>:
  [48, 48]

# the checksum: the sum of the header's bytes, the checksum field's 8
# bytes counted as spaces
def checksum(+blk: List<&2, U32>) -> U32:
  (sum(List.take(&2, U32, blk, 148n)) + 256 + sum(List.drop(&2, U32, blk, 156n)) : U32)

def path_of.if(n: List<&2, U32>, p: List<&2, U32>, empty: Bool) -> List<&2, U32>:
  match empty:
    case True{}:
      n
    case False{}:
      List.append(&2, U32, p, 47 <> n)

# the path a header names: prefix "/" name, or name when prefix is empty
def path_of(+blk: List<&2, U32>) -> List<&2, U32>:
  +p = cstr(field(blk, 345n, 155n))
  path_of.if(cstr(field(blk, 0n, 100n)), p, List.is_empty(&2, U32, p))

# `Header<blk, kind, path, size>`: blk is a ustar header block of type
# flag kind (byte 156), for path, whose data is size bytes (its size field)
type Header<-blk: List<&2, U32>, -kind: U32, -path: List<&2, U32>, -size: Nat> is Data:
  Header{hl: {List.length(&2, U32, blk) == 512n : Nat}, hm: {bytes_eq(field(blk, 257n, 6n), MAGIC()) == True{} : Bool}, hv: {bytes_eq(field(blk, 263n, 2n), VERSION()) == True{} : Bool}, sd: List<&2, U32>, sz: Octal<field(blk, 124n, 12n), sd>, hs: {octn(sd) == size : Nat}, cd: List<&2, U32>, ck: Octal<field(blk, 148n, 8n), cd>, hc: {oct32(cd) == checksum(blk) : U32}, hk: {at(blk, 156n) == kind : U32}, hp: {path_of(blk) == path : List<&2, U32>}}

# `HeaderP<blk, kind, path>`: blk is a header block as Header says, but
# for its size field, which is not read (a pax size record gives the size)
type HeaderP<-blk: List<&2, U32>, -kind: U32, -path: List<&2, U32>> is Data:
  HeaderP{hl: {List.length(&2, U32, blk) == 512n : Nat}, hm: {bytes_eq(field(blk, 257n, 6n), MAGIC()) == True{} : Bool}, hv: {bytes_eq(field(blk, 263n, 2n), VERSION()) == True{} : Bool}, cd: List<&2, U32>, ck: Octal<field(blk, 148n, 8n), cd>, hc: {oct32(cd) == checksum(blk) : U32}, hk: {at(blk, 156n) == kind : U32}, hp: {path_of(blk) == path : List<&2, U32>}}

# pax records
# -----------

# a record's key and value
type Kv is Data:
  Kv{key: List<&2, U32>, val: List<&2, U32>}

def has_eq(k: List<&2, U32>) -> Bool:
  match k:
    case Nil{}:
      False{}
    case b <> t:
      Bool.or(U32.is_eq(b, 61), has_eq(t))

# `Recs<data, kvs>`: data is pax records "len key=value\n", one after the
# other, with the keys and values kvs; len (decimal digits) counts the
# whole record, itself and the newline included; a key is not empty and
# has no "="
type Recs<-data: List<&2, U32>, -kvs: List<&2, Kv>> is Data:
  RNil{hd: {data == [] : List<&2, U32>}, hk: {kvs == [] : List<&2, Kv>}}
  RCon{ds: List<&2, U32>, key: List<&2, U32>, val: List<&2, U32>, rest: List<&2, U32>, hd: {data == List.append(&2, U32, ds, 32 <> List.append(&2, U32, key, 61 <> List.append(&2, U32, val, 10 <> rest))) : List<&2, U32>}, hn: {Bool.and(Bool.not(List.is_empty(&2, U32, ds)), ddigits(ds)) == True{} : Bool}, hl: {decn(ds) == Nat.add(List.length(&2, U32, ds), Nat.add(List.length(&2, U32, key), Nat.add(List.length(&2, U32, val), 3n))) : Nat}, hk: {Bool.and(Bool.not(List.is_empty(&2, U32, key)), Bool.not(has_eq(key))) == True{} : Bool}, kvs1: List<&2, Kv>, r: Recs<rest, kvs1>, he: {kvs == Kv{key, val} <> kvs1 : List<&2, Kv>}}

def last_path.if(+v: List<&2, U32>, later: Maybe<&2, List<&2, U32>>, is_path: Bool) -> Maybe<&2, List<&2, U32>>:
  match later:
    case Some{p}:
      Some{p}
    case None{}:
      match is_path:
        case True{}:
          Some{v}
        case False{}:
          None{}

# the value of the last "path" record
def last_path(kvs: List<&2, Kv>) -> Maybe<&2, List<&2, U32>>:
  match kvs:
    case Nil{}:
      None{}
    case Kv{k, +v} <> t:
      last_path.if(v, last_path(t), bytes_eq(k, [112, 97, 116, 104]))

def nonempty.if(+v: List<&2, U32>, empty: Bool) -> Maybe<&2, List<&2, U32>>:
  match empty:
    case True{}:
      None{}
    case False{}:
      Some{v}

def nonempty(m: Maybe<&2, List<&2, U32>>) -> Maybe<&2, List<&2, U32>>:
  match m:
    case None{}:
      None{}
    case Some{+v}:
      nonempty.if(v, List.is_empty(&2, U32, v))

# the path the records give the next entry: the last "path" record's
# value; a record with an empty value deletes it (POSIX: "If the value
# field is zero length, it shall delete any header block field ... of the
# same name"), so the header's own name stands
def pax_path(kvs: List<&2, Kv>) -> Maybe<&2, List<&2, U32>>:
  nonempty(last_path(kvs))

# the value of the last "size" record
def last_size(kvs: List<&2, Kv>) -> Maybe<&2, List<&2, U32>>:
  match kvs:
    case Nil{}:
      None{}
    case Kv{k, +v} <> t:
      last_path.if(v, last_size(t), bytes_eq(k, [115, 105, 122, 101]))

def size_val(m: Maybe<&2, List<&2, U32>>) -> Maybe<&2, Nat>:
  match m:
    case None{}:
      None{}
    case Some{v}:
      Some{decn(v)}

# the size the records give the next entry: the last "size" record's
# value, in decimal (an empty one deletes it, as for the path)
def pax_size(kvs: List<&2, Kv>) -> Maybe<&2, Nat>:
  size_val(nonempty(last_size(kvs)))

# a size record's value (if any, not empty) is decimal digits
def size_ok.go(m: Maybe<&2, List<&2, U32>>) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{v}:
      ddigits(v)

def size_ok(kvs: List<&2, Kv>) -> Bool:
  size_ok.go(nonempty(last_size(kvs)))

# Archives
# --------

# an entry: its type flag, path and data
type Ent is Data:
  Ent{kind: U32, path: List<&2, U32>, data: List<&2, U32>}

# what a pax x header before an entry says about it: its path and size
type Ov is Data:
  NoPax{}
  Pax{path: Maybe<&2, List<&2, U32>>, size: Maybe<&2, Nat>}

def pick_path(ov: Ov, p: List<&2, U32>) -> List<&2, U32>:
  match ov:
    case NoPax{}:
      p
    case Pax{m, z}:
      Maybe.default(&2, List<&2, U32>, m, p)

def ov_size(ov: Ov) -> Maybe<&2, Nat>:
  match ov:
    case NoPax{}:
      None{}
    case Pax{m, z}:
      z

# `EHdr<ov, blk, kind, path, size>`: an entry's header block: its own
# size field gives the size (Own), or a pax size record before it does
# (Over: then the size field is not read)
type EHdr<-ov: Ov, -blk: List<&2, U32>, -kind: U32, -path: List<&2, U32>, -size: Nat> is Data:
  Own{ho: {ov_size(ov) == None{} : Maybe<&2, Nat>}, h: Header<blk, kind, path, size>}
  Over{ho: {ov_size(ov) == Some{size} : Maybe<&2, Nat>}, h: HeaderP<blk, kind, path>}

# the padding after size bytes of data: up to a multiple of 512
def pad512(+size: Nat) -> Nat:
  Nat.mod(Nat.sub(512n, Nat.mod(size, 512n)), 512n)

# `Tar<ov, bytes, es>`: bytes is a sequence of entries es, then the end;
# ov is what a pax x header just before says about the first entry
type Tar<-ov: Ov, -bytes: List<&2, U32>, -es: List<&2, Ent>> is Data:
  # two or more zero blocks, then nothing
  End{hv: {ov == NoPax{} : Ov}, k: Nat, hk: {Nat.is_le(2n, k) == True{} : Bool}, hb: {bytes == List.replicate(U32, Nat.mul(512n, k), 0) : List<&2, U32>}, he: {es == [] : List<&2, Ent>}}
  # an entry: its header, its data, its padding; any type flag but x and g
  Entry{blk: List<&2, U32>, kind: U32, path: List<&2, U32>, size: Nat, h: EHdr<ov, blk, kind, path, size>, hk: {Bool.or(U32.is_eq(kind, 120), U32.is_eq(kind, 103)) == False{} : Bool}, data: List<&2, U32>, pad: List<&2, U32>, rest: List<&2, U32>, hb: {bytes == List.append(&2, U32, blk, List.append(&2, U32, data, List.append(&2, U32, pad, rest))) : List<&2, U32>}, hd: {List.length(&2, U32, data) == size : Nat}, hp: {List.length(&2, U32, pad) == pad512(size) : Nat}, es1: List<&2, Ent>, r: Tar<NoPax{}, rest, es1>, he: {es == Ent{kind, pick_path(ov, path), data} <> es1 : List<&2, Ent>}}
  # a pax x header: its records' last path and size are the next entry's
  # (what follows must be an entry: End, PaxX and PaxG all need NoPax)
  PaxX{hv: {ov == NoPax{} : Ov}, blk: List<&2, U32>, path: List<&2, U32>, size: Nat, h: Header<blk, 120, path, size>, data: List<&2, U32>, pad: List<&2, U32>, rest: List<&2, U32>, hb: {bytes == List.append(&2, U32, blk, List.append(&2, U32, data, List.append(&2, U32, pad, rest))) : List<&2, U32>}, hd: {List.length(&2, U32, data) == size : Nat}, hp: {List.length(&2, U32, pad) == pad512(size) : Nat}, kvs: List<&2, Kv>, rs: Recs<data, kvs>, hz: {size_ok(kvs) == True{} : Bool}, r: Tar<Pax{pax_path(kvs), pax_size(kvs)}, rest, es>}
  # a pax g header: skipped
  PaxG{hv: {ov == NoPax{} : Ov}, blk: List<&2, U32>, path: List<&2, U32>, size: Nat, h: Header<blk, 103, path, size>, data: List<&2, U32>, pad: List<&2, U32>, rest: List<&2, U32>, hb: {bytes == List.append(&2, U32, blk, List.append(&2, U32, data, List.append(&2, U32, pad, rest))) : List<&2, U32>}, hd: {List.length(&2, U32, data) == size : Nat}, hp: {List.length(&2, U32, pad) == pad512(size) : Nat}, kvs: List<&2, Kv>, rs: Recs<data, kvs>, r: Tar<NoPax{}, rest, es>}

# `Archive<bytes, es>`: bytes, every one a byte, is an archive of the
# entries es
type Archive<-bytes: List<&2, U32>, -es: List<&2, Ent>> is Data:
  Archive{hb: {is_bytes(bytes) == True{} : Bool}, t: Tar<NoPax{}, bytes, es>}

# Entries with their metadata (bsdtar, GNU tar and pax archives)
# ===============================================================
# `MArchive<bytes, es>` is the full relation; it reads, besides the path,
# the type flag and the data, each entry's link name, mode, uid, gid,
# mtime, uname, gname and device numbers. (Archive above, the name/data
# relation, stays while the laws move to MArchive.) It decides:
# - a header's magic is POSIX's ("ustar\0" then "00") or GNU tar's
#   ("ustar  \0"); a GNU header's prefix field (GNU's atime) must start
#   with a NUL, so that its path is its name field, as GNU reads it;
# - a numeric field is leading spaces, octal digits (at least one), then
#   spaces or NULs (none when the digits fill the field, as libarchive and
#   GNU tar write 8-digit ids and 12-digit sizes), or base-256: a first
#   byte 128, then the value's bytes, most significant first; mtime also
#   takes a negative base-256 value: a first byte 255, the whole field the
#   value in two's complement (GNU tar's; bsdtar writes 11 such bytes and
#   a space, and a pax mtime record with it, which is what stands);
# - pax x records (the last of a key, an empty value deleting it, as for
#   path and size above) override the entry's path, linkpath, size, uid,
#   gid, uname, gname, mtime ("-"? digits ("." digits)?, kept as its
#   sign, seconds and fraction digits) and, for a device, SCHILY.devmajor
#   and SCHILY.devminor; their numeric values are decimal digits;
# - GNU tar's L and K headers: their data up to its first NUL is the next
#   entry's path (L) or link name (K); before an entry come at most one L
#   and at most one K, in either order (GNU tar writes K first), then at
#   most one x (a pax record overrides an L or K value);
# - the device fields are read for type flags 3 and 4 only (0 otherwise);
# - every entry's data is its size bytes, whatever its type flag (0 or
#   NUL a regular file, 1 a hard link, 2 a symlink, 3 and 4 char and block
#   devices, 5 a directory, 6 a FIFO; others kept as they are).

def spaces(ls: List<&2, U32>) -> Bool:
  match ls:
    case Nil{}:
      True{}
    case t <> u:
      Bool.and(U32.is_eq(t, 32), spaces(u))

# bytes as a number, most significant first
def be.go(bs: List<&2, U32>, acc: Nat) -> Nat:
  match bs:
    case Nil{}:
      acc
    case b <> t:
      be.go(t, Nat.add(Nat.mul(acc, 256n), U32.to_nat(b)))

def be(bs: List<&2, U32>) -> Nat:
  be.go(bs, 0n)

# each byte b as 255 - b
def cmpl(bs: List<&2, U32>) -> List<&2, U32>:
  match bs:
    case Nil{}:
      []
    case b <> t:
      (255 - b : U32) <> cmpl(t)

# `Num<f, v>`: the numeric field f holds v (octal, or base-256)
type Num<-f: List<&2, U32>, -v: Nat> is Data:
  NOct{ls: List<&2, U32>, ds: List<&2, U32>, ts: List<&2, U32>, hf: {f == List.append(&2, U32, ls, List.append(&2, U32, ds, ts)) : List<&2, U32>}, hl: {spaces(ls) == True{} : Bool}, hd: {Bool.and(Bool.not(List.is_empty(&2, U32, ds)), odigits(ds)) == True{} : Bool}, ht: {terms(ts) == True{} : Bool}, hv: {octn(ds) == v : Nat}}
  NB256{bs: List<&2, U32>, hf: {f == 128 <> bs : List<&2, U32>}, hv: {be(bs) == v : Nat}}

# a time: its sign, seconds and the digits of its fraction of a second
# (a header field's has none; -0 is not 0)
type Time is Data:
  Time{neg: Bool, sec: Nat, frac: List<&2, U32>}

# `SNum<f, t>`: the mtime field f holds t: a number, or a negative
# base-256 value, -(1 + the complement of the bytes after the first)
type SNum<-f: List<&2, U32>, -t: Time> is Data:
  SPos{v: Nat, n: Num<f, v>, ht: {t == Time{False{}, v, []} : Time}}
  SNeg{bs: List<&2, U32>, hf: {f == 255 <> bs : List<&2, U32>}, ht: {t == Time{True{}, 1n+be(cmpl(bs)), []} : Time}}

# a pax time's sign: none, or "-"
type Sign<-sg: List<&2, U32>, -neg: Bool> is Data:
  SPlus{hs: {sg == [] : List<&2, U32>}, hn: {neg == False{} : Bool}}
  SMinus{hs: {sg == [45] : List<&2, U32>}, hn: {neg == True{} : Bool}}

# its fraction: none, or "." and digits
type Frac<-fr: List<&2, U32>, -fs: List<&2, U32>> is Data:
  FNone{hf: {fr == [] : List<&2, U32>}, hs: {fs == [] : List<&2, U32>}}
  FDot{hf: {fr == 46 <> fs : List<&2, U32>}, hd: {Bool.and(Bool.not(List.is_empty(&2, U32, fs)), ddigits(fs)) == True{} : Bool}}

# `PTime<v, t>`: a pax mtime value v is t
type PTime<-v: List<&2, U32>, -t: Time> is Data:
  PTime{neg: Bool, sg: List<&2, U32>, s: Sign<sg, neg>, ds: List<&2, U32>, fr: List<&2, U32>, fs: List<&2, U32>, f: Frac<fr, fs>, hf: {v == List.append(&2, U32, sg, List.append(&2, U32, ds, fr)) : List<&2, U32>}, hd: {Bool.and(Bool.not(List.is_empty(&2, U32, ds)), ddigits(ds)) == True{} : Bool}, ht: {t == Time{neg, decn(ds), fs} : Time}}

# `Fld<p, f, v>`: an entry's numeric value v: the pax value p (decimal
# digits) when there is one, else the header field f's
type Fld<-p: Maybe<&2, List<&2, U32>>, -f: List<&2, U32>, -v: Nat> is Data:
  FPax{ds: List<&2, U32>, hp: {p == Some{ds} : Maybe<&2, List<&2, U32>>}, hd: {ddigits(ds) == True{} : Bool}, hv: {decn(ds) == v : Nat}}
  FHdr{hp: {p == None{} : Maybe<&2, List<&2, U32>>}, n: Num<f, v>}

# `TFld<p, f, t>`: the same for the mtime
type TFld<-p: Maybe<&2, List<&2, U32>>, -f: List<&2, U32>, -t: Time> is Data:
  TPax{pv: List<&2, U32>, hp: {p == Some{pv} : Maybe<&2, List<&2, U32>>}, pt: PTime<pv, t>}
  THdr{hp: {p == None{} : Maybe<&2, List<&2, U32>>}, n: SNum<f, t>}

def is_dev(+k: U32) -> Bool:
  Bool.or(U32.is_eq(k, 51), U32.is_eq(k, 52))

# `Dev<k, p, f, v>`: a device number: read for a device (type flag k 3 or
# 4), else 0
type Dev<-k: U32, -p: Maybe<&2, List<&2, U32>>, -f: List<&2, U32>, -v: Nat> is Data:
  DRead{hk: {is_dev(k) == True{} : Bool}, fl: Fld<p, f, v>}
  DNone{hk: {is_dev(k) == False{} : Bool}, hv: {v == 0n : Nat}}

# the pax keys read
def KPATH() -> List<&2, U32>:
  [112, 97, 116, 104]

def KLINK() -> List<&2, U32>:
  [108, 105, 110, 107, 112, 97, 116, 104]

def KSIZE() -> List<&2, U32>:
  [115, 105, 122, 101]

def KUID() -> List<&2, U32>:
  [117, 105, 100]

def KGID() -> List<&2, U32>:
  [103, 105, 100]

def KUNAME() -> List<&2, U32>:
  [117, 110, 97, 109, 101]

def KGNAME() -> List<&2, U32>:
  [103, 110, 97, 109, 101]

def KMTIME() -> List<&2, U32>:
  [109, 116, 105, 109, 101]

# SCHILY.devmajor, SCHILY.devminor
def KMAJ() -> List<&2, U32>:
  [83, 67, 72, 73, 76, 89, 46, 100, 101, 118, 109, 97, 106, 111, 114]

def KMIN() -> List<&2, U32>:
  [83, 67, 72, 73, 76, 89, 46, 100, 101, 118, 109, 105, 110, 111, 114]

# the value of the last record of a key
def last_key(kvs: List<&2, Kv>, +key: List<&2, U32>) -> Maybe<&2, List<&2, U32>>:
  match kvs:
    case Nil{}:
      None{}
    case Kv{k, +v} <> t:
      last_path.if(v, last_key(t, key), bytes_eq(k, key))

# what the headers before an entry say about it: an L header's name, a K
# header's link name, an x header's records
type Pend is Data:
  Pend{l: Maybe<&2, List<&2, U32>>, k: Maybe<&2, List<&2, U32>>, x: Maybe<&2, List<&2, Kv>>}

def PNONE() -> Pend:
  Pend{None{}, None{}, None{}}

def px.of(x: Maybe<&2, List<&2, Kv>>, +key: List<&2, U32>) -> Maybe<&2, List<&2, U32>>:
  match x:
    case None{}:
      None{}
    case Some{kvs}:
      nonempty(last_key(kvs, key))

# the pax value of a key for the entry (an empty one deletes it)
def px(pd: Pend, +key: List<&2, U32>) -> Maybe<&2, List<&2, U32>>:
  match pd:
    case Pend{l, k, x}:
      px.of(x, key)

def gnu_l(pd: Pend) -> Maybe<&2, List<&2, U32>>:
  match pd:
    case Pend{l, k, x}:
      l

def gnu_k(pd: Pend) -> Maybe<&2, List<&2, U32>>:
  match pd:
    case Pend{l, k, x}:
      k

def or_else(m: Maybe<&2, List<&2, U32>>, d: List<&2, U32>) -> List<&2, U32>:
  Maybe.default(&2, List<&2, U32>, m, d)

# the entry's path: pax path, else the L name, else the header's
def e_path(+pd: Pend, +blk: List<&2, U32>) -> List<&2, U32>:
  or_else(px(pd, KPATH()), or_else(gnu_l(pd), path_of(blk)))

# its link name: pax linkpath, else the K name, else the linkname field
def e_link(+pd: Pend, +blk: List<&2, U32>) -> List<&2, U32>:
  or_else(px(pd, KLINK()), or_else(gnu_k(pd), cstr(field(blk, 157n, 100n))))

def e_uname(+pd: Pend, +blk: List<&2, U32>) -> List<&2, U32>:
  or_else(px(pd, KUNAME()), cstr(field(blk, 265n, 32n)))

def e_gname(+pd: Pend, +blk: List<&2, U32>) -> List<&2, U32>:
  or_else(px(pd, KGNAME()), cstr(field(blk, 297n, 32n)))

# "ustar  \0"
def GNU_MAGIC() -> List<&2, U32>:
  [117, 115, 116, 97, 114, 32, 32, 0]

type Magic<-blk: List<&2, U32>> is Data:
  MPosix{hm: {bytes_eq(field(blk, 257n, 6n), MAGIC()) == True{} : Bool}, hv: {bytes_eq(field(blk, 263n, 2n), VERSION()) == True{} : Bool}}
  MGnu{hm: {bytes_eq(field(blk, 257n, 8n), GNU_MAGIC()) == True{} : Bool}, hp: {at(blk, 345n) == 0 : U32}}

# `Blk<blk, kind>`: blk is a header block (512 bytes, a magic, a right
# checksum) of type flag kind
type Blk<-blk: List<&2, U32>, -kind: U32> is Data:
  Blk{hl: {List.length(&2, U32, blk) == 512n : Nat}, mg: Magic<blk>, cd: List<&2, U32>, ck: Octal<field(blk, 148n, 8n), cd>, hc: {oct32(cd) == checksum(blk) : U32}, hk: {at(blk, 156n) == kind : U32}}

# an entry's metadata
type Meta is Data:
  Meta{mode: Nat, uid: Nat, gid: Nat, mtime: Time, uname: List<&2, U32>, gname: List<&2, U32>, maj: Nat, min: Nat}

# an entry: its type flag, path, link name, metadata and data
type MEnt is Data:
  MEnt{kind: U32, path: List<&2, U32>, link: List<&2, U32>, meta: Meta, data: List<&2, U32>}

# `Fields<pd, blk, kind, size, m>`: an entry's size and metadata m, from
# its header blk and what the headers before it say (pd)
type Fields<-pd: Pend, -blk: List<&2, U32>, -kind: U32, -size: Nat, -m: Meta> is Data:
  Fields{fz: Fld<px(pd, KSIZE()), field(blk, 124n, 12n), size>, mode: Nat, fm: Num<field(blk, 100n, 8n), mode>, uid: Nat, fu: Fld<px(pd, KUID()), field(blk, 108n, 8n), uid>, gid: Nat, fg: Fld<px(pd, KGID()), field(blk, 116n, 8n), gid>, mtime: Time, ft: TFld<px(pd, KMTIME()), field(blk, 136n, 12n), mtime>, maj: Nat, fj: Dev<kind, px(pd, KMAJ()), field(blk, 329n, 8n), maj>, min: Nat, fn: Dev<kind, px(pd, KMIN()), field(blk, 337n, 8n), min>, hm: {m == Meta{mode, uid, gid, mtime, e_uname(pd, blk), e_gname(pd, blk), maj, min} : Meta}}

# x, g, L, K: headers about what follows, not entries
def is_meta(+k: U32) -> Bool:
  Bool.or(Bool.or(U32.is_eq(k, 120), U32.is_eq(k, 103)), Bool.or(U32.is_eq(k, 76), U32.is_eq(k, 75)))

# `MTar<pd, bytes, es>`: bytes is a sequence of entries es, then the end;
# pd is what the headers just before say about the first entry
type MTar<-pd: Pend, -bytes: List<&2, U32>, -es: List<&2, MEnt>> is Data:
  # two or more zero blocks, then nothing
  MEnd{hv: {pd == PNONE() : Pend}, k: Nat, hk: {Nat.is_le(2n, k) == True{} : Bool}, hb: {bytes == List.replicate(U32, Nat.mul(512n, k), 0) : List<&2, U32>}, he: {es == [] : List<&2, MEnt>}}
  # an entry: its header, its data, its padding
  MEntry{blk: List<&2, U32>, kind: U32, b: Blk<blk, kind>, hk: {is_meta(kind) == False{} : Bool}, size: Nat, m: Meta, f: Fields<pd, blk, kind, size, m>, data: List<&2, U32>, pad: List<&2, U32>, rest: List<&2, U32>, hb: {bytes == List.append(&2, U32, blk, List.append(&2, U32, data, List.append(&2, U32, pad, rest))) : List<&2, U32>}, hd: {List.length(&2, U32, data) == size : Nat}, hp: {List.length(&2, U32, pad) == pad512(size) : Nat}, es1: List<&2, MEnt>, r: MTar<PNONE(), rest, es1>, he: {es == MEnt{kind, e_path(pd, blk), e_link(pd, blk), m, data} <> es1 : List<&2, MEnt>}}
  # a pax x header: its records are about the next entry
  MPaxX{l: Maybe<&2, List<&2, U32>>, k: Maybe<&2, List<&2, U32>>, hv: {pd == Pend{l, k, None{}} : Pend}, blk: List<&2, U32>, b: Blk<blk, 120>, size: Nat, n: Num<field(blk, 124n, 12n), size>, data: List<&2, U32>, pad: List<&2, U32>, rest: List<&2, U32>, hb: {bytes == List.append(&2, U32, blk, List.append(&2, U32, data, List.append(&2, U32, pad, rest))) : List<&2, U32>}, hd: {List.length(&2, U32, data) == size : Nat}, hp: {List.length(&2, U32, pad) == pad512(size) : Nat}, kvs: List<&2, Kv>, rs: Recs<data, kvs>, r: MTar<Pend{l, k, Some{kvs}}, rest, es>}
  # a pax g header: skipped
  MPaxG{hv: {pd == PNONE() : Pend}, blk: List<&2, U32>, b: Blk<blk, 103>, size: Nat, n: Num<field(blk, 124n, 12n), size>, data: List<&2, U32>, pad: List<&2, U32>, rest: List<&2, U32>, hb: {bytes == List.append(&2, U32, blk, List.append(&2, U32, data, List.append(&2, U32, pad, rest))) : List<&2, U32>}, hd: {List.length(&2, U32, data) == size : Nat}, hp: {List.length(&2, U32, pad) == pad512(size) : Nat}, kvs: List<&2, Kv>, rs: Recs<data, kvs>, r: MTar<PNONE(), rest, es>}
  # a GNU L header: the next entry's path
  MGnuL{k: Maybe<&2, List<&2, U32>>, hv: {pd == Pend{None{}, k, None{}} : Pend}, blk: List<&2, U32>, b: Blk<blk, 76>, size: Nat, n: Num<field(blk, 124n, 12n), size>, data: List<&2, U32>, pad: List<&2, U32>, rest: List<&2, U32>, hb: {bytes == List.append(&2, U32, blk, List.append(&2, U32, data, List.append(&2, U32, pad, rest))) : List<&2, U32>}, hd: {List.length(&2, U32, data) == size : Nat}, hp: {List.length(&2, U32, pad) == pad512(size) : Nat}, r: MTar<Pend{Some{cstr(data)}, k, None{}}, rest, es>}
  # a GNU K header: the next entry's link name
  MGnuK{l: Maybe<&2, List<&2, U32>>, hv: {pd == Pend{l, None{}, None{}} : Pend}, blk: List<&2, U32>, b: Blk<blk, 75>, size: Nat, n: Num<field(blk, 124n, 12n), size>, data: List<&2, U32>, pad: List<&2, U32>, rest: List<&2, U32>, hb: {bytes == List.append(&2, U32, blk, List.append(&2, U32, data, List.append(&2, U32, pad, rest))) : List<&2, U32>}, hd: {List.length(&2, U32, data) == size : Nat}, hp: {List.length(&2, U32, pad) == pad512(size) : Nat}, r: MTar<Pend{l, Some{cstr(data)}, None{}}, rest, es>}

# `MArchive<bytes, es>`: bytes, every one a byte, is an archive of the
# entries es, with their metadata
type MArchive<-bytes: List<&2, U32>, -es: List<&2, MEnt>> is Data:
  MArchive{hb: {is_bytes(bytes) == True{} : Bool}, t: MTar<PNONE(), bytes, es>}

# bsdtar's encoding of an entry's head
# ====================================
# `bsd_head(b)` is what bsdtar 3.5.3 (libarchive 3.7.4's "restricted pax"
# writer, archive_write_set_format_pax.c over _ustar.c) writes before an
# entry's data: a pax 'x' header, its records and their padding when the
# entry needs one, then the entry's ustar header. The writer is proved to
# write it (LAWS.bend's head_spec), and the relations above read it.
#
# - numeric fields (mode, uid, gid, devmajor, devminor: 8 bytes) are 6
#   octal digits, a space and a NUL; values past that 7 digits and a NUL,
#   then 8 digits, then base-256 (128, then 7 bytes); the size field (12
#   bytes) 11 digits and a space, then 12 digits, then base-256; the mtime
#   field 11 digits and a space; negative or past 8^11 - 1, 11 base-256
#   bytes (two's complement, first byte | 128) and a space; the checksum 6
#   digits, a NUL and a space;
# - the name: as it is when ustar's name and prefix hold it (prefix "/"
#   name, the prefix at most 155 bytes, the name at most 100), else
#   libarchive's build_ustar_entry_name: a cut of the path's directories,
#   then the file name (cut to the room left, at most 98 bytes; 97 and a
#   '/' for a directory); a pax path record carries the whole path;
# - pax records, in libarchive's order: "hdrcharset=BINARY" when the path,
#   link, uname or gname is not strict UTF-8, then path (not ASCII, or no ustar
#   split), linkpath (over 100 bytes or not ASCII), gid (2^18 and up),
#   gname (over 31 bytes or not ASCII), uid, uname (likewise), the device
#   numbers (SCHILY.devmajor, SCHILY.devminor, 2^18 and up), mtime (when
#   there are records for the rest and the time has nanoseconds, and
#   whenever it is negative or past 8^11 - 1: "-"? seconds ("." the
#   nanoseconds' 9 digits less their trailing zeros)?), size (8^11 and up);
# - the 'x' header: named dirname/PaxHeader/basename (build_ustar_entry_name
#   with "PaxHeader/" inserted; "PaxHeader/blank" for an empty path,
#   "/PaxHeader/rootdir" for "/", "PaxHeader/currentdir" for "."), its
#   mode the entry's low 9 bits, uid and gid clipped to 777777 octal, mtime
#   clipped to [0, 8^11 - 1], no link name, the entry's uname and gname,
#   device fields 0, its size the records' length;
# - one departure from bsdtar's bytes: when the 'x' header's name field
#   would start with gzip's magic (31, 139: a path component starting with
#   them), the name is "./" and that name (past 98 bytes, the constant
#   "./PaxHeader/gzip-magic"), so that no archive reads as gzip'd.

# what bsdtar archives of an entry: path and link name as bytes, mode,
# uid, gid, size; mtime as its sign, seconds (the magnitude, for a
# negative one: libarchive's floor seconds) and nanoseconds; owner names;
# device numbers (written for type flags 3 and 4)
type BHead is Data:
  BHead{path: List<&2, U32>, kind: U32, mode: Nat, uid: Nat, gid: Nat, size: Nat, mneg: Bool, msec: Nat, ns: Nat, uname: List<&2, U32>, gname: List<&2, U32>, link: List<&2, U32>, maj: Nat, min: Nat}

def bpick(c: Bool, a: List<&2, U32>, b: List<&2, U32>) -> List<&2, U32>:
  match c:
    case True{}:
      a
    case False{}:
      b

def npick(c: Bool, a: Nat, b: Nat) -> Nat:
  match c:
    case True{}:
      a
    case False{}:
      b

# Numbers
# -------

# v < 8^k (dividing k times: no power to unfold)
def ofits(k: Nat, v: Nat) -> Bool:
  match k:
    case 0n:
      Nat.is_eq(v, 0n)
    case 1n+p:
      ofits(p, Nat.div(v, 8n))

# k octal digits of v (mod 8^k), most significant first, before tail
def odig(k: Nat, +v: Nat, tail: List<&2, U32>) -> List<&2, U32>:
  match k:
    case 0n:
      tail
    case 1n+p:
      odig(p, Nat.div(v, 8n), (48 + U32.from_nat(Nat.mod(v, 8n)) : U32) <> tail)

# k bytes of v (mod 256^k), most significant first, before tail
def bek(k: Nat, +v: Nat, tail: List<&2, U32>) -> List<&2, U32>:
  match k:
    case 0n:
      tail
    case 1n+p:
      bek(p, Nat.div(v, 256n), U32.from_nat(Nat.mod(v, 256n)) <> tail)

# decimal digits of v (at least one), before tail (fuel: v + 1 steps)
# (stop: the quotient is 0)
def decs.go(fuel: Nat, stop: Bool, +v: Nat, tail: List<&2, U32>) -> List<&2, U32>:
  match fuel stop:
    case _ True{}:
      tail
    case 0n False{}:
      tail
    case 1n+p False{}:
      decs.go(p, Nat.is_eq(Nat.div(v, 10n), 0n), Nat.div(v, 10n), (48 + U32.from_nat(Nat.mod(v, 10n)) : U32) <> tail)

def decs(+v: Nat) -> List<&2, U32>:
  decs.go(1n+v, False{}, v, [])

def SP_NUL() -> List<&2, U32>:
  [32, 0]

def SPC() -> List<&2, U32>:
  [32]

# mode, uid, gid, devmajor, devminor
def f_id.if(c6: Bool, c7: Bool, c8: Bool, +v: Nat) -> List<&2, U32>:
  match c6 c7 c8:
    case True{} _ _:
      odig(6n, v, SP_NUL())
    case False{} True{} _:
      odig(7n, v, [0])
    case False{} False{} True{}:
      odig(8n, v, [])
    case False{} False{} False{}:
      128 <> bek(7n, v, [])

def f_id(+v: Nat) -> List<&2, U32>:
  f_id.if(ofits(6n, v), ofits(7n, v), ofits(8n, v), v)

# the 'x' header's: 6 digits, past them 777777
def f_ids(+v: Nat) -> List<&2, U32>:
  bpick(ofits(6n, v), odig(6n, v, SP_NUL()), List.append(&2, U32, List.replicate(U32, 6n, 55), SP_NUL()))

def f_size.if(c11: Bool, c12: Bool, +v: Nat) -> List<&2, U32>:
  match c11 c12:
    case True{} _:
      odig(11n, v, SPC())
    case False{} True{}:
      odig(12n, v, [])
    case False{} False{}:
      128 <> bek(11n, v, [])

def f_size(+v: Nat) -> List<&2, U32>:
  f_size.if(ofits(11n, v), ofits(12n, v), v)

def f_mtime.if(+neg: Bool, c11: Bool, +sec: Nat) -> List<&2, U32>:
  match neg c11:
    case True{} _:
      List.append(&2, U32, cmpl(bek(11n, Nat.sub(sec, 1n), [])), SPC())
    case False{} True{}:
      odig(11n, sec, SPC())
    case False{} False{}:
      128 <> bek(10n, sec, SPC())

# -sec when neg: 256^11 - sec in 11 bytes is the complement of sec - 1's
def f_mtime(neg: Bool, +sec: Nat) -> List<&2, U32>:
  f_mtime.if(neg, ofits(11n, sec), sec)

def f_mtimes.if(neg: Bool, c11: Bool, +sec: Nat) -> List<&2, U32>:
  match neg c11:
    case True{} _:
      odig(11n, 0n, SPC())
    case False{} True{}:
      odig(11n, sec, SPC())
    case False{} False{}:
      List.append(&2, U32, List.replicate(U32, 11n, 55), SPC())

def f_mtimes(neg: Bool, +sec: Nat) -> List<&2, U32>:
  f_mtimes.if(neg, ofits(11n, sec), sec)

def ZDEV() -> List<&2, U32>:
  odig(6n, 0n, SP_NUL())

# Names
# -----

def nonascii(bs: List<&2, U32>) -> Bool:
  match bs:
    case Nil{}:
      False{}
    case b <> t:
      Bool.or(U32.is_le(128, b), nonascii(t))

# bytes [a, b) of s
def sub(s: List<&2, U32>, +a: Nat, b: Nat) -> List<&2, U32>:
  List.take(&2, U32, List.drop(&2, U32, s, a), Nat.sub(b, a))

# a field of n bytes: s cut or NUL-padded
def fieldn(+n: Nat, +s: List<&2, U32>) -> List<&2, U32>:
  List.append(&2, U32, List.take(&2, U32, s, n), List.replicate(U32, Nat.sub(n, List.length(&2, U32, s)), 0))

# the first index j >= k with s[j] = '/' (s's first byte at index i; hit:
# the byte before it, at i - 1, is one)
def slash_from(s: List<&2, U32>, +i: Nat, +k: Nat, hit: Bool) -> Maybe<&2, Nat>:
  match s hit:
    case _ True{}:
      Some{Nat.sub(i, 1n)}
    case Nil{} False{}:
      None{}
    case c <> t False{}:
      slash_from(t, 1n+i, k, Bool.and(Nat.is_le(k, i), U32.is_eq(c, 47)))

# the last index j in [1, k] with s[j] = '/' (s's first byte at index
# i), else best
def slash_back(s: List<&2, U32>, +i: Nat, +k: Nat, +best: Nat) -> Nat:
  match s:
    case Nil{}:
      best
    case c <> t:
      slash_back(t, 1n+i, k, npick(Bool.and(Bool.and(Nat.is_lt(0n, i), Nat.is_le(i, k)), U32.is_eq(c, 47)), i, best))

# ustar's split of a path into prefix and name: below 101 bytes no
# prefix; else at the first '/' that leaves at most 100 bytes after it
# (not the first byte, not the last, and at most 155 bytes before it);
# fits says whether one exists (if not, the name is the first 100 bytes)
type Split is Data:
  Split{fits: Bool, prefix: List<&2, U32>, name: List<&2, U32>}

def split.at_if(bad: Bool, +s: List<&2, U32>, +len: Nat, +j: Nat) -> Split:
  match bad:
    case True{}:
      Split{False{}, [], List.take(&2, U32, s, 100n)}
    case False{}:
      Split{True{}, List.take(&2, U32, s, j), sub(s, 1n+j, len)}

def split.at(+s: List<&2, U32>, +len: Nat, p: Maybe<&2, Nat>) -> Split:
  match p:
    case None{}:
      Split{False{}, [], List.take(&2, U32, s, 100n)}
    case Some{+j}:
      split.at_if(Bool.or(Nat.is_eq(1n+j, len), Nat.is_lt(155n, j)), s, len, j)

# (a '/' found at index 0 does not split: the search goes on from 1)
def split.p0j(+s: List<&2, U32>, +len: Nat, j: Nat) -> Split:
  match j:
    case 0n:
      split.at(s, len, slash_from(List.drop(&2, U32, s, 1n), 1n, 1n, False{}))
    case 1n+i:
      split.at(s, len, Some{1n+i})

def split.p0(+s: List<&2, U32>, +len: Nat, p: Maybe<&2, Nat>) -> Split:
  match p:
    case None{}:
      split.at(s, len, None{})
    case Some{j}:
      split.p0j(s, len, j)

def split.if(short: Bool, +s: List<&2, U32>, +len: Nat) -> Split:
  match short:
    case True{}:
      Split{True{}, [], s}
    case False{}:
      split.p0(s, len, slash_from(s, 0n, Nat.sub(len, 101n), False{}))

def split(+s: List<&2, U32>) -> Split:
  +len = List.length(&2, U32, s)
  split.if(Nat.is_le(len, 100n), s, len)

def split_fits(+p: Split) -> Bool:
  match p:
    case Split{fits, prefix, name}:
      fits

# a path's trailing "/" and "/." dropped: the reversed rest r, the count
# dropped and whether any was (k: 1 for a '/', 2 for "/.", 0 neither)
type Trail is Data:
  Trail{r: List<&2, U32>, n: Nat, slash: Bool}

def trail_k(+r: List<&2, U32>) -> Nat:
  npick(U32.is_eq(at(r, 0n), 47), 1n, npick(Bool.and(U32.is_eq(at(r, 0n), 46), U32.is_eq(at(r, 1n), 47)), 2n, 0n))

# (stop: k is 0)
def trail.go(fuel: Nat, +r: List<&2, U32>, +n: Nat, +sl: Bool, +k: Nat, stop: Bool) -> Trail:
  match fuel stop:
    case _ True{}:
      Trail{r, n, sl}
    case 0n False{}:
      Trail{r, n, sl}
    case 1n+p False{}:
      +r2 = List.drop(&2, U32, r, k)
      +k2 = trail_k(r2)
      trail.go(p, r2, Nat.add(n, k), True{}, k2, Nat.is_eq(k2, 0n))

def trail(+s: List<&2, U32>) -> Trail:
  +r = List.reverse(&2, U32, s)
  +k = trail_k(r)
  trail.go(List.length(&2, U32, s), r, 0n, False{}, k, Nat.is_eq(k, 0n))

# the length of a reversed path's last component (up to its '/')
# (stop: r starts with '/')
def comp_len(r: List<&2, U32>, stop: Bool) -> Nat:
  match r stop:
    case _ True{}:
      0n
    case Nil{} False{}:
      0n
    case c <> +t False{}:
      1n+comp_len(t, U32.is_eq(at(t, 0n), 47))

def PAXHEADER() -> List<&2, U32>:
  [80, 97, 120, 72, 101, 97, 100, 101, 114, 47]

# build_ustar_entry_name over the first len bytes of src: the prefix cut
# at the last '/' in its first 155 bytes (pe), then directories up to the
# room left (se), then "PaxHeader/" if ins, then the file name (cut to
# the room), then '/' for a directory. The file name's room is 98 bytes
# (97 for a directory), 11 less with "PaxHeader/"; what it leaves goes to
# the directories after the prefix.
def entry_name.go(+src: List<&2, U32>, +len: Nat, +ins: Bool, tr: Trail) -> List<&2, U32>:
  match tr:
    case Trail{+r, +dropped, +ns}:
      +fe = Nat.sub(len, dropped)
      +fn = Nat.sub(fe, comp_len(r, U32.is_eq(at(r, 0n), 47)))
      +sl0 = Nat.sub(npick(ns, 97n, 98n), npick(ins, 11n, 0n))
      +fe2 = Nat.min(Nat.add(fn, sl0), fe)
      +sl = Nat.sub(sl0, Nat.sub(fe2, fn))
      +w = List.take(&2, U32, src, 300n)
      +pe0 = slash_back(w, 0n, Nat.min(155n, fn), 0n)
      +pe = npick(Bool.and(Nat.is_lt(pe0, fn), U32.is_eq(at(w, pe0), 47)), 1n+pe0, pe0)
      +se0 = Nat.min(fn, Nat.add(pe, sl))
      +se1 = npick(Bool.or(U32.is_eq(at(w, se0), 47), Nat.is_eq(se0, pe)), se0, slash_back(List.drop(&2, U32, w, pe), pe, se0, pe))
      +se = npick(Bool.and(Nat.is_lt(se1, fn), U32.is_eq(at(w, se1), 47)), 1n+se1, se1)
      List.append(&2, U32, sub(w, 0n, pe), List.append(&2, U32, sub(w, pe, se), List.append(&2, U32, bpick(ins, PAXHEADER(), []), List.append(&2, U32, sub(src, fn, fe2), bpick(ns, [47], [])))))

def entry_name.if(short: Bool, +src: List<&2, U32>, +len: Nat, +ins: Bool) -> List<&2, U32>:
  match short:
    case True{}:
      List.take(&2, U32, src, len)
    case False{}:
      entry_name.go(src, len, ins, trail(List.take(&2, U32, src, len)))

def entry_name(+src: List<&2, U32>, +len: Nat, +ins: Bool) -> List<&2, U32>:
  entry_name.if(Bool.and(Nat.is_lt(len, 100n), Bool.not(ins)), src, len, ins)

# build_pax_attribute_name: dirname/PaxHeader/basename
def pax_name.go(+src: List<&2, U32>, tr: Trail) -> List<&2, U32>:
  match tr:
    case Trail{r, dropped, ns}:
      +p = Nat.sub(List.length(&2, U32, src), dropped)
      bpick(Nat.is_eq(p, 0n), List.append(&2, U32, [47], List.append(&2, U32, PAXHEADER(), [114, 111, 111, 116, 100, 105, 114])), bpick(Bool.and(Nat.is_eq(p, 1n), U32.is_eq(at(src, 0n), 46)), List.append(&2, U32, PAXHEADER(), [99, 117, 114, 114, 101, 110, 116, 100, 105, 114]), entry_name(src, p, True{})))

def pax_name.if(empty: Bool, +src: List<&2, U32>) -> List<&2, U32>:
  match empty:
    case True{}:
      List.append(&2, U32, PAXHEADER(), [98, 108, 97, 110, 107])
    case False{}:
      pax_name.go(src, trail(src))

def pax_name(+src: List<&2, U32>) -> List<&2, U32>:
  pax_name.if(List.is_empty(&2, U32, src), src)

# Records
# -------

# a record's length l: its rest (base bytes) and l's own digits
def rec_len(+base: Nat) -> Nat:
  +d = List.length(&2, U32, decs(base))
  +l = Nat.add(base, d)
  npick(Nat.is_eq(List.length(&2, U32, decs(l)), d), l, 1n+l)

# "LEN key=value\n"
def rec(+key: List<&2, U32>, +val: List<&2, U32>) -> List<&2, U32>:
  +l = rec_len(Nat.add(List.length(&2, U32, key), Nat.add(List.length(&2, U32, val), 3n)))
  List.append(&2, U32, decs(l), 32 <> List.append(&2, U32, key, 61 <> List.append(&2, U32, val, [10])))

def rec_if(+c: Bool, +key: List<&2, U32>, +val: List<&2, U32>) -> List<&2, U32>:
  bpick(c, rec(key, val), [])

# nanoseconds as "." and 9 digits less trailing zeros ("" for 0)
# leading '0's dropped (z: ds starts with one)
def drop0(ds: List<&2, U32>, z: Bool) -> List<&2, U32>:
  match ds z:
    case r False{}:
      r
    case Nil{} True{}:
      []
    case d <> +t True{}:
      drop0(t, U32.is_eq(at(t, 0n), 48))

def frac_strip(+ds: List<&2, U32>) -> List<&2, U32>:
  +r = List.reverse(&2, U32, ds)
  List.reverse(&2, U32, drop0(r, U32.is_eq(at(r, 0n), 48)))

# k decimal digits of v (mod 10^k), most significant first, before tail
def ddig(k: Nat, +v: Nat, tail: List<&2, U32>) -> List<&2, U32>:
  match k:
    case 0n:
      tail
    case 1n+p:
      ddig(p, Nat.div(v, 10n), (48 + U32.from_nat(Nat.mod(v, 10n)) : U32) <> tail)

def frac(+ns: Nat) -> List<&2, U32>:
  bpick(Nat.is_eq(ns, 0n), [], 46 <> frac_strip(ddig(9n, ns, [])))

def name_pax(+n: List<&2, U32>) -> Bool:
  Bool.or(Nat.is_lt(31n, List.length(&2, U32, n)), nonascii(n))

def path_pax(+p: List<&2, U32>) -> Bool:
  Bool.or(nonascii(p), Bool.not(split_fits(split(p))))

def link_pax(+l: List<&2, U32>) -> Bool:
  Bool.or(Nat.is_lt(100n, List.length(&2, U32, l)), nonascii(l))

# strict UTF-8 (RFC 3629): a lead byte, then the continuation bytes it
# needs, the first within [lo, hi] (no overlong forms, surrogates or code
# points past U+10FFFF), the others within [128, 191]
def upick(c: Bool, a: U32, b: U32) -> U32:
  match c:
    case True{}:
      a
    case False{}:
      b

# a lead byte: ASCII, or 194..244 (then 1, 2 or 3 continuation bytes)
def u8_ok(+b: U32) -> Bool:
  Bool.or(U32.is_lt(b, 128), Bool.and(U32.is_le(194, b), U32.is_lt(b, 245)))

def u8_need(+b: U32) -> Nat:
  npick(U32.is_lt(b, 128), 0n, npick(U32.is_lt(b, 224), 1n, npick(U32.is_lt(b, 240), 2n, 3n)))

def u8_lo(+b: U32) -> U32:
  upick(U32.is_eq(b, 224), 160, upick(U32.is_eq(b, 240), 144, 128))

def u8_hi(+b: U32) -> U32:
  upick(U32.is_eq(b, 237), 159, upick(U32.is_eq(b, 244), 143, 191))

# need continuation bytes are due, the next within [lo, hi]
def utf8.go(bs: List<&2, U32>, need: Nat, +lo: U32, +hi: U32) -> Bool:
  match bs need:
    case Nil{} n:
      Nat.is_eq(n, 0n)
    case +b <> t 1n+p:
      Bool.and(Bool.and(U32.is_le(lo, b), U32.is_le(b, hi)), utf8.go(t, p, 128, 191))
    case +b <> t 0n:
      Bool.and(u8_ok(b), utf8.go(t, u8_need(b), u8_lo(b), u8_hi(b)))

def utf8(bs: List<&2, U32>) -> Bool:
  utf8.go(bs, 0n, 128, 191)

def mt_out(+neg: Bool, +sec: Nat) -> Bool:
  Bool.or(neg, Bool.not(ofits(11n, sec)))

def big6(+v: Nat) -> Bool:
  Bool.not(ofits(6n, v))

# whether the entry has records for more than its size (then its mtime
# record, if it has nanoseconds, comes too)
def bsd_need(+b: BHead) -> Bool:
  match b:
    case BHead{+path, +kind, +mode, +uid, +gid, +size, +neg, +sec, +ns, +uname, +gname, +link, +maj, +min}:
      +dmaj = Bool.and(is_dev(kind), big6(maj))
      +dmin = Bool.and(is_dev(kind), big6(min))
      Bool.or(Bool.or(Bool.or(path_pax(path), link_pax(link)), Bool.or(big6(gid), name_pax(gname))), Bool.or(Bool.or(big6(uid), name_pax(uname)), Bool.or(Bool.or(dmaj, dmin), mt_out(neg, sec))))

# whether a name is not strict UTF-8 (libarchive cannot convert it: then
# "hdrcharset=BINARY" comes first)
def bsd_binary(+b: BHead) -> Bool:
  match b:
    case BHead{+path, +kind, +mode, +uid, +gid, +size, +neg, +sec, +ns, +uname, +gname, +link, +maj, +min}:
      Bool.not(Bool.and(Bool.and(utf8(path), utf8(link)), Bool.and(utf8(uname), utf8(gname))))

def KHDRCHARSET() -> List<&2, U32>:
  [104, 100, 114, 99, 104, 97, 114, 115, 101, 116]

def BINARY() -> List<&2, U32>:
  [66, 73, 78, 65, 82, 89]

# the value records, in libarchive's order
def bsd_recs.go(need: Bool, +b: BHead) -> List<&2, U32>:
  match b:
    case BHead{+path, +kind, +mode, +uid, +gid, +size, +neg, +sec, +ns, +uname, +gname, +link, +maj, +min}:
      +dmaj = Bool.and(is_dev(kind), big6(maj))
      +dmin = Bool.and(is_dev(kind), big6(min))
      List.append(&2, U32, rec_if(path_pax(path), KPATH(), path), List.append(&2, U32, rec_if(link_pax(link), KLINK(), link), List.append(&2, U32, rec_if(big6(gid), KGID(), decs(gid)), List.append(&2, U32, rec_if(name_pax(gname), KGNAME(), gname), List.append(&2, U32, rec_if(big6(uid), KUID(), decs(uid)), List.append(&2, U32, rec_if(name_pax(uname), KUNAME(), uname), List.append(&2, U32, rec_if(dmaj, KMAJ(), decs(maj)), List.append(&2, U32, rec_if(dmin, KMIN(), decs(min)), List.append(&2, U32, rec_if(Bool.and(need, Bool.or(mt_out(neg, sec), Bool.not(Nat.is_eq(ns, 0n)))), KMTIME(), List.append(&2, U32, bpick(neg, [45], []), List.append(&2, U32, decs(sec), frac(ns)))), rec_if(Bool.not(ofits(11n, size)), KSIZE(), decs(size)))))))))))

def bsd_recs(+b: BHead) -> List<&2, U32>:
  List.append(&2, U32, rec_if(bsd_binary(b), KHDRCHARSET(), BINARY()), bsd_recs.go(bsd_need(b), b))

# Blocks
# ------

# a header block from its fields, the checksum filled in
def bsd_block.of(+h: List<&2, U32>) -> List<&2, U32>:
  List.append(&2, U32, List.take(&2, U32, h, 148n), odig(6n, U32.to_nat(sum(h)), List.append(&2, U32, [0, 32], List.drop(&2, U32, h, 156n))))

def bsd_block(+sp: Split, +mode: List<&2, U32>, +uid: List<&2, U32>, +gid: List<&2, U32>, +size: List<&2, U32>, +mtime: List<&2, U32>, +t: U32, +link: List<&2, U32>, +uname: List<&2, U32>, +gname: List<&2, U32>, +maj: List<&2, U32>, +min: List<&2, U32>) -> List<&2, U32>:
  match sp:
    case Split{fits, prefix, name}:
      bsd_block.of(List.append(&2, U32, fieldn(100n, name), List.append(&2, U32, mode, List.append(&2, U32, uid, List.append(&2, U32, gid, List.append(&2, U32, size, List.append(&2, U32, mtime, List.append(&2, U32, List.replicate(U32, 8n, 32), t <> List.append(&2, U32, fieldn(100n, link), List.append(&2, U32, MAGIC(), List.append(&2, U32, VERSION(), List.append(&2, U32, fieldn(32n, uname), List.append(&2, U32, fieldn(32n, gname), List.append(&2, U32, maj, List.append(&2, U32, min, List.append(&2, U32, fieldn(155n, prefix), List.replicate(U32, 12n, 0)))))))))))))))))

# "././@LongHardLink" / "././@LongSymLink" for a link over 100 bytes
def LONGLINK(+hard: Bool) -> List<&2, U32>:
  List.append(&2, U32, [46, 47, 46, 47, 64, 76, 111, 110, 103], bpick(hard, [72, 97, 114, 100, 76, 105, 110, 107], [83, 121, 109, 76, 105, 110, 107]))

# a name field starting with gzip's magic
def gz_head(+sp: Split) -> Bool:
  match sp:
    case Split{fits, prefix, +name}:
      Bool.and(U32.is_eq(at(name, 0n), 31), U32.is_eq(at(name, 1n), 139))

def x_split.if(bad: Bool, +sp: Split, +pn: List<&2, U32>) -> Split:
  match bad:
    case False{}:
      sp
    case True{}:
      split(bpick(Nat.is_le(List.length(&2, U32, pn), 98n), List.append(&2, U32, [46, 47], pn), List.append(&2, U32, [46, 47], List.append(&2, U32, PAXHEADER(), [103, 122, 105, 112, 45, 109, 97, 103, 105, 99]))))

# the 'x' header's split: bsdtar's, but for a name field starting with
# gzip's magic
def x_split(+pn: List<&2, U32>) -> Split:
  +sp = split(pn)
  x_split.if(gz_head(sp), sp, pn)

# the 'x' header of records r
def bsd_xblock(+b: BHead, +r: List<&2, U32>) -> List<&2, U32>:
  match b:
    case BHead{+path, +kind, +mode, +uid, +gid, +size, +neg, +sec, +ns, +uname, +gname, +link, +maj, +min}:
      bsd_block(x_split(pax_name(path)), f_ids(Nat.mod(mode, 512n)), f_ids(uid), f_ids(gid), odig(11n, List.length(&2, U32, r), SPC()), f_mtimes(neg, sec), 120, [], uname, gname, ZDEV(), ZDEV())

# the entry's own header
def bsd_mblock(+b: BHead) -> List<&2, U32>:
  match b:
    case BHead{+path, +kind, +mode, +uid, +gid, +size, +neg, +sec, +ns, +uname, +gname, +link, +maj, +min}:
      +dv = is_dev(kind)
      bsd_block(split(bpick(path_pax(path), entry_name(path, List.length(&2, U32, path), False{}), path)), f_id(mode), f_id(uid), f_id(gid), f_size(size), f_mtime(neg, sec), kind, bpick(Nat.is_lt(100n, List.length(&2, U32, link)), LONGLINK(U32.is_eq(kind, 49)), link), uname, gname, bpick(dv, f_id(maj), ZDEV()), bpick(dv, f_id(min), ZDEV()))

def bsd_head.if(none: Bool, +b: BHead, +r: List<&2, U32>) -> List<&2, U32>:
  match none:
    case True{}:
      bsd_mblock(b)
    case False{}:
      List.append(&2, U32, bsd_xblock(b, r), List.append(&2, U32, r, List.append(&2, U32, List.replicate(U32, pad512(List.length(&2, U32, r)), 0), bsd_mblock(b))))

# bsdtar's head of an entry
def bsd_head(+b: BHead) -> List<&2, U32>:
  +r = bsd_recs(b)
  bsd_head.if(List.is_empty(&2, U32, r), b, r)

# What MArchive reads of it
# -------------------------

# the time read: the sign and seconds, and the nanoseconds' digits when
# there is an x header to carry them (bsd_need)
def bsd_time.go(need: Bool, +b: BHead) -> Time:
  match b:
    case BHead{+path, +kind, +mode, +uid, +gid, +size, +neg, +sec, +ns, +uname, +gname, +link, +maj, +min}:
      Time{neg, sec, bpick(need, frac_strip(bpick(Nat.is_eq(ns, 0n), [], ddig(9n, ns, []))), [])}

def bsd_time(+b: BHead) -> Time:
  bsd_time.go(bsd_need(b), b)

# the entry MArchive reads from bsd_head(b), data and padding
def bsd_ent.go(t: Time, +b: BHead, data: List<&2, U32>) -> MEnt:
  match b:
    case BHead{+path, +kind, +mode, +uid, +gid, +size, +neg, +sec, +ns, +uname, +gname, +link, +maj, +min}:
      +dv = is_dev(kind)
      MEnt{kind, path, link, Meta{mode, uid, gid, t, uname, gname, npick(dv, maj, 0n), npick(dv, min, 0n)}, data}

def bsd_ent(+b: BHead, data: List<&2, U32>) -> MEnt:
  bsd_ent.go(bsd_time(b), b, data)
