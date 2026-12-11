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
