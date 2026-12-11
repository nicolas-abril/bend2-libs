# gralha-ustar's laws. PROOF.bend proves each with a def of the same name;
# `bend PROOF.bend` prints ALL PROOFS CHECK once all of them hold.
#
# tar.bend models the archive round trip as pure functions over byte lists,
# over ustar.bend's real code: archive is what a tar c writes with
# Ustar.header, the data, Ustar.padding and the 1024-byte trailer;
# unarchive packs the bytes as Words.read packs a file and walks them as
# Ustar.walk does, with Ustar.header_at.
import Base
import ./tar.bend as T
import ./ustar.bend as Ustar
import ../byte-words/lists.bend as BL
import ../proof-kit/array.bend as Arr
import ../proof-kit/packed.bend as Pk
import ../proof-kit/lists.bend as Lk
import ./SPEC.bend as U
import ../u64/u64.bend as U64

# Reading an archive back gives its members, in order, for members whose
# names are at most 100 bytes with no NUL, every character and data byte
# below 256 (T.members_ok), and an archive of at most 1 GiB.
law archive:
  for ms: List<&1, T.Member>
  for ok: {T.members_ok(ms) == True{} : Bool}
  for big: {BL.large(T.archive(ms)) == True{} : Bool}
  {T.unarchive(T.archive(ms)) == ms : List<&1, T.Member>}

# A live header (its 512 bytes end within the n bytes read, and are not all
# zero) whose checksum field f (bytes 148..155) does not agree with the sum
# of its bytes (bytes 0..147 and 156..511, the field counted as eight
# spaces) reads as kind Ustar.bad_kind(), with no name and size 0, so the
# walk stops there.
law bad_sum:
  for arr: Array<U32>
  for off: U32
  for n: U32
  for s148: U32
  for sum: U32
  for f: String
  for live: {U32.is_ge((off + 512 : U32), (n + 1 : U32)) == False{} : Bool}
  for nz: {Ustar.hz_loop(128n, Ustar.Hz{arr, True{}}, (off >> 2n : U32)) == Ustar.Hz{arr, False{}} : Ustar.Hz}
  for e148: {Ustar.hk_loop(148n, Ustar.Hk{arr, 0}, off) == Ustar.Hk{arr, s148} : Ustar.Hk}
  for e356: {Ustar.hk_loop(356n, Ustar.Hk{arr, Ustar.ssum("        ", s148)}, (off + 156 : U32)) == Ustar.Hk{arr, sum} : Ustar.Hk}
  for ef: {Ustar.bytes_str(arr, (off + 148 : U32), 8) == (arr, f) : Array<U32> & String}
  for bad: {Ustar.sum_ok(f, sum) == False{} : Bool}
  {Ustar.header_at(arr, off, n) == Ustar.Hdr{arr, "", U64.zero(), Ustar.bad_kind(), off, False{}} : Ustar.Hdr}

# The archive is bytes: every value of an archive of members_ok members
# is below 256 (BL.bytes, which keeps each value's low byte, leaves it as
# it is).
law archive_bytes:
  for ms: List<&1, T.Member>
  for ok: {T.members_ok(ms) == True{} : Bool}
  {BL.bytes(T.archive(ms)) == T.archive(ms) : List<&2, U32>}

# A member's head
# ---------------
# Ustar.entry_head(name, size) is what goes before a member's data: its
# header, after a pax block (a pax 'x' header and its records, padded to
# 512) when the name is over 100 bytes or starts with gzip's magic, or the
# size is 8 GiB or more. The laws below hold for any size (a U64: below
# 2^64) and any name whose characters are bytes other than NUL
# (T.nchars_ok) and of at most 4096 bytes.

# Padding takes a size up to a multiple of 512: it is below 512 ...
law padding:
  for n: U64.U64
  {Nat.is_lt(U32.to_nat(Ustar.padding(n)), 512n) == True{} : Bool}

# ... and a size with its padding is a whole number of words (4 bytes)
law padded:
  for n: U64.U64
  {Nat.double(Nat.double(Pk.q4(Nat.add(U64.to_nat(n), U32.to_nat(Ustar.padding(n)))))) == Nat.add(U64.to_nat(n), U32.to_nat(Ustar.padding(n))) : Nat}

# A name of at most 4096 bytes has a pax record under 8 KiB (Lk.Bd(11n) =
# 8192): a bound on entry_len for the tar tool's own proofs. (header_at_x
# reads a record of any size within the archive.)
law record_len:
  for name: String
  for hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}
  {Nat.is_lt(U32.to_nat(Ustar.slen(Ustar.pax_record(name), 0)), Lk.Bd(11n)) == True{} : Bool}

# The head is entry_len(name) bytes ...
law head_len:
  for name: String
  for size: U64.U64
  for hc: {T.nchars_ok(name) == True{} : Bool}
  for hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}
  {String.length(Ustar.entry_head(name, size)) == U32.to_nat(Ustar.entry_len(name, size)) : Nat}

# ... every one of them a byte (below 256) ...
law head_bytes:
  for name: String
  for size: U64.U64
  for hc: {T.nchars_ok(name) == True{} : Bool}
  for hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}
  {BL.chars_ok(Ustar.entry_head(name, size)) == True{} : Bool}

# ... and it does not start with gzip's magic (31, 139), so an archive
# never does.
law head_magic:
  for name: String
  for size: U64.U64
  for hc: {T.nchars_ok(name) == True{} : Bool}
  for hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}
  {Ustar.starts_magic(Ustar.entry_head(name, size)) == False{} : Bool}

# Reading a member back
# ---------------------
# A member as tar c writes it (T.xmember_bytes: its head, its data, its
# padding) anywhere in a byte list xs, after the bytes pre, at a word
# boundary (|pre| = 4q), with xs packed at a depth d with room for it
# (as BL.pack_sized and Words.read pack it), read with its byte count n.

# A member with no pax block for its name (its size is below 2^31 here:
# no size record): header_at_x reads its header there, with the member's
# name and size.
law read_header:
  for d: Nat
  for hd: {Nat.is_lt(d, 32n) == True{} : Bool}
  for h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}
  for xs: List<&2, U32>
  for pre: List<&2, U32>
  for name: String
  for data: List<&2, U32>
  for rest: List<&2, U32>
  for hx: {xs == BL.app(pre, BL.app(T.xmember_bytes(name, data), rest)) : List<&2, U32>}
  for off: U32
  for hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}
  for q: Nat
  for hq: {Nat.double(Nat.double(q)) == Pk.lenn(pre) : Nat}
  for n: U32
  for hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}
  for room: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}
  for hc: {T.nchars_ok(name) == True{} : Bool}
  for hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}
  for hp: {Ustar.needs_pax(name) == False{} : Bool}
  {Ustar.header_at_x(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, T.size_of(data), 48, off, False{}} : Ustar.Hdr}

# A member with a pax block: header_at_x reads past the block, with the
# whole name from its record, the member's size, and the offset of the
# member's own header (the block's 512-byte header, record and padding
# after off).
law read_pax:
  for d: Nat
  for hd: {Nat.is_lt(d, 32n) == True{} : Bool}
  for h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}
  for xs: List<&2, U32>
  for pre: List<&2, U32>
  for name: String
  for data: List<&2, U32>
  for rest: List<&2, U32>
  for hx: {xs == BL.app(pre, BL.app(T.xmember_bytes(name, data), rest)) : List<&2, U32>}
  for off: U32
  for hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}
  for q: Nat
  for hq: {Nat.double(Nat.double(q)) == Pk.lenn(pre) : Nat}
  for n: U32
  for hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}
  for room: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}
  for hc: {T.nchars_ok(name) == True{} : Bool}
  for hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}
  for hp: {Ustar.needs_pax(name) == True{} : Bool}
  {Ustar.header_at_x(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, T.size_of(data), 48, (off + 512 + Ustar.slen(Ustar.pax_record(name), 0) + Ustar.pad32(Ustar.slen(Ustar.pax_record(name), 0)) : U32), False{}} : Ustar.Hdr}

# The trailer (1024 zero bytes) at the end of xs, the same way: header_at
# reads the archive's end there.
law read_end:
  for d: Nat
  for hd: {Nat.is_lt(d, 32n) == True{} : Bool}
  for h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}
  for xs: List<&2, U32>
  for pre: List<&2, U32>
  for hx: {xs == BL.app(pre, BL.zeros(1024n)) : List<&2, U32>}
  for off: U32
  for hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}
  for q: Nat
  for hq: {Nat.double(Nat.double(q)) == Pk.lenn(pre) : Nat}
  for n: U32
  for hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}
  for room: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}
  {Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}, U64.zero(), 0, off, True{}} : Ustar.Hdr}

# Reading a head in a window
# --------------------------
# tar x reads headers in a window: any array whose first n bytes
# (BL.unpack(arr, n)) hold a member's head but not necessarily its data,
# whatever its bytes past n.

# A member's head (Ustar.entry_head: a pax block when the name or the
# size needs one, then its header) anywhere in the first n bytes of any
# array, after pre, at a word boundary: header_at_x reads the member's
# header, its name and size (any size below 2^64), whatever follows in the
# array.
law read_head:
  for arr: Array<U32>
  for n: U32
  for pre: List<&2, U32>
  for name: String
  for size: U64.U64
  for rest: List<&2, U32>
  for hx: {BL.unpack(arr, n) == BL.app(pre, BL.app(BL.str_bytes(Ustar.entry_head(name, size)), rest)) : List<&2, U32>}
  for big: {BL.large(BL.unpack(arr, n)) == True{} : Bool}
  for off: U32
  for hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}
  for q: Nat
  for hq: {Nat.double(Nat.double(q)) == Pk.lenn(pre) : Nat}
  for hc: {T.nchars_ok(name) == True{} : Bool}
  for hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}
  {Ustar.header_at_x(arr, off, n) == Ustar.Hdr{arr, name, size, 48, (off + Ustar.entry_len(name, size) - 512 : U32), False{}} : Ustar.Hdr}

# A zero block there: the archive's end
law read_end_at:
  for arr: Array<U32>
  for n: U32
  for pre: List<&2, U32>
  for rest: List<&2, U32>
  for hx: {BL.unpack(arr, n) == BL.app(pre, BL.app(BL.zeros(512n), rest)) : List<&2, U32>}
  for big: {BL.large(BL.unpack(arr, n)) == True{} : Bool}
  for off: U32
  for hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}
  for q: Nat
  for hq: {Nat.double(Nat.double(q)) == Pk.lenn(pre) : Nat}
  {Ustar.header_at_x(arr, off, n) == Ustar.Hdr{arr, SNil{}, U64.zero(), 0, off, True{}} : Ustar.Hdr}

# The code against the specification (SPEC.bend)
# ----------------------------------------------

# a member as the specification's entry: a regular file (type flag '0')
def ent_of(m: T.Member) -> U.Ent:
  match m:
    case T.Member{name, data}:
      U.Ent{48, BL.str_bytes(name), data}

def ents(ms: List<&1, T.Member>) -> List<&2, U.Ent>:
  match ms:
    case Nil{}:
      []
    case Con{m, t}:
      ent_of(m) <> ents(t)

def file_if(dir: Bool, path: List<&2, U32>, data: List<&2, U32>, rest: List<&2, U.Ent>) -> List<&2, U.Ent>:
  match dir:
    case True{}:
      rest
    case False{}:
      U.Ent{48, path, data} <> rest

# what tar x makes of an archive's entries: every entry but a directory
# (type flag '5', skipped: there is no mkdir), in order, as a regular file
# with the entry's path and data; links, devices and FIFOs included
def files(es: List<&2, U.Ent>) -> List<&2, U.Ent>:
  match es:
    case Nil{}:
      []
    case Con{U.Ent{+kind, path, data}, t}:
      file_if(U32.is_eq(kind, 53), path, data, files(t))

# tar c writes ustar: the archive the tool writes (xarchive: a pax header
# first for a long or magic name, or a size of 8 GiB or more) of members
# with names of bytes other than NUL and data of bytes, any member's data
# below 2^64 bytes (each name below 1 GiB: T.xsizes_ok), is an archive
# SPEC.bend accepts, whose entries are the members, in order, as regular
# files
law conforms:
  for ms: List<&1, T.Member>
  for ok: {T.xmembers_ok(ms) == True{} : Bool}
  for fit: {T.xsizes_ok(ms) == True{} : Bool}
  U.Archive<T.xarchive(ms), ents(ms)>

# tar x reads ustar: for any archive SPEC.bend accepts (ustar or pax, any
# writer) of at most 1 GiB, the pax-aware walk the tool runs gives its
# entries but directories, in order, each with its path and data. (The
# walk holds the whole archive in one array: the bound is the array's.
# Member by member, read_head reads any size.)
law complete:
  for xs: List<&2, U32>
  for es: List<&2, U.Ent>
  for v: U.Archive<xs, es>
  for big: {BL.large(xs) == True{} : Bool}
  {ents(T.xunarchive(xs)) == files(es) : List<&2, U.Ent>}

# Sizes: digits of a U64
# ----------------------
# The pax size record's decimal (Ustar.dec64) and the size field's octal
# digits, over Ustar.divq / divr (a U64 divided by a U32).

law divmod:
  for x: U64.U64
  for d: U32
  for h0: {Nat.is_lt(0n, U32.to_nat(d)) == True{} : Bool}
  for h1: {Nat.is_lt(U32.to_nat(d), 1n+U64.up(31n, 1n)) == True{} : Bool}
  {Nat.add(Nat.mul(U64.to_nat(Ustar.divq(x, d)), U32.to_nat(d)), U32.to_nat(Ustar.divr(x, d))) == U64.to_nat(x) : Nat}

law divr:
  for x: U64.U64
  for d: U32
  for h0: {Nat.is_lt(0n, U32.to_nat(d)) == True{} : Bool}
  for h1: {Nat.is_lt(U32.to_nat(d), 1n+U64.up(31n, 1n)) == True{} : Bool}
  {Nat.is_lt(U32.to_nat(Ustar.divr(x, d)), U32.to_nat(d)) == True{} : Bool}

# dec64(v) is v's decimal digits (at least one) ...
law dec64:
  for v: U64.U64
  {U.decn(BL.str_bytes(Ustar.dec64(v))) == U64.to_nat(v) : Nat}

law dec64_digits:
  for v: U64.U64
  {Bool.and(Bool.not(List.is_empty(&2, U32, BL.str_bytes(Ustar.dec64(v)))), U.ddigits(BL.str_bytes(Ustar.dec64(v)))) == True{} : Bool}

# ... and undec reads them back, with no overflow
law dec64_back:
  for v: U64.U64
  {Ustar.undec(Ustar.dec64(v), U64.zero(), False{}, Ustar.head_digit_dec(Ustar.dec64(v))) == (v, False{}) : U64.U64 & Bool}

# The size field is 12 bytes; below 8 GiB the reader's octal reads the size
law size_len:
  for v: U64.U64
  {String.length(Ustar.size_field(v)) == 12n : Nat}

law size_small:
  for v: U64.U64
  for h: {Ustar.big_size(v) == False{} : Bool}
  {U64.from_nat(Ustar.unoctn(Ustar.size_field(v), 0n, Ustar.head_digit(Ustar.size_field(v)))) == v : U64.U64}
