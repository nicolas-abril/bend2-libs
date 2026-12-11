# tar's archive round trip as pure functions over byte lists, for the tar
# and tgz laws in LAWS.bend, over gralha-ustar's real code.
#
# archive is what tar c writes (Ustar.fill, Ustar.create_stream): for each
# member its header (Ustar.header), its bytes (what Words.fill_at copies in
# from the file), NUL padding up to 512 (Ustar.padding: fill skips over a
# zeroed sink), then 1024 zero bytes (GZero{1024}). xarchive is the tool's,
# with any member size below 2^64 (a U64, size_of).
#
# unarchive is what tar x does (Ustar.walk): the bytes packed as Words.read
# packs a file (BL.pack_sized), then walk_loop's walk with the same fuel and
# offsets over Ustar.header_at; each member is its name and the bytes
# tar_write hands Words.write ([off + 512, off + 512 + size)), and a
# directory entry (kind '5') is skipped as tar_write skips it. The whole
# archive is in one array, its offsets U32s: a member's size is its low word.
import Base
import ../byte-words/words.bend as Words
import ./ustar.bend as Ustar
import ../byte-words/lists.bend as BL
import ../u64/u64.bend as U64
import ./hdr.bend as Hd
import ./SPEC.bend as U
import ../proof-kit/lists.bend as Lk

type NMember is Type:
  NMember{name: String, data: List<&2, U32>}

# Create
# ------

def member_bytes(+name: String, +data: List<&2, U32>) -> List<&2, U32>:
  +n = BL.len(data)
  BL.app(BL.str_bytes(Ustar.header(name, U64.from_u32(n))), BL.app(data, BL.zeros(U32.to_nat(Ustar.pad32(n)))))

# a member's size: its data's length (mod 2^64)
def size_of(data: List<&2, U32>) -> U64.U64:
  U64.from_nat(List.length(&2, U32, data))

# what the tool (bend2-tar-demo's core.bend) writes for a member: its head
# (Ustar.entry_head: a pax block first for a long or magic name, or a size
# of 8 GiB or more), the data, the padding
def xmember_bytes(+name: String, +data: List<&2, U32>) -> List<&2, U32>:
  +n = size_of(data)
  BL.app(BL.str_bytes(Ustar.entry_head(name, n)), BL.app(data, BL.zeros(U32.to_nat(Ustar.padding(n)))))

def xarchive(ms: List<&1, NMember>) -> List<&2, U32>:
  match ms:
    case Nil{}:
      BL.zeros(1024n)
    case Con{NMember{name, data}, t}:
      BL.app(xmember_bytes(name, data), xarchive(t))

# tar c's archive of the members, in order
def archive(ms: List<&1, NMember>) -> List<&2, U32>:
  match ms:
    case Nil{}:
      BL.zeros(1024n)
    case Con{NMember{name, data}, t}:
      BL.app(member_bytes(name, data), archive(t))

# Extract
# -------

# bytes j, j - 1, .. onto acc, n of them (BL.unpack_go), so that the bytes
# [start, start + n) come out in order; the array comes back
def range(a: Array<U32>, +start: U32, +n: U32) -> Array<U32> & List<&2, U32>:
  BL.unpack_go(U32.to_nat(n), (a, []), (start + n - 1 : U32))

# a header read: the archive has ended, or what tar_emit does with the
# member (tar_write hands Words.write its bytes, or skips a directory),
# then the array back and the next header's offset
type Ws is Type:
  WEnd{}
  WStep{a: Array<U32>, out: List<&1, NMember>, next: U32}

def step_put(r: Array<U32> & List<&2, U32>, +name: String, +next: U32) -> Ws:
  (a, data) = r
  WStep{a, [NMember{name, data}], next}

def step(a: Array<U32>, +name: String, +off: U32, +size: U32, +next: U32, dir: Bool) -> Ws:
  match dir:
    case True{}:
      WStep{a, [], next}
    case False{}:
      step_put(range(a, (off + 512 : U32), size), name, next)

def hdr_step(h: Ustar.Hdr) -> Ws:
  match h:
    case Ustar.Hdr{a, name, size, kind, off, end}:
      match end:
        case True{}:
          WEnd{}
        case False{}:
          +sz = U64.low(size)
          +o = off
          step(a, name, o, sz, (o + 512 + sz + Ustar.pad32(sz) : U32), U32.is_eq(kind, 53))

def mcat(xs: List<&1, NMember>, ys: List<&1, NMember>) -> List<&1, NMember>:
  match xs:
    case Nil{}:
      ys
    case Con{h, t}:
      h <> mcat(t, ys)

# Ustar.walk_loop, collecting what it would write: st is the header the
# loop is at, already read (its effect happens only with fuel left)
def walk_go(fuel: Nat, st: Ws, +n: U32) -> List<&1, NMember>:
  match fuel, st:
    case f, WEnd{}:
      []
    case 0n, WStep{a, out, next}:
      []
    case 1n+p, WStep{a, out, next}:
      +nx = next
      mcat(out, walk_go(p, hdr_step(Ustar.header_at(a, nx, n)), n))

def walk_of(ob: Words.Sink, +n: U32) -> List<&1, NMember>:
  match ob:
    case Words.Sink{a, cap, pos}:
      walk_go(U32.to_nat((n / 512 + 1 : U32)), hdr_step(Ustar.header_at(a, 0, n)), n)

# tar x's members of an archive held as bytes
def unarchive(+xs: List<&2, U32>) -> List<&1, NMember>:
  walk_of(BL.pack_sized(xs), BL.len(xs))

# The same walk, pax-aware, as the gralha tar tool reads: each header
# through Ustar.header_at_x (a pax x header names the member after it, a
# g header is skipped)
def xwalk_go(fuel: Nat, st: Ws, +n: U32) -> List<&1, NMember>:
  match fuel, st:
    case f, WEnd{}:
      []
    case 0n, WStep{a, out, next}:
      []
    case 1n+p, WStep{a, out, next}:
      +nx = next
      mcat(out, xwalk_go(p, hdr_step(Ustar.header_at_x(a, nx, n)), n))

def xwalk_of(ob: Words.Sink, +n: U32) -> List<&1, NMember>:
  match ob:
    case Words.Sink{a, cap, pos}:
      xwalk_go(U32.to_nat((n / 512 + 1 : U32)), hdr_step(Ustar.header_at_x(a, 0, n)), n)

# tar x's members of an archive held as bytes, pax-aware
def xunarchive(+xs: List<&2, U32>) -> List<&1, NMember>:
  xwalk_of(BL.pack_sized(xs), BL.len(xs))

# The members the laws cover
# --------------------------
# names of at most 100 bytes (the ustar name field; no prefix field is
# written), with no NUL (the name ends at the first one) and every
# character a byte; the data all bytes

def str_ok(s: String, +k: U32) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{Chr{c}, t}:
      +cc = c
      U32.is_lt(k, 100) && U32.is_lt(0, cc) && U32.is_lt(cc, 256) && str_ok(t, (k + 1 : U32))

def members_ok(ms: List<&1, NMember>) -> Bool:
  match ms:
    case Nil{}:
      True{}
    case Con{NMember{name, data}, t}:
      str_ok(name, 0) && BL.bytes_ok(data) && members_ok(t)

# the tool's members: every name character a byte other than NUL (any
# length; tar c bounds it), the data all bytes
def nchars_ok(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{Chr{c}, t}:
      +cc = c
      U32.is_lt(0, cc) && U32.is_lt(cc, 256) && nchars_ok(t)

def xmembers_ok(ms: List<&1, NMember>) -> Bool:
  match ms:
    case Nil{}:
      True{}
    case Con{NMember{name, data}, t}:
      nchars_ok(name) && BL.bytes_ok(data) && xmembers_ok(t)

# n < 2^k, halving k times (no closed power to unfold)
def below(k: Nat, n: Nat) -> Bool:
  match k:
    case 0n:
      Nat.is_eq(n, 0n)
    case 1n+p:
      below(p, Nat.div(n, 2n))

# the sizes conforms covers: every name under 1 GiB (its pax record's
# length is a U32), every member's data under 2^64 bytes (its size is a
# U64; below(64n, n) is n < 2^64)
def xsizes_ok(ms: List<&1, NMember>) -> Bool:
  match ms:
    case Nil{}:
      True{}
    case Con{NMember{name, data}, t}:
      BL.large(BL.str_bytes(name)) && below(64n, List.length(&2, U32, data)) && xsizes_ok(t)

# Members with metadata (bsdtar's headers)
# =========================================
# A member is its header data (Hd.Mh: path, type flag, mode, owner, mtime,
# link name, devices) and its data. tar c writes each member as bsdtar
# does: Hd.head of the header (its size the data's), the data, padding,
# then 1024 zero bytes at the end (a named file: no 10240 blocking, as
# bsdtar -f FILE writes; blocking stdout is the tool's). (NMember above is
# the name-only model the old laws were proved over.)

type Member is Type:
  Member{h: Hd.Mh, data: List<&2, U32>}

def mh_path(h: Hd.Mh) -> String:
  match h:
    case Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}:
      path

def mh_kind(h: Hd.Mh) -> U32:
  match h:
    case Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}:
      kind

def mh_size(h: Hd.Mh) -> U64.U64:
  match h:
    case Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}:
      size

# the header with its size the data's
def sized(h: Hd.Mh, +data: List<&2, U32>) -> Hd.Mh:
  match h:
    case Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}:
      Hd.Mh{path, kind, mode, uid, gid, size_of(data), mtime, ns, uname, gname, link, maj, min}

def mbytes(+h: Hd.Mh, +data: List<&2, U32>) -> List<&2, U32>:
  +n = size_of(data)
  BL.app(BL.str_bytes(Hd.head(sized(h, data))), BL.app(data, BL.zeros(U32.to_nat(Ustar.padding(n)))))

# tar c's archive of the members, in order
def tarball(ms: List<&1, Member>) -> List<&2, U32>:
  match ms:
    case Nil{}:
      BL.zeros(1024n)
    case Con{Member{h, data}, t}:
      BL.app(mbytes(h, data), tarball(t))

# whether a pax 'x' header comes first
def needs_x(+h: Hd.Mh) -> Bool:
  Bool.not(U32.is_eq(Hd.slen(Hd.recs(h)), 0))

# The headers the laws cover
# --------------------------

# names and strings at most 65536 bytes (NMAX - 1: tar c's bound)
def NMAX() -> Nat:
  1n+Lk.Bd(14n)

# The laws take the bound as a parameter N with an equation hypothesis
# {1n+Lk.Bd(14n) == N : Nat} (as deflate's laws take S.p2(15n) as Q): the
# stock checker normalizes a big closed Nat (and overflows) whenever a
# conversion unfolds a def holding one, such as NMAX() or s_ok's body, so
# the definitions below hold N, never the number. The *_ok names without n
# are the same at N = NMAX().

# every character a byte other than NUL, fewer than N of them
def s_okn(+N: Nat, +s: String) -> Bool:
  nchars_ok(s) && Nat.is_lt(String.length(s), N)

# a type flag 0..6, a path, strings below N bytes, 12 mode bits,
# nanoseconds below 10^9
def h_okn(+N: Nat, h: Hd.Mh) -> Bool:
  match h:
    case Hd.Mh{+path, +kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}:
      U32.is_le(48, kind) && U32.is_le(kind, 54) && Bool.not(List.is_empty(&2, U32, BL.str_bytes(path))) && s_okn(N, path) && s_okn(N, uname) && s_okn(N, gname) && s_okn(N, link) && U32.is_lt(mode, 4096) && U32.is_lt(ns, 1000000000)

# only a regular file has data
def data_ok(+k: U32, data: List<&2, U32>) -> Bool:
  U32.is_eq(k, 48) || List.is_empty(&2, U32, data)

def mh_okn(+N: Nat, +h: Hd.Mh, +data: List<&2, U32>) -> Bool:
  h_okn(N, h) && data_ok(mh_kind(h), data) && BL.bytes_ok(data) && below(64n, List.length(&2, U32, data))

def mmembers_okn(+N: Nat, ms: List<&1, Member>) -> Bool:
  match ms:
    case Nil{}:
      True{}
    case Con{Member{h, data}, t}:
      mh_okn(N, h, data) && mmembers_okn(N, t)

# the same at N = NMAX()
def s_ok(+s: String) -> Bool:
  s_okn(NMAX(), s)

def h_ok(h: Hd.Mh) -> Bool:
  h_okn(NMAX(), h)

def mh_ok(+h: Hd.Mh, +data: List<&2, U32>) -> Bool:
  mh_okn(NMAX(), h, data)

def mmembers_ok(ms: List<&1, Member>) -> Bool:
  mmembers_okn(NMAX(), ms)

# The specification's view
# ------------------------

# a header as bsdtar's encoding takes it: Nats, bytes; mtime's sign and
# magnitude (an int64 in two's complement)
def mt_neg(+v: U64.U64) -> Bool:
  U32.is_le(2147483648, U64.high(v))

# the seconds' magnitude
def mt_mag(neg: Bool, +v: U64.U64) -> Nat:
  match neg:
    case True{}:
      U64.to_nat(U64.sub(U64.zero(), v))
    case False{}:
      U64.to_nat(v)

def spec_of(h: Hd.Mh) -> U.BHead:
  match h:
    case Hd.Mh{path, kind, mode, uid, gid, size, +mtime, ns, uname, gname, link, maj, min}:
      +neg = mt_neg(mtime)
      U.BHead{BL.str_bytes(path), kind, U32.to_nat(mode), U32.to_nat(uid), U32.to_nat(gid), U64.to_nat(size), neg, mt_mag(neg, mtime), U32.to_nat(ns), BL.str_bytes(uname), BL.str_bytes(gname), BL.str_bytes(link), U32.to_nat(maj), U32.to_nat(min)}

# a member as the specification's entry (MArchive's MEnt)
def ment(m: Member) -> U.MEnt:
  match m:
    case Member{h, +data}:
      U.bsd_ent(spec_of(sized(h, data)), data)

def ments(ms: List<&1, Member>) -> List<&2, U.MEnt>:
  match ms:
    case Nil{}:
      []
    case Con{m, t}:
      ment(m) <> ments(t)

# what the pax-aware walk (xunarchive) gives back of the members: every
# one but a directory, as its path and data
def names_if(dir: Bool, path: String, data: List<&2, U32>, rest: List<&1, NMember>) -> List<&1, NMember>:
  match dir:
    case True{}:
      rest
    case False{}:
      NMember{path, data} <> rest

def names(ms: List<&1, Member>) -> List<&1, NMember>:
  match ms:
    case Nil{}:
      []
    case Con{Member{h, data}, t}:
      +hh = h
      names_if(U32.is_eq(mh_kind(hh), 53), mh_path(hh), data, names(t))

# The old name-only model against the specification (LAWS.bend's complete)
# ------------------------------------------------------------------------

# a member as the specification's entry: a regular file (type flag '0')
def ent_of(m: NMember) -> U.Ent:
  match m:
    case NMember{name, data}:
      U.Ent{48, BL.str_bytes(name), data}

def ents(ms: List<&1, NMember>) -> List<&2, U.Ent>:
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
