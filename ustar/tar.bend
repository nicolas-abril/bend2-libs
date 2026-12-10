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

type Member is Type:
  Member{name: String, data: List<&2, U32>}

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

def xarchive(ms: List<&1, Member>) -> List<&2, U32>:
  match ms:
    case Nil{}:
      BL.zeros(1024n)
    case Con{Member{name, data}, t}:
      BL.app(xmember_bytes(name, data), xarchive(t))

# tar c's archive of the members, in order
def archive(ms: List<&1, Member>) -> List<&2, U32>:
  match ms:
    case Nil{}:
      BL.zeros(1024n)
    case Con{Member{name, data}, t}:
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
  WStep{a: Array<U32>, out: List<&1, Member>, next: U32}

def step_put(r: Array<U32> & List<&2, U32>, +name: String, +next: U32) -> Ws:
  (a, data) = r
  WStep{a, [Member{name, data}], next}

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

def mcat(xs: List<&1, Member>, ys: List<&1, Member>) -> List<&1, Member>:
  match xs:
    case Nil{}:
      ys
    case Con{h, t}:
      h <> mcat(t, ys)

# Ustar.walk_loop, collecting what it would write: st is the header the
# loop is at, already read (its effect happens only with fuel left)
def walk_go(fuel: Nat, st: Ws, +n: U32) -> List<&1, Member>:
  match fuel, st:
    case f, WEnd{}:
      []
    case 0n, WStep{a, out, next}:
      []
    case 1n+p, WStep{a, out, next}:
      +nx = next
      mcat(out, walk_go(p, hdr_step(Ustar.header_at(a, nx, n)), n))

def walk_of(ob: Words.Sink, +n: U32) -> List<&1, Member>:
  match ob:
    case Words.Sink{a, cap, pos}:
      walk_go(U32.to_nat((n / 512 + 1 : U32)), hdr_step(Ustar.header_at(a, 0, n)), n)

# tar x's members of an archive held as bytes
def unarchive(+xs: List<&2, U32>) -> List<&1, Member>:
  walk_of(BL.pack_sized(xs), BL.len(xs))

# The same walk, pax-aware, as the gralha tar tool reads: each header
# through Ustar.header_at_x (a pax x header names the member after it, a
# g header is skipped)
def xwalk_go(fuel: Nat, st: Ws, +n: U32) -> List<&1, Member>:
  match fuel, st:
    case f, WEnd{}:
      []
    case 0n, WStep{a, out, next}:
      []
    case 1n+p, WStep{a, out, next}:
      +nx = next
      mcat(out, xwalk_go(p, hdr_step(Ustar.header_at_x(a, nx, n)), n))

def xwalk_of(ob: Words.Sink, +n: U32) -> List<&1, Member>:
  match ob:
    case Words.Sink{a, cap, pos}:
      xwalk_go(U32.to_nat((n / 512 + 1 : U32)), hdr_step(Ustar.header_at_x(a, 0, n)), n)

# tar x's members of an archive held as bytes, pax-aware
def xunarchive(+xs: List<&2, U32>) -> List<&1, Member>:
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

def members_ok(ms: List<&1, Member>) -> Bool:
  match ms:
    case Nil{}:
      True{}
    case Con{Member{name, data}, t}:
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

def xmembers_ok(ms: List<&1, Member>) -> Bool:
  match ms:
    case Nil{}:
      True{}
    case Con{Member{name, data}, t}:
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
def xsizes_ok(ms: List<&1, Member>) -> Bool:
  match ms:
    case Nil{}:
      True{}
    case Con{Member{name, data}, t}:
      BL.large(BL.str_bytes(name)) && below(64n, List.length(&2, U32, data)) && xsizes_ok(t)
