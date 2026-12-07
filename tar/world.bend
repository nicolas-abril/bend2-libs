# The worlds tar's round trip covers (deflate/LAWS.bend, tar_real): files
# as (name, bytes) for Tar.run_create and Tar.run_extract (core.bend).
import Base
import ./core.bend as Tar
import ../deflate/tar.bend as T
import ../deflate/roundtrip.bend as R
import ../gzip-frame/gzip.bend as Gzip
import ../crc32/crc32.bend as Crc32
import ../byte-words/words.bend as Words

# the files' names, in order: what tar c is given
def names(ws: List<&2, Tar.Wf>) -> List<&2, String>:
  match ws:
    case Nil{}:
      []
    case Con{Tar.Wf{n, b}, t}:
      n <> names(t)

# the files as the archive's members
def members(ws: List<&2, Tar.Wf>) -> List<&1, T.Member>:
  match ws:
    case Nil{}:
      []
    case Con{Tar.Wf{n, b}, t}:
      T.Member{n, b} <> members(t)

# n is none of xs
def fresh(+n: String, xs: List<&2, String>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, t}:
      Bool.and(Bool.not(String.eq(n, x)), fresh(n, t))

# no name twice: tar c reads each name's file by its name
def distinct(ws: List<&2, Tar.Wf>) -> Bool:
  match ws:
    case Nil{}:
      True{}
    case Con{Tar.Wf{+n, b}, +t}:
      Bool.and(fresh(n, names(t)), distinct(t))

# a name that does not start with gzip's magic 1f 8b (tar x reads an
# archive that does as gzip'd; tar c puts such a name in a pax header)
def unmagic(s: String) -> Bool:
  match s:
    case SCon{Chr{a}, SCon{Chr{b}, t}}:
      Bool.not(Bool.and(U32.is_eq(a, 31), U32.is_eq(b, 139)))
    case _:
      True{}

# names of at most 4096 bytes (a pax record's limit)
def nl_ok(ms: List<&1, T.Member>) -> Bool:
  match ms:
    case Nil{}:
      True{}
    case Con{T.Member{name, data}, t}:
      Bool.and(Nat.is_lt(String.length(name), 4097n), nl_ok(t))

# distinct names of at most 4096 bytes, no NUL, characters and data bytes
# below 256 (T.xmembers_ok), and the archive tar c writes (a pax block
# before a long or magic name) at most 2^30 bytes (R.large)
def world_ok(+ws: List<&2, Tar.Wf>) -> Bool:
  Bool.and(distinct(ws), Bool.and(T.xmembers_ok(members(ws)), Bool.and(nl_ok(members(ws)), R.large(T.xarchive(members(ws))))))

# every file's name is one tar x writes as it is: relative, not empty, no
# ".." component (Tar.name_ok)
def safe_all(fs: List<&2, Tar.Wf>) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{Tar.Wf{n, b}, t}:
      Bool.and(Tar.name_ok(n), safe_all(t))

# What tar c checks before it writes anything (Tar.ck_go); it dies on a
# world that fails it. size_of is the size tar c is told for a name: the
# first file of that name, its length (2^32 - 1 past 2^30 bytes, Tar.fsize).
def size_of(+ws: List<&2, Tar.Wf>, +n: String) -> U32:
  Tar.fsize(Tar.look(ws, n))

# each name safe (Tar.name_ok), at most 4096 bytes (Tar.fits), its file
# at most 2^30 bytes (Tar.tm_ok), and none of the later names (Tar.unseen)
def good(+ws: List<&2, Tar.Wf>, xs: List<&2, String>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{h, +t}:
      +nm = h
      Bool.and(Bool.and(Tar.tm_ok(nm, size_of(ws, nm)), Tar.unseen(nm, t)), good(ws, t))

# the archive's members' bytes (a head, the data, its padding each),
# summed from the last name, saturated at 2^30 + 1 (Tar.tot_add)
def total(+ws: List<&2, Tar.Wf>, xs: List<&2, String>) -> U32:
  match xs:
    case Nil{}:
      0
    case Con{h, t}:
      +nm = h
      Tar.tot_add(total(ws, t), nm, size_of(ws, nm))

# tar c of the world's names goes ahead: every member good (a long name,
# or one with gzip's magic, goes in a pax header), and the archive
# (members and two zero blocks) at most 2^30 bytes
def create_ok(+ws: List<&2, Tar.Wf>) -> Bool:
  +ns = names(ws)
  Bool.and(good(ws, ns), Tar.room(total(ws, ns)))

# Command lines
# -------------

# the flag letters: z (gzip), v (verbose)
def zs(z: Bool) -> String:
  match z:
    case True{}:
      "z"
    case False{}:
      ""

def vs(v: Bool) -> String:
  match v:
    case True{}:
      "v"
    case False{}:
      ""

# a level digit: k for k < 10, none from 10 on
def ds(k: Nat) -> String:
  match k:
    case 0n:
      "0"
    case 1n+k1:
      match k1:
        case 0n:
          "1"
        case 1n+k2:
          match k2:
            case 0n:
              "2"
            case 1n+k3:
              match k3:
                case 0n:
                  "3"
                case 1n+k4:
                  match k4:
                    case 0n:
                      "4"
                    case 1n+k5:
                      match k5:
                        case 0n:
                          "5"
                        case 1n+k6:
                          match k6:
                            case 0n:
                              "6"
                            case 1n+k7:
                              match k7:
                                case 0n:
                                  "7"
                                case 1n+k8:
                                  match k8:
                                    case 0n:
                                      "8"
                                    case 1n+k9:
                                      match k9:
                                        case 0n:
                                          "9"
                                        case 1n+k10:
                                          ""

# the level it sets: k, else gzip's default 6
def lvl(k: Nat) -> U32:
  match k:
    case 0n:
      0
    case 1n+k1:
      match k1:
        case 0n:
          1
        case 1n+k2:
          match k2:
            case 0n:
              2
            case 1n+k3:
              match k3:
                case 0n:
                  3
                case 1n+k4:
                  match k4:
                    case 0n:
                      4
                    case 1n+k5:
                      match k5:
                        case 0n:
                          5
                        case 1n+k6:
                          match k6:
                            case 0n:
                              6
                            case 1n+k7:
                              match k7:
                                case 0n:
                                  7
                                case 1n+k8:
                                  match k8:
                                    case 0n:
                                      8
                                    case 1n+k9:
                                      match k9:
                                        case 0n:
                                          9
                                        case 1n+k10:
                                          6

# tar -c[z][v][0-9]f F names
def c_args(z: Bool, v: Bool, k: Nat, +f: String, ns: List<&2, String>) -> List<&2, String>:
  "tar" <> String.append("-c", String.append(zs(z), String.append(vs(v), String.append(ds(k), "f")))) <> f <> ns

# tar -x[z][v]f F
def x_args(z: Bool, v: Bool, +f: String) -> List<&2, String>:
  "tar" <> String.append("-x", String.append(zs(z), String.append(vs(v), "f"))) <> f <> []

# Bad gzip input: tar x takes its input as gzip'd when asked to (z) or when
# it starts with gzip's magic, reads it as Tar.run_extract does, and
# decodes it whole. The input is bad when the decoded bytes disagree with
# the gzip trailer: their CRC-32 (Crc32.pure, the textbook CRC, bit by bit)
# is not the trailer's CRC32, or their count (mod 2^32) is not its ISIZE.
def gz_bad_crc(r: Array<U32> & U32, +m: U32, +crc: U32, +isize: U32) -> Bool:
  (a, c) = r
  Bool.not(Bool.and(U32.is_eq(c, crc), U32.is_eq(m, isize)))

def gz_bad_dc(d: Gzip.Dc) -> Bool:
  match d:
    case Gzip.Dc{a, m, crc, isize}:
      +mm = m
      gz_bad_crc(Crc32.pure(a, 0, mm, 0), mm, crc, isize)

def gz_bad_z(z: Bool, a: Array<U32>, +n: U32) -> Bool:
  match z:
    case True{}:
      gz_bad_dc(Gzip.decode_checked(a, n))
    case False{}:
      False{}

def gz_bad_peek(r: Array<U32> & Bool, +n: U32, gz: Bool) -> Bool:
  (a, magic) = r
  gz_bad_z(gz || magic, a, n)

def gz_bad(+bytes: List<&2, U32>, gz: Bool) -> Bool:
  +n = Tar.llen(bytes, 0)
  gz_bad_peek(Gzip.is_gzip(Tar.wb_go(bytes, Array.new(U32, Words.depth_for(((n >> 2n) + 4 : U32)), 0), 0)), n, gz)
