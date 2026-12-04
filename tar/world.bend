# The worlds tar's round trip covers (deflate/LAWS.bend, tar_real): files
# as (name, bytes) for Tar.run_create and Tar.run_extract (core.bend).
import Base
import ./core.bend as Tar
import ../deflate/tar.bend as T
import ../deflate/roundtrip.bend as R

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

# a name that does not start with gzip's magic 1f 8b
def unmagic(s: String) -> Bool:
  match s:
    case SCon{Chr{a}, SCon{Chr{b}, t}}:
      Bool.not(Bool.and(U32.is_eq(a, 31), U32.is_eq(b, 139)))
    case _:
      True{}

# tar x takes an archive that starts with gzip's magic for gzip'd, with or
# without z (as bsdtar does): the first name must not start with it
def no_magic(ws: List<&2, Tar.Wf>) -> Bool:
  match ws:
    case Nil{}:
      True{}
    case Con{Tar.Wf{n, b}, t}:
      unmagic(n)

# distinct names of at most 100 bytes, no NUL, characters and data bytes
# below 256 (T.members_ok), the first name not gzip's magic, and the
# archive at most 2^30 bytes (R.large)
def world_ok(+ws: List<&2, Tar.Wf>) -> Bool:
  Bool.and(distinct(ws), Bool.and(T.members_ok(members(ws)), Bool.and(no_magic(ws), R.large(T.archive(members(ws))))))
