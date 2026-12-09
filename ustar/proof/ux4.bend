# complete, part 4: the pax-aware walk. hx_kind on each kind of header
# (HXE: an entry stands; HXG: a g header is skipped; HXX: an x header
# names the next), and what a step adds to the entries (STO).
import Base
import ../SPEC.bend as U
import ../tar.bend as T
import ../ustar.bend as Ustar
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ./ux1.bend as X1

# the laws' ents and files (PROOF.bend shows them the same)
def ents(ms: List<&1, T.Member>) -> List<&2, U.Ent>:
  match ms:
    case Nil{}:
      []
    case Con{T.Member{name, data}, t}:
      U.Ent{48, BL.str_bytes(name), data} <> ents(t)

def file_if(dir: Bool, path: List<&2, U32>, data: List<&2, U32>, rest: List<&2, U.Ent>) -> List<&2, U.Ent>:
  match dir:
    case True{}:
      rest
    case False{}:
      U.Ent{48, path, data} <> rest

def files(es: List<&2, U.Ent>) -> List<&2, U.Ent>:
  match es:
    case Nil{}:
      []
    case Con{U.Ent{+kind, path, data}, t}:
      file_if(U32.is_eq(kind, 53), path, data, files(t))

def HXE.g(g: Nat, -a: Array<U32>, +nm: String, +sz: U32, +kind: U32, +off: U32, +n: U32) -> {Ustar.hx_kind(g, Ustar.Hx{False{}, False{}, a, nm, sz, kind, off, False{}}, n) == Ustar.Hdr{a, nm, sz, kind, off, False{}} : Ustar.Hdr}:
  match g:
    case 0n:
      {==}
    case 1n+(+p):
      {==}

# hx_kind on an entry's header: it stands
def HXE.k(+g: Nat, -a: Array<U32>, +nm: String, +sz: U32, +kind: U32, +off: U32, +n: U32, x: Bool, +ex: {U32.is_eq(kind, 120) == x : Bool}, y: Bool, +ey: {U32.is_eq(kind, 103) == y : Bool}, +h: {Bool.or(x, y) == False{} : Bool}) -> {Ustar.hx_kind(g, Ustar.Hx{x, y, a, nm, sz, kind, off, False{}}, n) == Ustar.Hdr{a, nm, sz, kind, off, False{}} : Ustar.Hdr}:
  match x y:
    case True{} y:
      Arr.C1.Bool.clash.tf({Ustar.hx_kind(g, Ustar.Hx{True{}, y, a, nm, sz, kind, off, False{}}, n) == Ustar.Hdr{a, nm, sz, kind, off, False{}} : Ustar.Hdr}, h)
    case False{} True{}:
      Arr.C1.Bool.clash.tf({Ustar.hx_kind(g, Ustar.Hx{False{}, True{}, a, nm, sz, kind, off, False{}}, n) == Ustar.Hdr{a, nm, sz, kind, off, False{}} : Ustar.Hdr}, h)
    case False{} False{}:
      HXE.g(g, a, nm, sz, kind, off, n)

def HXE(+g: Nat, -a: Array<U32>, +nm: String, +sz: U32, +kind: U32, +off: U32, +n: U32, +h: {Bool.or(U32.is_eq(kind, 120), U32.is_eq(kind, 103)) == False{} : Bool}) -> {Ustar.hx_kind(g, Ustar.hx_class(Ustar.Hdr{a, nm, sz, kind, off, False{}}), n) == Ustar.Hdr{a, nm, sz, kind, off, False{}} : Ustar.Hdr}:
  HXE.k(g, a, nm, sz, kind, off, n, U32.is_eq(kind, 120), {==}, U32.is_eq(kind, 103), {==}, h)

# a g header: skipped, a fuel step
def HXG(+p: Nat, -a: Array<U32>, +nm: String, +sz: U32, +off: U32, +n: U32) -> {Ustar.hx_kind(1n+p, Ustar.hx_class(Ustar.Hdr{a, nm, sz, 103, off, False{}}), n) == Ustar.hx_kind(p, Ustar.hx_class(Ustar.header_at(a, (off + 512 + sz + Ustar.padding(sz) : U32), n)), n) : Ustar.Hdr}:
  {==}

# an x header: its records name the header after it
def HXX(+p: Nat, -a: Array<U32>, +nm: String, +sz: U32, +off: U32, +n: U32) -> {Ustar.hx_kind(1n+p, Ustar.hx_class(Ustar.Hdr{a, nm, sz, 120, off, False{}}), n) == Ustar.hx_name(Ustar.bytes_str(a, (off + 512 : U32), Ustar.pick(U32.is_le(sz, n), sz, 0)), (off + 512 + sz + Ustar.padding(sz) : U32), n) : Ustar.Hdr}:
  {==}

