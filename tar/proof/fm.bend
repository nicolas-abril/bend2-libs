# tar create's fill as pure functions over Data. tup and gup mirror the
# manifest and the stream state (Ustar.Tm, Ustar.Gsrc) as Data, so that
# they can be used more than once; pf is Tar.fill_go step by step, with
# the batch's bytes as a list (most recent first, as Pk.packr takes them)
# and the turns its fill requests take (k); pok is what each step needs
# (positions, room, the lengths behind the stream), checked once from the
# invariants (fi.bend); ms/gs are the bytes still to come.
import Base
import ../../deflate/proof/array.bend as Arr
import ../../deflate/proof/packed.bend as Pk
import ../../deflate/proof/link.bend as Lk
import ../../deflate/proof/tar2.bend as T2
import ../../deflate/tar.bend as T
import ../../ustar/ustar.bend as Ustar
import ../core.bend as Tar

# Data mirrors
# ------------

type TmD is Data:
  TmD{name: String, size: U32}

def tup(ts: List<&2, TmD>) -> List<&1, Ustar.Tm>:
  match ts:
    case Nil{}:
      []
    case Con{TmD{n, s}, t}:
      Ustar.Tm{n, s} <> tup(t)

type GsD is Data:
  DFiles{ms: List<&2, TmD>}
  DData{name: String, size: U32, at: U32, rest: List<&2, TmD>}
  DPad{rest: List<&2, TmD>, left: U32}
  DZero{left: U32}
  DDone{}

def gup(g: GsD) -> Ustar.Gsrc:
  match g:
    case DFiles{ms}:
      Ustar.GFiles{tup(ms)}
    case DData{n, s, a, r}:
      Ustar.GData{n, s, a, tup(r)}
    case DPad{r, l}:
      Ustar.GPad{tup(r), l}
    case DZero{l}:
      Ustar.GZero{l}
    case DDone{}:
      Ustar.GDone{}

def dnext(+n: String, +s: U32, +at: U32, rest: List<&2, TmD>, done: Bool) -> GsD:
  match done:
    case True{}:
      DPad{rest, Ustar.padding(s)}
    case False{}:
      DData{n, s, at, rest}

def pnext(rest: List<&2, TmD>, +left: U32, done: Bool) -> GsD:
  match done:
    case True{}:
      DFiles{rest}
    case False{}:
      DPad{rest, left}

def znext(+left: U32, done: Bool) -> GsD:
  match done:
    case True{}:
      DDone{}
    case False{}:
      DZero{left}

def gup.d(+n: String, +s: U32, +at: U32, +rest: List<&2, TmD>, done: Bool) -> {gup(dnext(n, s, at, rest, done)) == Ustar.gs_data_next(n, s, at, tup(rest), done) : Ustar.Gsrc}:
  match done:
    case True{}:
      {==}
    case False{}:
      {==}

def gup.p(+rest: List<&2, TmD>, +left: U32, done: Bool) -> {gup(pnext(rest, left, done)) == Ustar.gs_pad_next(tup(rest), left, done) : Ustar.Gsrc}:
  match done:
    case True{}:
      {==}
    case False{}:
      {==}

def gup.z(+left: U32, done: Bool) -> {gup(znext(left, done)) == Ustar.gs_zero_next(left, done) : Ustar.Gsrc}:
  match done:
    case True{}:
      {==}
    case False{}:
      {==}

# A step's numbers, as fill_go has them
# -------------------------------------

def dtake(+s: U32, +at: U32, +pos: U32, +lim: U32) -> U32:
  Tar.pick(U32.is_lt((s - at : U32), (lim - pos : U32)), (s - at : U32), (lim - pos : U32))

def ptake(+left: U32, +pos: U32, +lim: U32) -> U32:
  Tar.pick(U32.is_lt(left, (lim - pos : U32)), left, (lim - pos : U32))

# a data step's bytes: what the fill request writes
def chunk(+W: List<&2, Tar.Wf>, +n: String, +at: U32, +take: U32) -> List<&2, U32>:
  List.take(&2, U32, List.drop(&2, U32, Tar.look(W, n), U32.to_nat(at)), U32.to_nat(take))

def hbytes(+n: String, +s: U32) -> List<&2, U32>:
  T.str_bytes(Ustar.entry_head(n, s))

# a member's head: written when it fits before lim (Tar.head_src and
# head_put), else the stream stays at the member
def hsrc(fits: Bool, +n: String, +s: U32, rest: List<&2, TmD>) -> GsD:
  match fits:
    case True{}:
      DData{n, s, 0, rest}
    case False{}:
      DFiles{Con{TmD{n, s}, rest}}

def hacc(fits: Bool, +n: String, +s: U32, acc: List<&2, U32>) -> List<&2, U32>:
  match fits:
    case True{}:
      Lk.rev_onto(hbytes(n, s), acc)
    case False{}:
      acc

def hpos(fits: Bool, +n: String, +s: U32, +pos: U32) -> U32:
  match fits:
    case True{}:
      Lk.posn(hbytes(n, s), pos)
    case False{}:
      pos

# where the head ends: entry_len past pos
def hnext(+n: String, +pos: U32) -> U32:
  (pos + Ustar.entry_len(n) : U32)

def hfits(+n: String, +pos: U32, +lim: U32) -> Bool:
  U32.is_le(hnext(n, pos), lim)

def gup.h(fits: Bool, +n: String, +s: U32, +rest: List<&2, TmD>) -> {gup(hsrc(fits, n, s, rest)) == Tar.head_src(fits, n, s, tup(rest)) : Ustar.Gsrc}:
  match fits:
    case True{}:
      {==}
    case False{}:
      {==}

# The fill
# --------

type PfR is Data:
  PfR{g: GsD, acc: List<&2, U32>, pos: U32, done: Bool, k: Nat}

def pk(r: PfR) -> PfR:
  match r:
    case PfR{g, a, p, d, k}:
      PfR{g, a, p, d, 1n+k}

def pf(f: Nat, more: Bool, g: GsD, acc: List<&2, U32>, +pos: U32, +lim: U32, +W: List<&2, Tar.Wf>) -> PfR:
  match f, more, g:
    case f, m, DDone{}:
      PfR{DDone{}, acc, pos, True{}, 0n}
    case f, False{}, s:
      PfR{s, acc, pos, False{}, 0n}
    case 0n, True{}, s:
      PfR{s, acc, pos, False{}, 0n}
    case 1n+p, True{}, DFiles{Nil{}}:
      pf(p, True{}, DZero{1024}, acc, pos, lim, W)
    case 1n+p, True{}, DFiles{Con{TmD{name, size}, rest}}:
      +nm = name
      +sz = size
      +ft = hfits(nm, pos, lim)
      pf(p, Bool.and(ft, U32.is_lt(hnext(nm, pos), lim)), hsrc(ft, nm, sz, rest), hacc(ft, nm, sz, acc), hpos(ft, nm, sz, pos), lim, W)
    case 1n+p, True{}, DData{name, size, at, rest}:
      +nm = name
      +sz = size
      +aa = at
      +take = dtake(sz, aa, pos, lim)
      +next_at = (aa + take : U32)
      +next_pos = (pos + take : U32)
      pk(pf(p, U32.is_lt(next_pos, lim), dnext(nm, sz, next_at, rest, U32.is_eq(next_at, sz)), Lk.rev_onto(chunk(W, nm, aa, take), acc), next_pos, lim, W))
    case 1n+p, True{}, DPad{rest, left}:
      +ll = left
      +take = ptake(ll, pos, lim)
      +next_left = (ll - take : U32)
      +next_pos = (pos + take : U32)
      pf(p, U32.is_le((next_pos + 512 : U32), lim), pnext(rest, next_left, U32.is_eq(next_left, 0)), Lk.rev_onto(T.zeros(U32.to_nat(take)), acc), next_pos, lim, W)
    case 1n+p, True{}, DZero{left}:
      +ll = left
      +take = ptake(ll, pos, lim)
      +next_left = (ll - take : U32)
      +next_pos = (pos + take : U32)
      pf(p, U32.is_lt(next_pos, lim), znext(next_left, U32.is_eq(next_left, 0)), Lk.rev_onto(T.zeros(U32.to_nat(take)), acc), next_pos, lim, W)

def pf.g(r: PfR) -> GsD:
  match r:
    case PfR{g, a, p, d, k}:
      g

def pf.acc(r: PfR) -> List<&2, U32>:
  match r:
    case PfR{g, a, p, d, k}:
      a

def pf.pos(r: PfR) -> U32:
  match r:
    case PfR{g, a, p, d, k}:
      p

def pf.done(r: PfR) -> Bool:
  match r:
    case PfR{g, a, p, d, k}:
      d

def pf.k(r: PfR) -> Nat:
  match r:
    case PfR{g, a, p, d, k}:
      k

# What each step needs
# --------------------
# at a step: its position is the bytes so far; a write has room in the
# 4 2^D bytes; a data step's size is its file's length, and its numbers
# add up (at + take, take + left after)

def at0(+pos: U32, +acc: List<&2, U32>) -> Bool:
  Nat.is_eq(U32.to_nat(pos), Pk.lenn(acc))

def room(+D: Nat, +xs: List<&2, U32>, +acc: List<&2, U32>) -> Bool:
  Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, acc)), Lk.Bd(D))

# a header's write: room past it for put_str's growth test, and its
# characters bytes
def hroom(+D: Nat, +n: String, +s: U32, +acc: List<&2, U32>) -> Bool:
  Bool.and(Nat.is_lt(Nat.add(16n, Pk.lenn(Lk.rev_onto(hbytes(n, s), acc))), Lk.Bd(D)), T2.cok(Ustar.entry_head(n, s)))

# only a head that is written needs its room
def hroomf(fits: Bool, +D: Nat, +n: String, +s: U32, +acc: List<&2, U32>) -> Bool:
  match fits:
    case True{}:
      hroom(D, n, s, acc)
    case False{}:
      True{}

def pok(f: Nat, more: Bool, g: GsD, acc: List<&2, U32>, +pos: U32, +lim: U32, +W: List<&2, Tar.Wf>, +D: Nat) -> Bool:
  match f, more, g:
    case f, m, DDone{}:
      True{}
    case f, False{}, s:
      True{}
    case 0n, True{}, s:
      True{}
    case 1n+p, True{}, DFiles{Nil{}}:
      pok(p, True{}, DZero{1024}, acc, pos, lim, W, D)
    case 1n+p, True{}, DFiles{Con{TmD{name, size}, rest}}:
      +nm = name
      +sz = size
      +ac = acc
      +ft = hfits(nm, pos, lim)
      Bool.and(at0(pos, ac), Bool.and(hroomf(ft, D, nm, sz, ac), pok(p, Bool.and(ft, U32.is_lt(hnext(nm, pos), lim)), hsrc(ft, nm, sz, rest), hacc(ft, nm, sz, ac), hpos(ft, nm, sz, pos), lim, W, D)))
    case 1n+p, True{}, DData{name, size, at, rest}:
      +nm = name
      +sz = size
      +aa = at
      +ac = acc
      +take = dtake(sz, aa, pos, lim)
      +next_at = (aa + take : U32)
      +next_pos = (pos + take : U32)
      Bool.and(at0(pos, ac), Bool.and(room(D, chunk(W, nm, aa, take), ac),
        Bool.and(Nat.is_eq(U32.to_nat(sz), Pk.lenn(Tar.look(W, nm))),
        Bool.and(Nat.is_eq(U32.to_nat(next_at), Nat.add(U32.to_nat(aa), U32.to_nat(take))),
        pok(p, U32.is_lt(next_pos, lim), dnext(nm, sz, next_at, rest, U32.is_eq(next_at, sz)), Lk.rev_onto(chunk(W, nm, aa, take), ac), next_pos, lim, W, D)))))
    case 1n+p, True{}, DPad{rest, left}:
      +ll = left
      +take = ptake(ll, pos, lim)
      +next_left = (ll - take : U32)
      +next_pos = (pos + take : U32)
      Bool.and(Nat.is_eq(U32.to_nat(ll), Nat.add(U32.to_nat(take), U32.to_nat(next_left))),
        pok(p, U32.is_le((next_pos + 512 : U32), lim), pnext(rest, next_left, U32.is_eq(next_left, 0)), Lk.rev_onto(T.zeros(U32.to_nat(take)), acc), next_pos, lim, W, D))
    case 1n+p, True{}, DZero{left}:
      +ll = left
      +take = ptake(ll, pos, lim)
      +next_left = (ll - take : U32)
      +next_pos = (pos + take : U32)
      Bool.and(Nat.is_eq(U32.to_nat(ll), Nat.add(U32.to_nat(take), U32.to_nat(next_left))),
        pok(p, U32.is_lt(next_pos, lim), znext(next_left, U32.is_eq(next_left, 0)), Lk.rev_onto(T.zeros(U32.to_nat(take)), acc), next_pos, lim, W, D))

# The bytes to come
# -----------------

def ms(+W: List<&2, Tar.Wf>, ts: List<&2, TmD>) -> List<&2, U32>:
  match ts:
    case Nil{}:
      T.zeros(1024n)
    case Con{TmD{n, s}, t}:
      +nm = n
      +sz = s
      T.app(hbytes(nm, sz), T.app(Tar.look(W, nm), T.app(T.zeros(U32.to_nat(Ustar.padding(sz))), ms(W, t))))

def gs(+W: List<&2, Tar.Wf>, g: GsD) -> List<&2, U32>:
  match g:
    case DFiles{ts}:
      ms(W, ts)
    case DData{n, s, at, rest}:
      T.app(List.drop(&2, U32, Tar.look(W, n), U32.to_nat(at)), T.app(T.zeros(U32.to_nat(Ustar.padding(s))), ms(W, rest)))
    case DPad{rest, left}:
      T.app(T.zeros(U32.to_nat(left)), ms(W, rest))
    case DZero{left}:
      T.zeros(U32.to_nat(left))
    case DDone{}:
      []

# pk only counts
def pk.g(r: PfR) -> {pf.g(pk(r)) == pf.g(r) : GsD}:
  match r:
    case PfR{g, a, p, d, k}:
      {==}

def pk.acc(r: PfR) -> {pf.acc(pk(r)) == pf.acc(r) : List<&2, U32>}:
  match r:
    case PfR{g, a, p, d, k}:
      {==}

def pk.pos(r: PfR) -> {pf.pos(pk(r)) == pf.pos(r) : U32}:
  match r:
    case PfR{g, a, p, d, k}:
      {==}

def pk.done(r: PfR) -> {pf.done(pk(r)) == pf.done(r) : Bool}:
  match r:
    case PfR{g, a, p, d, k}:
      {==}

def pk.k(r: PfR) -> {pf.k(pk(r)) == 1n+pf.k(r) : Nat}:
  match r:
    case PfR{g, a, p, d, k}:
      {==}
