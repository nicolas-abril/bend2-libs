# complete, part 4: the pax-aware walk. hx_kind on each kind of header
# (HXE: an entry stands; HXG: a g header is skipped; HXX: an x header
# names the next), and what a step adds to the entries (STO).
import Base
import ../SPEC.bend as U
import ../tar.bend as T
import ../ustar.bend as Ustar
import ../../byte-words/lists.bend as BL
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ./tar4.bend as T4
import ./tar5.bend as T5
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


# The end
# -------

# K >= 512 zeros at off read as the end (tar5's HDR0 for any K)
def HDR0g(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(512n, 1n+K) == True{} : Bool}, +hx: {xs == BL.app(pre, BL.zeros(K)) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +Q: Nat, +hQ: {Nat.double(Nat.double(Q)) == Pk.lenn(pre) : Nat}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}) -> {Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}, 0, 0, off, True{}} : Ustar.Hdr}:
  +L = Pk.lenn(pre)
  +e = Equal.trans(Nat, 1n+Pk.lenn(xs), 1n+Nat.add(L, K), Nat.add(L, 1n+K),
    Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(xs), Nat.add(L, K), Equal.trans(Nat, Pk.lenn(xs), Nat.add(L, Pk.lenn(BL.zeros(K))), Nat.add(L, K), Lk.lenx(xs, pre, BL.zeros(K), hx), Equal.cong(Nat, Nat, z => Nat.add(L, z), Pk.lenn(BL.zeros(K)), K, Lk.lenn.zeros(K)))),
    Equal.sym(Nat, Nat.add(L, 1n+K), 1n+Nat.add(L, K), Arr.C4.Nat.add_succ(L, K)))
  +hM = Nt.lt.sub2(Nat.add(L, 512n), 1n+Pk.lenn(xs), Nat.add(L, 1n+K), e, Nt.lt.addl(L, 512n, 1n+K, hK))
  +hB = Nt.ltB(Nat.add(L, 512n), Pk.lenn(xs), Lk.Bd(d), hM, Pk.lt.pred(Pk.lenn(xs), Lk.Bd(d), hN))
  +hQ0 = Equal.trans(Nat, Nat.double(Nat.double(Q)), L, Nat.add(L, 0n), hQ, Equal.sym(Nat, Nat.add(L, 0n), L, Arr.C4.Nat.add_zero(L)))
  %Equal.sym(Bool, U32.is_ge((off + 512 : U32), (n + 1 : U32)), False{}, T5.geb(d, h2, off, n, L, Pk.lenn(xs), hoff, hn, hN, hM)) : {Ustar.hdr_go(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, _) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}, 0, 0, off, True{}} : Ustar.Hdr}
  %Equal.sym(Ustar.Hz, Ustar.hz_loop(128n, Ustar.Hz{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), True{}}, (off >> 2n : U32)), Ustar.Hz{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), T4.HZm(d, Pk.packr(d, Lk.rev_onto(xs, [])), 128n, True{}, Q)}, T4.HZL(d, hd, h2, Lk.rev_onto(xs, []), 128n, True{}, (off >> 2n : U32), Q, T5.qoff(off, L, Q, hoff, hQ), T5.hzb(d, L, Q, hQ, hB))) : {Ustar.hdr_live(Ustar.hz_of(_), off) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}, 0, 0, off, True{}} : Ustar.Hdr}
  %Equal.sym(Bool, T4.HZm(d, Pk.packr(d, Lk.rev_onto(xs, [])), 128n, True{}, Q), True{}, T5.HZ.t(d, hd, h2, xs, hl, pre, K, hx, 128n, Q, 0n, hQ0, T5.hzb(d, L, Q, hQ, hB))) : {Ustar.hdr_live(Ustar.hz_of(Ustar.Hz{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), _}), off) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}, 0, 0, off, True{}} : Ustar.Hdr}
  {==}

# the end through hx_kind and hdr_step: no entries
def END(+g: Nat, -a: Array<U32>, +off: U32, +n: U32) -> {T.hdr_step(Ustar.hx_kind(g, Ustar.hx_class(Ustar.Hdr{a, SNil{}, 0, 0, off, True{}}), n)) == T.WEnd{} : T.Ws}:
  match g:
    case 0n:
      {==}
    case 1n+(+p):
      {==}
