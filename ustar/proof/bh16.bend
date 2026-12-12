# read_head: a member's head read back by header_at_x. RHC is the core in
# a window at a depth with room (as the old wh's RDHw/RDXw): bh12's RHA
# when the head has no records, bh15's RHB when it has. RDHD is the law
# (proof/wb: an array is toArr of a Data tree, whose bytes unpack lists;
# the depth is the one BL.large gives room at, as wh's READ_HEAD).
import Base
import ../SPEC.bend as U
import ../ustar.bend as Ustar
import ../tar.bend as T
import ../hdr.bend as Hd
import ../../u64/u64.bend as U64
import ../../byte-words/lists.bend as BL
import ../../byte-words/words.bend as Words
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/array.bend as Arr
import ./wb.bend as WB
import ./bh12.bend as H12
import ./bh15.bend as H15

def RHCc(c: Bool, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +t: Arr.D.BT, +ht: {WB.WL(t, Pk.lenn(xs), 0n) == xs : List<&2, U32>}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool},
    +pre: List<&2, U32>, +path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, +rest: List<&2, U32>, +hx: {xs == BL.app(pre, BL.app(BL.str_bytes(Hd.head(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min})), rest)) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +q: Nat, +hq: {Nat.double(Nat.double(q)) == Pk.lenn(pre) : Nat}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat},
    +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +ok: {T.h_okn(N, Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}) == True{} : Bool}, +ec: {List.is_empty(&2, U32, U.bsd_recs(T.spec_of(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}))) == c : Bool})
    -> {Ustar.header_at_x(Arr.AR.toArr(t), off, n) == Ustar.Hdr{Arr.AR.toArr(t), path, size, kind, (off + Hd.head_len(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}) - 512 : U32), False{}} : Ustar.Hdr}:
  match c:
    case True{}:
      H12.RHA(d, hd, h2, xs, t, ht, hN, pre, path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, rest, hx, off, hoff, q, hq, n, hn, N, eN, ok, ec)
    case False{}:
      H15.RHB(d, hd, h2, xs, t, ht, hN, pre, path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, rest, hx, off, hoff, q, hq, n, hn, N, eN, ok, ec)

# read_head's core at a depth with room
def RHC(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +t: Arr.D.BT, +ht: {WB.WL(t, Pk.lenn(xs), 0n) == xs : List<&2, U32>}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool},
    +pre: List<&2, U32>, +h: Hd.Mh, +rest: List<&2, U32>, +hx: {xs == BL.app(pre, BL.app(BL.str_bytes(Hd.head(h)), rest)) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +q: Nat, +hq: {Nat.double(Nat.double(q)) == Pk.lenn(pre) : Nat}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat},
    +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +ok: {T.h_okn(N, h) == True{} : Bool})
    -> {Ustar.header_at_x(Arr.AR.toArr(t), off, n) == Ustar.Hdr{Arr.AR.toArr(t), T.mh_path(h), T.mh_size(h), T.mh_kind(h), (off + Hd.head_len(h) - 512 : U32), False{}} : Ustar.Hdr}:
  match h:
    case Hd.Mh{+path, +kind, +mode, +uid, +gid, +size, +mtime, +ns, +uname, +gname, +link, +maj, +min}:
      RHCc(List.is_empty(&2, U32, U.bsd_recs(T.spec_of(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}))), d, hd, h2, xs, t, ht, hN, pre, path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, rest, hx, off, hoff, q, hq, n, hn, N, eN, ok, {==})

def RD.t(+t: Arr.D.BT, +n: U32, +pre: List<&2, U32>, +h: Hd.Mh, +rest: List<&2, U32>, +hx: {BL.unpack(Arr.AR.toArr(t), n) == BL.app(pre, BL.app(BL.str_bytes(Hd.head(h)), rest)) : List<&2, U32>}, +big: {BL.large(BL.unpack(Arr.AR.toArr(t), n)) == True{} : Bool},
    +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +q: Nat, +hq: {Nat.double(Nat.double(q)) == Pk.lenn(pre) : Nat}, +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +ok: {T.h_okn(N, h) == True{} : Bool})
    -> {Ustar.header_at_x(Arr.AR.toArr(t), off, n) == Ustar.Hdr{Arr.AR.toArr(t), T.mh_path(h), T.mh_size(h), T.mh_kind(h), (off + Hd.head_len(h) - 512 : U32), False{}} : Ustar.Hdr}:
  +L = U32.to_nat(n)
  +xs = WB.WL(t, L, 0n)
  +Un = BL.unpack(Arr.AR.toArr(t), n)
  +eU = WB.UNW(t, n)
  +hxs = Equal.trans(List<&2, U32>, xs, Un, BL.app(pre, BL.app(BL.str_bytes(Hd.head(h)), rest)), Equal.sym(List<&2, U32>, Un, xs, eU), hx)
  +bigx = Equal.trans(Bool, BL.large(xs), BL.large(Un), True{}, Equal.cong(List<&2, U32>, Bool, l => BL.large(l), xs, Un, Equal.sym(List<&2, U32>, Un, xs, eU)), big)
  +eL = WB.WL.len(t, L, 0n)
  +ht = Equal.cong(Nat, List<&2, U32>, z => WB.WL(t, z, 0n), Pk.lenn(xs), L, eL)
  RHC(Words.depth_for(((BL.len(xs) >> 2n) + 3 : U32)), Lk.OUT.e(xs, bigx), Lk.OUT.e2(xs, bigx), xs, t, ht, Lk.OUT.room(xs, bigx), pre, h, rest, hxs, off, hoff, q, hq, n, Equal.sym(Nat, Pk.lenn(xs), L, eL), N, eN, ok)

def RD.m(-arr: Array<U32>, r: Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == arr : Array<U32>}>, +n: U32, +pre: List<&2, U32>, +h: Hd.Mh, +rest: List<&2, U32>, +hx: {BL.unpack(arr, n) == BL.app(pre, BL.app(BL.str_bytes(Hd.head(h)), rest)) : List<&2, U32>}, +big: {BL.large(BL.unpack(arr, n)) == True{} : Bool},
    +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +q: Nat, +hq: {Nat.double(Nat.double(q)) == Pk.lenn(pre) : Nat}, +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +ok: {T.h_okn(N, h) == True{} : Bool})
    -> {Ustar.header_at_x(arr, off, n) == Ustar.Hdr{arr, T.mh_path(h), T.mh_size(h), T.mh_kind(h), (off + Hd.head_len(h) - 512 : U32), False{}} : Ustar.Hdr}:
  match r:
    case (+t, +e):
      +eu = Equal.cong(Array<U32>, List<&2, U32>, a => BL.unpack(a, n), Arr.AR.toArr(t), arr, e)
      +hx2 = Equal.trans(List<&2, U32>, BL.unpack(Arr.AR.toArr(t), n), BL.unpack(arr, n), BL.app(pre, BL.app(BL.str_bytes(Hd.head(h)), rest)), eu, hx)
      +big2 = Equal.trans(Bool, BL.large(BL.unpack(Arr.AR.toArr(t), n)), BL.large(BL.unpack(arr, n)), True{}, Equal.cong(List<&2, U32>, Bool, l => BL.large(l), BL.unpack(Arr.AR.toArr(t), n), BL.unpack(arr, n), eu), big)
      %e : {Ustar.header_at_x(_, off, n) == Ustar.Hdr{_, T.mh_path(h), T.mh_size(h), T.mh_kind(h), (off + Hd.head_len(h) - 512 : U32), False{}} : Ustar.Hdr}
      RD.t(t, n, pre, h, rest, hx2, big2, off, hoff, q, hq, N, eN, ok)

# read_head, in the law's argument order
def RDHD(arr: Array<U32>, +n: U32, +pre: List<&2, U32>, +h: Hd.Mh, +rest: List<&2, U32>, +hx: {BL.unpack(arr, n) == BL.app(pre, BL.app(BL.str_bytes(Hd.head(h)), rest)) : List<&2, U32>}, +big: {BL.large(BL.unpack(arr, n)) == True{} : Bool},
    +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +q: Nat, +hq: {Nat.double(Nat.double(q)) == Pk.lenn(pre) : Nat}, +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +ok: {T.h_okn(N, h) == True{} : Bool})
    -> {Ustar.header_at_x(arr, off, n) == Ustar.Hdr{arr, T.mh_path(h), T.mh_size(h), T.mh_kind(h), (off + Hd.head_len(h) - 512 : U32), False{}} : Ustar.Hdr}:
  RD.m(arr, WB.MIR(arr), n, pre, h, rest, hx, big, off, hoff, q, hq, N, eN, ok)
