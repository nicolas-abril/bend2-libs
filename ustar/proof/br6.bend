# head_spec, records part 6 (proof/br6): the laws' string bound as the
# parameter N (eN: {1n+Lk.Bd(14n) == N : Nat}, so the closed number is
# never normalized). A bound below N is one below 1 + Bd(14) (NB); h_okn's
# strings are below it (OKL: br5's Lens); Hd.recs is SPEC's bsd_recs of
# spec_of for any header h_okn accepts (RECS), given the path's pax
# condition as SPEC's (pp, from the names' split).
import Base
import ../SPEC.bend as U
import ../ustar.bend as Ustar
import ../hdr.bend as Hd
import ../tar.bend as T
import ../../u64/u64.bend as U64
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/lists.bend as Lk
import ./br5.bend as R5

# a bound below N is one below 1 + Bd(14)
def NB(+L: Nat, +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +h: {Nat.is_lt(L, N) == True{} : Bool}) -> {Nat.is_lt(L, 1n+Lk.Bd(14n)) == True{} : Bool}:
  +es = Equal.sym(Nat, 1n+Lk.Bd(14n), N, eN)
  %es : {Nat.is_lt(L, _) == True{} : Bool}
  h

# s_okn's bound
def SOK(+N: Nat, +s: String, +h: {T.s_okn(N, s) == True{} : Bool}) -> {Nat.is_lt(String.length(s), N) == True{} : Bool}:
  Arr.BP.and.r(T.nchars_ok(s), Nat.is_lt(String.length(s), N), h)

# the four strings' bounds out of h_okn (&& nests to the left)
def OKL(+N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, +ok: {T.h_okn(N, Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}) == True{} : Bool}) -> R5.Lens<path, uname, gname, link>:
  +A2 = Bool.and(Bool.and(U32.is_le(48, kind), U32.is_le(kind, 54)), Bool.not(List.is_empty(&2, U32, BL.str_bytes(path))))
  +A3 = Bool.and(A2, T.s_okn(N, path))
  +A4 = Bool.and(A3, T.s_okn(N, uname))
  +A5 = Bool.and(A4, T.s_okn(N, gname))
  +A6 = Bool.and(A5, T.s_okn(N, link))
  +A7 = Bool.and(A6, U32.is_lt(mode, 4096))
  +k7 = Arr.BP.and.l(A7, U32.is_lt(ns, 1000000000), ok)
  +k6 = Arr.BP.and.l(A6, U32.is_lt(mode, 4096), k7)
  +k5 = Arr.BP.and.l(A5, T.s_okn(N, link), k6)
  +k4 = Arr.BP.and.l(A4, T.s_okn(N, gname), k5)
  +k3 = Arr.BP.and.l(A3, T.s_okn(N, uname), k4)
  +sl = Arr.BP.and.r(A5, T.s_okn(N, link), k6)
  +sg = Arr.BP.and.r(A4, T.s_okn(N, gname), k5)
  +su = Arr.BP.and.r(A3, T.s_okn(N, uname), k4)
  +sp = Arr.BP.and.r(A2, T.s_okn(N, path), k3)
  R5.Lens{NB(String.length(path), N, eN, SOK(N, path, sp)), NB(String.length(uname), N, eN, SOK(N, uname, su)), NB(String.length(gname), N, eN, SOK(N, gname, sg)), NB(String.length(link), N, eN, SOK(N, link, sl))}

# Hd.recs is SPEC's bsd_recs of spec_of, for any header h_okn accepts
def RECS(h: Hd.Mh, +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +ok: {T.h_okn(N, h) == True{} : Bool}, +pp: {Hd.path_pax(T.mh_path(h)) == U.path_pax(BL.str_bytes(T.mh_path(h))) : Bool}) -> {BL.str_bytes(Hd.recs(h)) == U.bsd_recs(T.spec_of(h)) : List<&2, U32>}:
  match h:
    case Hd.Mh{+path, +kind, +mode, +uid, +gid, +size, +mtime, +ns, +uname, +gname, +link, +maj, +min}:
      R5.RECSl(path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, OKL(N, eN, path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, ok), pp)
