# head_spec, assembled (HEAD): str_bytes(Hd.head(h)) is SPEC's bsd_head
# of spec_of(h). From the records (proof/br5's RECSl: Hd.recs is
# bsd_recs, given 4b's Lens bounds and path_pax, proof/bs12's PP), the
# 'x' header and the member's header (proof/bs15), and the records'
# padding (cf2's PADN). Hypotheses still explicit here (to be discharged
# from T.h_ok's bounds, session 6b's parameterized form): U = 2^32 (eU,
# never evaluated), 2048 + |path| < U (hP), |link| < U (hl), and the
# records' length below U (hR: no lemma bounds Hd.recs' length yet).
import Base
import ../SPEC.bend as U
import ../ustar.bend as Ustar
import ../hdr.bend as Hd
import ../tar.bend as T
import ../../u64/u64.bend as U64
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ./cf2.bend as C2
import ./bs5.bend as B5
import ./bs6.bend as B6
import ./bs7.bend as B7
import ./bs8.bend as B8
import ./bs10.bend as B10
import ./bs12.bend as B12
import ./bs15.bend as B15
import ./br5.bend as R5

def LEN(+S: List<&2, U32>) -> Nat:
  List.length(&2, U32, S)

# the records' padding
def PADB(+r: String, +R: List<&2, U32>, +eR: {BL.str_bytes(r) == R : List<&2, U32>}, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +hR: {Nat.is_lt(LEN(BL.str_bytes(r)), U) == True{} : Bool}) -> {BL.str_bytes(Hd.pad(Hd.slen(r))) == List.replicate(U32, U.pad512(LEN(R)), 0) : List<&2, U32>}:
  +n = Hd.slen(r)
  +K = U32.to_nat(Ustar.pad32(n))
  +hs = B8.SLB(r, U, eU, hR)
  +eK = Equal.trans(Nat, K, U.pad512(U32.to_nat(n)), U.pad512(LEN(R)), C2.PADN(n),
    Equal.trans(Nat, U.pad512(U32.to_nat(n)), U.pad512(LEN(BL.str_bytes(r))), U.pad512(LEN(R)), Equal.cong(Nat, Nat, z => U.pad512(z), U32.to_nat(n), LEN(BL.str_bytes(r)), hs), Equal.cong(List<&2, U32>, Nat, z => U.pad512(LEN(z)), BL.str_bytes(r), R, eR)))
  Equal.trans(List<&2, U32>, BL.str_bytes(Ustar.sfill(K, 0, "")), List.append(&2, U32, List.replicate(U32, K, 0), []), List.replicate(U32, U.pad512(LEN(R)), 0), B5.SFR(K, 0, ""),
    Equal.trans(List<&2, U32>, List.append(&2, U32, List.replicate(U32, K, 0), []), List.replicate(U32, K, 0), List.replicate(U32, U.pad512(LEN(R)), 0), B5.ANL(List.replicate(U32, K, 0)),
      Equal.cong(Nat, List<&2, U32>, z => List.replicate(U32, z, 0), K, U.pad512(LEN(R)), eK)))

def HI(none: Bool, +path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, +r: String, +R: List<&2, U32>, +eR: {BL.str_bytes(r) == R : List<&2, U32>}, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +hP: {Nat.is_lt(Nat.add(2048n, LEN(BL.str_bytes(path))), U) == True{} : Bool}, +hl: {Nat.is_lt(LEN(BL.str_bytes(link)), U) == True{} : Bool}, +hR: {Nat.is_lt(LEN(BL.str_bytes(r)), U) == True{} : Bool}) -> {BL.str_bytes(Hd.head_if(none, Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, r)) == U.bsd_head.if(none, T.spec_of(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}), R) : List<&2, U32>}:
  match none:
    case True{}:
      B15.MBLK(path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, U, eU, hP, hl)
    case False{}:
      +m : Hd.Mh = Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}
      +b = T.spec_of(m)
      +hr32 = Nt.lt.rw(String.length(r), LEN(BL.str_bytes(r)), Arr.C4.Nat.up(32n, 1n), Equal.sym(Nat, LEN(BL.str_bytes(r)), String.length(r), B5.SNL(r)), Nt.to32(LEN(BL.str_bytes(r)), U, Equal.sym(Nat, Arr.C4.Nat.up(32n, 1n), U, eU), hR))
      +ex = Equal.trans(List<&2, U32>, BL.str_bytes(Hd.x_block(m, r)), U.bsd_xblock(b, BL.str_bytes(r)), U.bsd_xblock(b, R), B15.XBLK(path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, r, U, eU, hP, hr32), Equal.cong(List<&2, U32>, List<&2, U32>, z => U.bsd_xblock(b, z), BL.str_bytes(r), R, eR))
      +PD = List.replicate(U32, U.pad512(LEN(R)), 0)
      +e3 = B6.SBAC(Hd.pad(Hd.slen(r)), Hd.m_block(m), PD, U.bsd_mblock(b), PADB(r, R, eR, U, eU, hR), B15.MBLK(path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, U, eU, hP, hl))
      +e2 = B6.SBAC(r, Hd.pad(Hd.slen(r)) ++ Hd.m_block(m), R, List.append(&2, U32, PD, U.bsd_mblock(b)), eR, e3)
      B6.SBAC(Hd.x_block(m, r), r ++ Hd.pad(Hd.slen(r)) ++ Hd.m_block(m), U.bsd_xblock(b, R), List.append(&2, U32, R, List.append(&2, U32, PD, U.bsd_mblock(b))), ex, e2)

# the head is bsdtar's
def HEAD(+path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, ls: R5.Lens<path, uname, gname, link>, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +hP: {Nat.is_lt(Nat.add(2048n, LEN(BL.str_bytes(path))), U) == True{} : Bool}, +hl: {Nat.is_lt(LEN(BL.str_bytes(link)), U) == True{} : Bool}, +hR: {Nat.is_lt(LEN(BL.str_bytes(Hd.recs(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}))), U) == True{} : Bool}) -> {BL.str_bytes(Hd.head(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min})) == U.bsd_head(T.spec_of(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min})) : List<&2, U32>}:
  +m : Hd.Mh = Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}
  +b = T.spec_of(m)
  +r = Hd.recs(m)
  +R = U.bsd_recs(b)
  +M = LEN(BL.str_bytes(path))
  +pp = B12.PP(path, U, eU, B10.BNDM(M, M, U, Nt.le.refl(M), B15.W512(M, U, hP)))
  +eR = R5.RECSl(path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, ls, pp)
  +hs = B8.SLB(r, U, eU, hR)
  +ec = Equal.trans(Bool, U32.is_eq(Hd.slen(r), 0), Nat.is_eq(LEN(BL.str_bytes(r)), 0n), List.is_empty(&2, U32, R), B7.UEQ(Hd.slen(r), 0, LEN(BL.str_bytes(r)), 0n, hs, {==}),
    Equal.trans(Bool, Nat.is_eq(LEN(BL.str_bytes(r)), 0n), List.is_empty(&2, U32, BL.str_bytes(r)), List.is_empty(&2, U32, R), B12.EMP(BL.str_bytes(r)), Equal.cong(List<&2, U32>, Bool, z => List.is_empty(&2, U32, z), BL.str_bytes(r), R, eR)))
  Equal.trans(List<&2, U32>, BL.str_bytes(Hd.head_if(U32.is_eq(Hd.slen(r), 0), m, r)), BL.str_bytes(Hd.head_if(List.is_empty(&2, U32, R), m, r)), U.bsd_head.if(List.is_empty(&2, U32, R), b, R),
    Equal.cong(Bool, List<&2, U32>, z => BL.str_bytes(Hd.head_if(z, m, r)), U32.is_eq(Hd.slen(r), 0), List.is_empty(&2, U32, R), ec),
    HI(List.is_empty(&2, U32, R), path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, r, R, eR, U, eU, hP, hl, hR))
