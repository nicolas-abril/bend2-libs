# head_spec, part 15: the header blocks. The 'x' header (XBLK) and the
# member's own header (MBLK) are SPEC's bsd_xblock / bsd_mblock of
# spec_of, for a path with 2048 + its length below U = 2^32 (never
# evaluated, eU) and a link below U; the records r below 2^32 bytes.
import Base
import ../SPEC.bend as U
import ../ustar.bend as Ustar
import ../hdr.bend as Hd
import ../tar.bend as T
import ../../u64/u64.bend as U64
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ./bs2.bend as B2
import ./bs3.bend as B3
import ./bs4.bend as B4
import ./bs5.bend as B5
import ./bs6.bend as B6
import ./bs7.bend as B7
import ./bs8.bend as B8
import ./bs10.bend as B10
import ./bs12.bend as B12
import ./bs13.bend as B13
import ./bs14.bend as B14

def LEN(+S: List<&2, U32>) -> Nat:
  List.length(&2, U32, S)

def PSK(c: Bool, +a: String, +b: String, +A: List<&2, U32>, +B: List<&2, U32>, +ea: {BL.str_bytes(a) == A : List<&2, U32>}, +eb: {BL.str_bytes(b) == B : List<&2, U32>}) -> {BL.str_bytes(Hd.pick_s(c, a, b)) == U.bpick(c, A, B) : List<&2, U32>}:
  match c:
    case True{}:
      ea
    case False{}:
      eb

# 512 + |path| below U, from 2048 + |path|
def W512(+M: Nat, +U: Nat, +hP: {Nat.is_lt(Nat.add(2048n, M), U) == True{} : Bool}) -> {Nat.is_lt(Nat.add(512n, M), U) == True{} : Bool}:
  Nt.lelt(Nat.add(512n, M), Nat.add(2048n, M), U, Nt.le.addl(1536n, M), hP)

# a name at most 611 bytes past the path is below U, with 512 to spare
def W611(+X: Nat, +M: Nat, +U: Nat, +hX: {Nat.is_lt(X, 1n+Nat.add(611n, M)) == True{} : Bool}, +hP: {Nat.is_lt(Nat.add(2048n, M), U) == True{} : Bool}) -> {Nat.is_lt(Nat.add(512n, X), U) == True{} : Bool}:
  Nt.lelt(Nat.add(512n, X), Nat.add(512n, Nat.add(611n, M)), U, Nt.add.le(512n, X, 512n, Nat.add(611n, M), Nt.le.refl(512n), hX), Nt.lelt(Nat.add(512n, Nat.add(611n, M)), Nat.add(2048n, M), U, Nt.le.addl(925n, M), hP))

def XBLK(+path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, +r: String, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +hP: {Nat.is_lt(Nat.add(2048n, LEN(BL.str_bytes(path))), U) == True{} : Bool}, +hr: {Nat.is_lt(String.length(r), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {BL.str_bytes(Hd.x_block(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, r)) == U.bsd_xblock(T.spec_of(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}), BL.str_bytes(r)) : List<&2, U32>}:
  +P = BL.str_bytes(path)
  +M = LEN(P)
  +hW = W512(M, U, hP)
  +pn = Hd.pax_name(path)
  +PN = U.pax_name(P)
  +eP = B12.PAXN(path, U, eU, hW)
  +hX = Nt.lt.rw(Nat.add(512n, LEN(BL.str_bytes(pn))), Nat.add(512n, LEN(PN)), U, Equal.cong(List<&2, U32>, Nat, z => Nat.add(512n, LEN(z)), BL.str_bytes(pn), PN, eP), W611(LEN(PN), M, U, B13.PNL(P), hP))
  +esp = Equal.trans(U.Split, B7.spm(Hd.x_split(pn)), U.x_split(BL.str_bytes(pn)), U.x_split(PN), B13.XSPL(pn, U, eU, hX), Equal.cong(List<&2, U32>, U.Split, z => U.x_split(z), BL.str_bytes(pn), PN, eP))
  +em = Equal.trans(List<&2, U32>, BL.str_bytes(Hd.f_id_strict((mode .&. 511 : U32))), U.f_ids(U32.to_nat((mode .&. 511 : U32))), U.f_ids(Nat.mod(U32.to_nat(mode), 512n)), B2.FIDS((mode .&. 511 : U32)),
    Equal.cong(Nat, List<&2, U32>, z => U.f_ids(z), U32.to_nat((mode .&. 511 : U32)), Nat.mod(U32.to_nat(mode), 512n), B14.MOD(mode)))
  +neg = T.mt_neg(mtime)
  B14.BLKG(Hd.x_split(pn), Hd.f_id_strict((mode .&. 511 : U32)), Hd.f_id_strict(Hd.pick(U32.is_lt(uid, 262144), uid, 262143)), Hd.f_id_strict(Hd.pick(U32.is_lt(gid, 262144), gid, 262143)), Ustar.digs(11n, U64.from_u32(Hd.slen(r)), 8, " "), Hd.f_mtime_strict(mtime), 120, "", uname, gname, Hd.zdev(), Hd.zdev(),
    U.x_split(PN), esp,
    U.f_ids(Nat.mod(U32.to_nat(mode), 512n)), U.f_ids(U32.to_nat(uid)), U.f_ids(U32.to_nat(gid)), U.odig(11n, LEN(BL.str_bytes(r)), U.SPC()), U.f_mtimes(neg, T.mt_mag(neg, mtime)), [], BL.str_bytes(uname), BL.str_bytes(gname), U.ZDEV(), U.ZDEV(),
    em, B14.CLIP(uid), B14.CLIP(gid), B6.XSZ(r, hr), B2.FMS(mtime), {==}, {==}, {==}, {==}, {==})

def MBLK(+path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +hP: {Nat.is_lt(Nat.add(2048n, LEN(BL.str_bytes(path))), U) == True{} : Bool}, +hl: {Nat.is_lt(LEN(BL.str_bytes(link)), U) == True{} : Bool}) -> {BL.str_bytes(Hd.m_block(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min})) == U.bsd_mblock(T.spec_of(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min})) : List<&2, U32>}:
  +P = BL.str_bytes(path)
  +M = LEN(P)
  +hW = W512(M, U, hP)
  +hMU = B10.BNDM(M, M, U, Nt.le.refl(M), hW)
  +c = U.path_pax(P)
  +NM = U.bpick(c, U.entry_name(P, M, False{}), P)
  +nm = Hd.m_name(Hd.path_pax(path), path)
  +enm = Equal.trans(List<&2, U32>, BL.str_bytes(nm), BL.str_bytes(Hd.m_name(c, path)), NM,
    Equal.cong(Bool, List<&2, U32>, z => BL.str_bytes(Hd.m_name(z, path)), Hd.path_pax(path), c, B12.PP(path, U, eU, hMU)),
    B13.MN(c, path, U, eU, hW))
  +hNM = B13.BPL(c, U.entry_name(P, M, False{}), P, Nat.add(611n, M), B13.ENL(P, M, False{}), Nt.le.addl(611n, M))
  +hnm = Nt.lt.rw(LEN(BL.str_bytes(nm)), LEN(NM), U, Equal.cong(List<&2, U32>, Nat, z => LEN(z), BL.str_bytes(nm), NM, enm), Nt.lt.k(512n, LEN(NM), U, W611(LEN(NM), M, U, hNM, hP)))
  +esp = Equal.trans(U.Split, B7.spm(Hd.split(nm)), U.split(BL.str_bytes(nm)), U.split(NM), B7.SPLIT(nm, U, eU, hnm), Equal.cong(List<&2, U32>, U.Split, z => U.split(z), BL.str_bytes(nm), NM, enm))
  +dv = Hd.is_dev(kind)
  +neg = T.mt_neg(mtime)
  B14.BLKG(Hd.split(nm), Hd.f_id(mode), Hd.f_id(uid), Hd.f_id(gid), Hd.f_size(size), Hd.f_mtime(mtime), kind, Hd.link_field(kind, link), uname, gname, Hd.pick_s(dv, Hd.f_id(maj), Hd.zdev()), Hd.pick_s(dv, Hd.f_id(min), Hd.zdev()),
    U.split(NM), esp,
    U.f_id(U32.to_nat(mode)), U.f_id(U32.to_nat(uid)), U.f_id(U32.to_nat(gid)), U.f_size(U64.to_nat(size)), U.f_mtime(neg, T.mt_mag(neg, mtime)), U.bpick(Nat.is_lt(100n, LEN(BL.str_bytes(link))), U.LONGLINK(U32.is_eq(kind, 49)), BL.str_bytes(link)), BL.str_bytes(uname), BL.str_bytes(gname), U.bpick(dv, U.f_id(U32.to_nat(maj)), U.ZDEV()), U.bpick(dv, U.f_id(U32.to_nat(min)), U.ZDEV()),
    B3.FID(mode), B3.FID(uid), B3.FID(gid), B3.FSZ(size), B4.FMT(mtime), B8.LINKF(kind, link, U, eU, hl), {==}, {==},
    PSK(dv, Hd.f_id(maj), Hd.zdev(), U.f_id(U32.to_nat(maj)), U.ZDEV(), B3.FID(maj), {==}), PSK(dv, Hd.f_id(min), Hd.zdev(), U.f_id(U32.to_nat(min)), U.ZDEV(), B3.FID(min), {==}))
