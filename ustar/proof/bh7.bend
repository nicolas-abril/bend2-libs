# head_magic (HMAGIC): Ustar.starts_magic(Hd.head(h)) == False for any
# header h_okn accepts. bsd_head with records starts with the 'x' block
# (512 bytes, bh1's XBL), whose split has no gz_head (bh6's XNG, BSM);
# with none, no path record (PPF: a record is never empty), so the
# member's block's split is the path's, which has no gz_head (bh6's PPN).
import Base
import ../SPEC.bend as U
import ../hdr.bend as Hd
import ../ustar.bend as Ustar
import ../tar.bend as T
import ../../u64/u64.bend as U64
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/lists.bend as Lk
import ./bs_head.bend as BH
import ./bh1.bend as H1
import ./bh6.bend as H6

# empty appends
def EA(X: List<&2, U32>, +Y: List<&2, U32>, +h: {List.is_empty(&2, U32, List.append(&2, U32, X, Y)) == True{} : Bool}) -> {List.is_empty(&2, U32, Y) == True{} : Bool}:
  match X:
    case Nil{}:
      h
    case x <> t:
      Nt.clash.ft({List.is_empty(&2, U32, Y) == True{} : Bool}, h)

def NE1(A: List<&2, U32>, +x: U32, +Z: List<&2, U32>) -> {List.is_empty(&2, U32, List.append(&2, U32, A, x <> Z)) == False{} : Bool}:
  match A:
    case Nil{}:
      {==}
    case a <> t:
      {==}

def NEA(A: List<&2, U32>, +Y: List<&2, U32>, +hA: {List.is_empty(&2, U32, A) == False{} : Bool}) -> {List.is_empty(&2, U32, List.append(&2, U32, A, Y)) == False{} : Bool}:
  match A:
    case Nil{}:
      Nt.clash.ft({List.is_empty(&2, U32, List.append(&2, U32, [], Y)) == False{} : Bool}, Equal.sym(Bool, True{}, False{}, hA))
    case a <> t:
      {==}

# a record is never empty: an empty rec_if is off
def ERI(c: Bool, +K: List<&2, U32>, +V: List<&2, U32>, +Y: List<&2, U32>, +h: {List.is_empty(&2, U32, List.append(&2, U32, U.rec_if(c, K, V), Y)) == True{} : Bool}) -> {c == False{} : Bool}:
  match c:
    case False{}:
      {==}
    case True{}:
      +l = U.rec_len(Nat.add(List.length(&2, U32, K), Nat.add(List.length(&2, U32, V), 3n)))
      +Z = List.append(&2, U32, K, 61 <> List.append(&2, U32, V, [10]))
      +n = NEA(U.rec(K, V), Y, NE1(U.decs(l), 32, Z))
      Nt.clash.ft({True{} == False{} : Bool}, Equal.trans(Bool, False{}, List.is_empty(&2, U32, List.append(&2, U32, U.rec(K, V), Y)), True{}, Equal.sym(Bool, List.is_empty(&2, U32, List.append(&2, U32, U.rec(K, V), Y)), False{}, n), h))

# no records: no path record
def PPF(+path: List<&2, U32>, +kind: U32, +mode: Nat, +uid: Nat, +gid: Nat, +size: Nat, +neg: Bool, +sec: Nat, +ns: Nat, +uname: List<&2, U32>, +gname: List<&2, U32>, +link: List<&2, U32>, +maj: Nat, +min: Nat, +h: {List.is_empty(&2, U32, U.bsd_recs(U.BHead{path, kind, mode, uid, gid, size, neg, sec, ns, uname, gname, link, maj, min})) == True{} : Bool}) -> {U.path_pax(path) == False{} : Bool}:
  +b : U.BHead = U.BHead{path, kind, mode, uid, gid, size, neg, sec, ns, uname, gname, link, maj, min}
  +need = U.bsd_need(b)
  +h1 = EA(U.rec_if(U.bsd_binary(b), U.KHDRCHARSET(), U.BINARY()), U.bsd_recs.go(need, b), h)
  +dmaj = Bool.and(U.is_dev(kind), U.big6(maj))
  +dmin = Bool.and(U.is_dev(kind), U.big6(min))
  +c9 = Bool.and(need, Bool.or(U.mt_out(neg, sec), Bool.not(Nat.is_eq(ns, 0n))))
  +MV = List.append(&2, U32, U.bpick(neg, [45], []), List.append(&2, U32, U.decs(sec), U.frac(ns)))
  +R10 = U.rec_if(Bool.not(U.ofits(11n, size)), U.KSIZE(), U.decs(size))
  +X9 = List.append(&2, U32, U.rec_if(c9, U.KMTIME(), MV), R10)
  +X8 = List.append(&2, U32, U.rec_if(dmin, U.KMIN(), U.decs(min)), X9)
  +X7 = List.append(&2, U32, U.rec_if(dmaj, U.KMAJ(), U.decs(maj)), X8)
  +X6 = List.append(&2, U32, U.rec_if(U.name_pax(uname), U.KUNAME(), uname), X7)
  +X5 = List.append(&2, U32, U.rec_if(U.big6(uid), U.KUID(), U.decs(uid)), X6)
  +X4 = List.append(&2, U32, U.rec_if(U.name_pax(gname), U.KGNAME(), gname), X5)
  +X3 = List.append(&2, U32, U.rec_if(U.big6(gid), U.KGID(), U.decs(gid)), X4)
  +X2 = List.append(&2, U32, U.rec_if(U.link_pax(link), U.KLINK(), link), X3)
  ERI(U.path_pax(path), U.KPATH(), path, X2, h1)

# bsd_head does not start with the magic, either way
def HMI(c: Bool, +path: List<&2, U32>, +kind: U32, +mode: Nat, +uid: Nat, +gid: Nat, +size: Nat, +neg: Bool, +sec: Nat, +ns: Nat, +uname: List<&2, U32>, +gname: List<&2, U32>, +link: List<&2, U32>, +maj: Nat, +min: Nat, +ec: {List.is_empty(&2, U32, U.bsd_recs(U.BHead{path, kind, mode, uid, gid, size, neg, sec, ns, uname, gname, link, maj, min})) == c : Bool}) -> {H6.SM(U.bsd_head.if(c, U.BHead{path, kind, mode, uid, gid, size, neg, sec, ns, uname, gname, link, maj, min}, U.bsd_recs(U.BHead{path, kind, mode, uid, gid, size, neg, sec, ns, uname, gname, link, maj, min}))) == False{} : Bool}:
  match c:
    case True{}:
      +dv = U.is_dev(kind)
      +en = U.entry_name(path, List.length(&2, U32, path), False{})
      +lk = U.bpick(Nat.is_lt(100n, List.length(&2, U32, link)), U.LONGLINK(U32.is_eq(kind, 49)), link)
      +pf = PPF(path, kind, mode, uid, gid, size, neg, sec, ns, uname, gname, link, maj, min, ec)
      +e1 = H6.BSM(U.split(U.bpick(U.path_pax(path), en, path)), U.f_id(mode), U.f_id(uid), U.f_id(gid), U.f_size(size), U.f_mtime(neg, sec), kind, lk, uname, gname, U.bpick(dv, U.f_id(maj), U.ZDEV()), U.bpick(dv, U.f_id(min), U.ZDEV()))
      +e2 = Equal.cong(Bool, Bool, z => U.gz_head(U.split(U.bpick(z, en, path))), U.path_pax(path), False{}, pf)
      Equal.trans(Bool, H6.SM(U.bsd_block(U.split(U.bpick(U.path_pax(path), en, path)), U.f_id(mode), U.f_id(uid), U.f_id(gid), U.f_size(size), U.f_mtime(neg, sec), kind, lk, uname, gname, U.bpick(dv, U.f_id(maj), U.ZDEV()), U.bpick(dv, U.f_id(min), U.ZDEV()))), U.gz_head(U.split(U.bpick(U.path_pax(path), en, path))), False{}, e1,
        Equal.trans(Bool, U.gz_head(U.split(U.bpick(U.path_pax(path), en, path))), U.gz_head(U.split(path)), False{}, e2, H6.PPN(path, pf)))
    case False{}:
      +b : U.BHead = U.BHead{path, kind, mode, uid, gid, size, neg, sec, ns, uname, gname, link, maj, min}
      +R = U.bsd_recs(b)
      +X = U.bsd_xblock(b, R)
      +Y = List.append(&2, U32, R, List.append(&2, U32, List.replicate(U32, U.pad512(List.length(&2, U32, R)), 0), U.bsd_mblock(b)))
      +hl = Equal.trans(Bool, Nat.is_lt(1n, List.length(&2, U32, X)), Nat.is_lt(1n, 512n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(1n, z), List.length(&2, U32, X), 512n, H1.XBL(b, R)), {==})
      +e1 = H6.SMA(X, Y, hl)
      +e2 = H6.BSM(U.x_split(U.pax_name(path)), U.f_ids(Nat.mod(mode, 512n)), U.f_ids(uid), U.f_ids(gid), U.odig(11n, List.length(&2, U32, R), U.SPC()), U.f_mtimes(neg, sec), 120, [], uname, gname, U.ZDEV(), U.ZDEV())
      Equal.trans(Bool, H6.SM(List.append(&2, U32, X, Y)), H6.SM(X), False{}, e1,
        Equal.trans(Bool, H6.SM(X), U.gz_head(U.x_split(U.pax_name(path))), False{}, e2, H6.XNG(U.pax_name(path))))

def HM(+path: List<&2, U32>, +kind: U32, +mode: Nat, +uid: Nat, +gid: Nat, +size: Nat, +neg: Bool, +sec: Nat, +ns: Nat, +uname: List<&2, U32>, +gname: List<&2, U32>, +link: List<&2, U32>, +maj: Nat, +min: Nat) -> {H6.SM(U.bsd_head(U.BHead{path, kind, mode, uid, gid, size, neg, sec, ns, uname, gname, link, maj, min})) == False{} : Bool}:
  HMI(List.is_empty(&2, U32, U.bsd_recs(U.BHead{path, kind, mode, uid, gid, size, neg, sec, ns, uname, gname, link, maj, min})), path, kind, mode, uid, gid, size, neg, sec, ns, uname, gname, link, maj, min, {==})

def HMAGm(+N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, +ok: {T.h_okn(N, Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}) == True{} : Bool}) -> {Ustar.starts_magic(Hd.head(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min})) == False{} : Bool}:
  +m : Hd.Mh = Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}
  +neg = T.mt_neg(mtime)
  +e = BH.HEADN(m, N, eN, ok)
  +hm = HM(BL.str_bytes(path), kind, U32.to_nat(mode), U32.to_nat(uid), U32.to_nat(gid), U64.to_nat(size), neg, T.mt_mag(neg, mtime), U32.to_nat(ns), BL.str_bytes(uname), BL.str_bytes(gname), BL.str_bytes(link), U32.to_nat(maj), U32.to_nat(min))
  Equal.trans(Bool, Ustar.starts_magic(Hd.head(m)), H6.SM(BL.str_bytes(Hd.head(m))), False{}, H6.SMS(Hd.head(m)),
    Equal.trans(Bool, H6.SM(BL.str_bytes(Hd.head(m))), H6.SM(U.bsd_head(T.spec_of(m))), False{}, Equal.cong(List<&2, U32>, Bool, z => H6.SM(z), BL.str_bytes(Hd.head(m)), U.bsd_head(T.spec_of(m)), e), hm))

# head_magic's statement: for any header h_okn accepts
def HMAGIC(h: Hd.Mh, +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +ok: {T.h_okn(N, h) == True{} : Bool}) -> {Ustar.starts_magic(Hd.head(h)) == False{} : Bool}:
  match h:
    case Hd.Mh{+path, +kind, +mode, +uid, +gid, +size, +mtime, +ns, +uname, +gname, +link, +maj, +min}:
      HMAGm(N, eN, path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, ok)
