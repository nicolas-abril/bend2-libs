# head_bytes (HBYTES): every character of the head is a byte, for any
# header h_okn accepts. Records of byte-list keys and values are byte
# lists (REC, RECS); so is bsd_head of byte-list strings and a byte type
# flag (HB, from bh4's XB/MB); bs_head's HEADN takes the head to bsd_head,
# whose strings are the header's (nchars_ok, NCB) and whose type flag is
# at most 54 (KB).
import Base
import ../SPEC.bend as U
import ../hdr.bend as Hd
import ../tar.bend as T
import ../../u64/u64.bend as U64
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/lists.bend as Lk
import ./bs7.bend as B7
import ./bs_head.bend as BH
import ./bh3.bend as H3
import ./bh4.bend as H4

# records
# -------

def REC(+key: List<&2, U32>, +val: List<&2, U32>, +hk: {BL.bytes_ok(key) == True{} : Bool}, +hv: {BL.bytes_ok(val) == True{} : Bool}) -> {BL.bytes_ok(U.rec(key, val)) == True{} : Bool}:
  +l = U.rec_len(Nat.add(List.length(&2, U32, key), Nat.add(List.length(&2, U32, val), 3n)))
  +V = List.append(&2, U32, val, [10])
  +K : List<&2, U32> = 61 <> V
  +KV = List.append(&2, U32, key, K)
  +S : List<&2, U32> = 32 <> KV
  H3.APP(U.decs(l), S, H3.DEC(l), H3.CONS(32, KV, {==}, H3.APP(key, K, hk, H3.CONS(61, V, {==}, H3.APP(val, [10], hv, {==})))))

def RIF(+c: Bool, +key: List<&2, U32>, +val: List<&2, U32>, +hk: {BL.bytes_ok(key) == True{} : Bool}, +hv: {BL.bytes_ok(val) == True{} : Bool}) -> {BL.bytes_ok(U.rec_if(c, key, val)) == True{} : Bool}:
  H3.PK(c, U.rec(key, val), [], REC(key, val, hk, hv), {==})

def RGO(+need: Bool, +path: List<&2, U32>, +kind: U32, +mode: Nat, +uid: Nat, +gid: Nat, +size: Nat, +neg: Bool, +sec: Nat, +ns: Nat, +uname: List<&2, U32>, +gname: List<&2, U32>, +link: List<&2, U32>, +maj: Nat, +min: Nat, +hp: {BL.bytes_ok(path) == True{} : Bool}, +hu: {BL.bytes_ok(uname) == True{} : Bool}, +hg: {BL.bytes_ok(gname) == True{} : Bool}, +hl: {BL.bytes_ok(link) == True{} : Bool}) -> {BL.bytes_ok(U.bsd_recs.go(need, U.BHead{path, kind, mode, uid, gid, size, neg, sec, ns, uname, gname, link, maj, min})) == True{} : Bool}:
  +dmaj = Bool.and(U.is_dev(kind), U.big6(maj))
  +dmin = Bool.and(U.is_dev(kind), U.big6(min))
  +c9 = Bool.and(need, Bool.or(U.mt_out(neg, sec), Bool.not(Nat.is_eq(ns, 0n))))
  +MV = List.append(&2, U32, U.bpick(neg, [45], []), List.append(&2, U32, U.decs(sec), U.frac(ns)))
  +hMV = H3.APP(U.bpick(neg, [45], []), List.append(&2, U32, U.decs(sec), U.frac(ns)), H3.PK(neg, [45], [], {==}, {==}), H3.APP(U.decs(sec), U.frac(ns), H3.DEC(sec), H3.FRC(ns)))
  +R10 = U.rec_if(Bool.not(U.ofits(11n, size)), U.KSIZE(), U.decs(size))
  +h10 = RIF(Bool.not(U.ofits(11n, size)), U.KSIZE(), U.decs(size), {==}, H3.DEC(size))
  +R9 = U.rec_if(c9, U.KMTIME(), MV)
  +X9 = List.append(&2, U32, R9, R10)
  +h9 = H3.APP(R9, R10, RIF(c9, U.KMTIME(), MV, {==}, hMV), h10)
  +R8 = U.rec_if(dmin, U.KMIN(), U.decs(min))
  +X8 = List.append(&2, U32, R8, X9)
  +h8 = H3.APP(R8, X9, RIF(dmin, U.KMIN(), U.decs(min), {==}, H3.DEC(min)), h9)
  +R7 = U.rec_if(dmaj, U.KMAJ(), U.decs(maj))
  +X7 = List.append(&2, U32, R7, X8)
  +h7 = H3.APP(R7, X8, RIF(dmaj, U.KMAJ(), U.decs(maj), {==}, H3.DEC(maj)), h8)
  +R6 = U.rec_if(U.name_pax(uname), U.KUNAME(), uname)
  +X6 = List.append(&2, U32, R6, X7)
  +h6 = H3.APP(R6, X7, RIF(U.name_pax(uname), U.KUNAME(), uname, {==}, hu), h7)
  +R5 = U.rec_if(U.big6(uid), U.KUID(), U.decs(uid))
  +X5 = List.append(&2, U32, R5, X6)
  +h5 = H3.APP(R5, X6, RIF(U.big6(uid), U.KUID(), U.decs(uid), {==}, H3.DEC(uid)), h6)
  +R4 = U.rec_if(U.name_pax(gname), U.KGNAME(), gname)
  +X4 = List.append(&2, U32, R4, X5)
  +h4 = H3.APP(R4, X5, RIF(U.name_pax(gname), U.KGNAME(), gname, {==}, hg), h5)
  +R3 = U.rec_if(U.big6(gid), U.KGID(), U.decs(gid))
  +X3 = List.append(&2, U32, R3, X4)
  +h3 = H3.APP(R3, X4, RIF(U.big6(gid), U.KGID(), U.decs(gid), {==}, H3.DEC(gid)), h4)
  +R2 = U.rec_if(U.link_pax(link), U.KLINK(), link)
  +X2 = List.append(&2, U32, R2, X3)
  +h2 = H3.APP(R2, X3, RIF(U.link_pax(link), U.KLINK(), link, {==}, hl), h3)
  +R1 = U.rec_if(U.path_pax(path), U.KPATH(), path)
  H3.APP(R1, X2, RIF(U.path_pax(path), U.KPATH(), path, {==}, hp), h2)

def RECS(+path: List<&2, U32>, +kind: U32, +mode: Nat, +uid: Nat, +gid: Nat, +size: Nat, +neg: Bool, +sec: Nat, +ns: Nat, +uname: List<&2, U32>, +gname: List<&2, U32>, +link: List<&2, U32>, +maj: Nat, +min: Nat, +hp: {BL.bytes_ok(path) == True{} : Bool}, +hu: {BL.bytes_ok(uname) == True{} : Bool}, +hg: {BL.bytes_ok(gname) == True{} : Bool}, +hl: {BL.bytes_ok(link) == True{} : Bool}) -> {BL.bytes_ok(U.bsd_recs(U.BHead{path, kind, mode, uid, gid, size, neg, sec, ns, uname, gname, link, maj, min})) == True{} : Bool}:
  +b : U.BHead = U.BHead{path, kind, mode, uid, gid, size, neg, sec, ns, uname, gname, link, maj, min}
  H3.APP(U.rec_if(U.bsd_binary(b), U.KHDRCHARSET(), U.BINARY()), U.bsd_recs.go(U.bsd_need(b), b), RIF(U.bsd_binary(b), U.KHDRCHARSET(), U.BINARY(), {==}, {==}), RGO(U.bsd_need(b), path, kind, mode, uid, gid, size, neg, sec, ns, uname, gname, link, maj, min, hp, hu, hg, hl))

# the head
# --------

def HIF(c: Bool, +path: List<&2, U32>, +kind: U32, +mode: Nat, +uid: Nat, +gid: Nat, +size: Nat, +neg: Bool, +sec: Nat, +ns: Nat, +uname: List<&2, U32>, +gname: List<&2, U32>, +link: List<&2, U32>, +maj: Nat, +min: Nat, +R: List<&2, U32>, +hR: {BL.bytes_ok(R) == True{} : Bool}, +hp: {BL.bytes_ok(path) == True{} : Bool}, +hu: {BL.bytes_ok(uname) == True{} : Bool}, +hg: {BL.bytes_ok(gname) == True{} : Bool}, +hl: {BL.bytes_ok(link) == True{} : Bool}, +hk: {U32.is_lt(kind, 256) == True{} : Bool}) -> {BL.bytes_ok(U.bsd_head.if(c, U.BHead{path, kind, mode, uid, gid, size, neg, sec, ns, uname, gname, link, maj, min}, R)) == True{} : Bool}:
  match c:
    case True{}:
      H4.MB(path, kind, mode, uid, gid, size, neg, sec, ns, uname, gname, link, maj, min, hp, hu, hg, hl, hk)
    case False{}:
      +b : U.BHead = U.BHead{path, kind, mode, uid, gid, size, neg, sec, ns, uname, gname, link, maj, min}
      +M = U.bsd_mblock(b)
      +hM = H4.MB(path, kind, mode, uid, gid, size, neg, sec, ns, uname, gname, link, maj, min, hp, hu, hg, hl, hk)
      +PD = List.replicate(U32, U.pad512(List.length(&2, U32, R)), 0)
      +X2 = List.append(&2, U32, PD, M)
      +h2 = H3.APP(PD, M, H3.RP(U.pad512(List.length(&2, U32, R)), 0, {==}), hM)
      +X1 = List.append(&2, U32, R, X2)
      H3.APP(U.bsd_xblock(b, R), X1, H4.XB(path, kind, mode, uid, gid, size, neg, sec, ns, uname, gname, link, maj, min, R, hp, hu, hg), H3.APP(R, X2, hR, h2))

def HB(+path: List<&2, U32>, +kind: U32, +mode: Nat, +uid: Nat, +gid: Nat, +size: Nat, +neg: Bool, +sec: Nat, +ns: Nat, +uname: List<&2, U32>, +gname: List<&2, U32>, +link: List<&2, U32>, +maj: Nat, +min: Nat, +hp: {BL.bytes_ok(path) == True{} : Bool}, +hu: {BL.bytes_ok(uname) == True{} : Bool}, +hg: {BL.bytes_ok(gname) == True{} : Bool}, +hl: {BL.bytes_ok(link) == True{} : Bool}, +hk: {U32.is_lt(kind, 256) == True{} : Bool}) -> {BL.bytes_ok(U.bsd_head(U.BHead{path, kind, mode, uid, gid, size, neg, sec, ns, uname, gname, link, maj, min})) == True{} : Bool}:
  +R = U.bsd_recs(U.BHead{path, kind, mode, uid, gid, size, neg, sec, ns, uname, gname, link, maj, min})
  HIF(List.is_empty(&2, U32, R), path, kind, mode, uid, gid, size, neg, sec, ns, uname, gname, link, maj, min, R, RECS(path, kind, mode, uid, gid, size, neg, sec, ns, uname, gname, link, maj, min, hp, hu, hg, hl), hp, hu, hg, hl, hk)

# strings
# -------

# chars_ok is bytes_ok of the bytes
def CB(s: String) -> {BL.chars_ok(s) == BL.bytes_ok(BL.str_bytes(s)) : Bool}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      Equal.cong(Bool, Bool, z => Bool.and(U32.is_lt(c, 256), z), BL.chars_ok(t), BL.bytes_ok(BL.str_bytes(t)), CB(t))

# a string nchars_ok accepts is bytes
def NCB(s: String, +h: {T.nchars_ok(s) == True{} : Bool}) -> {BL.bytes_ok(BL.str_bytes(s)) == True{} : Bool}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      +A = Bool.and(U32.is_lt(0, c), U32.is_lt(c, 256))
      +hA = Arr.BP.and.l(A, T.nchars_ok(t), h)
      H3.CONS(c, BL.str_bytes(t), Arr.BP.and.r(U32.is_lt(0, c), U32.is_lt(c, 256), hA), NCB(t, Arr.BP.and.r(A, T.nchars_ok(t), h)))

def SNC(+N: Nat, +s: String, +h: {T.s_okn(N, s) == True{} : Bool}) -> {BL.bytes_ok(BL.str_bytes(s)) == True{} : Bool}:
  NCB(s, Arr.BP.and.l(T.nchars_ok(s), Nat.is_lt(String.length(s), N), h))

# a type flag at most 54 is a byte
def KB(+kind: U32, +h: {U32.is_le(kind, 54) == True{} : Bool}) -> {U32.is_lt(kind, 256) == True{} : Bool}:
  +K = U32.to_nat(kind)
  +h1 = Equal.trans(Bool, Nat.is_lt(K, 55n), Nat.is_le(K, 54n), True{}, Equal.sym(Bool, Nat.is_le(K, 54n), Nat.is_lt(K, 55n), B7.NLT1(K, 54n)),
    Equal.trans(Bool, Nat.is_le(K, 54n), U32.is_le(kind, 54), True{}, Equal.sym(Bool, U32.is_le(kind, 54), Nat.is_le(K, 54n), B7.ULE(kind, 54, K, 54n, {==}, {==})), h))
  Equal.trans(Bool, U32.is_lt(kind, 256), Nat.is_lt(K, 256n), True{}, B7.ULT(kind, 256, K, 256n, {==}, {==}), Nt.LTLE(K, 55n, 256n, h1, {==}))

def HBYm(+N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, +ok: {T.h_okn(N, Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}) == True{} : Bool}) -> {BL.chars_ok(Hd.head(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min})) == True{} : Bool}:
  +m : Hd.Mh = Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}
  +A1 = Bool.and(U32.is_le(48, kind), U32.is_le(kind, 54))
  +A2 = Bool.and(A1, Bool.not(List.is_empty(&2, U32, BL.str_bytes(path))))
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
  +k2 = Arr.BP.and.l(A2, T.s_okn(N, path), k3)
  +k1 = Arr.BP.and.l(A1, Bool.not(List.is_empty(&2, U32, BL.str_bytes(path))), k2)
  +sl = Arr.BP.and.r(A5, T.s_okn(N, link), k6)
  +sg = Arr.BP.and.r(A4, T.s_okn(N, gname), k5)
  +su = Arr.BP.and.r(A3, T.s_okn(N, uname), k4)
  +sp = Arr.BP.and.r(A2, T.s_okn(N, path), k3)
  +hk = KB(kind, Arr.BP.and.r(U32.is_le(48, kind), U32.is_le(kind, 54), k1))
  +neg = T.mt_neg(mtime)
  +hb = HB(BL.str_bytes(path), kind, U32.to_nat(mode), U32.to_nat(uid), U32.to_nat(gid), U64.to_nat(size), neg, T.mt_mag(neg, mtime), U32.to_nat(ns), BL.str_bytes(uname), BL.str_bytes(gname), BL.str_bytes(link), U32.to_nat(maj), U32.to_nat(min), SNC(N, path, sp), SNC(N, uname, su), SNC(N, gname, sg), SNC(N, link, sl), hk)
  +e = BH.HEADN(m, N, eN, ok)
  +eb = Equal.trans(Bool, BL.bytes_ok(BL.str_bytes(Hd.head(m))), BL.bytes_ok(U.bsd_head(T.spec_of(m))), True{}, Equal.cong(List<&2, U32>, Bool, z => BL.bytes_ok(z), BL.str_bytes(Hd.head(m)), U.bsd_head(T.spec_of(m)), e), hb)
  Equal.trans(Bool, BL.chars_ok(Hd.head(m)), BL.bytes_ok(BL.str_bytes(Hd.head(m))), True{}, CB(Hd.head(m)), eb)

# head_bytes' statement: for any header h_okn accepts
def HBYTES(h: Hd.Mh, +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +ok: {T.h_okn(N, h) == True{} : Bool}) -> {BL.chars_ok(Hd.head(h)) == True{} : Bool}:
  match h:
    case Hd.Mh{+path, +kind, +mode, +uid, +gid, +size, +mtime, +ns, +uname, +gname, +link, +maj, +min}:
      HBYm(N, eN, path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, ok)
