# head_bytes, part 4: names and blocks are byte lists. A split of a byte
# list has byte-list parts (SPL; SPB says both parts are), so has the
# 'x' header's split (XSP); entry_name and pax_name of a byte list are
# byte lists (EN, PN); a block of byte-list fields and a byte type flag is
# one (BLK), so are the 'x' block (XB) and the member's block (MB).
import Base
import ../SPEC.bend as U
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ./bh3.bend as H3

def LEN(+S: List<&2, U32>) -> Nat:
  List.length(&2, U32, S)

# both parts of a split are byte lists
def SPB(sp: U.Split) -> Bool:
  match sp:
    case U.Split{fits, prefix, name}:
      Bool.and(BL.bytes_ok(prefix), BL.bytes_ok(name))

def SPK(+f: Bool, +p: List<&2, U32>, +n: List<&2, U32>, +hp: {BL.bytes_ok(p) == True{} : Bool}, +hn: {BL.bytes_ok(n) == True{} : Bool}) -> {SPB(U.Split{f, p, n}) == True{} : Bool}:
  Arr.BP.and.mk(BL.bytes_ok(p), BL.bytes_ok(n), hp, hn)

# splits
# ------

def SAI(bad: Bool, +s: List<&2, U32>, +len: Nat, +j: Nat, +hs: {BL.bytes_ok(s) == True{} : Bool}) -> {SPB(U.split.at_if(bad, s, len, j)) == True{} : Bool}:
  match bad:
    case True{}:
      SPK(False{}, [], List.take(&2, U32, s, 100n), {==}, H3.TK(s, 100n, hs))
    case False{}:
      SPK(True{}, List.take(&2, U32, s, j), U.sub(s, 1n+j, len), H3.TK(s, j, hs), H3.SUB(s, 1n+j, len, hs))

def SAT(p: Maybe<&2, Nat>, +s: List<&2, U32>, +len: Nat, +hs: {BL.bytes_ok(s) == True{} : Bool}) -> {SPB(U.split.at(s, len, p)) == True{} : Bool}:
  match p:
    case None{}:
      SPK(False{}, [], List.take(&2, U32, s, 100n), {==}, H3.TK(s, 100n, hs))
    case Some{+j}:
      SAI(Bool.or(Nat.is_eq(1n+j, len), Nat.is_lt(155n, j)), s, len, j, hs)

def SP0J(j: Nat, +s: List<&2, U32>, +len: Nat, +hs: {BL.bytes_ok(s) == True{} : Bool}) -> {SPB(U.split.p0j(s, len, j)) == True{} : Bool}:
  match j:
    case 0n:
      SAT(U.slash_from(List.drop(&2, U32, s, 1n), 1n, 1n, False{}), s, len, hs)
    case 1n+(+i):
      SAT(Some{1n+i}, s, len, hs)

def SP0(p: Maybe<&2, Nat>, +s: List<&2, U32>, +len: Nat, +hs: {BL.bytes_ok(s) == True{} : Bool}) -> {SPB(U.split.p0(s, len, p)) == True{} : Bool}:
  match p:
    case None{}:
      SAT(None{}, s, len, hs)
    case Some{+j}:
      SP0J(j, s, len, hs)

def SIF(short: Bool, +s: List<&2, U32>, +len: Nat, +hs: {BL.bytes_ok(s) == True{} : Bool}) -> {SPB(U.split.if(short, s, len)) == True{} : Bool}:
  match short:
    case True{}:
      SPK(True{}, [], s, {==}, hs)
    case False{}:
      SP0(U.slash_from(s, 0n, Nat.sub(len, 101n), False{}), s, len, hs)

def SPL(+s: List<&2, U32>, +hs: {BL.bytes_ok(s) == True{} : Bool}) -> {SPB(U.split(s)) == True{} : Bool}:
  SIF(Nat.is_le(List.length(&2, U32, s), 100n), s, List.length(&2, U32, s), hs)

def XSI(bad: Bool, +sp: U.Split, +pn: List<&2, U32>, +hsp: {SPB(sp) == True{} : Bool}, +hpn: {BL.bytes_ok(pn) == True{} : Bool}) -> {SPB(U.x_split.if(bad, sp, pn)) == True{} : Bool}:
  match bad:
    case False{}:
      hsp
    case True{}:
      +A = List.append(&2, U32, [46, 47], pn)
      +B = List.append(&2, U32, [46, 47], List.append(&2, U32, U.PAXHEADER(), [103, 122, 105, 112, 45, 109, 97, 103, 105, 99]))
      SPL(U.bpick(Nat.is_le(List.length(&2, U32, pn), 98n), A, B), H3.PK(Nat.is_le(List.length(&2, U32, pn), 98n), A, B, H3.APP([46, 47], pn, {==}, hpn), {==}))

def XSP(+pn: List<&2, U32>, +h: {BL.bytes_ok(pn) == True{} : Bool}) -> {SPB(U.x_split(pn)) == True{} : Bool}:
  XSI(U.gz_head(U.split(pn)), U.split(pn), pn, SPL(pn, h), h)

# names
# -----

def ENG(+src: List<&2, U32>, +len: Nat, +ins: Bool, tr: U.Trail, +hs: {BL.bytes_ok(src) == True{} : Bool}) -> {BL.bytes_ok(U.entry_name.go(src, len, ins, tr)) == True{} : Bool}:
  match tr:
    case U.Trail{+r, +dropped, +ns}:
      +fe = Nat.sub(len, dropped)
      +fn = Nat.sub(fe, U.comp_len(r, U32.is_eq(U.at(r, 0n), 47)))
      +sl0 = Nat.sub(U.npick(ns, 97n, 98n), U.npick(ins, 11n, 0n))
      +fe2 = Nat.min(Nat.add(fn, sl0), fe)
      +sl = Nat.sub(sl0, Nat.sub(fe2, fn))
      +w = List.take(&2, U32, src, 300n)
      +pe0 = U.slash_back(w, 0n, Nat.min(155n, fn), 0n)
      +pe = U.npick(Bool.and(Nat.is_lt(pe0, fn), U32.is_eq(U.at(w, pe0), 47)), 1n+pe0, pe0)
      +se0 = Nat.min(fn, Nat.add(pe, sl))
      +se1 = U.npick(Bool.or(U32.is_eq(U.at(w, se0), 47), Nat.is_eq(se0, pe)), se0, U.slash_back(List.drop(&2, U32, w, pe), pe, se0, pe))
      +se = U.npick(Bool.and(Nat.is_lt(se1, fn), U32.is_eq(U.at(w, se1), 47)), 1n+se1, se1)
      +hw = H3.TK(src, 300n, hs)
      +X4 = List.append(&2, U32, U.sub(src, fn, fe2), U.bpick(ns, [47], []))
      +h4 = H3.APP(U.sub(src, fn, fe2), U.bpick(ns, [47], []), H3.SUB(src, fn, fe2, hs), H3.PK(ns, [47], [], {==}, {==}))
      +X3 = List.append(&2, U32, U.bpick(ins, U.PAXHEADER(), []), X4)
      +h3 = H3.APP(U.bpick(ins, U.PAXHEADER(), []), X4, H3.PK(ins, U.PAXHEADER(), [], {==}, {==}), h4)
      +X2 = List.append(&2, U32, U.sub(w, pe, se), X3)
      +h2 = H3.APP(U.sub(w, pe, se), X3, H3.SUB(w, pe, se, hw), h3)
      H3.APP(U.sub(w, 0n, pe), X2, H3.SUB(w, 0n, pe, hw), h2)

def ENI(short: Bool, +src: List<&2, U32>, +len: Nat, +ins: Bool, +hs: {BL.bytes_ok(src) == True{} : Bool}) -> {BL.bytes_ok(U.entry_name.if(short, src, len, ins)) == True{} : Bool}:
  match short:
    case True{}:
      H3.TK(src, len, hs)
    case False{}:
      ENG(src, len, ins, U.trail(List.take(&2, U32, src, len)), hs)

def EN(+src: List<&2, U32>, +len: Nat, +ins: Bool, +hs: {BL.bytes_ok(src) == True{} : Bool}) -> {BL.bytes_ok(U.entry_name(src, len, ins)) == True{} : Bool}:
  ENI(Bool.and(Nat.is_lt(len, 100n), Bool.not(ins)), src, len, ins, hs)

def PNG(+src: List<&2, U32>, tr: U.Trail, +hs: {BL.bytes_ok(src) == True{} : Bool}) -> {BL.bytes_ok(U.pax_name.go(src, tr)) == True{} : Bool}:
  match tr:
    case U.Trail{r, +dropped, ns}:
      +p = Nat.sub(List.length(&2, U32, src), dropped)
      +A = List.append(&2, U32, [47], List.append(&2, U32, U.PAXHEADER(), [114, 111, 111, 116, 100, 105, 114]))
      +B = List.append(&2, U32, U.PAXHEADER(), [99, 117, 114, 114, 101, 110, 116, 100, 105, 114])
      +c2 = Bool.and(Nat.is_eq(p, 1n), U32.is_eq(U.at(src, 0n), 46))
      H3.PK(Nat.is_eq(p, 0n), A, U.bpick(c2, B, U.entry_name(src, p, True{})), {==}, H3.PK(c2, B, U.entry_name(src, p, True{}), {==}, EN(src, p, True{}, hs)))

def PNI(empty: Bool, +src: List<&2, U32>, +hs: {BL.bytes_ok(src) == True{} : Bool}) -> {BL.bytes_ok(U.pax_name.if(empty, src)) == True{} : Bool}:
  match empty:
    case True{}:
      {==}
    case False{}:
      PNG(src, U.trail(src), hs)

def PN(+src: List<&2, U32>, +hs: {BL.bytes_ok(src) == True{} : Bool}) -> {BL.bytes_ok(U.pax_name(src)) == True{} : Bool}:
  PNI(List.is_empty(&2, U32, src), src, hs)

# blocks
# ------

def BOF(+H: List<&2, U32>, +hH: {BL.bytes_ok(H) == True{} : Bool}) -> {BL.bytes_ok(U.bsd_block.of(H)) == True{} : Bool}:
  +D = List.append(&2, U32, [0, 32], List.drop(&2, U32, H, 156n))
  H3.APP(List.take(&2, U32, H, 148n), U.odig(6n, U32.to_nat(U.sum(H)), D), H3.TK(H, 148n, hH), H3.ODG(6n, U32.to_nat(U.sum(H)), D, H3.APP([0, 32], List.drop(&2, U32, H, 156n), {==}, H3.DR(H, 156n, hH))))

def BLK(sp: U.Split, +mode: List<&2, U32>, +uid: List<&2, U32>, +gid: List<&2, U32>, +size: List<&2, U32>, +mtime: List<&2, U32>, +t: U32, +link: List<&2, U32>, +uname: List<&2, U32>, +gname: List<&2, U32>, +maj: List<&2, U32>, +min: List<&2, U32>, +hsp: {SPB(sp) == True{} : Bool}, +hm: {BL.bytes_ok(mode) == True{} : Bool}, +hu: {BL.bytes_ok(uid) == True{} : Bool}, +hg: {BL.bytes_ok(gid) == True{} : Bool}, +hs: {BL.bytes_ok(size) == True{} : Bool}, +hmt: {BL.bytes_ok(mtime) == True{} : Bool}, +ht: {U32.is_lt(t, 256) == True{} : Bool}, +hl: {BL.bytes_ok(link) == True{} : Bool}, +hun: {BL.bytes_ok(uname) == True{} : Bool}, +hgn: {BL.bytes_ok(gname) == True{} : Bool}, +hj: {BL.bytes_ok(maj) == True{} : Bool}, +hn: {BL.bytes_ok(min) == True{} : Bool}) -> {BL.bytes_ok(U.bsd_block(sp, mode, uid, gid, size, mtime, t, link, uname, gname, maj, min)) == True{} : Bool}:
  match sp:
    case U.Split{fits, +prefix, +name}:
      +hpre = Arr.BP.and.l(BL.bytes_ok(prefix), BL.bytes_ok(name), hsp)
      +hnam = Arr.BP.and.r(BL.bytes_ok(prefix), BL.bytes_ok(name), hsp)
      +Z1 = List.append(&2, U32, U.fieldn(155n, prefix), List.replicate(U32, 12n, 0))
      +e1 = H3.APP(U.fieldn(155n, prefix), List.replicate(U32, 12n, 0), H3.FLD(155n, prefix, hpre), {==})
      +Z2 = List.append(&2, U32, min, Z1)
      +e2 = H3.APP(min, Z1, hn, e1)
      +Z3 = List.append(&2, U32, maj, Z2)
      +e3 = H3.APP(maj, Z2, hj, e2)
      +Z4 = List.append(&2, U32, U.fieldn(32n, gname), Z3)
      +e4 = H3.APP(U.fieldn(32n, gname), Z3, H3.FLD(32n, gname, hgn), e3)
      +Z5 = List.append(&2, U32, U.fieldn(32n, uname), Z4)
      +e5 = H3.APP(U.fieldn(32n, uname), Z4, H3.FLD(32n, uname, hun), e4)
      +Z6 = List.append(&2, U32, U.VERSION(), Z5)
      +e6 = H3.APP(U.VERSION(), Z5, {==}, e5)
      +Z7 = List.append(&2, U32, U.MAGIC(), Z6)
      +e7 = H3.APP(U.MAGIC(), Z6, {==}, e6)
      +Z8 = List.append(&2, U32, U.fieldn(100n, link), Z7)
      +e8 = H3.APP(U.fieldn(100n, link), Z7, H3.FLD(100n, link, hl), e7)
      +Z9 : List<&2, U32> = t <> Z8
      +e9 = H3.CONS(t, Z8, ht, e8)
      +Z10 = List.append(&2, U32, List.replicate(U32, 8n, 32), Z9)
      +e10 = H3.APP(List.replicate(U32, 8n, 32), Z9, {==}, e9)
      +Z11 = List.append(&2, U32, mtime, Z10)
      +e11 = H3.APP(mtime, Z10, hmt, e10)
      +Z12 = List.append(&2, U32, size, Z11)
      +e12 = H3.APP(size, Z11, hs, e11)
      +Z13 = List.append(&2, U32, gid, Z12)
      +e13 = H3.APP(gid, Z12, hg, e12)
      +Z14 = List.append(&2, U32, uid, Z13)
      +e14 = H3.APP(uid, Z13, hu, e13)
      +Z15 = List.append(&2, U32, mode, Z14)
      +e15 = H3.APP(mode, Z14, hm, e14)
      +H = List.append(&2, U32, U.fieldn(100n, name), Z15)
      BOF(H, H3.APP(U.fieldn(100n, name), Z15, H3.FLD(100n, name, hnam), e15))

def LL(hard: Bool) -> {BL.bytes_ok(U.LONGLINK(hard)) == True{} : Bool}:
  match hard:
    case True{}:
      {==}
    case False{}:
      {==}

# the 'x' block and the member's block, for byte-list strings
def XB(+path: List<&2, U32>, +kind: U32, +mode: Nat, +uid: Nat, +gid: Nat, +size: Nat, +neg: Bool, +sec: Nat, +ns: Nat, +uname: List<&2, U32>, +gname: List<&2, U32>, +link: List<&2, U32>, +maj: Nat, +min: Nat, +R: List<&2, U32>, +hp: {BL.bytes_ok(path) == True{} : Bool}, +hu: {BL.bytes_ok(uname) == True{} : Bool}, +hg: {BL.bytes_ok(gname) == True{} : Bool}) -> {BL.bytes_ok(U.bsd_xblock(U.BHead{path, kind, mode, uid, gid, size, neg, sec, ns, uname, gname, link, maj, min}, R)) == True{} : Bool}:
  BLK(U.x_split(U.pax_name(path)), U.f_ids(Nat.mod(mode, 512n)), U.f_ids(uid), U.f_ids(gid), U.odig(11n, List.length(&2, U32, R), U.SPC()), U.f_mtimes(neg, sec), 120, [], uname, gname, U.ZDEV(), U.ZDEV(), XSP(U.pax_name(path), PN(path, hp)), H3.FIDS(Nat.mod(mode, 512n)), H3.FIDS(uid), H3.FIDS(gid), H3.ODG(11n, List.length(&2, U32, R), U.SPC(), {==}), H3.FMS(neg, sec), {==}, {==}, hu, hg, {==}, {==})

def MB(+path: List<&2, U32>, +kind: U32, +mode: Nat, +uid: Nat, +gid: Nat, +size: Nat, +neg: Bool, +sec: Nat, +ns: Nat, +uname: List<&2, U32>, +gname: List<&2, U32>, +link: List<&2, U32>, +maj: Nat, +min: Nat, +hp: {BL.bytes_ok(path) == True{} : Bool}, +hu: {BL.bytes_ok(uname) == True{} : Bool}, +hg: {BL.bytes_ok(gname) == True{} : Bool}, +hl: {BL.bytes_ok(link) == True{} : Bool}, +hk: {U32.is_lt(kind, 256) == True{} : Bool}) -> {BL.bytes_ok(U.bsd_mblock(U.BHead{path, kind, mode, uid, gid, size, neg, sec, ns, uname, gname, link, maj, min})) == True{} : Bool}:
  +dv = U.is_dev(kind)
  +nm = U.bpick(U.path_pax(path), U.entry_name(path, List.length(&2, U32, path), False{}), path)
  +lk = U.bpick(Nat.is_lt(100n, List.length(&2, U32, link)), U.LONGLINK(U32.is_eq(kind, 49)), link)
  BLK(U.split(nm), U.f_id(mode), U.f_id(uid), U.f_id(gid), U.f_size(size), U.f_mtime(neg, sec), kind, lk, uname, gname, U.bpick(dv, U.f_id(maj), U.ZDEV()), U.bpick(dv, U.f_id(min), U.ZDEV()), SPL(nm, H3.PK(U.path_pax(path), U.entry_name(path, List.length(&2, U32, path), False{}), path, EN(path, List.length(&2, U32, path), False{}, hp), hp)), H3.FID(mode), H3.FID(uid), H3.FID(gid), H3.FSZ(size), H3.FMT(neg, sec), hk, H3.PK(Nat.is_lt(100n, List.length(&2, U32, link)), U.LONGLINK(U32.is_eq(kind, 49)), link, LL(U32.is_eq(kind, 49)), hl), hu, hg, H3.PK(dv, U.f_id(maj), U.ZDEV(), H3.FID(maj), {==}), H3.PK(dv, U.f_id(min), U.ZDEV(), H3.FID(min), {==}))
