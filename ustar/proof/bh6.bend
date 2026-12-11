# head_magic (HMAGIC): the head never starts with gzip's magic (31, 139),
# for any header h_okn accepts. On SPEC's side (bs_head's HEADN): a block
# starts as its name field, so with gzip's magic exactly when gz_head says
# (BSM). With records the head starts with the 'x' block, whose x_split
# never has gz_head (XNG: bsdtar's split, or "./" and the name, below 101
# bytes); without, the path needs no record (PPF), so it is ASCII and fits
# ustar's split (SPA: a fitting split's name is ASCII), and an ASCII
# name's second byte is not 139 (AT1).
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
import ./bs7.bend as B7
import ./bs_head.bend as BH
import ./bh1.bend as H1

# a byte list starting with 31, 139
def SM1(+a: U32, t: List<&2, U32>) -> Bool:
  match t:
    case Nil{}:
      False{}
    case b <> r:
      Bool.and(U32.is_eq(a, 31), U32.is_eq(b, 139))

def SM(xs: List<&2, U32>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case a <> t:
      SM1(a, t)

def SMS1(+a: U32, t: String) -> {Ustar.starts_magic(SCon{Chr{a}, t}) == SM(a <> BL.str_bytes(t)) : Bool}:
  match t:
    case SNil{}:
      {==}
    case SCon{Chr{b}, r}:
      {==}

def SMS(s: String) -> {Ustar.starts_magic(s) == SM(BL.str_bytes(s)) : Bool}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+a}, +t}:
      SMS1(a, t)

# two bytes or more in front decide
def SMA1(+a: U32, t: List<&2, U32>, +Y: List<&2, U32>, +h: {Nat.is_lt(1n, 1n+List.length(&2, U32, t)) == True{} : Bool}) -> {SM(List.append(&2, U32, a <> t, Y)) == SM(a <> t) : Bool}:
  match t:
    case Nil{}:
      Nt.clash.ft({SM(List.append(&2, U32, [a], Y)) == SM([a]) : Bool}, h)
    case b <> r:
      {==}

def SMA(X: List<&2, U32>, +Y: List<&2, U32>, +h: {Nat.is_lt(1n, List.length(&2, U32, X)) == True{} : Bool}) -> {SM(List.append(&2, U32, X, Y)) == SM(X) : Bool}:
  match X:
    case Nil{}:
      Nt.lt0.no({SM(List.append(&2, U32, [], Y)) == SM([]) : Bool}, 1n, h)
    case +a <> +t:
      SMA1(a, t, Y, h)

# blocks
# ------

def BSM2(+a: U32, t: List<&2, U32>, +fits: Bool, +prefix: List<&2, U32>, +mode: List<&2, U32>, +uid: List<&2, U32>, +gid: List<&2, U32>, +size: List<&2, U32>, +mtime: List<&2, U32>, +k: U32, +link: List<&2, U32>, +uname: List<&2, U32>, +gname: List<&2, U32>, +maj: List<&2, U32>, +min: List<&2, U32>) -> {SM(U.bsd_block(U.Split{fits, prefix, a <> t}, mode, uid, gid, size, mtime, k, link, uname, gname, maj, min)) == U.gz_head(U.Split{fits, prefix, a <> t}) : Bool}:
  match t:
    case Nil{}:
      {==}
    case b <> r:
      {==}

def BSMn(name: List<&2, U32>, +fits: Bool, +prefix: List<&2, U32>, +mode: List<&2, U32>, +uid: List<&2, U32>, +gid: List<&2, U32>, +size: List<&2, U32>, +mtime: List<&2, U32>, +k: U32, +link: List<&2, U32>, +uname: List<&2, U32>, +gname: List<&2, U32>, +maj: List<&2, U32>, +min: List<&2, U32>) -> {SM(U.bsd_block(U.Split{fits, prefix, name}, mode, uid, gid, size, mtime, k, link, uname, gname, maj, min)) == U.gz_head(U.Split{fits, prefix, name}) : Bool}:
  match name:
    case Nil{}:
      {==}
    case +a <> +t:
      BSM2(a, t, fits, prefix, mode, uid, gid, size, mtime, k, link, uname, gname, maj, min)

def BSM(sp: U.Split, +mode: List<&2, U32>, +uid: List<&2, U32>, +gid: List<&2, U32>, +size: List<&2, U32>, +mtime: List<&2, U32>, +k: U32, +link: List<&2, U32>, +uname: List<&2, U32>, +gname: List<&2, U32>, +maj: List<&2, U32>, +min: List<&2, U32>) -> {SM(U.bsd_block(sp, mode, uid, gid, size, mtime, k, link, uname, gname, maj, min)) == U.gz_head(sp) : Bool}:
  match sp:
    case U.Split{+fits, +prefix, +name}:
      BSMn(name, fits, prefix, mode, uid, gid, size, mtime, k, link, uname, gname, maj, min)

# the 'x' header's split
# ----------------------

def GZS(+pn: List<&2, U32>, +h: {Nat.is_le(List.length(&2, U32, pn), 98n) == True{} : Bool}) -> {U.gz_head(U.split(List.append(&2, U32, [46, 47], pn))) == False{} : Bool}:
  +s = List.append(&2, U32, [46, 47], pn)
  +L = List.length(&2, U32, s)
  +h2 : {Nat.is_le(L, 100n) == True{} : Bool} = h
  Equal.trans(Bool, U.gz_head(U.split.if(Nat.is_le(L, 100n), s, L)), U.gz_head(U.split.if(True{}, s, L)), False{}, Equal.cong(Bool, Bool, z => U.gz_head(U.split.if(z, s, L)), Nat.is_le(L, 100n), True{}, h2), {==})

def XNGb(c: Bool, +pn: List<&2, U32>, +e: {Nat.is_le(List.length(&2, U32, pn), 98n) == c : Bool}) -> {U.gz_head(U.split(U.bpick(c, List.append(&2, U32, [46, 47], pn), List.append(&2, U32, [46, 47], List.append(&2, U32, U.PAXHEADER(), [103, 122, 105, 112, 45, 109, 97, 103, 105, 99]))))) == False{} : Bool}:
  match c:
    case True{}:
      GZS(pn, e)
    case False{}:
      {==}

def XNGc(c: Bool, +pn: List<&2, U32>, +e: {U.gz_head(U.split(pn)) == c : Bool}) -> {U.gz_head(U.x_split.if(c, U.split(pn), pn)) == False{} : Bool}:
  match c:
    case False{}:
      e
    case True{}:
      XNGb(Nat.is_le(List.length(&2, U32, pn), 98n), pn, {==})

def XNG(+pn: List<&2, U32>) -> {U.gz_head(U.x_split(pn)) == False{} : Bool}:
  XNGc(U.gz_head(U.split(pn)), pn, {==})

# ASCII names
# -----------

def NA(+xs: List<&2, U32>) -> Bool:
  Bool.not(U.nonascii(xs))

def NAC(+a: U32, +t: List<&2, U32>, +h: {Bool.not(U.nonascii(a <> t)) == True{} : Bool}) -> {Bool.not(U.nonascii(t)) == True{} : Bool}:
  +hf = Nt.not.t(U.nonascii(a <> t), Equal.sym(Bool, Bool.not(U.nonascii(a <> t)), True{}, h))
  +ht = Nt.ORR(U32.is_le(128, a), U.nonascii(t), hf)
  Equal.cong(Bool, Bool, z => Bool.not(z), U.nonascii(t), False{}, ht)

def NTK(a: List<&2, U32>, n: Nat, +h: {Bool.not(U.nonascii(a)) == True{} : Bool}) -> {Bool.not(U.nonascii(List.take(&2, U32, a, n))) == True{} : Bool}:
  match a n:
    case Nil{} k:
      {==}
    case x <> t 0n:
      {==}
    case +x <> +t 1n+(+p):
      +hf = Nt.not.t(U.nonascii(x <> t), Equal.sym(Bool, Bool.not(U.nonascii(x <> t)), True{}, h))
      +hx = Nt.ORL(U32.is_le(128, x), U.nonascii(t), hf)
      +ht = Nt.not.t(U.nonascii(List.take(&2, U32, t, p)), Equal.sym(Bool, Bool.not(U.nonascii(List.take(&2, U32, t, p))), True{}, NTK(t, p, NAC(x, t, h))))
      +e = Equal.trans(Bool, Bool.or(U32.is_le(128, x), U.nonascii(List.take(&2, U32, t, p))), Bool.or(False{}, U.nonascii(List.take(&2, U32, t, p))), False{}, Equal.cong(Bool, Bool, z => Bool.or(z, U.nonascii(List.take(&2, U32, t, p))), U32.is_le(128, x), False{}, hx), ht)
      Equal.cong(Bool, Bool, z => Bool.not(z), U.nonascii(x <> List.take(&2, U32, t, p)), False{}, e)

def NDR(a: List<&2, U32>, n: Nat, +h: {Bool.not(U.nonascii(a)) == True{} : Bool}) -> {Bool.not(U.nonascii(List.drop(&2, U32, a, n))) == True{} : Bool}:
  match a n:
    case Nil{} k:
      {==}
    case x <> t 0n:
      h
    case +x <> +t 1n+(+p):
      NDR(t, p, NAC(x, t, h))

# a split's name is ASCII when the split fits
def SPA(sp: U.Split) -> Bool:
  match sp:
    case U.Split{fits, prefix, name}:
      Bool.or(Bool.not(fits), Bool.not(U.nonascii(name)))

def SAI(bad: Bool, +s: List<&2, U32>, +len: Nat, +j: Nat, +hs: {Bool.not(U.nonascii(s)) == True{} : Bool}) -> {SPA(U.split.at_if(bad, s, len, j)) == True{} : Bool}:
  match bad:
    case True{}:
      {==}
    case False{}:
      NTK(List.drop(&2, U32, s, 1n+j), Nat.sub(len, 1n+j), NDR(s, 1n+j, hs))

def SAT(p: Maybe<&2, Nat>, +s: List<&2, U32>, +len: Nat, +hs: {Bool.not(U.nonascii(s)) == True{} : Bool}) -> {SPA(U.split.at(s, len, p)) == True{} : Bool}:
  match p:
    case None{}:
      {==}
    case Some{+j}:
      SAI(Bool.or(Nat.is_eq(1n+j, len), Nat.is_lt(155n, j)), s, len, j, hs)

def SP0J(j: Nat, +s: List<&2, U32>, +len: Nat, +hs: {Bool.not(U.nonascii(s)) == True{} : Bool}) -> {SPA(U.split.p0j(s, len, j)) == True{} : Bool}:
  match j:
    case 0n:
      SAT(U.slash_from(List.drop(&2, U32, s, 1n), 1n, 1n, False{}), s, len, hs)
    case 1n+(+i):
      SAT(Some{1n+i}, s, len, hs)

def SP0(p: Maybe<&2, Nat>, +s: List<&2, U32>, +len: Nat, +hs: {Bool.not(U.nonascii(s)) == True{} : Bool}) -> {SPA(U.split.p0(s, len, p)) == True{} : Bool}:
  match p:
    case None{}:
      {==}
    case Some{+j}:
      SP0J(j, s, len, hs)

def SIF(short: Bool, +s: List<&2, U32>, +len: Nat, +hs: {Bool.not(U.nonascii(s)) == True{} : Bool}) -> {SPA(U.split.if(short, s, len)) == True{} : Bool}:
  match short:
    case True{}:
      hs
    case False{}:
      SP0(U.slash_from(s, 0n, Nat.sub(len, 101n), False{}), s, len, hs)

def SPL(+s: List<&2, U32>, +hs: {Bool.not(U.nonascii(s)) == True{} : Bool}) -> {SPA(U.split(s)) == True{} : Bool}:
  SIF(Nat.is_le(List.length(&2, U32, s), 100n), s, List.length(&2, U32, s), hs)

# an ASCII list's second byte is not 139
def NE(a: Nat, c: Nat, h: {Nat.is_lt(a, c) == True{} : Bool}) -> {Nat.is_eq(a, c) == False{} : Bool}:
  match a c:
    case 0n 0n:
      Nt.lt0.no({Nat.is_eq(0n, 0n) == False{} : Bool}, 0n, h)
    case 0n 1n+q:
      {==}
    case 1n+p 0n:
      Nt.lt0.no({Nat.is_eq(1n+p, 0n) == False{} : Bool}, 1n+p, h)
    case 1n+p 1n+q:
      NE(p, q, h)

def B139(+b: U32, +h: {U32.is_le(128, b) == False{} : Bool}) -> {U32.is_eq(b, 139) == False{} : Bool}:
  +B = U32.to_nat(b)
  +h1 = Equal.trans(Bool, Nat.is_lt(128n, 1n+B), Nat.is_le(128n, B), False{}, Equal.sym(Bool, Nat.is_le(128n, B), Nat.is_lt(128n, 1n+B), B7.NLT1(128n, B)),
    Equal.trans(Bool, Nat.is_le(128n, B), U32.is_le(128, b), False{}, Equal.sym(Bool, U32.is_le(128, b), Nat.is_le(128n, B), B7.ULE(128, b, 128n, B, {==}, {==})), h))
  +h2 : {Nat.is_lt(B, 128n) == True{} : Bool} = Nt.ge.lt(128n, 1n+B, h1)
  Equal.trans(Bool, U32.is_eq(b, 139), Nat.is_eq(B, 139n), False{}, B7.UEQ(b, 139, B, 139n, {==}, {==}), NE(B, 139n, Nt.LTLE(B, 128n, 139n, h2, {==})))

def AT2(+a: U32, t: List<&2, U32>, +h: {Bool.not(U.nonascii(t)) == True{} : Bool}) -> {U32.is_eq(U.at(a <> t, 1n), 139) == False{} : Bool}:
  match t:
    case Nil{}:
      {==}
    case +b <> +r:
      +hf = Nt.not.t(U.nonascii(b <> r), Equal.sym(Bool, Bool.not(U.nonascii(b <> r)), True{}, h))
      B139(b, Nt.ORL(U32.is_le(128, b), U.nonascii(r), hf))

def AT1(xs: List<&2, U32>, +h: {Bool.not(U.nonascii(xs)) == True{} : Bool}) -> {U32.is_eq(U.at(xs, 1n), 139) == False{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case +a <> +t:
      AT2(a, t, NAC(a, t, h))

# a fitting split of an ASCII list has no gz_head
def GZA(sp: U.Split, +hA: {SPA(sp) == True{} : Bool}, +hf: {U.split_fits(sp) == True{} : Bool}) -> {U.gz_head(sp) == False{} : Bool}:
  match sp:
    case U.Split{+fits, +prefix, +name}:
      +hn = Equal.trans(Bool, Bool.not(U.nonascii(name)), Bool.or(Bool.not(True{}), Bool.not(U.nonascii(name))), True{}, {==},
        Equal.trans(Bool, Bool.or(Bool.not(True{}), Bool.not(U.nonascii(name))), Bool.or(Bool.not(fits), Bool.not(U.nonascii(name))), True{}, Equal.cong(Bool, Bool, z => Bool.or(Bool.not(z), Bool.not(U.nonascii(name))), True{}, fits, Equal.sym(Bool, fits, True{}, hf)), hA))
      +e = AT1(name, hn)
      Equal.trans(Bool, Bool.and(U32.is_eq(U.at(name, 0n), 31), U32.is_eq(U.at(name, 1n), 139)), Bool.and(U32.is_eq(U.at(name, 0n), 31), False{}), False{}, Equal.cong(Bool, Bool, z => Bool.and(U32.is_eq(U.at(name, 0n), 31), z), U32.is_eq(U.at(name, 1n), 139), False{}, e), Nt.andF(U32.is_eq(U.at(name, 0n), 31)))

# a path with no path record: ASCII and fitting, so no gz_head
def PPN(+p: List<&2, U32>, +h: {U.path_pax(p) == False{} : Bool}) -> {U.gz_head(U.split(p)) == False{} : Bool}:
  +na = Nt.ORL(U.nonascii(p), Bool.not(U.split_fits(U.split(p))), h)
  +nf = Nt.ORR(U.nonascii(p), Bool.not(U.split_fits(U.split(p))), h)
  +hA = SPL(p, Equal.cong(Bool, Bool, z => Bool.not(z), U.nonascii(p), False{}, na))
  GZA(U.split(p), hA, Nt.not.f(U.split_fits(U.split(p)), Equal.sym(Bool, Bool.not(U.split_fits(U.split(p))), False{}, nf)))
