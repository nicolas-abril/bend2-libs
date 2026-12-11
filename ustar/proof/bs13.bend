# head_spec, part 13: name lengths and splits. entry_name and pax_name
# are at most 611 bytes longer than the path (ENL, PNL); the 'x' header's
# split is SPEC's x_split (XSPL); the main header's name (MN). U is 2^32,
# never evaluated (eU).
import Base
import ../SPEC.bend as U
import ../ustar.bend as Ustar
import ../hdr.bend as Hd
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ./bs5.bend as B5
import ./bs7.bend as B7
import ./bs8.bend as B8
import ./bs9.bend as B9
import ./bs10.bend as B10
import ./bs11.bend as B11
import ./bs12.bend as B12

def LEN(+S: List<&2, U32>) -> Nat:
  List.length(&2, U32, S)

# lengths
# -------

def LAPP(X: List<&2, U32>, +Y: List<&2, U32>) -> {LEN(List.append(&2, U32, X, Y)) == Nat.add(LEN(X), LEN(Y)) : Nat}:
  match X:
    case Nil{}:
      {==}
    case h <> +t:
      Equal.cong(Nat, Nat, z => 1n+z, LEN(List.append(&2, U32, t, Y)), Nat.add(LEN(t), LEN(Y)), LAPP(t, Y))

def TKLE(X: List<&2, U32>, n: Nat) -> {Nat.is_lt(LEN(List.take(&2, U32, X, n)), 1n+LEN(X)) == True{} : Bool}:
  match X n:
    case Nil{} k:
      {==}
    case h <> +t 0n:
      {==}
    case h <> +t 1n+(+p):
      TKLE(t, p)

def SUBLL(+X: List<&2, U32>, +a: Nat, +b: Nat) -> {Nat.is_lt(LEN(U.sub(X, a, b)), 1n+LEN(X)) == True{} : Bool}:
  +D = List.drop(&2, U32, X, a)
  Nt.le.trans(LEN(U.sub(X, a, b)), LEN(D), LEN(X), TKLE(D, Nat.sub(b, a)), B10.DRLE(X, a))

def BPL(c: Bool, +A: List<&2, U32>, +B: List<&2, U32>, +n: Nat, +hA: {Nat.is_lt(LEN(A), 1n+n) == True{} : Bool}, +hB: {Nat.is_lt(LEN(B), 1n+n) == True{} : Bool}) -> {Nat.is_lt(LEN(U.bpick(c, A, B)), 1n+n) == True{} : Bool}:
  match c:
    case True{}:
      hA
    case False{}:
      hB

# five pieces: two of at most 300 bytes, the PaxHeader/, the file name, a '/'
def ENLP(+a: List<&2, U32>, +b: List<&2, U32>, +c: List<&2, U32>, +d: List<&2, U32>, +e: List<&2, U32>, +M: Nat, +ha: {Nat.is_lt(LEN(a), 301n) == True{} : Bool}, +hb: {Nat.is_lt(LEN(b), 301n) == True{} : Bool}, +hc: {Nat.is_lt(LEN(c), 11n) == True{} : Bool}, +hd: {Nat.is_lt(LEN(d), 1n+M) == True{} : Bool}, +he: {Nat.is_lt(LEN(e), 2n) == True{} : Bool}) -> {Nat.is_lt(LEN(List.append(&2, U32, a, List.append(&2, U32, b, List.append(&2, U32, c, List.append(&2, U32, d, e))))), 1n+Nat.add(611n, M)) == True{} : Bool}:
  +DE = List.append(&2, U32, d, e)
  +CDE = List.append(&2, U32, c, DE)
  +BCDE = List.append(&2, U32, b, CDE)
  +eL = Equal.trans(Nat, LEN(List.append(&2, U32, a, BCDE)), Nat.add(LEN(a), LEN(BCDE)), Nat.add(LEN(a), Nat.add(LEN(b), Nat.add(LEN(c), Nat.add(LEN(d), LEN(e))))), LAPP(a, BCDE),
    Equal.cong(Nat, Nat, z => Nat.add(LEN(a), z), LEN(BCDE), Nat.add(LEN(b), Nat.add(LEN(c), Nat.add(LEN(d), LEN(e)))),
      Equal.trans(Nat, LEN(BCDE), Nat.add(LEN(b), LEN(CDE)), Nat.add(LEN(b), Nat.add(LEN(c), Nat.add(LEN(d), LEN(e)))), LAPP(b, CDE),
        Equal.cong(Nat, Nat, z => Nat.add(LEN(b), z), LEN(CDE), Nat.add(LEN(c), Nat.add(LEN(d), LEN(e))),
          Equal.trans(Nat, LEN(CDE), Nat.add(LEN(c), LEN(DE)), Nat.add(LEN(c), Nat.add(LEN(d), LEN(e))), LAPP(c, DE), Equal.cong(Nat, Nat, z => Nat.add(LEN(c), z), LEN(DE), Nat.add(LEN(d), LEN(e)), LAPP(d, e)))))))
  +h4 = Nt.add.le(LEN(d), LEN(e), M, 1n, hd, he)
  +h3 = Nt.add.le(LEN(c), Nat.add(LEN(d), LEN(e)), 10n, Nat.add(M, 1n), hc, h4)
  +h2 = Nt.add.le(LEN(b), Nat.add(LEN(c), Nat.add(LEN(d), LEN(e))), 300n, Nat.add(10n, Nat.add(M, 1n)), hb, h3)
  +h1 = Nt.add.le(LEN(a), Nat.add(LEN(b), Nat.add(LEN(c), Nat.add(LEN(d), LEN(e)))), 300n, Nat.add(300n, Nat.add(10n, Nat.add(M, 1n))), ha, h2)
  +eY = Equal.cong(Nat, Nat, z => Nat.add(300n, Nat.add(300n, Nat.add(10n, z))), Nat.add(M, 1n), 1n+M, B7.A1(M))
  Nt.lt.rw(LEN(List.append(&2, U32, a, BCDE)), Nat.add(LEN(a), Nat.add(LEN(b), Nat.add(LEN(c), Nat.add(LEN(d), LEN(e))))), 1n+Nat.add(611n, M), eL,
    Nt.le.rwb(Nat.add(LEN(a), Nat.add(LEN(b), Nat.add(LEN(c), Nat.add(LEN(d), LEN(e))))), Nat.add(300n, Nat.add(300n, Nat.add(10n, Nat.add(M, 1n)))), Nat.add(611n, M), eY, h1))

def ENLR(+S: List<&2, U32>, +K: Nat, +FN: Nat, +SL: Nat, +FE2: Nat, +ins: Bool, +ns: Bool) -> {Nat.is_lt(LEN(B11.u_res(S, List.take(&2, U32, S, 300n), K, FN, SL, FE2, ins, ns)), 1n+Nat.add(611n, LEN(S))) == True{} : Bool}:
  +W = List.take(&2, U32, S, 300n)
  +pe = B11.u_pe(W, K, FN)
  +hW = B10.TKN(S, 300n)
  ENLP(U.sub(W, 0n, pe), U.sub(W, pe, B11.u_se(W, K, FN, SL)), U.bpick(ins, U.PAXHEADER(), []), U.sub(S, FN, FE2), U.bpick(ns, [47], []), LEN(S),
    Nt.le.trans(LEN(U.sub(W, 0n, pe)), LEN(W), 300n, SUBLL(W, 0n, pe), hW),
    Nt.le.trans(LEN(U.sub(W, pe, B11.u_se(W, K, FN, SL))), LEN(W), 300n, SUBLL(W, pe, B11.u_se(W, K, FN, SL)), hW),
    BPL(ins, U.PAXHEADER(), [], 10n, {==}, {==}), SUBLL(S, FN, FE2), BPL(ns, [47], [], 1n, {==}, {==}))

def ENLg(tr: U.Trail, +S: List<&2, U32>, +L: Nat, +ins: Bool) -> {Nat.is_lt(LEN(U.entry_name.go(S, L, ins, tr)), 1n+Nat.add(611n, LEN(S))) == True{} : Bool}:
  match tr:
    case U.Trail{+r, +dropped, +ns}:
      +fe = Nat.sub(L, dropped)
      +fn = Nat.sub(fe, U.comp_len(r, U32.is_eq(U.at(r, 0n), 47)))
      +sl0 = Nat.sub(U.npick(ns, 97n, 98n), U.npick(ins, 11n, 0n))
      +fe2 = Nat.min(Nat.add(fn, sl0), fe)
      ENLR(S, Nat.min(155n, fn), fn, Nat.sub(sl0, Nat.sub(fe2, fn)), fe2, ins, ns)

def ENLI(c: Bool, +S: List<&2, U32>, +L: Nat, +ins: Bool) -> {Nat.is_lt(LEN(U.entry_name.if(c, S, L, ins)), 1n+Nat.add(611n, LEN(S))) == True{} : Bool}:
  match c:
    case True{}:
      Nt.le.trans(LEN(List.take(&2, U32, S, L)), LEN(S), Nat.add(611n, LEN(S)), TKLE(S, L), Nt.le.addl(611n, LEN(S)))
    case False{}:
      ENLg(U.trail(List.take(&2, U32, S, L)), S, L, ins)

def ENL(+S: List<&2, U32>, +L: Nat, +ins: Bool) -> {Nat.is_lt(LEN(U.entry_name(S, L, ins)), 1n+Nat.add(611n, LEN(S))) == True{} : Bool}:
  ENLI(Bool.and(Nat.is_lt(L, 100n), Bool.not(ins)), S, L, ins)

def PNLg(tr: U.Trail, +S: List<&2, U32>) -> {Nat.is_lt(LEN(U.pax_name.go(S, tr)), 1n+Nat.add(611n, LEN(S))) == True{} : Bool}:
  match tr:
    case U.Trail{r, +dropped, ns}:
      +p = Nat.sub(LEN(S), dropped)
      +N = Nat.add(611n, LEN(S))
      BPL(Nat.is_eq(p, 0n), List.append(&2, U32, [47], List.append(&2, U32, U.PAXHEADER(), [114, 111, 111, 116, 100, 105, 114])), U.bpick(Bool.and(Nat.is_eq(p, 1n), U32.is_eq(U.at(S, 0n), 46)), List.append(&2, U32, U.PAXHEADER(), [99, 117, 114, 114, 101, 110, 116, 100, 105, 114]), U.entry_name(S, p, True{})), N, {==},
        BPL(Bool.and(Nat.is_eq(p, 1n), U32.is_eq(U.at(S, 0n), 46)), List.append(&2, U32, U.PAXHEADER(), [99, 117, 114, 114, 101, 110, 116, 100, 105, 114]), U.entry_name(S, p, True{}), N, {==}, ENL(S, p, True{})))

def PNLi(c: Bool, +S: List<&2, U32>) -> {Nat.is_lt(LEN(U.pax_name.if(c, S)), 1n+Nat.add(611n, LEN(S))) == True{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      PNLg(U.trail(S), S)

def PNL(+S: List<&2, U32>) -> {Nat.is_lt(LEN(U.pax_name(S)), 1n+Nat.add(611n, LEN(S))) == True{} : Bool}:
  PNLi(List.is_empty(&2, U32, S), S)

# the 'x' header's split
# ----------------------

def GZn(n: String) -> {Bool.and(Ustar.head_is(n, 31), Ustar.head_is(Ustar.sdrop(1n, n), 139)) == Bool.and(U32.is_eq(U.at(BL.str_bytes(n), 0n), 31), U32.is_eq(U.at(BL.str_bytes(n), 1n), 139)) : Bool}:
  match n:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      Equal.cong(Bool, Bool, z => Bool.and(U32.is_eq(c, 31), z), Ustar.head_is(t, 139), U32.is_eq(U.at(BL.str_bytes(t), 0n), 139), B9.HIS(t, 139))

def GZ(sp: Hd.Sp) -> {Hd.gz_head(sp) == U.gz_head(B7.spm(sp)) : Bool}:
  match sp:
    case Hd.Sp{f, p, +n}:
      GZn(n)

def XPK(c: Bool, +pn: String) -> {BL.str_bytes(Hd.pick_s(c, "./" ++ pn, "./PaxHeader/gzip-magic")) == U.bpick(c, List.append(&2, U32, [46, 47], BL.str_bytes(pn)), List.append(&2, U32, [46, 47], List.append(&2, U32, U.PAXHEADER(), [103, 122, 105, 112, 45, 109, 97, 103, 105, 99]))) : List<&2, U32>}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def XPL(c: Bool, +pn: String, +U: Nat, +hX: {Nat.is_lt(Nat.add(512n, LEN(BL.str_bytes(pn))), U) == True{} : Bool}) -> {Nat.is_lt(LEN(BL.str_bytes(Hd.pick_s(c, "./" ++ pn, "./PaxHeader/gzip-magic"))), U) == True{} : Bool}:
  match c:
    case True{}:
      B10.BNDa(2n, LEN(BL.str_bytes(pn)), LEN(BL.str_bytes(pn)), U, {==}, Nt.le.refl(LEN(BL.str_bytes(pn))), hX)
    case False{}:
      B10.BNDa(22n, 0n, LEN(BL.str_bytes(pn)), U, {==}, {==}, hX)

def XSI(b: Bool, +sp: Hd.Sp, +pn: String, +esp: {B7.spm(sp) == U.split(BL.str_bytes(pn)) : U.Split}, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +hX: {Nat.is_lt(Nat.add(512n, LEN(BL.str_bytes(pn))), U) == True{} : Bool}) -> {B7.spm(Hd.x_split_if(b, sp, pn)) == U.x_split.if(b, U.split(BL.str_bytes(pn)), BL.str_bytes(pn)) : U.Split}:
  match b:
    case False{}:
      esp
    case True{}:
      +P = BL.str_bytes(pn)
      +M = LEN(P)
      +hs = B8.SLB(pn, U, eU, B10.BNDM(M, M, U, Nt.le.refl(M), hX))
      +c = Nat.is_le(M, 98n)
      +s2 = Hd.pick_s(c, "./" ++ pn, "./PaxHeader/gzip-magic")
      +ec = B7.ULE(Hd.slen(pn), 98, M, 98n, hs, {==})
      Equal.trans(U.Split, B7.spm(Hd.split(Hd.pick_s(U32.is_le(Hd.slen(pn), 98), "./" ++ pn, "./PaxHeader/gzip-magic"))), B7.spm(Hd.split(s2)), U.split(U.bpick(c, List.append(&2, U32, [46, 47], P), List.append(&2, U32, [46, 47], List.append(&2, U32, U.PAXHEADER(), [103, 122, 105, 112, 45, 109, 97, 103, 105, 99])))),
        Equal.cong(Bool, U.Split, z => B7.spm(Hd.split(Hd.pick_s(z, "./" ++ pn, "./PaxHeader/gzip-magic"))), U32.is_le(Hd.slen(pn), 98), c, ec),
        Equal.trans(U.Split, B7.spm(Hd.split(s2)), U.split(BL.str_bytes(s2)), U.split(U.bpick(c, List.append(&2, U32, [46, 47], P), List.append(&2, U32, [46, 47], List.append(&2, U32, U.PAXHEADER(), [103, 122, 105, 112, 45, 109, 97, 103, 105, 99])))),
          B7.SPLIT(s2, U, eU, XPL(c, pn, U, hX)),
          Equal.cong(List<&2, U32>, U.Split, z => U.split(z), BL.str_bytes(s2), U.bpick(c, List.append(&2, U32, [46, 47], P), List.append(&2, U32, [46, 47], List.append(&2, U32, U.PAXHEADER(), [103, 122, 105, 112, 45, 109, 97, 103, 105, 99]))), XPK(c, pn))))

def XSPL(+pn: String, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +hX: {Nat.is_lt(Nat.add(512n, LEN(BL.str_bytes(pn))), U) == True{} : Bool}) -> {B7.spm(Hd.x_split(pn)) == U.x_split(BL.str_bytes(pn)) : U.Split}:
  +P = BL.str_bytes(pn)
  +M = LEN(P)
  +sp = Hd.split(pn)
  +esp = B7.SPLIT(pn, U, eU, B10.BNDM(M, M, U, Nt.le.refl(M), hX))
  +eg = Equal.trans(Bool, Hd.gz_head(sp), U.gz_head(B7.spm(sp)), U.gz_head(U.split(P)), GZ(sp), Equal.cong(U.Split, Bool, z => U.gz_head(z), B7.spm(sp), U.split(P), esp))
  Equal.trans(U.Split, B7.spm(Hd.x_split_if(Hd.gz_head(sp), sp, pn)), B7.spm(Hd.x_split_if(U.gz_head(U.split(P)), sp, pn)), U.x_split(P),
    Equal.cong(Bool, U.Split, z => B7.spm(Hd.x_split_if(z, sp, pn)), Hd.gz_head(sp), U.gz_head(U.split(P)), eg),
    XSI(U.gz_head(U.split(P)), sp, pn, esp, U, eU, hX))

# the main header's name
def MN(c: Bool, +path: String, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +hW: {Nat.is_lt(Nat.add(512n, LEN(BL.str_bytes(path))), U) == True{} : Bool}) -> {BL.str_bytes(Hd.m_name(c, path)) == U.bpick(c, U.entry_name(BL.str_bytes(path), LEN(BL.str_bytes(path)), False{}), BL.str_bytes(path)) : List<&2, U32>}:
  match c:
    case True{}:
      +M = LEN(BL.str_bytes(path))
      B11.EN(path, Hd.slen(path), M, B8.SLB(path, U, eU, B10.BNDM(M, M, U, Nt.le.refl(M), hW)), False{}, Nt.le.refl(M), U, eU, hW)
    case False{}:
      {==}
