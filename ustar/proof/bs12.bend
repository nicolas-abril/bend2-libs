# head_spec, part 12: the names' rest. nonascii (NA), the split's fits
# (SPF), path_pax (PP), libarchive's build_pax_attribute_name (PAXN),
# length bounds of entry_name and pax_name (ENL, PNL: at most 611 bytes
# more than the path), the 'x' header's split (XSPL) and the main
# header's name (MN). U is 2^32, never evaluated (eU).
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

def LEN(+S: List<&2, U32>) -> Nat:
  List.length(&2, U32, S)

def NA(s: String) -> {Hd.nonascii(s) == U.nonascii(BL.str_bytes(s)) : Bool}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      Equal.cong(Bool, Bool, z => Bool.or(U32.is_le(128, c), z), Hd.nonascii(t), U.nonascii(BL.str_bytes(t)), NA(t))

def SPF(sp: Hd.Sp) -> {Hd.sp_fits(sp) == U.split_fits(B7.spm(sp)) : Bool}:
  match sp:
    case Hd.Sp{f, p, n}:
      {==}

# path_pax, for a path below 2^32 bytes
def PP(+p: String, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +hL: {Nat.is_lt(LEN(BL.str_bytes(p)), U) == True{} : Bool}) -> {Hd.path_pax(p) == U.path_pax(BL.str_bytes(p)) : Bool}:
  +P = BL.str_bytes(p)
  +ef = Equal.trans(Bool, Hd.sp_fits(Hd.split(p)), U.split_fits(B7.spm(Hd.split(p))), U.split_fits(U.split(P)), SPF(Hd.split(p)),
    Equal.cong(U.Split, Bool, z => U.split_fits(z), B7.spm(Hd.split(p)), U.split(P), B7.SPLIT(p, U, eU, hL)))
  Equal.trans(Bool, Bool.or(Hd.nonascii(p), Bool.not(Hd.sp_fits(Hd.split(p)))), Bool.or(U.nonascii(P), Bool.not(Hd.sp_fits(Hd.split(p)))), U.path_pax(P),
    Equal.cong(Bool, Bool, z => Bool.or(z, Bool.not(Hd.sp_fits(Hd.split(p)))), Hd.nonascii(p), U.nonascii(P), NA(p)),
    Equal.cong(Bool, Bool, z => Bool.or(U.nonascii(P), Bool.not(z)), Hd.sp_fits(Hd.split(p)), U.split_fits(U.split(P)), ef))

def BPK(c: Bool, +a: String, +b: String, +A: List<&2, U32>, +B: List<&2, U32>, +ea: {BL.str_bytes(a) == A : List<&2, U32>}, +eb: {BL.str_bytes(b) == B : List<&2, U32>}) -> {BL.str_bytes(Bool.pick(String, c, a, b)) == U.bpick(c, A, B) : List<&2, U32>}:
  match c:
    case True{}:
      ea
    case False{}:
      eb

def EMP(X: List<&2, U32>) -> {Nat.is_eq(LEN(X), 0n) == List.is_empty(&2, U32, X) : Bool}:
  match X:
    case Nil{}:
      {==}
    case h <> t:
      {==}

# build_pax_attribute_name
# ------------------------

def PNG(tr: Hd.Tr, +src: String, +hT: {Nat.add(LEN(B10.trr(B9.trm(tr))), B10.trn(B9.trm(tr))) == LEN(BL.str_bytes(src)) : Nat}, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +hW: {Nat.is_lt(Nat.add(512n, LEN(BL.str_bytes(src))), U) == True{} : Bool}) -> {BL.str_bytes(Hd.pax_name_go(src, tr)) == U.pax_name.go(BL.str_bytes(src), B9.trm(tr)) : List<&2, U32>}:
  match tr:
    case Hd.Tr{+r, +dropped, +ns}:
      +S = BL.str_bytes(src)
      +M = LEN(S)
      +LR = LEN(BL.str_bytes(r))
      +D = U32.to_nat(dropped)
      +hs = B8.SLB(src, U, eU, B10.BNDM(M, M, U, Nt.le.refl(M), hW))
      +eA = Equal.trans(Nat, M, Nat.add(LR, D), Nat.add(D, LR), Equal.sym(Nat, Nat.add(LR, D), M, hT), Nt.add.comm(LR, D))
      +hLD = Equal.trans(Bool, Nat.is_lt(M, D), Nat.is_lt(Nat.add(D, LR), D), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, D), M, Nat.add(D, LR), eA), B10.ADDGE(D, LR))
      +p = (Hd.slen(src) - dropped : U32)
      +P = Nat.sub(M, D)
      +hp = B10.USUB(Hd.slen(src), dropped, M, D, hs, {==}, hLD)
      +c0H = U32.is_eq(p, 0)
      +c0N = Nat.is_eq(P, 0n)
      +c1H = Bool.and(U32.is_eq(p, 1), Ustar.head_is(src, 46))
      +c1N = Bool.and(Nat.is_eq(P, 1n), U32.is_eq(U.at(S, 0n), 46))
      +e1 = Equal.trans(Bool, c1H, Bool.and(Nat.is_eq(P, 1n), Ustar.head_is(src, 46)), c1N,
        Equal.cong(Bool, Bool, z => Bool.and(z, Ustar.head_is(src, 46)), U32.is_eq(p, 1), Nat.is_eq(P, 1n), B7.UEQ(p, 1, P, 1n, hp, {==})),
        Equal.cong(Bool, Bool, z => Bool.and(Nat.is_eq(P, 1n), z), Ustar.head_is(src, 46), U32.is_eq(U.at(S, 0n), 46), B9.HIS(src, 46)))
      +EN = Hd.entry_name(src, p, True{})
      +A1 : String = "/PaxHeader/rootdir"
      +A2 : String = "PaxHeader/currentdir"
      Equal.trans(List<&2, U32>, BL.str_bytes(Bool.pick(String, c0H, A1, Bool.pick(String, c1H, A2, EN))), BL.str_bytes(Bool.pick(String, c0N, A1, Bool.pick(String, c1N, A2, EN))), U.pax_name.go(S, U.Trail{BL.str_bytes(r), D, ns}),
        Equal.trans(List<&2, U32>, BL.str_bytes(Bool.pick(String, c0H, A1, Bool.pick(String, c1H, A2, EN))), BL.str_bytes(Bool.pick(String, c0N, A1, Bool.pick(String, c1H, A2, EN))), BL.str_bytes(Bool.pick(String, c0N, A1, Bool.pick(String, c1N, A2, EN))),
          Equal.cong(Bool, List<&2, U32>, z => BL.str_bytes(Bool.pick(String, z, A1, Bool.pick(String, c1H, A2, EN))), c0H, c0N, B7.UEQ(p, 0, P, 0n, hp, {==})),
          Equal.cong(Bool, List<&2, U32>, z => BL.str_bytes(Bool.pick(String, c0N, A1, Bool.pick(String, z, A2, EN))), c1H, c1N, e1)),
        BPK(c0N, A1, Bool.pick(String, c1N, A2, EN), List.append(&2, U32, [47], List.append(&2, U32, U.PAXHEADER(), [114, 111, 111, 116, 100, 105, 114])), U.bpick(c1N, List.append(&2, U32, U.PAXHEADER(), [99, 117, 114, 114, 101, 110, 116, 100, 105, 114]), U.entry_name(S, P, True{})), {==},
          BPK(c1N, A2, EN, List.append(&2, U32, U.PAXHEADER(), [99, 117, 114, 114, 101, 110, 116, 100, 105, 114]), U.entry_name(S, P, True{}), {==}, B11.EN(src, p, P, hp, True{}, B10.SUBLE(M, D), U, eU, hW))))

def PNI(empty: Bool, +src: String, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +hW: {Nat.is_lt(Nat.add(512n, LEN(BL.str_bytes(src))), U) == True{} : Bool}) -> {BL.str_bytes(Hd.pax_name_if(empty, src)) == U.pax_name.if(empty, BL.str_bytes(src)) : List<&2, U32>}:
  match empty:
    case True{}:
      {==}
    case False{}:
      +S = BL.str_bytes(src)
      +M = LEN(S)
      +hMU = B10.BNDM(M, M, U, Nt.le.refl(M), hW)
      +hs = B8.SLB(src, U, eU, hMU)
      +r0 = Ustar.srev(src, "")
      +R0 = BL.str_bytes(r0)
      +RV = List.reverse.go(&2, U32, S, [])
      +eR0 = B9.SRV(src, "")
      +eRL = Equal.trans(Nat, LEN(R0), LEN(RV), M, Equal.cong(List<&2, U32>, Nat, z => LEN(z), R0, RV, eR0),
        Equal.trans(Nat, LEN(RV), Nat.add(M, 0n), M, B10.RVL(S, []), Arr.C4.Nat.add_zero(M)))
      +tr = Hd.trail_s(Hd.slen(src), r0)
      +K0 = U.trail_k(R0)
      +G = U.trail.go(M, R0, 0n, False{}, K0, Nat.is_eq(K0, 0n))
      +ht = B9.TRS(Hd.slen(src), M, hs, r0, U, eU, Nt.lt.sub(LEN(R0), M, U, eRL, hMU))
      +hT = Equal.trans(Nat, Nat.add(LEN(B10.trr(B9.trm(tr))), B10.trn(B9.trm(tr))), Nat.add(LEN(B10.trr(G)), B10.trn(G)), M,
        Equal.cong(U.Trail, Nat, z => Nat.add(LEN(B10.trr(z)), B10.trn(z)), B9.trm(tr), G, ht),
        Equal.trans(Nat, Nat.add(LEN(B10.trr(G)), B10.trn(G)), Nat.add(LEN(R0), 0n), M, B10.TRI(M, Nat.is_eq(K0, 0n), R0, 0n, False{}, K0, B9.TKL(R0)),
          Equal.trans(Nat, Nat.add(LEN(R0), 0n), LEN(R0), M, Arr.C4.Nat.add_zero(LEN(R0)), eRL)))
      +eG = Equal.cong(List<&2, U32>, U.Trail, z => U.trail.go(M, z, 0n, False{}, U.trail_k(z), Nat.is_eq(U.trail_k(z), 0n)), R0, RV, eR0)
      Equal.trans(List<&2, U32>, BL.str_bytes(Hd.pax_name_go(src, tr)), U.pax_name.go(S, B9.trm(tr)), U.pax_name.go(S, U.trail(S)),
        PNG(tr, src, hT, U, eU, hW),
        Equal.cong(U.Trail, List<&2, U32>, z => U.pax_name.go(S, z), B9.trm(tr), U.trail(S), Equal.trans(U.Trail, B9.trm(tr), G, U.trail(S), ht, eG)))

def PAXN(+src: String, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +hW: {Nat.is_lt(Nat.add(512n, LEN(BL.str_bytes(src))), U) == True{} : Bool}) -> {BL.str_bytes(Hd.pax_name(src)) == U.pax_name(BL.str_bytes(src)) : List<&2, U32>}:
  +S = BL.str_bytes(src)
  +M = LEN(S)
  +hs = B8.SLB(src, U, eU, B10.BNDM(M, M, U, Nt.le.refl(M), hW))
  +c = List.is_empty(&2, U32, S)
  +ec = Equal.trans(Bool, U32.is_eq(Hd.slen(src), 0), Nat.is_eq(M, 0n), c, B7.UEQ(Hd.slen(src), 0, M, 0n, hs, {==}), EMP(S))
  Equal.trans(List<&2, U32>, BL.str_bytes(Hd.pax_name_if(U32.is_eq(Hd.slen(src), 0), src)), BL.str_bytes(Hd.pax_name_if(c, src)), U.pax_name.if(c, S),
    Equal.cong(Bool, List<&2, U32>, z => BL.str_bytes(Hd.pax_name_if(z, src)), U32.is_eq(Hd.slen(src), 0), c, ec),
    PNI(c, src, U, eU, hW))
