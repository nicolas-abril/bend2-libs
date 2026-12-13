# head_spec, part 11: libarchive's build_ustar_entry_name. The index
# picks after the file name's room (ENW, over named pieces h_*/u_* of
# entry_name_go's body), entry_name_go from the trailing count (ENG) and
# the whole entry_name (EN) for src below 2^32 - 512 bytes and len at
# most its length. U is 2^32, never evaluated (eU).
import Base
import ../SPEC.bend as U
import ../ustar.bend as Ustar
import ../hdr.bend as Hd
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ./bs5.bend as B5
import ./bs6.bend as B6
import ./bs7.bend as B7
import ./bs9.bend as B9
import ./bs10.bend as B10

def LEN(+S: List<&2, U32>) -> Nat:
  List.length(&2, U32, S)

# entry_name_go's body from the prefix on, both sides
# ---------------------------------------------------

def h_pe0(+w: String, +k: U32) -> U32:
  Hd.slash_back(w, 0, k, 0)

def h_pe(+w: String, +k: U32, +fn: U32) -> U32:
  +pe0 = h_pe0(w, k)
  Hd.pick(Bool.and(U32.is_lt(pe0, fn), U32.is_eq(Hd.at(w, pe0), 47)), (pe0 + 1 : U32), pe0)

def h_se0(+w: String, +k: U32, +fn: U32, +sl: U32) -> U32:
  +pe = h_pe(w, k, fn)
  Hd.pick(U32.is_lt(fn, (pe + sl : U32)), fn, (pe + sl : U32))

def h_se1(+w: String, +k: U32, +fn: U32, +sl: U32) -> U32:
  +pe = h_pe(w, k, fn)
  Hd.slash_back(Ustar.sdrop(U32.to_nat(pe), w), pe, h_se0(w, k, fn, sl), pe)

def h_se1b(+w: String, +k: U32, +fn: U32, +sl: U32) -> U32:
  +se0 = h_se0(w, k, fn, sl)
  Bool.pick(U32, Bool.or(U32.is_eq(Hd.at(w, se0), 47), U32.is_eq(se0, h_pe(w, k, fn))), se0, h_se1(w, k, fn, sl))

def h_se(+w: String, +k: U32, +fn: U32, +sl: U32) -> U32:
  +se1b = h_se1b(w, k, fn, sl)
  Hd.pick(Bool.and(U32.is_lt(se1b, fn), U32.is_eq(Hd.at(w, se1b), 47)), (se1b + 1 : U32), se1b)

def h_res(+src: String, +w: String, +k: U32, +fn: U32, +sl: U32, +fe2: U32, +ins: Bool, +ns: Bool) -> String:
  +pe = h_pe(w, k, fn)
  Hd.sub(w, 0, pe) ++ Hd.sub(w, pe, h_se(w, k, fn, sl)) ++ Hd.pick_s(ins, "PaxHeader/", "") ++ Hd.sub(src, fn, fe2) ++ Hd.pick_s(ns, "/", "")

def u_pe0(+W: List<&2, U32>, +K: Nat) -> Nat:
  U.slash_back(W, 0n, K, 0n)

def u_pe(+W: List<&2, U32>, +K: Nat, +FN: Nat) -> Nat:
  +pe0 = u_pe0(W, K)
  U.npick(Bool.and(Nat.is_lt(pe0, FN), U32.is_eq(U.at(W, pe0), 47)), 1n+pe0, pe0)

def u_se0(+W: List<&2, U32>, +K: Nat, +FN: Nat, +SL: Nat) -> Nat:
  Nat.min(FN, Nat.add(u_pe(W, K, FN), SL))

def u_sb(+W: List<&2, U32>, +K: Nat, +FN: Nat, +SL: Nat) -> Nat:
  +pe = u_pe(W, K, FN)
  U.slash_back(List.drop(&2, U32, W, pe), pe, u_se0(W, K, FN, SL), pe)

def u_se1(+W: List<&2, U32>, +K: Nat, +FN: Nat, +SL: Nat) -> Nat:
  +se0 = u_se0(W, K, FN, SL)
  U.npick(Bool.or(U32.is_eq(U.at(W, se0), 47), Nat.is_eq(se0, u_pe(W, K, FN))), se0, u_sb(W, K, FN, SL))

def u_se(+W: List<&2, U32>, +K: Nat, +FN: Nat, +SL: Nat) -> Nat:
  +se1 = u_se1(W, K, FN, SL)
  U.npick(Bool.and(Nat.is_lt(se1, FN), U32.is_eq(U.at(W, se1), 47)), 1n+se1, se1)

def u_res(+Src: List<&2, U32>, +W: List<&2, U32>, +K: Nat, +FN: Nat, +SL: Nat, +FE2: Nat, +ins: Bool, +ns: Bool) -> List<&2, U32>:
  +pe = u_pe(W, K, FN)
  List.append(&2, U32, U.sub(W, 0n, pe), List.append(&2, U32, U.sub(W, pe, u_se(W, K, FN, SL)), List.append(&2, U32, U.bpick(ins, U.PAXHEADER(), []), List.append(&2, U32, U.sub(Src, FN, FE2), U.bpick(ns, [47], [])))))

# Hd.at of w is SPEC's at of its bytes
def ATW(+w: String, +W: List<&2, U32>, +hw: {BL.str_bytes(w) == W : List<&2, U32>}, +a: U32, +A: Nat, +ha: {U32.to_nat(a) == A : Nat}) -> {Hd.at(w, a) == U.at(W, A) : U32}:
  Equal.trans(U32, Hd.at(w, a), U.at(BL.str_bytes(w), U32.to_nat(a)), U.at(W, A), B9.SAT(w, U32.to_nat(a)),
    Equal.trans(U32, U.at(BL.str_bytes(w), U32.to_nat(a)), U.at(W, U32.to_nat(a)), U.at(W, A), Equal.cong(List<&2, U32>, U32, z => U.at(z, U32.to_nat(a)), BL.str_bytes(w), W, hw), Equal.cong(Nat, U32, z => U.at(W, z), U32.to_nat(a), A, ha)))

def SUBW(+w: String, +W: List<&2, U32>, +hw: {BL.str_bytes(w) == W : List<&2, U32>}, +a: U32, +b: U32, +A: Nat, +B: Nat, +ha: {U32.to_nat(a) == A : Nat}, +hb: {U32.to_nat(b) == B : Nat}) -> {BL.str_bytes(Hd.sub(w, a, b)) == U.sub(W, A, B) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, BL.str_bytes(Hd.sub(w, a, b)), U.sub(BL.str_bytes(w), A, B), U.sub(W, A, B), B7.SUBL(w, a, b, A, B, ha, hb), Equal.cong(List<&2, U32>, List<&2, U32>, z => U.sub(z, A, B), BL.str_bytes(w), W, hw))

def ENW(+src: String, +ins: Bool, +ns: Bool, +fn: U32, +FN: Nat, +hfn: {U32.to_nat(fn) == FN : Nat}, +fe2: U32, +FE2: Nat, +hfe2: {U32.to_nat(fe2) == FE2 : Nat}, +sl: U32, +SL: Nat, +hsl: {U32.to_nat(sl) == SL : Nat}, +k: U32, +K: Nat, +hk: {U32.to_nat(k) == K : Nat}, +w: String, +hw: {BL.str_bytes(w) == List.take(&2, U32, BL.str_bytes(src), 300n) : List<&2, U32>}, +hFN: {Nat.is_lt(FN, 1n+LEN(BL.str_bytes(src))) == True{} : Bool}, +hSL: {Nat.is_lt(SL, 513n) == True{} : Bool}, +hKF: {Nat.is_lt(K, 1n+FN) == True{} : Bool}, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +hW: {Nat.is_lt(Nat.add(512n, LEN(BL.str_bytes(src))), U) == True{} : Bool}) -> {BL.str_bytes(h_res(src, w, k, fn, sl, fe2, ins, ns)) == u_res(BL.str_bytes(src), List.take(&2, U32, BL.str_bytes(src), 300n), K, FN, SL, FE2, ins, ns) : List<&2, U32>}:
  +S = BL.str_bytes(src)
  +M = LEN(S)
  +W = List.take(&2, U32, S, 300n)
  +Bw = BL.str_bytes(w)
  +hFNU = B10.BNDM(FN, M, U, hFN, hW)
  +hW3 = B10.TKN(S, 300n)
  +hBw = Nt.lt.sub(LEN(Bw), LEN(W), 513n, Equal.cong(List<&2, U32>, Nat, z => LEN(z), Bw, W, hw), Nt.lelt(LEN(W), 300n, 513n, hW3, {==}))
  # the prefix end
  +pe0 = h_pe0(w, k)
  +PE0 = u_pe0(W, K)
  +hpe0 = Equal.trans(Nat, U32.to_nat(pe0), U.slash_back(Bw, 0n, K, 0n), PE0,
    B9.SB(w, 0, 0n, {==}, k, K, hk, 0, 0n, {==}, U, eU, B10.BNDa(LEN(Bw), 0n, M, U, hBw, {==}, hW)),
    Equal.cong(List<&2, U32>, Nat, z => U.slash_back(z, 0n, K, 0n), Bw, W, hw))
  +hPE0 = Nt.le.trans(PE0, K, FN, B10.SBLE(W, 0n, K, 0n, {==}), hKF)
  +pe = h_pe(w, k, fn)
  +PE = u_pe(W, K, FN)
  +hpe = Equal.trans(Nat, U32.to_nat(pe), U.npick(Bool.and(Nat.is_lt(PE0, FN), U32.is_eq(U.at(Bw, PE0), 47)), 1n+PE0, PE0), PE,
    B10.PEL(pe0, PE0, hpe0, fn, FN, hfn, w, U, eU, hFNU),
    Equal.cong(List<&2, U32>, Nat, z => U.npick(Bool.and(Nat.is_lt(PE0, FN), U32.is_eq(U.at(z, PE0), 47)), 1n+PE0, PE0), Bw, W, hw))
  +hPE = B10.PELE(U32.is_eq(U.at(W, PE0), 47), PE0, FN, hPE0)
  +hPEM = Nt.le.trans(PE, FN, M, hPE, hFN)
  # the directories' end
  +hsum = B9.UADD(pe, sl, PE, SL, hpe, hsl, U, eU, B10.BNDb(PE, SL, M, U, hPEM, hSL, hW))
  +se0 = h_se0(w, k, fn, sl)
  +SE0 = u_se0(W, K, FN, SL)
  +hse0 = B10.UMIN(fn, (pe + sl : U32), FN, Nat.add(PE, SL), hfn, hsum)
  +D = Ustar.sdrop(U32.to_nat(pe), w)
  +DW = List.drop(&2, U32, W, PE)
  +eD = Equal.trans(List<&2, U32>, BL.str_bytes(D), List.drop(&2, U32, Bw, U32.to_nat(pe)), DW, B5.SDR(U32.to_nat(pe), w),
    Equal.trans(List<&2, U32>, List.drop(&2, U32, Bw, U32.to_nat(pe)), List.drop(&2, U32, W, U32.to_nat(pe)), DW, Equal.cong(List<&2, U32>, List<&2, U32>, z => List.drop(&2, U32, z, U32.to_nat(pe)), Bw, W, hw), Equal.cong(Nat, List<&2, U32>, z => List.drop(&2, U32, W, z), U32.to_nat(pe), PE, hpe)))
  +hD = Nt.lt.sub(LEN(BL.str_bytes(D)), LEN(DW), 513n, Equal.cong(List<&2, U32>, Nat, z => LEN(z), BL.str_bytes(D), DW, eD), Nt.lelt(LEN(DW), 300n, 513n, Nt.le.trans(LEN(DW), LEN(W), 300n, B10.DRLE(W, PE), hW3), {==}))
  +SB1 = u_sb(W, K, FN, SL)
  +hse1 = Equal.trans(Nat, U32.to_nat(h_se1(w, k, fn, sl)), U.slash_back(BL.str_bytes(D), PE, SE0, PE), SB1,
    B9.SB(D, pe, PE, hpe, se0, SE0, hse0, pe, PE, hpe, U, eU, B10.BNDa(LEN(BL.str_bytes(D)), PE, M, U, hD, hPEM, hW)),
    Equal.cong(List<&2, U32>, Nat, z => U.slash_back(z, PE, SE0, PE), BL.str_bytes(D), DW, eD))
  +cH = Bool.or(U32.is_eq(Hd.at(w, se0), 47), U32.is_eq(se0, pe))
  +cN = Bool.or(U32.is_eq(U.at(W, SE0), 47), Nat.is_eq(SE0, PE))
  +ec = Equal.trans(Bool, cH, Bool.or(U32.is_eq(U.at(W, SE0), 47), U32.is_eq(se0, pe)), cN,
    Equal.cong(U32, Bool, z => Bool.or(U32.is_eq(z, 47), U32.is_eq(se0, pe)), Hd.at(w, se0), U.at(W, SE0), ATW(w, W, hw, se0, SE0, hse0)),
    Equal.cong(Bool, Bool, z => Bool.or(U32.is_eq(U.at(W, SE0), 47), z), U32.is_eq(se0, pe), Nat.is_eq(SE0, PE), B7.UEQ(se0, pe, SE0, PE, hse0, hpe)))
  +se1b = h_se1b(w, k, fn, sl)
  +SE1 = u_se1(W, K, FN, SL)
  +hse1b = Equal.trans(Nat, U32.to_nat(se1b), U32.to_nat(Bool.pick(U32, cN, se0, h_se1(w, k, fn, sl))), SE1,
    Equal.cong(Bool, Nat, z => U32.to_nat(Bool.pick(U32, z, se0, h_se1(w, k, fn, sl))), cH, cN, ec),
    B10.PKB(cN, se0, h_se1(w, k, fn, sl), SE0, SB1, hse0, hse1))
  +se = h_se(w, k, fn, sl)
  +SE = u_se(W, K, FN, SL)
  +hse = Equal.trans(Nat, U32.to_nat(se), U.npick(Bool.and(Nat.is_lt(SE1, FN), U32.is_eq(U.at(Bw, SE1), 47)), 1n+SE1, SE1), SE,
    B10.PEL(se1b, SE1, hse1b, fn, FN, hfn, w, U, eU, hFNU),
    Equal.cong(List<&2, U32>, Nat, z => U.npick(Bool.and(Nat.is_lt(SE1, FN), U32.is_eq(U.at(z, SE1), 47)), 1n+SE1, SE1), Bw, W, hw))
  # the name
  +e4 = B6.SBAC(Hd.sub(src, fn, fe2), Hd.pick_s(ns, "/", ""), U.sub(S, FN, FE2), U.bpick(ns, [47], []), B7.SUBL(src, fn, fe2, FN, FE2, hfn, hfe2), B10.SLS(ns))
  +e3 = B6.SBAC(Hd.pick_s(ins, "PaxHeader/", ""), Hd.sub(src, fn, fe2) ++ Hd.pick_s(ns, "/", ""), U.bpick(ins, U.PAXHEADER(), []), List.append(&2, U32, U.sub(S, FN, FE2), U.bpick(ns, [47], [])), B10.PXS(ins), e4)
  +e2 = B6.SBAC(Hd.sub(w, pe, se), Hd.pick_s(ins, "PaxHeader/", "") ++ Hd.sub(src, fn, fe2) ++ Hd.pick_s(ns, "/", ""), U.sub(W, PE, SE), List.append(&2, U32, U.bpick(ins, U.PAXHEADER(), []), List.append(&2, U32, U.sub(S, FN, FE2), U.bpick(ns, [47], []))), SUBW(w, W, hw, pe, se, PE, SE, hpe, hse), e3)
  B6.SBAC(Hd.sub(w, 0, pe), Hd.sub(w, pe, se) ++ Hd.pick_s(ins, "PaxHeader/", "") ++ Hd.sub(src, fn, fe2) ++ Hd.pick_s(ns, "/", ""), U.sub(W, 0n, PE), List.append(&2, U32, U.sub(W, PE, SE), List.append(&2, U32, U.bpick(ins, U.PAXHEADER(), []), List.append(&2, U32, U.sub(S, FN, FE2), U.bpick(ns, [47], [])))), SUBW(w, W, hw, 0, pe, 0n, PE, {==}, hpe), e2)

# entry_name_go
# -------------

def ENG(tr: Hd.Tr, +src: String, +len: U32, +L: Nat, +hl: {U32.to_nat(len) == L : Nat}, +ins: Bool, +hT: {Nat.add(LEN(B10.trr(B9.trm(tr))), B10.trn(B9.trm(tr))) == L : Nat}, +hLM: {Nat.is_lt(L, 1n+LEN(BL.str_bytes(src))) == True{} : Bool}, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +hW: {Nat.is_lt(Nat.add(512n, LEN(BL.str_bytes(src))), U) == True{} : Bool}) -> {BL.str_bytes(Hd.entry_name_go(src, len, ins, tr)) == U.entry_name.go(BL.str_bytes(src), L, ins, B9.trm(tr)) : List<&2, U32>}:
  match tr:
    case Hd.Tr{+r, +dropped, +ns}:
      +S = BL.str_bytes(src)
      +M = LEN(S)
      +R = BL.str_bytes(r)
      +D = U32.to_nat(dropped)
      +LR = LEN(R)
      # fe = len - dropped = |r|
      +eA = Equal.trans(Nat, L, Nat.add(LR, D), Nat.add(D, LR), Equal.sym(Nat, Nat.add(LR, D), L, hT), Nt.add.comm(LR, D))
      +hLD = Equal.trans(Bool, Nat.is_lt(L, D), Nat.is_lt(Nat.add(D, LR), D), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, D), L, Nat.add(D, LR), eA), B10.ADDGE(D, LR))
      +FE = Nat.sub(L, D)
      +eFE = Equal.trans(Nat, FE, Nat.sub(Nat.add(D, LR), D), LR, Equal.cong(Nat, Nat, z => Nat.sub(z, D), L, Nat.add(D, LR), eA), B10.SUBA(D, LR))
      +fe = (len - dropped : U32)
      +hfe = B10.USUB(len, dropped, L, D, hl, {==}, hLD)
      +hLRL = Nt.le.rw(LR, FE, L, Equal.sym(Nat, FE, LR, eFE), B10.SUBLE(L, D))
      +hLRM = Nt.le.trans(LR, L, M, hLRL, hLM)
      # cl = the last component's length
      +Y = U32.is_eq(U.at(R, 0n), 47)
      +C = U.comp_len(R, Y)
      +cl = Hd.comp_len(r, 0, Ustar.head_is(r, 47))
      +hcl = Equal.trans(Nat, U32.to_nat(cl), U32.to_nat(Hd.comp_len(r, 0, Y)), C,
        Equal.cong(Bool, Nat, z => U32.to_nat(Hd.comp_len(r, 0, z)), Ustar.head_is(r, 47), Y, B9.HIS(r, 47)),
        Equal.trans(Nat, U32.to_nat(Hd.comp_len(r, 0, Y)), Nat.add(C, 0n), C,
          B9.CL(r, Y, 0, 0n, {==}, U, eU, Nt.lt.sub(Nat.add(LR, 0n), LR, U, Arr.C4.Nat.add_zero(LR), B10.BNDM(LR, M, U, hLRM, hW))),
          Arr.C4.Nat.add_zero(C)))
      +hCF = Nt.le.rwb(C, LR, FE, Equal.sym(Nat, FE, LR, eFE), B10.CLL(R, Y))
      +fn = (fe - cl : U32)
      +FN = Nat.sub(FE, C)
      +hfn = B10.USUB(fe, cl, FE, C, hfe, hcl, Nt.le.flip(C, FE, hCF))
      +hFNFE = B10.SUBLE(FE, C)
      +hFNM = Nt.le.trans(FN, FE, M, hFNFE, Nt.le.trans(FE, L, M, B10.SUBLE(L, D), hLM))
      # the file name's room
      +sl0 = (Hd.pick(ns, 97, 98) - Hd.pick(ins, 11, 0) : U32)
      +SL0 = Nat.sub(U.npick(ns, 97n, 98n), U.npick(ins, 11n, 0n))
      +hsl0 = B10.SL0(ns, ins)
      +hx = B9.UADD(fn, sl0, FN, SL0, hfn, hsl0, U, eU, B10.BNDb(FN, SL0, M, U, hFNM, B10.SL0B(ns, ins), hW))
      +fe2 = Hd.pick(U32.is_lt((fn + sl0 : U32), fe), (fn + sl0 : U32), fe)
      +FE2 = Nat.min(Nat.add(FN, SL0), FE)
      +hfe2 = B10.UMIN((fn + sl0 : U32), fe, Nat.add(FN, SL0), FE, hx, hfe)
      +hFN2 = B10.MINGE(FN, Nat.add(FN, SL0), FE, Nt.le.addr(FN, SL0), hFNFE)
      +hd = B10.USUB(fe2, fn, FE2, FN, hfe2, hfn, Nt.le.flip(FN, FE2, hFN2))
      +SD = Nat.sub(FE2, FN)
      +hSD = B10.SUBLE2(FE2, FN, SL0, B5.MINLE(Nat.add(FN, SL0), FE))
      +sl = (sl0 - (fe2 - fn : U32) : U32)
      +SL = Nat.sub(SL0, SD)
      +hsl = B10.USUB(sl0, (fe2 - fn : U32), SL0, SD, hsl0, hd, Nt.le.flip(SD, SL0, hSD))
      +hSL = Nt.le.lt(SL, SL0, 513n, B10.SUBLE(SL0, SD), B10.SL0B(ns, ins))
      +k = Hd.pick(U32.is_lt(155, fn), 155, fn)
      +K = Nat.min(155n, FN)
      +hk = B10.UMIN(155, fn, 155n, FN, {==}, hfn)
      ENW(src, ins, ns, fn, FN, hfn, fe2, FE2, hfe2, sl, SL, hsl, k, K, hk, Ustar.stake(300n, src), B5.STKB(300n, src), hFNM, hSL, B10.MINL2(155n, FN), U, eU, hW)

# entry_name
# ----------

def ENI(short: Bool, +src: String, +len: U32, +L: Nat, +hl: {U32.to_nat(len) == L : Nat}, +ins: Bool, +hLM: {Nat.is_lt(L, 1n+LEN(BL.str_bytes(src))) == True{} : Bool}, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +hW: {Nat.is_lt(Nat.add(512n, LEN(BL.str_bytes(src))), U) == True{} : Bool}) -> {BL.str_bytes(Hd.entry_name_if(short, src, len, ins)) == U.entry_name.if(short, BL.str_bytes(src), L, ins) : List<&2, U32>}:
  match short:
    case True{}:
      Equal.trans(List<&2, U32>, BL.str_bytes(Ustar.stake(U32.to_nat(len), src)), List.take(&2, U32, BL.str_bytes(src), U32.to_nat(len)), List.take(&2, U32, BL.str_bytes(src), L), B5.STKB(U32.to_nat(len), src),
        Equal.cong(Nat, List<&2, U32>, z => List.take(&2, U32, BL.str_bytes(src), z), U32.to_nat(len), L, hl))
    case False{}:
      +Sr = BL.str_bytes(src)
      +M = LEN(Sr)
      +S = List.take(&2, U32, Sr, L)
      +r0 = Ustar.srev(Ustar.stake(U32.to_nat(len), src), "")
      +R0 = BL.str_bytes(r0)
      +RV = List.reverse.go(&2, U32, S, [])
      +eR0 = Equal.trans(List<&2, U32>, R0, List.reverse.go(&2, U32, BL.str_bytes(Ustar.stake(U32.to_nat(len), src)), []), RV, B9.SRV(Ustar.stake(U32.to_nat(len), src), ""),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.reverse.go(&2, U32, z, []), BL.str_bytes(Ustar.stake(U32.to_nat(len), src)), S,
          Equal.trans(List<&2, U32>, BL.str_bytes(Ustar.stake(U32.to_nat(len), src)), List.take(&2, U32, Sr, U32.to_nat(len)), S, B5.STKB(U32.to_nat(len), src), Equal.cong(Nat, List<&2, U32>, z => List.take(&2, U32, Sr, z), U32.to_nat(len), L, hl))))
      +eS = B10.TKLEN(Sr, L, hLM)
      +eRL = Equal.trans(Nat, LEN(R0), LEN(RV), L, Equal.cong(List<&2, U32>, Nat, z => LEN(z), R0, RV, eR0),
        Equal.trans(Nat, LEN(RV), Nat.add(LEN(S), 0n), L, B10.RVL(S, []), Equal.trans(Nat, Nat.add(LEN(S), 0n), LEN(S), L, Arr.C4.Nat.add_zero(LEN(S)), eS)))
      +hLU = B10.BNDM(L, M, U, hLM, hW)
      +tr = Hd.trail_s(len, r0)
      +K0 = U.trail_k(R0)
      +G = U.trail.go(L, R0, 0n, False{}, K0, Nat.is_eq(K0, 0n))
      +ht = B9.TRS(len, L, hl, r0, U, eU, Nt.lt.sub(LEN(R0), L, U, eRL, hLU))
      +hT = Equal.trans(Nat, Nat.add(LEN(B10.trr(B9.trm(tr))), B10.trn(B9.trm(tr))), Nat.add(LEN(B10.trr(G)), B10.trn(G)), L,
        Equal.cong(U.Trail, Nat, z => Nat.add(LEN(B10.trr(z)), B10.trn(z)), B9.trm(tr), G, ht),
        Equal.trans(Nat, Nat.add(LEN(B10.trr(G)), B10.trn(G)), Nat.add(LEN(R0), 0n), L, B10.TRI(L, Nat.is_eq(K0, 0n), R0, 0n, False{}, K0, B9.TKL(R0)),
          Equal.trans(Nat, Nat.add(LEN(R0), 0n), LEN(R0), L, Arr.C4.Nat.add_zero(LEN(R0)), eRL)))
      +eG = Equal.trans(U.Trail, G, U.trail.go(L, RV, 0n, False{}, U.trail_k(RV), Nat.is_eq(U.trail_k(RV), 0n)), U.trail(S),
        Equal.cong(List<&2, U32>, U.Trail, z => U.trail.go(L, z, 0n, False{}, U.trail_k(z), Nat.is_eq(U.trail_k(z), 0n)), R0, RV, eR0),
        Equal.cong(Nat, U.Trail, z => U.trail.go(z, RV, 0n, False{}, U.trail_k(RV), Nat.is_eq(U.trail_k(RV), 0n)), L, LEN(S), Equal.sym(Nat, LEN(S), L, eS)))
      Equal.trans(List<&2, U32>, BL.str_bytes(Hd.entry_name_go(src, len, ins, tr)), U.entry_name.go(Sr, L, ins, B9.trm(tr)), U.entry_name.go(Sr, L, ins, U.trail(S)),
        ENG(tr, src, len, L, hl, ins, hT, hLM, U, eU, hW),
        Equal.cong(U.Trail, List<&2, U32>, z => U.entry_name.go(Sr, L, ins, z), B9.trm(tr), U.trail(S), Equal.trans(U.Trail, B9.trm(tr), G, U.trail(S), ht, eG)))

# entry_name over src's first len bytes (len at most its length, the
# length below 2^32 - 512)
def EN(+src: String, +len: U32, +L: Nat, +hl: {U32.to_nat(len) == L : Nat}, +ins: Bool, +hLM: {Nat.is_lt(L, 1n+LEN(BL.str_bytes(src))) == True{} : Bool}, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +hW: {Nat.is_lt(Nat.add(512n, LEN(BL.str_bytes(src))), U) == True{} : Bool}) -> {BL.str_bytes(Hd.entry_name(src, len, ins)) == U.entry_name(BL.str_bytes(src), L, ins) : List<&2, U32>}:
  +c = Bool.and(Nat.is_lt(L, 100n), Bool.not(ins))
  Equal.trans(List<&2, U32>, BL.str_bytes(Hd.entry_name_if(Bool.and(U32.is_lt(len, 100), Bool.not(ins)), src, len, ins)), BL.str_bytes(Hd.entry_name_if(c, src, len, ins)), U.entry_name.if(c, BL.str_bytes(src), L, ins),
    Equal.cong(Bool, List<&2, U32>, z => BL.str_bytes(Hd.entry_name_if(Bool.and(z, Bool.not(ins)), src, len, ins)), U32.is_lt(len, 100), Nat.is_lt(L, 100n), B7.ULT(len, 100, L, 100n, hl, {==})),
    ENI(c, src, len, L, hl, ins, hLM, U, eU, hW))
