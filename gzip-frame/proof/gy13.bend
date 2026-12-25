# decode_verified's window step over a good file (out large): a window
# that holds out's bytes from its base (win_ok) passes the 2^30 check, and
# the output array becomes out's first max(pe, e) bytes, packed at the
# grown depth (WG); the step keeps the invariant Iv (WN); and the last
# window, ending out, leaves out packed at depth_for(|out|) (WEND).
import Base
import ../gzip.bend as Gz
import ../reader.bend as Rr
import ../drive.bend as Dr
import ../../u64/u64.bend as U64
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL
import ./gy0.bend as Y0
import ./gy2.bend as Y2
import ./gy3.bend as Y3
import ./gy7.bend as Y7
import ./gy9.bend as Y9
import ./gy10.bend as Y10
import ./gy12.bend as Y12
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt

# Names
# -----

# the depth decode_verified ends at
def TT(+out: List<&2, U32>) -> Nat:
  Words.depth_for(((BL.len(out) >> 2n) + 3 : U32))

def GOAL(+out: List<&2, U32>) -> Gz.Gv:
  Gz.GzOk{Y10.A(out, TT(out), Pk.lenn(out)), BL.len(out)}

# a window of m bytes at base: where it ends, the depth it asks, the depth
# kept, the bytes copied, the bytes of output after it, the bytes dropped
def wE(+base: U64.U64, +m: U32) -> U32:
  (U64.low(base) + m : U32)

def wD(+base: U64.U64, +m: U32) -> Nat:
  Words.depth_for(((wE(base, m) >> 2n) + 3 : U32))

def DD(+d: Nat, +base: U64.U64, +m: U32) -> Nat:
  Y10.dm(Nat.is_lt(d, wD(base, m)), d, wD(base, m))

def wK(+pe: U32, +base: U64.U64, +m: U32) -> U32:
  Gz.pick(U32.is_le(pe, wE(base, m)), (wE(base, m) - pe : U32), 0)

def PE2(+pe: U32, +base: U64.U64, +m: U32) -> U32:
  (pe + wK(pe, base, m) : U32)

def DR(+m: U32) -> U32:
  Rr.drop_for(m, 4294967295)

# The invariant between requests: pe at most |out|, base at most pe, the
# depth at most TT, pe below the array's room, the depth small
type Iv<-out: List<&2, U32>, -d: Nat, -base: U64.U64, -pe: U32> is Data:
  Iv{hPo: {Nat.is_lt(Pk.lenn(out), U32.to_nat(pe)) == False{} : Bool}, hBP: {Nat.is_lt(U32.to_nat(pe), U64.to_nat(base)) == False{} : Bool}, hdT: {Nat.is_lt(TT(out), d) == False{} : Bool}, hPd: {Nat.is_lt(U32.to_nat(pe), Lk.Bd(d)) == True{} : Bool}, hd: {Nat.is_lt(d, 32n) == True{} : Bool}, h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}}

# Nat facts
# ---------

def LTR(+x: Nat) -> {Nat.is_lt(x, x) == False{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+(+y):
      LTR(y)

def LTS(+x: Nat) -> {Nat.is_lt(1n+x, x) == False{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+(+y):
      LTS(y)

def LT2(+x: Nat, +h: {Nat.is_lt(2n+x, 32n) == True{} : Bool}) -> {Nat.is_lt(x, 32n) == True{} : Bool}:
  Arr.BP.le.lt.trans(x, 2n+x, 32n, Lk.ge.trans(2n+x, 1n+x, x, LTS(1n+x), LTS(x)), h)

def ADDM(+B: Nat, +x: Nat, +y: Nat, +h: {Nat.is_lt(x, y) == False{} : Bool}) -> {Nat.is_lt(Nat.add(B, x), Nat.add(B, y)) == False{} : Bool}:
  match B:
    case 0n:
      h
    case 1n+(+C):
      ADDM(C, x, y, h)

def ADDLE(+B: Nat, +M: Nat) -> {Nat.is_lt(Nat.add(B, M), M) == False{} : Bool}:
  match B:
    case 0n:
      LTR(M)
    case 1n+(+C):
      Lk.ge.trans(1n+Nat.add(C, M), Nat.add(C, M), M, LTS(Nat.add(C, M)), ADDLE(C, M))

def NOTF(+b: Bool, +h: {Bool.not(b) == False{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      Nt.clash.ft({False{} == True{} : Bool}, Equal.sym(Bool, True{}, False{}, h))

def LENL(+xs: List<&2, U32>) -> {List.length(&2, U32, xs) == Pk.lenn(xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(Nat, Nat, k => 1n+k, List.length(&2, U32, t), Pk.lenn(t), LENL(t))

# max(P, E), as the window's copy leaves pe
def mx(c: Bool, +P: Nat, +E: Nat) -> Nat:
  match c:
    case True{}:
      E
    case False{}:
      P

# pe <= e as Nats
def PLE(+pe: U32, +e: U32, +h: {U32.is_le(pe, e) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(e), U32.to_nat(pe)) == False{} : Bool}:
  Y9.NOTT(Nat.is_lt(U32.to_nat(e), U32.to_nat(pe)), Equal.trans(Bool, Bool.not(Nat.is_lt(U32.to_nat(e), U32.to_nat(pe))), U32.is_le(pe, e), True{}, Equal.sym(Bool, U32.is_le(pe, e), Bool.not(Nat.is_lt(U32.to_nat(e), U32.to_nat(pe))), Arr.BP.U.le(pe, e)), h))

def PGT(+pe: U32, +e: U32, +h: {U32.is_le(pe, e) == False{} : Bool}) -> {Nat.is_lt(U32.to_nat(e), U32.to_nat(pe)) == True{} : Bool}:
  NOTF(Nat.is_lt(U32.to_nat(e), U32.to_nat(pe)), Equal.trans(Bool, Bool.not(Nat.is_lt(U32.to_nat(e), U32.to_nat(pe))), U32.is_le(pe, e), False{}, Equal.sym(Bool, U32.is_le(pe, e), Bool.not(Nat.is_lt(U32.to_nat(e), U32.to_nat(pe))), Arr.BP.U.le(pe, e)), h))

def MXE(c: Bool, +pe: U32, +e: U32, +hc: {U32.is_le(pe, e) == c : Bool}) -> {Nat.add(U32.to_nat(pe), U32.to_nat(Gz.pick(c, (e - pe : U32), 0))) == mx(c, U32.to_nat(pe), U32.to_nat(e)) : Nat}:
  match c:
    case True{}:
      Equal.trans(Nat, Nat.add(U32.to_nat(pe), U32.to_nat((e - pe : U32))), Nat.add(U32.to_nat(pe), Nat.sub(U32.to_nat(e), U32.to_nat(pe))), U32.to_nat(e),
        Equal.cong(Nat, Nat, k => Nat.add(U32.to_nat(pe), k), U32.to_nat((e - pe : U32)), Nat.sub(U32.to_nat(e), U32.to_nat(pe)), Y9.KV(pe, e, hc)),
        Y9.ADS(U32.to_nat(pe), U32.to_nat(e), PLE(pe, e, hc)))
    case False{}:
      Equal.trans(Nat, Nat.add(U32.to_nat(pe), U32.to_nat(0)), Nat.add(U32.to_nat(pe), 0n), U32.to_nat(pe),
        Equal.cong(Nat, Nat, k => Nat.add(U32.to_nat(pe), k), U32.to_nat(0), 0n, Arr.BP.U.zero()),
        Y10.ADD0(U32.to_nat(pe)))

# Y >= P and Y >= E: Y >= max
def MXA(c: Bool, +pe: U32, +e: U32, +hc: {U32.is_le(pe, e) == c : Bool}, +Y: Nat, +hYP: {Nat.is_lt(Y, U32.to_nat(pe)) == False{} : Bool}, +hYE: {Nat.is_lt(Y, U32.to_nat(e)) == False{} : Bool}) -> {Nat.is_lt(Y, mx(c, U32.to_nat(pe), U32.to_nat(e))) == False{} : Bool}:
  match c:
    case True{}:
      hYE
    case False{}:
      hYP

# P < Y and E < Y: max < Y
def MXB(c: Bool, +pe: U32, +e: U32, +hc: {U32.is_le(pe, e) == c : Bool}, +Y: Nat, +hPY: {Nat.is_lt(U32.to_nat(pe), Y) == True{} : Bool}, +hEY: {Nat.is_lt(U32.to_nat(e), Y) == True{} : Bool}) -> {Nat.is_lt(mx(c, U32.to_nat(pe), U32.to_nat(e)), Y) == True{} : Bool}:
  match c:
    case True{}:
      hEY
    case False{}:
      hPY

# E <= max
def MXC(c: Bool, +pe: U32, +e: U32, +hc: {U32.is_le(pe, e) == c : Bool}) -> {Nat.is_lt(mx(c, U32.to_nat(pe), U32.to_nat(e)), U32.to_nat(e)) == False{} : Bool}:
  match c:
    case True{}:
      LTR(U32.to_nat(e))
    case False{}:
      Y12.LTA(U32.to_nat(e), U32.to_nat(pe), PGT(pe, e, hc))

# pe after the window is max(P, E)
def PX(+out: List<&2, U32>, +ok: {BL.large(out) == True{} : Bool}, +pe: U32, +base: U64.U64, +m: U32, +hPo: {Nat.is_lt(Pk.lenn(out), U32.to_nat(pe)) == False{} : Bool}, +hE: {Nat.is_lt(Pk.lenn(out), U32.to_nat(wE(base, m))) == False{} : Bool}) -> {U32.to_nat(PE2(pe, base, m)) == mx(U32.is_le(pe, wE(base, m)), U32.to_nat(pe), U32.to_nat(wE(base, m))) : Nat}:
  Equal.trans(Nat, U32.to_nat(PE2(pe, base, m)), Nat.add(U32.to_nat(pe), U32.to_nat(wK(pe, base, m))), mx(U32.is_le(pe, wE(base, m)), U32.to_nat(pe), U32.to_nat(wE(base, m))),
    Y9.PEK(out, ok, pe, wE(base, m), hPo, hE, U32.is_le(pe, wE(base, m)), {==}),
    MXE(U32.is_le(pe, wE(base, m)), pe, wE(base, m), {==}))

# The window's bytes
# ------------------

def WL(+t: Arr.D.BT, +m: U32) -> {Pk.lenn(Y3.wbs(t, m)) == U32.to_nat(m) : Nat}:
  Equal.trans(Nat, Pk.lenn(Y3.wbs(t, m)), Pk.lenn(Y0.gbl(Dr.get_bytes(U32.to_nat(m), Dr.Gb{Arr.AR.toArr(t), []}, 0))), U32.to_nat(m),
    Equal.cong(List<&2, U32>, Nat, x => Pk.lenn(x), Y3.wbs(t, m), Y0.gbl(Dr.get_bytes(U32.to_nat(m), Dr.Gb{Arr.AR.toArr(t), []}, 0)), Equal.sym(List<&2, U32>, Y0.gbl(Dr.get_bytes(U32.to_nat(m), Dr.Gb{Arr.AR.toArr(t), []}, 0)), Y3.wbs(t, m), Y10.gbw(t, m))),
    Y2.WLEN(t, U32.to_nat(m), 0))

def BO(+out: List<&2, U32>, +pe: U32, +base: U64.U64, +hPo: {Nat.is_lt(Pk.lenn(out), U32.to_nat(pe)) == False{} : Bool}, +hBP: {Nat.is_lt(U32.to_nat(pe), U64.to_nat(base)) == False{} : Bool}) -> {Nat.is_lt(Pk.lenn(out), U64.to_nat(base)) == False{} : Bool}:
  Lk.ge.trans(Pk.lenn(out), U32.to_nat(pe), U64.to_nat(base), hPo, hBP)

def BS(+out: List<&2, U32>, +ok: {BL.large(out) == True{} : Bool}, +base: U64.U64, +t: Arr.D.BT, +m: U32, +hw: {Dr.win_ok(out, Dr.Wv{base, Y3.wbs(t, m)}) == True{} : Bool}) -> {Y3.wbs(t, m) == List.take(&2, U32, List.drop(&2, U32, out, U64.to_nat(base)), U32.to_nat(m)) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, Y3.wbs(t, m), List.take(&2, U32, List.drop(&2, U32, out, U64.to_nat(base)), Pk.lenn(Y3.wbs(t, m))), List.take(&2, U32, List.drop(&2, U32, out, U64.to_nat(base)), U32.to_nat(m)),
    Y7.WOK(TT(out), Lk.OUT.e2(out, ok), out, Y12.TTo(out, ok), base, Y3.wbs(t, m), hw),
    Equal.cong(Nat, List<&2, U32>, k => List.take(&2, U32, List.drop(&2, U32, out, U64.to_nat(base)), k), Pk.lenn(Y3.wbs(t, m)), U32.to_nat(m), WL(t, m)))

def BM(+out: List<&2, U32>, +ok: {BL.large(out) == True{} : Bool}, +base: U64.U64, +pe: U32, +hPo: {Nat.is_lt(Pk.lenn(out), U32.to_nat(pe)) == False{} : Bool}, +hBP: {Nat.is_lt(U32.to_nat(pe), U64.to_nat(base)) == False{} : Bool}, +t: Arr.D.BT, +m: U32, +hw: {Dr.win_ok(out, Dr.Wv{base, Y3.wbs(t, m)}) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(out), Nat.add(U64.to_nat(base), U32.to_nat(m))) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Pk.lenn(out), Nat.add(U64.to_nat(base), U32.to_nat(m))), Nat.is_lt(Pk.lenn(out), Nat.add(U64.to_nat(base), Pk.lenn(Y3.wbs(t, m)))), False{},
    Equal.cong(Nat, Bool, k => Nat.is_lt(Pk.lenn(out), Nat.add(U64.to_nat(base), k)), U32.to_nat(m), Pk.lenn(Y3.wbs(t, m)), Equal.sym(Nat, Pk.lenn(Y3.wbs(t, m)), U32.to_nat(m), WL(t, m))),
    Y7.WOK.le(TT(out), Lk.OUT.e2(out, ok), out, Y12.TTo(out, ok), base, Y3.wbs(t, m), hw, BO(out, pe, base, hPo, hBP)))

def HE(+out: List<&2, U32>, +ok: {BL.large(out) == True{} : Bool}, +base: U64.U64, +m: U32, +hBM: {Nat.is_lt(Pk.lenn(out), Nat.add(U64.to_nat(base), U32.to_nat(m))) == False{} : Bool}) -> {Nat.is_lt(Pk.lenn(out), U32.to_nat(wE(base, m))) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Pk.lenn(out), U32.to_nat(wE(base, m))), Nat.is_lt(Pk.lenn(out), Nat.add(U64.to_nat(base), U32.to_nat(m))), False{},
    Equal.cong(Nat, Bool, k => Nat.is_lt(Pk.lenn(out), k), U32.to_nat(wE(base, m)), Nat.add(U64.to_nat(base), U32.to_nat(m)), Y9.EV(out, ok, base, m, hBM)),
    hBM)

# The step
# --------

def WG(+out: List<&2, U32>, +ok: {BL.large(out) == True{} : Bool}, +d: Nat, +base: U64.U64, +pe: U32, +t: Arr.D.BT, +m: U32, +hw: {Dr.win_ok(out, Dr.Wv{base, Y3.wbs(t, m)}) == True{} : Bool}, -eof: Bool, -s: Rr.Gs, -inp: Array<U32>, +iv: Iv<out, d, base, pe>)
    -> {Gz.dv_win(U64.le(U64.add_u32(base, m), U64.from_u32(1073741824)), Arr.AR.toArr(t), m, eof, s, inp, Y10.A(out, d, U32.to_nat(pe)), d, base, pe) == Gz.dv_next(eof, Gz.Cp{Arr.AR.toArr(t), Y10.A(out, DD(d, base, m), U32.to_nat(PE2(pe, base, m)))}, s, inp, DD(d, base, m), base, m, wE(base, m), PE2(pe, base, m)) : Gz.Dvs}:
  match iv:
    case Iv{+hPo, +hBP, +hdT, +hPd, +hd, +h2}:
      +P = U32.to_nat(pe)
      +hBM = BM(out, ok, base, pe, hPo, hBP, t, m, hw)
      +hE = HE(out, ok, base, m, hBM)
      +ee = wE(base, m)
      +d2 = wD(base, m)
      +c = Nat.is_lt(d, d2)
      +D = DD(d, base, m)
      +hd22 = Y9.D2B(out, ok, ee, hE)
      +hd2 = LT2(d2, hd22)
      +hD = Y12.DMd(c, d, d2, hd, hd2)
      +h2D = Y12.DM2(c, d, d2, h2, hd22)
      +c2 = U32.is_le(pe, ee)
      +K = wK(pe, base, m)
      -A0 = Y10.A(out, d, P)
      +hck = Y9.CK30(out, ok, base, m, hBM)
      +hgrow = Y10.GROW(c, out, d, hd, h2, d2, hD, h2D, pe, hPo, hPd, Y12.DMP(c, d, d2, {==}, P, hPd))
      +hcp = Y10.CPW(c2, out, D, hD, h2D, t, m, base, pe, U64.low(base), ee, Y9.BV(out, ok, base, m, hBM), Y9.EV(out, ok, base, m, hBM), BS(out, ok, base, t, m, hw), hBM, hBP, hPo, {==}, Y12.DME(c, d, d2, {==}, U32.to_nat(ee), Y9.DBD(out, ok, ee, hE)))
      +hpk = Y9.PEK(out, ok, pe, ee, hPo, hE, c2, {==})
      Equal.trans(Gz.Dvs, Gz.dv_win(U64.le(U64.add_u32(base, m), U64.from_u32(1073741824)), Arr.AR.toArr(t), m, eof, s, inp, A0, d, base, pe), Gz.dv_win(True{}, Arr.AR.toArr(t), m, eof, s, inp, A0, d, base, pe), Gz.dv_next(eof, Gz.Cp{Arr.AR.toArr(t), Y10.A(out, D, U32.to_nat(PE2(pe, base, m)))}, s, inp, D, base, m, ee, PE2(pe, base, m)),
        Equal.cong(Bool, Gz.Dvs, x => Gz.dv_win(x, Arr.AR.toArr(t), m, eof, s, inp, A0, d, base, pe), U64.le(U64.add_u32(base, m), U64.from_u32(1073741824)), True{}, hck),
        Equal.trans(Gz.Dvs, Gz.dv_put(Gz.dv_grow(c, A0, d, d2, pe), Arr.AR.toArr(t), m, eof, s, inp, base, U64.low(base), ee, pe), Gz.dv_put(Gz.Og{Y10.A(out, D, P), D}, Arr.AR.toArr(t), m, eof, s, inp, base, U64.low(base), ee, pe), Gz.dv_next(eof, Gz.Cp{Arr.AR.toArr(t), Y10.A(out, D, U32.to_nat(PE2(pe, base, m)))}, s, inp, D, base, m, ee, PE2(pe, base, m)),
          Equal.cong(Gz.Og, Gz.Dvs, g => Gz.dv_put(g, Arr.AR.toArr(t), m, eof, s, inp, base, U64.low(base), ee, pe), Gz.dv_grow(c, A0, d, d2, pe), Gz.Og{Y10.A(out, D, P), D}, hgrow),
          Equal.trans(Gz.Dvs, Gz.dv_next(eof, Gz.copy(Gz.Cp{Arr.AR.toArr(t), Y10.A(out, D, P)}, (pe - U64.low(base) : U32), pe, K), s, inp, D, base, m, ee, PE2(pe, base, m)), Gz.dv_next(eof, Gz.Cp{Arr.AR.toArr(t), Y10.A(out, D, Nat.add(P, U32.to_nat(K)))}, s, inp, D, base, m, ee, PE2(pe, base, m)), Gz.dv_next(eof, Gz.Cp{Arr.AR.toArr(t), Y10.A(out, D, U32.to_nat(PE2(pe, base, m)))}, s, inp, D, base, m, ee, PE2(pe, base, m)),
            Equal.cong(Gz.Cp, Gz.Dvs, x => Gz.dv_next(eof, x, s, inp, D, base, m, ee, PE2(pe, base, m)), Gz.copy(Gz.Cp{Arr.AR.toArr(t), Y10.A(out, D, P)}, (pe - U64.low(base) : U32), pe, K), Gz.Cp{Arr.AR.toArr(t), Y10.A(out, D, Nat.add(P, U32.to_nat(K)))}, hcp),
            Equal.cong(Nat, Gz.Dvs, k => Gz.dv_next(eof, Gz.Cp{Arr.AR.toArr(t), Y10.A(out, D, k)}, s, inp, D, base, m, ee, PE2(pe, base, m)), Nat.add(P, U32.to_nat(K)), U32.to_nat(PE2(pe, base, m)), Equal.sym(Nat, U32.to_nat(PE2(pe, base, m)), Nat.add(P, U32.to_nat(K)), hpk)))))

# the invariant after the window
def WN(+out: List<&2, U32>, +ok: {BL.large(out) == True{} : Bool}, +d: Nat, +base: U64.U64, +pe: U32, +t: Arr.D.BT, +m: U32, +hw: {Dr.win_ok(out, Dr.Wv{base, Y3.wbs(t, m)}) == True{} : Bool}, +iv: Iv<out, d, base, pe>) -> Iv<out, DD(d, base, m), U64.add_u32(base, DR(m)), PE2(pe, base, m)>:
  match iv:
    case Iv{+hPo, +hBP, +hdT, +hPd, +hd, +h2}:
      +P = U32.to_nat(pe)
      +B = U64.to_nat(base)
      +M = U32.to_nat(m)
      +hBM = BM(out, ok, base, pe, hPo, hBP, t, m, hw)
      +hE = HE(out, ok, base, m, hBM)
      +ee = wE(base, m)
      +E = U32.to_nat(ee)
      +d2 = wD(base, m)
      +c = Nat.is_lt(d, d2)
      +hd22 = Y9.D2B(out, ok, ee, hE)
      +hd2 = LT2(d2, hd22)
      +c2 = U32.is_le(pe, ee)
      +X = mx(c2, P, E)
      +hX = PX(out, ok, pe, base, m, hPo, hE)
      +DRn = U32.to_nat(DR(m))
      +hMD = ADDM(B, M, DRn, Y9.DRLE(m, 4294967295))
      +hED = Equal.trans(Bool, Nat.is_lt(E, Nat.add(B, DRn)), Nat.is_lt(Nat.add(B, M), Nat.add(B, DRn)), False{},
        Equal.cong(Nat, Bool, k => Nat.is_lt(k, Nat.add(B, DRn)), E, Nat.add(B, M), Y9.EV(out, ok, base, m, hBM)), hMD)
      +hB2 = Y9.BASE2(out, ok, base, DR(m), Lk.ge.trans(Pk.lenn(out), Nat.add(B, M), Nat.add(B, DRn), hBM, hMD))
      +hPo2 = Equal.trans(Bool, Nat.is_lt(Pk.lenn(out), U32.to_nat(PE2(pe, base, m))), Nat.is_lt(Pk.lenn(out), X), False{},
        Equal.cong(Nat, Bool, k => Nat.is_lt(Pk.lenn(out), k), U32.to_nat(PE2(pe, base, m)), X, hX),
        MXA(c2, pe, ee, {==}, Pk.lenn(out), hPo, hE))
      +hBP2 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(PE2(pe, base, m)), U64.to_nat(U64.add_u32(base, DR(m)))), Nat.is_lt(X, Nat.add(B, DRn)), False{},
        Equal.trans(Bool, Nat.is_lt(U32.to_nat(PE2(pe, base, m)), U64.to_nat(U64.add_u32(base, DR(m)))), Nat.is_lt(X, U64.to_nat(U64.add_u32(base, DR(m)))), Nat.is_lt(X, Nat.add(B, DRn)),
          Equal.cong(Nat, Bool, k => Nat.is_lt(k, U64.to_nat(U64.add_u32(base, DR(m)))), U32.to_nat(PE2(pe, base, m)), X, hX),
          Equal.cong(Nat, Bool, k => Nat.is_lt(X, k), U64.to_nat(U64.add_u32(base, DR(m))), Nat.add(B, DRn), hB2)),
        Lk.ge.trans(X, E, Nat.add(B, DRn), MXC(c2, pe, ee, {==}), hED))
      +hdT2 = Y12.DMT(c, d, d2, TT(out), hdT, Y9.DTT(out, ok, ee, hE))
      +hPd2 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(PE2(pe, base, m)), Lk.Bd(DD(d, base, m))), Nat.is_lt(X, Lk.Bd(DD(d, base, m))), True{},
        Equal.cong(Nat, Bool, k => Nat.is_lt(k, Lk.Bd(DD(d, base, m))), U32.to_nat(PE2(pe, base, m)), X, hX),
        MXB(c2, pe, ee, {==}, Lk.Bd(DD(d, base, m)), Y12.DMP(c, d, d2, {==}, P, hPd), Y12.DME(c, d, d2, {==}, E, Y9.DBD(out, ok, ee, hE))))
      Iv{hPo2, hBP2, hdT2, hPd2, Y12.DMd(c, d, d2, hd, hd2), Y12.DM2(c, d, d2, h2, hd22)}

# the kept depth, when the window asks TT, is TT
def DMTT(c: Bool, +d: Nat, +T: Nat, +hc: {Nat.is_lt(d, T) == c : Bool}, +hdT: {Nat.is_lt(T, d) == False{} : Bool}) -> {Y10.dm(c, d, T) == T : Nat}:
  match c:
    case True{}:
      {==}
    case False{}:
      Y12.ANTI(d, T, hc, hdT)

# the last window, ending out: the result is out packed at TT
def WEND(+out: List<&2, U32>, +ok: {BL.large(out) == True{} : Bool}, +d: Nat, +base: U64.U64, +pe: U32, +t: Arr.D.BT, +m: U32, +hw: {Dr.win_ok(out, Dr.Wv{base, Y3.wbs(t, m)}) == True{} : Bool}, +hl: {Nat.is_eq(Nat.add(U64.to_nat(base), U32.to_nat(BL.len(Y3.wbs(t, m)))), List.length(&2, U32, out)) == True{} : Bool}, +iv: Iv<out, d, base, pe>)
    -> {Gz.GzOk{Y10.A(out, DD(d, base, m), U32.to_nat(PE2(pe, base, m))), wE(base, m)} == GOAL(out) : Gz.Gv}:
  match iv:
    case Iv{+hPo, +hBP, +hdT, +hPd, +hd, +h2}:
      +P = U32.to_nat(pe)
      +B = U64.to_nat(base)
      +M = U32.to_nat(m)
      +L = Pk.lenn(out)
      +bs = Y3.wbs(t, m)
      +hBM = BM(out, ok, base, pe, hPo, hBP, t, m, hw)
      +hE = HE(out, ok, base, m, hBM)
      +ee = wE(base, m)
      +E = U32.to_nat(ee)
      +hML = Lk.ge.trans(L, Nat.add(B, M), M, hBM, ADDLE(B, M))
      +hbB = Equal.trans(Bool, Nat.is_lt(Pk.lenn(bs), Lk.Bd(TT(out))), Nat.is_lt(M, Lk.Bd(TT(out))), True{},
        Equal.cong(Nat, Bool, k => Nat.is_lt(k, Lk.Bd(TT(out))), Pk.lenn(bs), M, WL(t, m)),
        Arr.BP.le.lt.trans(M, L, Lk.Bd(TT(out)), hML, Y12.TTo(out, ok)))
      +hbl = Equal.trans(Nat, U32.to_nat(BL.len(bs)), Pk.lenn(bs), M, Lk.len.vd(bs, TT(out), Lk.OUT.e2(out, ok), hbB), WL(t, m))
      +hl2 = Pk.eq.true(Nat.add(B, U32.to_nat(BL.len(bs))), List.length(&2, U32, out), hl)
      +hEL = Equal.trans(Nat, E, Nat.add(B, M), L,
        Y9.EV(out, ok, base, m, hBM),
        Equal.trans(Nat, Nat.add(B, M), Nat.add(B, U32.to_nat(BL.len(bs))), L,
          Equal.cong(Nat, Nat, k => Nat.add(B, k), M, U32.to_nat(BL.len(bs)), Equal.sym(Nat, U32.to_nat(BL.len(bs)), M, hbl)),
          Equal.trans(Nat, Nat.add(B, U32.to_nat(BL.len(bs))), List.length(&2, U32, out), L, hl2, LENL(out))))
      +hee = Y9.TTE(out, ok, ee, hEL)
      +c2 = U32.is_le(pe, ee)
      +X = mx(c2, P, E)
      +hX = PX(out, ok, pe, base, m, hPo, hE)
      +hXL0 = Equal.trans(Bool, Nat.is_lt(X, L), Nat.is_lt(X, E), False{},
        Equal.cong(Nat, Bool, k => Nat.is_lt(X, k), L, E, Equal.sym(Nat, E, L, hEL)),
        MXC(c2, pe, ee, {==}))
      +hXL = Equal.trans(Nat, U32.to_nat(PE2(pe, base, m)), X, L, hX,
        Y12.ANTI(X, L, hXL0, MXA(c2, pe, ee, {==}, L, hPo, hE)))
      +hDT = Equal.trans(Nat, DD(d, base, m), Y10.dm(Nat.is_lt(d, TT(out)), d, TT(out)), TT(out),
        Equal.cong(U32, Nat, x => Y10.dm(Nat.is_lt(d, Words.depth_for(((x >> 2n) + 3 : U32))), d, Words.depth_for(((x >> 2n) + 3 : U32))), ee, BL.len(out), hee),
        DMTT(Nat.is_lt(d, TT(out)), d, TT(out), {==}, hdT))
      Equal.trans(Gz.Gv, Gz.GzOk{Y10.A(out, DD(d, base, m), U32.to_nat(PE2(pe, base, m))), ee}, Gz.GzOk{Y10.A(out, TT(out), U32.to_nat(PE2(pe, base, m))), ee}, GOAL(out),
        Equal.cong(Nat, Gz.Gv, k => Gz.GzOk{Y10.A(out, k, U32.to_nat(PE2(pe, base, m))), ee}, DD(d, base, m), TT(out), hDT),
        Equal.trans(Gz.Gv, Gz.GzOk{Y10.A(out, TT(out), U32.to_nat(PE2(pe, base, m))), ee}, Gz.GzOk{Y10.A(out, TT(out), L), ee}, GOAL(out),
          Equal.cong(Nat, Gz.Gv, k => Gz.GzOk{Y10.A(out, TT(out), k), ee}, U32.to_nat(PE2(pe, base, m)), L, hXL),
          Equal.cong(U32, Gz.Gv, x => Gz.GzOk{Y10.A(out, TT(out), L), x}, ee, BL.len(out), hee)))
