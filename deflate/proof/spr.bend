# What SPEC.bend asks beyond the decoder (stream.bend's bx), for the
# encoder's dynamic header: its run-length tokens do not open with repeat
# code 16. Each run opens with 18, 17 or 0 (zeros) or with its length,
# which is below 16 (header.bend's ef, the tokens in stream order).
import Base
import ./spec.bend as S
import ./stream.bend as St
import ./header.bend as H
import ./tables.bend as Tb
import ./encblock.bend as E
import ./encdisp.bend as ED
import ./encdisp2.bend as E2
import ../deflate.bend as D
import ../../proof-kit/array.bend as Arr

# the first token is not 16
def nf(+ts: List<&2, D.Tok>) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{+h, +t}:
      match h:
        case D.Tok{+s, +e, +eb, +ds, +dx, +db}:
          Bool.not(U32.is_eq(s, 16))

def nf.rts(+ts: List<&2, D.Tok>) -> {St.r16(E.rts(ts)) == nf(ts) : Bool}:
  match ts:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      match h:
        case D.Tok{+s, +e, +eb, +ds, +dx, +db}:
          {==}

def nf.zf(n: Nat, +r: U32, b11: Bool, b3: Bool, b1: Bool, +Y: List<&2, D.Tok>, +hY: {nf(Y) == True{} : Bool}) -> {nf(H.zf(n, r, b11, b3, b1, Y)) == True{} : Bool}:
  match n, b11, b3, b1:
    case 0n, k1, k2, k3:
      hY
    case 1n+(+q), True{}, k2, k3:
      {==}
    case 1n+(+q), False{}, True{}, k3:
      {==}
    case 1n+(+q), False{}, False{}, True{}:
      {==}
    case 1n+(+q), False{}, False{}, False{}:
      hY

# a length below 16 is not 16
def ne16.a(+l: U32, c: Bool, +ec: {U32.is_eq(l, 16) == c : Bool}, +h: {U32.is_lt(l, 16) == True{} : Bool}) -> {Bool.not(U32.is_eq(l, 16)) == True{} : Bool}:
  match c:
    case False{}:
      Equal.cong(Bool, Bool, z => Bool.not(z), U32.is_eq(l, 16), False{}, ec)
    case True{}:
      +el = Tb.ueq(l, 16, ec)
      Arr.C1.Bool.clash.ft({Bool.not(U32.is_eq(l, 16)) == True{} : Bool}, Equal.trans(Bool, U32.is_lt(16, 16), U32.is_lt(l, 16), True{}, Equal.cong(U32, Bool, z => U32.is_lt(z, 16), 16, l, Equal.sym(U32, l, 16, el)), h))

def ne16(+l: U32, +h: {U32.is_lt(l, 16) == True{} : Bool}) -> {Bool.not(U32.is_eq(l, 16)) == True{} : Bool}:
  ne16.a(l, U32.is_eq(l, 16), {==}, h)

def nf.runf(+l: U32, +r: U32, z: Bool, +Y: List<&2, D.Tok>, +hl: {U32.is_lt(l, 16) == True{} : Bool}, +hY: {nf(Y) == True{} : Bool}) -> {nf(H.runf(l, r, z, Y)) == True{} : Bool}:
  match z:
    case True{}:
      nf.zf(U32.to_nat((r + 1 : U32)), r, U32.is_ge(r, 11), U32.is_ge(r, 3), U32.is_ge(r, 1), Y, hY)
    case False{}:
      ne16(l, hl)

def nf.ef(n: Nat, +d: Nat, +t: Arr.D.BT, more: Bool, +i: U32, +total: U32, +ha: {H.allt(t) == True{} : Bool}) -> {nf(H.ef(n, d, t, i, more, total)) == True{} : Bool}:
  match n, more:
    case 0n, m:
      {==}
    case 1n+(+p), False{}:
      {==}
    case 1n+(+p), True{}:
      +l = Arr.AR.A.at(d, t, U32.to_nat(i))
      +rr = H.runr(d, t, i, total)
      nf.runf(l, rr, U32.is_eq(l, 0), H.ef(p, d, t, (i + rr : U32), U32.is_lt((i + rr : U32), total), total), H.at.allt(d, t, U32.to_nat(i), ha), nf.ef(p, d, t, U32.is_lt((i + rr : U32), total), (i + rr : U32), total, ha))

# the encoder's run-length tokens (header.bend's WENC, for nf)
def NENC(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, fc: Array<U32>, +total: U32, +hts: {Nat.is_lt(U32.to_nat(total), Arr.AR.P2(d)) == True{} : Bool}, +hpos: {U32.is_lt(0, total) == True{} : Bool}, +ha: {H.allt(t) == True{} : Bool}) -> {nf(D.trev(H.retoks(D.re_loop(U32.to_nat(total), D.Re{Arr.AR.toArr(t), [], fc, 0, True{}}, total)), [])) == True{} : Bool}:
  +N = U32.to_nat(total)
  +htot = Arr.V.Lt.succ(N, Arr.AR.P2(d), hts)
  +rel = H.REL(N, d, hd, t, h, True{}, D.Rt{[], fc}, 0, total, htot, hpos)
  %hpos : {nf(D.trev(H.retoks(D.re_loop(N, D.Re{Arr.AR.toArr(t), [], fc, 0, _}, total)), [])) == True{} : Bool}
  Equal.trans(Bool, nf(D.trev(H.retoks(D.re_loop(N, D.re_of(Arr.AR.toArr(t), D.Rt{[], fc}, 0, total), total)), [])), nf(H.ef(N, d, t, 0, U32.is_lt(0, total), total)), True{},
    Equal.cong(List<&2, D.Tok>, Bool, z => nf(z), D.trev(H.retoks(D.re_loop(N, D.re_of(Arr.AR.toArr(t), D.Rt{[], fc}, 0, total), total)), []), H.ef(N, d, t, 0, U32.is_lt(0, total), total), rel),
    nf.ef(N, d, t, U32.is_lt(0, total), 0, total, ha))

# Exported: OKD's hr16 (encdisp2's CTK.wf, for nf)
def R16(+FL: Arr.D.BT, +FD: Arr.D.BT, +P: Nat, +hP: {S.p2(15n) == P : Nat}) -> {St.r16(E.rts(D.trev(E2.CTK(FL, FD), []))) == True{} : Bool}:
  +R = H.retoks(D.re_loop(U32.to_nat(ED.TOT(FL, FD)), D.Re{Arr.AR.toArr(E2.ALLt(FL, FD)), [], Array.new(U32, 5n, 0), 0, True{}}, ED.TOT(FL, FD)))
  Equal.trans(Bool, St.r16(E.rts(D.trev(E2.CTK(FL, FD), []))), nf(D.trev(E2.CTK(FL, FD), [])), True{}, nf.rts(D.trev(E2.CTK(FL, FD), [])),
    Equal.trans(Bool, nf(D.trev(E2.CTK(FL, FD), [])), nf(D.trev(R, [])), True{}, Equal.cong(List<&2, D.Tok>, Bool, z => nf(D.trev(z, [])), E2.CTK(FL, FD), R, Equal.sym(List<&2, D.Tok>, R, E2.CTK(FL, FD), E2.ctk.u(FL, FD))),
      NENC(9n, {==}, E2.ALLt(FL, FD), E2.ALLt.perf(FL, FD), Array.new(U32, 5n, 0), ED.TOT(FL, FD), E2.tot.p9(FL, FD), ED.TOT.pos(FL, FD), E2.ALLt.allt(FL, FD, P, hP))))
