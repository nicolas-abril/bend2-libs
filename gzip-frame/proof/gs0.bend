# One live step of the reader keeps the invariant and takes the measure
# down (law source_complete; gralha-deflate's PROOF-PLAN.md, "Streaming"):
# from gs4's RA at status RGo, reader.bend's step gives SR, by the place:
# AMem gs7's STM, ATrl gs5's STT, AHdr / AFirst gs9's SH, AScan gs6's SCN.
# Exported: STEP.
import Base
import ../../deflate/SPEC.bend as Sp
import ../../deflate/deflate.bend as D
import ../../deflate/window.bend as Wn
import ../SPEC.bend as G
import ../reader.bend as Rr
import ./gch2.bend as H2
import ./gsj.bend as Gj
import ./gsa.bend as Ga
import ./gsb.bend as Gb
import ./gsd.bend as Gd
import ./gse.bend as Ge
import ./gsr.bend as Gr
import ./gsx.bend as Gx
import ./gsz.bend as Gz
import ./gs4.bend as R4
import ../../crc32/crc32.bend as Crc32
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/stream.bend as St
import ../../deflate/proof/decoder.bend as Dc
import ../../deflate/proof/hblock.bend as Hb
import ../../deflate/proof/cs2.bend as C2
import ../../deflate/proof/wend.bend as We
import ../../deflate/proof/wrun.bend as Wr
import ../../deflate/proof/wput.bend as Wp
import ../../deflate/proof/wstep.bend as Ws
import ../../deflate/proof/whuf.bend as Wh
import ../../deflate/proof/lzr.bend as Lz
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt
import ./gs5.bend as G5
import ./gs6.bend as G6
import ./gs7.bend as G7
import ./gs8.bend as G8
import ./gs9.bend as G9

# Exported
def STEP(+KM: R4.Km, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +eof: Bool, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +hEd: {Nat.is_lt(Wr.ew(8n, eof, N), Lk.Bd(d)) == True{} : Bool}, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +hQ: {S.p2(15n) == Q : Nat}, +dF1: Nat, +FL: Arr.D.BT, +lf: List<&2, Nat>, +ef: {St.fixlit() == lf : List<&2, Nat>}, +dF2: Nat, +FD: Arr.D.BT, +ld: List<&2, Nat>, +ed: {St.fixdst() == ld : List<&2, Nat>}, +hh: {D.fixed_rich() == D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})} : D.Hs}, +hF1: {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}, +hF2: {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool}, +hN64: {Nat.is_lt(Nat.add(N, 64n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +hNU: {Nat.is_lt(Nat.add(N, 1536n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +hK: {Nat.is_lt(Nat.add(N, 131072n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, -zz: Wn.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, +m: Nat, at: Rr.At, h: R4.RA(KM, at, zz, crc, cnt, from, eof, Rr.RGo{}, d, z, I, N, n, e, lim, Q, G, out, m))
    -> R4.SR(KM, Rr.step(at, zz, crc, cnt, total, from, lim, eof), d, z, I, N, n, eof, e, lim, Q, G, out, m):
  match at:
    case Rr.AMem{+seen}:
      G7.STM(seen, KM, d, hd, h2, z, I, N, n, hn, hzI, hW, eof, hE, e, lim, Q, G, out, hEd, he, h2e, hlim, hQ, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, hN64, zz, crc, cnt, total, from, m, h)
    case Rr.ATrl{}:
      G5.STT(KM, d, hd, h2, z, I, N, n, hn, hzI, hW, eof, hE, e, lim, Q, G, out, zz, crc, cnt, total, from, m, h)
    case Rr.AHdr{}:
      G9.SH(KM, d, hd, h2, z, I, N, n, hn, hzI, hW, eof, hE, e, lim, Q, G, out, hNU, hK, hQ, zz, from, False{}, m, total, h)
    case Rr.AFirst{}:
      G9.SH(KM, d, hd, h2, z, I, N, n, hn, hzI, hW, eof, hE, e, lim, Q, G, out, hNU, hK, hQ, zz, from, True{}, m, total, h)
    case Rr.AScan{+flg, +hp}:
      G6.SCN(KM, d, hd, h2, z, I, N, n, hn, hzI, hW, eof, hE, e, lim, Q, G, out, hNU, zz, crc, cnt, total, from, flg, hp, m, h)

# go's result: the invariant, at a status other than RGo
def ngo(st: Rr.Rs) -> Bool:
  match st:
    case Rr.RGo{}:
      False{}
    case _:
      True{}

# Exported
def GR(+KM: R4.Km, r: Rr.Rd, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>) -> Data:
  match r:
    case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eof2, st}:
      Sigma<&2, &2, Nat, m2 =>
      Sigma<&2, &2, R4.RI(KM, Rr.Rd{zz, crc, cnt, total, from, at, eof2, st}, d, z, I, N, n, eof, e, lim, Q, G, out, m2), _ =>
      {ngo(st) == True{} : Bool}>>

def GRT(+KM: R4.Km, -a: Rr.Rd, -b: Rr.Rd, +eab: {a == b : Rr.Rd}, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, h: GR(KM, a, d, z, I, N, n, eof, e, lim, Q, G, out)) -> GR(KM, b, d, z, I, N, n, eof, e, lim, Q, G, out):
  %eab : GR(KM, _, d, z, I, N, n, eof, e, lim, Q, G, out)
  h

# go stops at once at a status other than RGo
def GO.x(p: Nat, -zz: Wn.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, +eof2: Bool, st: Rr.Rs, +lim: U32, +h: {ngo(st) == True{} : Bool}) -> {Rr.go(p, Rr.Rd{zz, crc, cnt, total, from, at, eof2, st}, lim) == Rr.Rd{zz, crc, cnt, total, from, at, eof2, st} : Rr.Rd}:
  match p:
    case 0n:
      {==}
    case 1n+q:
      match st:
        case Rr.RGo{}:
          Arr.C1.Bool.clash.ft({Rr.go(1n+q, Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RGo{}}, lim) == Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RGo{}} : Rr.Rd}, h)
        case Rr.RFull{}:
          {==}
        case Rr.RIn{}:
          {==}
        case Rr.RDone{}:
          {==}
        case Rr.RBadCrc{}:
          {==}
        case Rr.RBadSize{}:
          {==}
        case Rr.RBadData{}:
          {==}

# after a step: by the new status, on with go or stop
def GO.s(+KM: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, p: Nat, +m: Nat, +hk: {Nat.is_lt(m, 1n+p) == True{} : Bool}, zz: Wn.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, at: Rr.At, +eof2: Bool, st: Rr.Rs, +m2: Nat, ri: R4.RI(KM, Rr.Rd{zz, crc, cnt, total, from, at, eof2, st}, d, z, I, N, n, eof, e, lim, Q, G, out, m2), +hm: {R4.mok(st, m2, m) == True{} : Bool}, ih: @r2:Rr.Rd -> @m3:Nat -> R4.RI(KM, r2, d, z, I, N, n, eof, e, lim, Q, G, out, m3) -> {Nat.is_lt(m3, p) == True{} : Bool} -> GR(KM, Rr.go(p, r2, lim), d, z, I, N, n, eof, e, lim, Q, G, out))
    -> GR(KM, Rr.go(p, Rr.Rd{zz, crc, cnt, total, from, at, eof2, st}, lim), d, z, I, N, n, eof, e, lim, Q, G, out):
  match st:
    case Rr.RGo{}:
      ih(Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RGo{}}, m2, ri, Nt.lt.le2(m2, m, p, hm, hk))
    case Rr.RFull{}:
      GRT(KM, Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RFull{}}, Rr.go(p, Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RFull{}}, lim), Equal.sym(Rr.Rd, Rr.go(p, Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RFull{}}, lim), Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RFull{}}, GO.x(p, zz, crc, cnt, total, from, at, eof2, Rr.RFull{}, lim, {==})), d, z, I, N, n, eof, e, lim, Q, G, out, (m2, (ri, {==})))
    case Rr.RIn{}:
      GRT(KM, Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RIn{}}, Rr.go(p, Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RIn{}}, lim), Equal.sym(Rr.Rd, Rr.go(p, Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RIn{}}, lim), Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RIn{}}, GO.x(p, zz, crc, cnt, total, from, at, eof2, Rr.RIn{}, lim, {==})), d, z, I, N, n, eof, e, lim, Q, G, out, (m2, (ri, {==})))
    case Rr.RDone{}:
      GRT(KM, Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RDone{}}, Rr.go(p, Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RDone{}}, lim), Equal.sym(Rr.Rd, Rr.go(p, Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RDone{}}, lim), Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RDone{}}, GO.x(p, zz, crc, cnt, total, from, at, eof2, Rr.RDone{}, lim, {==})), d, z, I, N, n, eof, e, lim, Q, G, out, (m2, (ri, {==})))
    case Rr.RBadCrc{}:
      GRT(KM, Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RBadCrc{}}, Rr.go(p, Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RBadCrc{}}, lim), Equal.sym(Rr.Rd, Rr.go(p, Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RBadCrc{}}, lim), Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RBadCrc{}}, GO.x(p, zz, crc, cnt, total, from, at, eof2, Rr.RBadCrc{}, lim, {==})), d, z, I, N, n, eof, e, lim, Q, G, out, (m2, (ri, {==})))
    case Rr.RBadSize{}:
      GRT(KM, Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RBadSize{}}, Rr.go(p, Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RBadSize{}}, lim), Equal.sym(Rr.Rd, Rr.go(p, Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RBadSize{}}, lim), Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RBadSize{}}, GO.x(p, zz, crc, cnt, total, from, at, eof2, Rr.RBadSize{}, lim, {==})), d, z, I, N, n, eof, e, lim, Q, G, out, (m2, (ri, {==})))
    case Rr.RBadData{}:
      GRT(KM, Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RBadData{}}, Rr.go(p, Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RBadData{}}, lim), Equal.sym(Rr.Rd, Rr.go(p, Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RBadData{}}, lim), Rr.Rd{zz, crc, cnt, total, from, at, eof2, Rr.RBadData{}}, GO.x(p, zz, crc, cnt, total, from, at, eof2, Rr.RBadData{}, lim, {==})), d, z, I, N, n, eof, e, lim, Q, G, out, (m2, (ri, {==})))

# the step's result taken apart
def GO.r(+KM: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, p: Nat, +m: Nat, +hk: {Nat.is_lt(m, 1n+p) == True{} : Bool}, r: Rr.Rd, s: R4.SR(KM, r, d, z, I, N, n, eof, e, lim, Q, G, out, m), ih: @r2:Rr.Rd -> @m3:Nat -> R4.RI(KM, r2, d, z, I, N, n, eof, e, lim, Q, G, out, m3) -> {Nat.is_lt(m3, p) == True{} : Bool} -> GR(KM, Rr.go(p, r2, lim), d, z, I, N, n, eof, e, lim, Q, G, out))
    -> GR(KM, Rr.go(p, r, lim), d, z, I, N, n, eof, e, lim, Q, G, out):
  match r:
    case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eof2, st}:
      match s:
        case (+m2, s1):
          match s1:
            case (ri, +hm):
              GO.s(KM, d, z, I, N, n, eof, e, lim, Q, G, out, p, m, hk, zz, crc, cnt, total, from, at, eof2, st, m2, ri, hm, ih)

# one step from RGo (eof2 is the invariant's eof)
def GO.g(+KM: R4.Km, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +eof: Bool, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +hEd: {Nat.is_lt(Wr.ew(8n, eof, N), Lk.Bd(d)) == True{} : Bool}, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +hQ: {S.p2(15n) == Q : Nat}, +dF1: Nat, +FL: Arr.D.BT, +lf: List<&2, Nat>, +ef: {St.fixlit() == lf : List<&2, Nat>}, +dF2: Nat, +FD: Arr.D.BT, +ld: List<&2, Nat>, +ed: {St.fixdst() == ld : List<&2, Nat>}, +hh: {D.fixed_rich() == D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})} : D.Hs}, +hF1: {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}, +hF2: {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool}, +hN64: {Nat.is_lt(Nat.add(N, 64n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +hNU: {Nat.is_lt(Nat.add(N, 1536n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +hK: {Nat.is_lt(Nat.add(N, 131072n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, p: Nat, +m: Nat, +hk: {Nat.is_lt(m, 1n+p) == True{} : Bool}, zz: Wn.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, at: Rr.At, +eof2: Bool, +hev: {eof2 == eof : Bool}, ha: R4.RA(KM, at, zz, crc, cnt, from, eof, Rr.RGo{}, d, z, I, N, n, e, lim, Q, G, out, m), ih: @r2:Rr.Rd -> @m3:Nat -> R4.RI(KM, r2, d, z, I, N, n, eof, e, lim, Q, G, out, m3) -> {Nat.is_lt(m3, p) == True{} : Bool} -> GR(KM, Rr.go(p, r2, lim), d, z, I, N, n, eof, e, lim, Q, G, out))
    -> GR(KM, Rr.go(p, Rr.step(at, zz, crc, cnt, total, from, lim, eof2), lim), d, z, I, N, n, eof, e, lim, Q, G, out):
  match at:
    case Rr.AMem{+seen}:
      %Equal.sym(Bool, eof2, eof, hev) : GR(KM, Rr.go(p, Rr.step(Rr.AMem{seen}, zz, crc, cnt, total, from, lim, _), lim), d, z, I, N, n, eof, e, lim, Q, G, out)
      GO.r(KM, d, z, I, N, n, eof, e, lim, Q, G, out, p, m, hk, Rr.step(Rr.AMem{seen}, zz, crc, cnt, total, from, lim, eof), STEP(KM, d, hd, h2, z, I, N, n, hn, hzI, hW, eof, hE, e, lim, Q, G, out, hEd, he, h2e, hlim, hQ, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, hN64, hNU, hK, zz, crc, cnt, total, from, m, Rr.AMem{seen}, ha), ih)
    case Rr.ATrl{}:
      %Equal.sym(Bool, eof2, eof, hev) : GR(KM, Rr.go(p, Rr.step(Rr.ATrl{}, zz, crc, cnt, total, from, lim, _), lim), d, z, I, N, n, eof, e, lim, Q, G, out)
      GO.r(KM, d, z, I, N, n, eof, e, lim, Q, G, out, p, m, hk, Rr.step(Rr.ATrl{}, zz, crc, cnt, total, from, lim, eof), STEP(KM, d, hd, h2, z, I, N, n, hn, hzI, hW, eof, hE, e, lim, Q, G, out, hEd, he, h2e, hlim, hQ, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, hN64, hNU, hK, zz, crc, cnt, total, from, m, Rr.ATrl{}, ha), ih)
    case Rr.AHdr{}:
      %Equal.sym(Bool, eof2, eof, hev) : GR(KM, Rr.go(p, Rr.step(Rr.AHdr{}, zz, crc, cnt, total, from, lim, _), lim), d, z, I, N, n, eof, e, lim, Q, G, out)
      GO.r(KM, d, z, I, N, n, eof, e, lim, Q, G, out, p, m, hk, Rr.step(Rr.AHdr{}, zz, crc, cnt, total, from, lim, eof), STEP(KM, d, hd, h2, z, I, N, n, hn, hzI, hW, eof, hE, e, lim, Q, G, out, hEd, he, h2e, hlim, hQ, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, hN64, hNU, hK, zz, crc, cnt, total, from, m, Rr.AHdr{}, ha), ih)
    case Rr.AFirst{}:
      %Equal.sym(Bool, eof2, eof, hev) : GR(KM, Rr.go(p, Rr.step(Rr.AFirst{}, zz, crc, cnt, total, from, lim, _), lim), d, z, I, N, n, eof, e, lim, Q, G, out)
      GO.r(KM, d, z, I, N, n, eof, e, lim, Q, G, out, p, m, hk, Rr.step(Rr.AFirst{}, zz, crc, cnt, total, from, lim, eof), STEP(KM, d, hd, h2, z, I, N, n, hn, hzI, hW, eof, hE, e, lim, Q, G, out, hEd, he, h2e, hlim, hQ, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, hN64, hNU, hK, zz, crc, cnt, total, from, m, Rr.AFirst{}, ha), ih)
    case Rr.AScan{+flg, +hp}:
      %Equal.sym(Bool, eof2, eof, hev) : GR(KM, Rr.go(p, Rr.step(Rr.AScan{flg, hp}, zz, crc, cnt, total, from, lim, _), lim), d, z, I, N, n, eof, e, lim, Q, G, out)
      GO.r(KM, d, z, I, N, n, eof, e, lim, Q, G, out, p, m, hk, Rr.step(Rr.AScan{flg, hp}, zz, crc, cnt, total, from, lim, eof), STEP(KM, d, hd, h2, z, I, N, n, hn, hzI, hW, eof, hE, e, lim, Q, G, out, hEd, he, h2e, hlim, hQ, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, hN64, hNU, hK, zz, crc, cnt, total, from, m, Rr.AScan{flg, hp}, ha), ih)

def GO.t(+KM: R4.Km, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +eof: Bool, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +hEd: {Nat.is_lt(Wr.ew(8n, eof, N), Lk.Bd(d)) == True{} : Bool}, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +hQ: {S.p2(15n) == Q : Nat}, +dF1: Nat, +FL: Arr.D.BT, +lf: List<&2, Nat>, +ef: {St.fixlit() == lf : List<&2, Nat>}, +dF2: Nat, +FD: Arr.D.BT, +ld: List<&2, Nat>, +ed: {St.fixdst() == ld : List<&2, Nat>}, +hh: {D.fixed_rich() == D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})} : D.Hs}, +hF1: {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}, +hF2: {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool}, +hN64: {Nat.is_lt(Nat.add(N, 64n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +hNU: {Nat.is_lt(Nat.add(N, 1536n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +hK: {Nat.is_lt(Nat.add(N, 131072n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, p: Nat, +m: Nat, +hk: {Nat.is_lt(m, 1n+p) == True{} : Bool}, zz: Wn.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, at: Rr.At, +eof2: Bool, st: Rr.Rs, h: R4.RI(KM, Rr.Rd{zz, crc, cnt, total, from, at, eof2, st}, d, z, I, N, n, eof, e, lim, Q, G, out, m), ih: @r2:Rr.Rd -> @m3:Nat -> R4.RI(KM, r2, d, z, I, N, n, eof, e, lim, Q, G, out, m3) -> {Nat.is_lt(m3, p) == True{} : Bool} -> GR(KM, Rr.go(p, r2, lim), d, z, I, N, n, eof, e, lim, Q, G, out))
    -> GR(KM, Rr.go(1n+p, Rr.Rd{zz, crc, cnt, total, from, at, eof2, st}, lim), d, z, I, N, n, eof, e, lim, Q, G, out):
  match st:
    case Rr.RGo{}:
      match h:
        case (+hev, h1):
          match h1:
            case (+hg, ha):
              GO.g(KM, d, hd, h2, z, I, N, n, hn, hzI, hW, eof, hE, e, lim, Q, G, out, hEd, he, h2e, hlim, hQ, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, hN64, hNU, hK, p, m, hk, zz, crc, cnt, total, from, at, eof2, hev, ha, ih)
    case Rr.RFull{}:
      (m, (h, {==}))
    case Rr.RIn{}:
      (m, (h, {==}))
    case Rr.RDone{}:
      (m, (h, {==}))
    case Rr.RBadCrc{}:
      (m, (h, {==}))
    case Rr.RBadSize{}:
      (m, (h, {==}))
    case Rr.RBadData{}:
      (m, (h, {==}))

# Exported: go from the invariant with fuel above the measure ends with
# the invariant at a status other than RGo
def GOI(+KM: R4.Km, k: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +eof: Bool, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +hEd: {Nat.is_lt(Wr.ew(8n, eof, N), Lk.Bd(d)) == True{} : Bool}, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +hQ: {S.p2(15n) == Q : Nat}, +dF1: Nat, +FL: Arr.D.BT, +lf: List<&2, Nat>, +ef: {St.fixlit() == lf : List<&2, Nat>}, +dF2: Nat, +FD: Arr.D.BT, +ld: List<&2, Nat>, +ed: {St.fixdst() == ld : List<&2, Nat>}, +hh: {D.fixed_rich() == D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})} : D.Hs}, +hF1: {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}, +hF2: {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool}, +hN64: {Nat.is_lt(Nat.add(N, 64n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +hNU: {Nat.is_lt(Nat.add(N, 1536n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +hK: {Nat.is_lt(Nat.add(N, 131072n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, r: Rr.Rd, +m: Nat, h: R4.RI(KM, r, d, z, I, N, n, eof, e, lim, Q, G, out, m), +hk: {Nat.is_lt(m, k) == True{} : Bool})
    -> GR(KM, Rr.go(k, r, lim), d, z, I, N, n, eof, e, lim, Q, G, out):
  match k:
    case 0n:
      Nt.nolt0(GR(KM, Rr.go(0n, r, lim), d, z, I, N, n, eof, e, lim, Q, G, out), m, hk)
    case 1n+(+p):
      match r:
        case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eof2, st}:
          GO.t(KM, d, hd, h2, z, I, N, n, hn, hzI, hW, eof, hE, e, lim, Q, G, out, hEd, he, h2e, hlim, hQ, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, hN64, hNU, hK, p, m, hk, zz, crc, cnt, total, from, at, eof2, st, h, r2 => m3 => ri => hk3 => GOI(KM, p, d, hd, h2, z, I, N, n, hn, hzI, hW, eof, hE, e, lim, Q, G, out, hEd, he, h2e, hlim, hQ, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, hN64, hNU, hK, r2, m3, ri, hk3))
