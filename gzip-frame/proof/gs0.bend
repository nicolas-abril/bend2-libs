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
def STEP(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +eof: Bool, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == eof : Bool}, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +hEd: {Nat.is_lt(Wr.ew(8n, eof, N), Lk.Bd(d)) == True{} : Bool}, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hlim: {Nat.is_lt(U32.to_nat(lim), Lk.Bd(e)) == True{} : Bool}, +hQ: {S.p2(15n) == Q : Nat}, +dF1: Nat, +FL: Arr.D.BT, +lf: List<&2, Nat>, +ef: {St.fixlit() == lf : List<&2, Nat>}, +dF2: Nat, +FD: Arr.D.BT, +ld: List<&2, Nat>, +ed: {St.fixdst() == ld : List<&2, Nat>}, +hh: {D.fixed_tables() == D.Hs{Hb.HF(FL, lf, 288), Hb.HF(FD, ld, 30)} : D.Hs}, +hF1: {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}, +hF2: {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool}, +hN64: {Nat.is_lt(Nat.add(N, 64n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +hNU: {Nat.is_lt(Nat.add(N, 1536n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +hK: {Nat.is_lt(Nat.add(N, 131072n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, -zz: Wn.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, +m: Nat, at: Rr.At, h: R4.RA(at, zz, crc, cnt, from, eof, Rr.RGo{}, d, z, I, N, n, e, lim, Q, G, out, m))
    -> R4.SR(Rr.step(at, zz, crc, cnt, total, from, lim, eof), d, z, I, N, n, eof, e, lim, Q, G, out, m):
  match at:
    case Rr.AMem{}:
      G7.STM(d, hd, h2, z, I, N, n, hn, hzI, hW, eof, hE, e, lim, Q, G, out, hEd, he, h2e, hlim, hQ, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, hN64, zz, crc, cnt, total, from, m, h)
    case Rr.ATrl{}:
      G5.STT(d, hd, h2, z, I, N, n, hn, hzI, hW, eof, hE, e, lim, Q, G, out, zz, crc, cnt, total, from, m, h)
    case Rr.AHdr{}:
      G9.SH(d, hd, h2, z, I, N, n, hn, hzI, hW, eof, hE, e, lim, Q, G, out, hNU, hK, hQ, zz, from, False{}, m, total, h)
    case Rr.AFirst{}:
      G9.SH(d, hd, h2, z, I, N, n, hn, hzI, hW, eof, hE, e, lim, Q, G, out, hNU, hK, hQ, zz, from, True{}, m, total, h)
    case Rr.AScan{+flg, +hp}:
      G6.SCN(d, hd, h2, z, I, N, n, hn, hzI, hW, eof, hE, e, lim, Q, G, out, hNU, zz, crc, cnt, total, from, flg, hp, m, h)
