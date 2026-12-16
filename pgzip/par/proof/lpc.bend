# The pieces of a region: what its members' ends ms (latest first) cut the
# bytes os, over the window W, into: qs, their CRCs and counts (latest
# first), and tp, the bytes after the last end (newest first). res1 gives
# them (lres1), the chain's trailer check takes them (lpk).
import Base
import ../../../crc32/crc32.bend as Crc32
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/packed.bend as Pk
import ../chain.bend as C

type PCR<-W: List<&2, U32>, -ms: List<&2, C.Mk>, -qs: List<&2, C.Pc>, -os: List<&2, U32>, -tp: List<&2, U32>> is Data:
  R0{e1: {ms == [] : List<&2, C.Mk>}, e2: {qs == [] : List<&2, C.Pc>}, e3: {os == Lk.lapp(tp, W) : List<&2, U32>}}
  R1{ms1: List<&2, C.Mk>, qs1: List<&2, C.Pc>, os1: List<&2, U32>, tp1: List<&2, U32>, pv: PCR<W, ms1, qs1, os1, tp1>, pos: U32, c: U32, s: U32, hat: {U32.to_nat(pos) == Pk.lenn(os1) : Nat}, e1: {ms == Con{C.Mk{pos, c, s}, ms1} : List<&2, C.Mk>},
     e2: {qs == Con{C.Pc{pos, Crc32.list(0, Lk.rev_onto(tp1, [])), U32.from_nat(Pk.lenn(tp1)), c, s}, qs1} : List<&2, C.Pc>}, e3: {os == Lk.lapp(tp, os1) : List<&2, U32>}}
