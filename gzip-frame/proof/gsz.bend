# A member's data run to its end, as the reader's ATrl state (laws
# source_complete / source_rejected; gralha-deflate's PROOF-PLAN.md,
# "Streaming"). gsa's AQ at KL with the model done (SE): st_mem's result
# (mres) is the reader at the trailer byte (gsr's MTL: window byte B - I),
# with the member's CRC register and count those of its whole output om
# (gsd's MC.crc / MC.cnt over the run's bytes Y, gsx's MD and gsr's MO:
# the output so far D ++ rev Y is om), and the history's output window
# os2 ++ G is om over H0.
import Base
import ../reader.bend as Rr
import ./gch2.bend as H2
import ./gsj.bend as Gj
import ./gsa.bend as Ga
import ./gsb.bend as Gb
import ./gsd.bend as Gd
import ./gsr.bend as Gr
import ./gsx.bend as Gx
import ../../crc32/crc32.bend as Crc32
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/stream.bend as St
import ../../deflate/proof/hblock.bend as Hb
import ../../deflate/proof/wstep.bend as Ws
import ../../deflate/proof/wput.bend as Wp
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk

# the trailer's byte in the window
def TB(+r: Hb.RS) -> U32:
  (Hb.rpos(r) - (Hb.rcnt(r) >> 3n) : U32)

# Exported: MEND's result: st_mem's step at the trailer, the trailer at
# window byte B - I, the output window over the history is om's
def ME(+d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +crc: U32, +cnt: U32, +total: U32, +from: U32, +os2: List<&2, U32>, +pos2: U32, +r: Hb.RS, +G: List<&2, U32>, +B: Nat, +H0: List<&2, U32>, +om: List<&2, U32>, +seen: U32) -> Data:
  Sigma<&2, &2, {Rr.st_mem(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), crc, cnt, total, from, lim, eof, seen) == Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), TB(r), n, Arr.AR.toArr(Pk.packr(e, os2)), pos2), Crc32.list(0, om), U32.from_nat(List.length(&2, U32, om)), (total + (pos2 - from : U32) : U32), pos2, Rr.ATrl{}, eof, Rr.RGo{}} : Rr.Rd}, _ =>
  Sigma<&2, &2, {U32.to_nat(TB(r)) == Nat.sub(B, I) : Nat}, _ =>
  {Lk.lapp(os2, G) == St.onto(om, H0) : List<&2, U32>}>>

# mres at KL, its CRC and count rewritten
def MR(+d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +os2: List<&2, U32>, +pos2: U32, +r: Hb.RS, +o: Nat, +ps: List<&2, List<&2, Bool>>, +c1: U32, +c2: U32, +k1: U32, +k2: U32, +ec: {c1 == c2 : U32}, +ek: {k1 == k2 : U32}, +total: U32, +sn: U32)
    -> {Ga.mres(d, Wp.win(z, I, N), n, e, os2, pos2, Ws.SE{r, o, ps}, Ws.KL{}, c1, k1, total, eof, sn) == Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), TB(r), n, Arr.AR.toArr(Pk.packr(e, os2)), pos2), c2, k2, total, pos2, Rr.ATrl{}, eof, Rr.RGo{}} : Rr.Rd}:
  Equal.trans(Rr.Rd, Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), TB(r), n, Arr.AR.toArr(Pk.packr(e, os2)), pos2), c1, k1, total, pos2, Rr.ATrl{}, eof, Rr.RGo{}}, Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), TB(r), n, Arr.AR.toArr(Pk.packr(e, os2)), pos2), c2, k1, total, pos2, Rr.ATrl{}, eof, Rr.RGo{}}, Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), TB(r), n, Arr.AR.toArr(Pk.packr(e, os2)), pos2), c2, k2, total, pos2, Rr.ATrl{}, eof, Rr.RGo{}},
    Equal.cong(U32, Rr.Rd, c => Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), TB(r), n, Arr.AR.toArr(Pk.packr(e, os2)), pos2), c, k1, total, pos2, Rr.ATrl{}, eof, Rr.RGo{}}, c1, c2, ec),
    Equal.cong(U32, Rr.Rd, k => Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), TB(r), n, Arr.AR.toArr(Pk.packr(e, os2)), pos2), c2, k, total, pos2, Rr.ATrl{}, eof, Rr.RGo{}}, k1, k2, ek))

# Exported: AQ's facts at KL, the model done (SE{r, o, ps}), for a member
# whose bytes after its data, A, are z's from B (I <= B <= |z|), its output
# om (F == om over H0), the output so far D (os ++ G == D over H0) with the
# CRC register and count D's
def MEND(+mfl: U32, +seen: U32, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +Q: Nat, +pad: List<&2, Bool>, +A: List<&2, U32>, +F: List<&2, U32>, +G: List<&2, U32>, +lim: U32, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +D: List<&2, U32>, +total: U32, +from: U32, +os2: List<&2, U32>, +pos2: U32, +r: Hb.RS, +o: Nat, +ps: List<&2, List<&2, Bool>>, +Y: List<&2, U32>,
    +est: {Rr.st_mem(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, lim, eof, seen) == Ga.mres(d, Wp.win(z, I, N), n, e, os2, pos2, Ws.SE{r, o, ps}, Ws.KL{}, Crc32.list(Crc32.list(0, D), Lk.rev_onto(Y, [])), (U32.from_nat(List.length(&2, U32, D)) + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), eof, Rr.mem_seen(seen, (pos2 - from : U32))) : Rr.Rd},
    +inv: Ws.INV(mfl, 8n, z, I, N, eof, Gb.TM(pad, A, z), Q, F, G, os2, pos2, Ws.SE{r, o, ps}),
    +eY: {os2 == Lk.lapp(Y, os) : List<&2, U32>}, +hk: {U32.to_nat((pos2 - from : U32)) == Pk.lenn(Y) : Nat},
    +B: Nat, +hA: {List.drop(&2, U32, z, B) == A : List<&2, U32>}, +hBz: {Nat.is_lt(Pk.lenn(z), B) == False{} : Bool}, +hpd: {Nat.is_lt(S.blen(pad), 8n) == True{} : Bool}, +hT: {Nat.is_lt(S.blen(Gb.TM(pad, A, z)), 128n) == False{} : Bool}, +hIB: {Nat.is_lt(B, I) == False{} : Bool},
    +H0: List<&2, U32>, +om: List<&2, U32>, +hF: {F == St.onto(om, H0) : List<&2, U32>}, +hD: {Lk.lapp(os, G) == St.onto(D, H0) : List<&2, U32>})
    -> ME(d, z, I, N, n, eof, e, lim, os, pos, s, Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, os2, pos2, r, G, B, H0, om, seen):
  +DY = List.append(&2, U32, D, Lk.rev_onto(Y, []))
  +hD2 = Gx.MD(os, G, D, H0, hD, Y, os2, eY)
  +eD = Gr.MO(mfl, z, I, N, eof, Gb.TM(pad, A, z), Q, F, G, os2, pos2, r, o, ps, inv, DY, H0, om, hF, hD2)
  +ec = Equal.trans(U32, Crc32.list(Crc32.list(0, D), Lk.rev_onto(Y, [])), Crc32.list(0, DY), Crc32.list(0, om), Gd.MC.crc(D, Y), Equal.cong(List<&2, U32>, U32, l => Crc32.list(0, l), DY, om, eD))
  +ek = Equal.trans(U32, (U32.from_nat(List.length(&2, U32, D)) + (pos2 - from : U32) : U32), U32.from_nat(List.length(&2, U32, DY)), U32.from_nat(List.length(&2, U32, om)), Gd.MC.cnt(D, Y, (pos2 - from : U32), hk), Equal.cong(List<&2, U32>, U32, l => U32.from_nat(List.length(&2, U32, l)), DY, om, eD))
  +e1 = Equal.trans(Rr.Rd, Rr.st_mem(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, lim, eof, seen), Ga.mres(d, Wp.win(z, I, N), n, e, os2, pos2, Ws.SE{r, o, ps}, Ws.KL{}, Crc32.list(Crc32.list(0, D), Lk.rev_onto(Y, [])), (U32.from_nat(List.length(&2, U32, D)) + (pos2 - from : U32) : U32), (total + (pos2 - from : U32) : U32), eof, Rr.mem_seen(seen, (pos2 - from : U32))), Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), TB(r), n, Arr.AR.toArr(Pk.packr(e, os2)), pos2), Crc32.list(0, om), U32.from_nat(List.length(&2, U32, om)), (total + (pos2 - from : U32) : U32), pos2, Rr.ATrl{}, eof, Rr.RGo{}},
    est, MR(d, z, I, N, n, eof, e, os2, pos2, r, o, ps, Crc32.list(Crc32.list(0, D), Lk.rev_onto(Y, [])), Crc32.list(0, om), (U32.from_nat(List.length(&2, U32, D)) + (pos2 - from : U32) : U32), U32.from_nat(List.length(&2, U32, om)), ec, ek, (total + (pos2 - from : U32) : U32), Rr.mem_seen(seen, (pos2 - from : U32))))
  +eL = Equal.trans(List<&2, U32>, Lk.lapp(os2, G), St.onto(DY, H0), St.onto(om, H0), hD2, Equal.cong(List<&2, U32>, List<&2, U32>, l => St.onto(l, H0), DY, om, eD))
  (e1, (Gr.MTL(mfl, z, I, N, eof, pad, A, Q, F, G, os2, pos2, r, o, ps, inv, B, hA, hBz, hpd, hT, hIB), eL))
