# A member's trailer, checked (laws source_complete; gralha-deflate's
# PROOF-PLAN.md, "Streaming"). The reader's CRC register is Crc32.list(0,
# o) and its count U32.from_nat(|o|) after a member's output o (bytes):
# the trailer SPEC.bend writes for o, T8(crc32 o, from_nat |o|), at the
# window's byte P with its 8 bytes in the window passes both checks, and
# the reader stands at P + 8 where a member may start (AHdr): TRS.ok.
import Base
import ../SPEC.bend as G
import ../reader.bend as Rr
import ./gch2.bend as H2
import ./gsj.bend as Gj
import ./gcf1.bend as Gc1
import ./gzwi.bend as Gwi
import ./gsy.bend as Gy
import ../../crc32/proof/crcp.bend as Crp
import ../../deflate/proof/b0list.bend as B0
import ../../crc32/crc32.bend as Crc32
import ../../deflate/SPEC.bend as Sp
import ../../deflate/proof/cs12.bend as C12
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt
import ../../byte-words/lists.bend as BL

# the spec's CRC-32 of bytes is the reader's
def CRO(+o: List<&2, U32>, +hob: {Sp.is_bytes(o) == True{} : Bool}) -> {U32.is_eq(G.crc32(o), Crc32.list(0, o)) == True{} : Bool}:
  +e = Equal.trans(U32, G.crc32(o), G.crc32(BL.bytes(o)), Crc32.list(0, o), Equal.cong(List<&2, U32>, U32, l => G.crc32(l), o, BL.bytes(o), Equal.sym(List<&2, U32>, BL.bytes(o), o, C12.bytes.id(o, hob))), Gc1.CRC(o))
  Equal.trans(Bool, U32.is_eq(G.crc32(o), Crc32.list(0, o)), U32.is_eq(Crc32.list(0, o), Crc32.list(0, o)), True{}, Equal.cong(U32, Bool, x => U32.is_eq(x, Crc32.list(0, o)), G.crc32(o), Crc32.list(0, o), e), Nt.ueqr(Crc32.list(0, o)))

# Exported: the trailer of o passes; the reader at P + 8, AHdr
def TRS.ok(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 8n), Lk.Bd(d)) == True{} : Bool}, +P: Nat, +p: U32, +hp: {U32.to_nat(p) == P : Nat},
    +o: List<&2, U32>, +hob: {Sp.is_bytes(o) == True{} : Bool}, +tl: List<&2, U32>, +hY: {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app(Gj.T8(G.crc32(o), U32.from_nat(List.length(&2, U32, o))), tl) : List<&2, U32>}, -out: Array<U32>, +pos: U32, +total: U32, +from: U32, +lim: U32, +eof: Bool, +h8: {Nat.is_lt(N, Nat.add(P, 8n)) == False{} : Bool})
    -> {Rr.step(Rr.ATrl{}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, out, pos), Crc32.list(0, o), U32.from_nat(List.length(&2, U32, o)), total, from, lim, eof) == Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), (p + 8 : U32), n, out, pos), 0, 0, total, pos, Rr.AHdr{}, eof, Rr.RGo{}} : Rr.Rd}:
  Gj.TS.ok(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, G.crc32(o), U32.from_nat(List.length(&2, U32, o)), tl, hY, out, pos, Crc32.list(0, o), U32.from_nat(List.length(&2, U32, o)), total, eof, h8, Nt.ueqr(U32.from_nat(List.length(&2, U32, o))), CRO(o, hob))

# A run's output Y (newest first) after the member's output D so far: the
# CRC register and the count go on to D ++ rev Y's
def MC.crc(+D: List<&2, U32>, +Y: List<&2, U32>) -> {Crc32.list(Crc32.list(0, D), Lk.rev_onto(Y, [])) == Crc32.list(0, List.append(&2, U32, D, Lk.rev_onto(Y, []))) : U32}:
  Equal.sym(U32, Crc32.list(0, List.append(&2, U32, D, Lk.rev_onto(Y, []))), Crc32.list(Crc32.list(0, D), Lk.rev_onto(Y, [])), Crp.APP(0, D, Lk.rev_onto(Y, [])))

def MC.cnt(+D: List<&2, U32>, +Y: List<&2, U32>, +k: U32, +hk: {U32.to_nat(k) == Pk.lenn(Y) : Nat}) -> {(U32.from_nat(List.length(&2, U32, D)) + k : U32) == U32.from_nat(List.length(&2, U32, List.append(&2, U32, D, Lk.rev_onto(Y, [])))) : U32}:
  +L = List.length(&2, U32, D)
  +RY = Lk.rev_onto(Y, [])
  +e1 = Equal.cong(Nat, Nat, x => Nat.add(L, x), U32.to_nat(k), Pk.lenn(Y), hk)
  +e2 = Equal.cong(Nat, Nat, x => Nat.add(L, x), Pk.lenn(Y), Pk.lenn(RY), Equal.sym(Nat, Pk.lenn(RY), Pk.lenn(Y), B0.len.r0(Y)))
  +e3 = Equal.cong(Nat, Nat, x => Nat.add(L, x), Pk.lenn(RY), List.length(&2, U32, RY), Equal.sym(Nat, List.length(&2, U32, RY), Pk.lenn(RY), H2.lenL(RY)))
  +e4 = Equal.sym(Nat, List.length(&2, U32, List.append(&2, U32, D, RY)), Nat.add(L, List.length(&2, U32, RY)), Gwi.LLA(D, RY))
  +eN = Equal.trans(Nat, Nat.add(L, U32.to_nat(k)), Nat.add(L, Pk.lenn(Y)), List.length(&2, U32, List.append(&2, U32, D, RY)), e1,
    Equal.trans(Nat, Nat.add(L, Pk.lenn(Y)), Nat.add(L, Pk.lenn(RY)), List.length(&2, U32, List.append(&2, U32, D, RY)), e2,
      Equal.trans(Nat, Nat.add(L, Pk.lenn(RY)), Nat.add(L, List.length(&2, U32, RY)), List.length(&2, U32, List.append(&2, U32, D, RY)), e3, e4)))
  Equal.trans(U32, (U32.from_nat(L) + k : U32), U32.from_nat(Nat.add(L, U32.to_nat(k))), U32.from_nat(List.length(&2, U32, List.append(&2, U32, D, RY))), Gy.CNT.r(L, k),
    Equal.cong(Nat, U32, m => U32.from_nat(m), Nat.add(L, U32.to_nat(k)), List.length(&2, U32, List.append(&2, U32, D, RY)), eN))
