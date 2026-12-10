# The reader at a member's trailer, before the 8 trailer bytes are in the
# window (laws source_complete / source_rejected; gralha-deflate's
# PROOF-PLAN.md, "Streaming"). z's bytes from I + P are the trailer T8(c,
# s) then tl; when the window ends before them (N < P + 8) the input does
# not end there (gsq's SQ.e), so eof is False (TEF), and st_trl asks for
# input (gsj's TS.in): STR.in. (With the 8 bytes in the window: gsd's
# TRS.ok and gsj's TS.bs / TS.bc.)
import Base
import ../reader.bend as Rr
import ./gch2.bend as H2
import ./gsj.bend as Gj
import ./gsq.bend as Gq
import ../../byte-words/lists.bend as BL
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt

# Exported: the trailer cut by the window: not the input's end
def TEF(+z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == eof : Bool}, +P: Nat, +hPN: {Nat.is_lt(N, P) == False{} : Bool}, +c: U32, +s: U32, +tl: List<&2, U32>, +hY: {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app(Gj.T8(c, s), tl) : List<&2, U32>}, +h8: {Nat.is_lt(N, Nat.add(P, 8n)) == True{} : Bool}) -> {eof == False{} : Bool}:
  +hlt = Gq.SQ.e(z, I, N, P, hzI, hPN, Gj.T8(c, s), tl, hY, h8)
  Equal.trans(Bool, eof, Nat.is_eq(Nat.add(I, N), Pk.lenn(z)), False{}, Equal.sym(Bool, Nat.is_eq(Nat.add(I, N), Pk.lenn(z)), eof, hE), Lk.lt.ne(Nat.add(I, N), Pk.lenn(z), hlt))

# Exported: st_trl asks for input
def STR.in(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +eof: Bool, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == eof : Bool},
    +P: Nat, +p: U32, +hp: {U32.to_nat(p) == P : Nat}, +hPN: {Nat.is_lt(N, P) == False{} : Bool}, +c: U32, +s: U32, +tl: List<&2, U32>, +hY: {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app(Gj.T8(c, s), tl) : List<&2, U32>}, -out: Array<U32>, +pos: U32, +crc: U32, +cnt: U32, +total: U32, +from: U32, +lim: U32, +h8: {Nat.is_lt(N, Nat.add(P, 8n)) == True{} : Bool})
    -> {Rr.step(Rr.ATrl{}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, out, pos), crc, cnt, total, from, lim, eof) == Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, out, pos), crc, cnt, total, pos, Rr.ATrl{}, eof, Rr.RIn{}} : Rr.Rd}:
  +eF = TEF(z, I, N, eof, hzI, hE, P, hPN, c, s, tl, hY, h8)
  +hW8 = Nt.lelt(Nat.add(N, 8n), Nat.add(N, 15n), Lk.Bd(d), Nt.add.le.r(N, 8n, 15n, {==}), hW)
  Equal.trans(Rr.Rd, Rr.step(Rr.ATrl{}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, out, pos), crc, cnt, total, from, lim, eof), Rr.step(Rr.ATrl{}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, out, pos), crc, cnt, total, from, lim, False{}), Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, out, pos), crc, cnt, total, pos, Rr.ATrl{}, eof, Rr.RIn{}},
    Equal.cong(Bool, Rr.Rd, b => Rr.step(Rr.ATrl{}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, out, pos), crc, cnt, total, from, lim, b), eof, False{}, eF),
    Equal.trans(Rr.Rd, Rr.step(Rr.ATrl{}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, out, pos), crc, cnt, total, from, lim, False{}), Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, out, pos), crc, cnt, total, pos, Rr.ATrl{}, False{}, Rr.RIn{}}, Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, out, pos), crc, cnt, total, pos, Rr.ATrl{}, eof, Rr.RIn{}},
      Gj.TS.in(d, h2, H2.AZ(d, Gj.ZW(z, I, N)), N, n, hn, hW8, P, p, hp, hPN, h8, out, pos, crc, cnt, total),
      Equal.cong(Bool, Rr.Rd, b => Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, out, pos), crc, cnt, total, pos, Rr.ATrl{}, b, Rr.RIn{}}, False{}, eof, Equal.sym(Bool, eof, False{}, eF))))
