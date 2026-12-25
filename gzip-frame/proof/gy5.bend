# LAWS.bend's laws about decode_verified, for its run over the reader
# (gzip.bend's dv_*): rejected from source_rejected (gdu's SR) on run's
# drive of the same file (gy4's ST, RQ) and the run's simulation (gy3's
# SB).
import Base
import ../SPEC.bend as G
import ../gzip.bend as Gz
import ../reader.bend as Rr
import ../drive.bend as Dr
import ../../deflate/SPEC.bend as Sp
import ../../u64/u64.bend as U64
import ../../byte-words/lists.bend as BL
import ../../byte-words/words.bend as Words
import ./gy2.bend as Y2
import ./gy3.bend as Y3
import ./gy4.bend as Y4
import ./gdu.bend as Gu
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt

# Exported: LAWS.bend's rejected (as gzwk's RJ)
def RJ(+z: List<&2, U32>, +out: List<&2, U32>, v: G.Damaged<z, out>, +isb: {Sp.is_bytes(z) == True{} : Bool}, +okz: {BL.large(z) == True{} : Bool}, +ok: {BL.large(out) == True{} : Bool}, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}) -> {Gz.passed(Gz.decode_verified(Y2.AZ(d, z), BL.len(z))) == False{} : Bool}:
  +n = BL.len(z)
  +hd = Nt.lt.addr(2n, d, 32n, h2)
  +hn = Lk.OUT.n(z, okz)
  +room = Arr.V.Lt.mono(Pk.lenn(z), 8n, Lk.Bd(d), hL)
  +s = Y4.l32v(Words.le32_at(Y2.AZ(d, z), (n - 4 : U32)))
  +D = Y4.d0(s, n)
  +F = Gz.dv_fuel(n)
  +hb0 = Gu.SR(z, out, v, isb, Y4.HZ(z, n, hn), Y4.HZ(out, BL.len(out), Lk.OUT.n(out, ok)), [], {==}, 18n, 1048576, 18n, Y4.INP(z), Gz.p2(20n), Y4.P2E(20n), F, Y4.HF(z, n, hn))
  +hb = Equal.trans(Bool, Dr.bad(Dr.drive(F, Dr.DQ{Y4.q0(z, n), [], U64.zero(), []}, z, Rr.out_lim())), Dr.bad(Dr.run(F, z, [], 18n, 1048576, 18n)), True{},
    Equal.cong(Dr.Dv, Bool, x => Dr.bad(x), Dr.drive(F, Dr.DQ{Y4.q0(z, n), [], U64.zero(), []}, z, Rr.out_lim()), Dr.run(F, z, [], 18n, 1048576, 18n), Equal.sym(Dr.Dv, Dr.run(F, z, [], 18n, 1048576, 18n), Dr.drive(F, Dr.DQ{Y4.q0(z, n), [], U64.zero(), []}, z, Rr.out_lim()), Y4.RQ(F, z, n, hn))), hb0)
  Equal.trans(Bool, Gz.passed(Gz.decode_verified(Y2.AZ(d, z), n)), Gz.passed(Gz.dv_go(F, Gz.DvQ{Y4.q0(z, n), Y2.AZ(d, z), Arr.AR.toArr(Pk.Zt(D)), D, U64.zero(), 0}, n)), False{},
    Equal.cong(Gz.Gv, Bool, g => Gz.passed(g), Gz.decode_verified(Y2.AZ(d, z), n), Gz.dv_go(F, Gz.DvQ{Y4.q0(z, n), Y2.AZ(d, z), Arr.AR.toArr(Pk.Zt(D)), D, U64.zero(), 0}, n), Y4.ST(d, hd, h2, z, room, n, hn, s, Y4.L32K(Pk.packr(d, Lk.rev_onto(z, [])), (n - 4 : U32)))),
    Y3.SB(F, Y4.q0(z, n), [], U64.zero(), d, hd, h2, z, room, n, hn, Pk.Zt(D), D, 0, hb, Y3.STEPB(Y4.q0(z, n), [], U64.zero(), d, hd, h2, z, room, n, hn, Pk.Zt(D), D, 0)))
