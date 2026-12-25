# decode_verified on a Gzip<z, out>, out large: out, packed at
# depth_for(|out| / 4 + 3) (UTL, gzwd's old statement). The drive from
# decode_verified's first request reads out (source_complete, gdt's SC);
# decode_verified runs beside it (gy14's SG) from an empty output array
# sized by the last ISIZE, at most |out| (gy6's ISZ).
import Base
import ../SPEC.bend as G
import ../gzip.bend as Gz
import ../reader.bend as Rr
import ../drive.bend as Dr
import ../../u64/u64.bend as U64
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL
import ./gy0.bend as Y0
import ./gy2.bend as Y2
import ./gy4.bend as Y4
import ./gy6.bend as Y6
import ./gy9.bend as Y9
import ./gy10.bend as Y10
import ./gy11.bend as Y11
import ./gy8.bend as Y8
import ./gy13.bend as Y13
import ./gy14.bend as Y14
import ./gch2.bend as H2
import ./gdt.bend as Gt
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt

# the ISIZE decode_verified sizes its array by (s, or 0 if refused)
def e0(+s: U32, +n: U32) -> U32:
  Gz.pick(U32.is_le(s, 1073741824) && U32.is_le(s, Gz.pick(U32.is_lt(n, 1040000), ((n * 1032) + 258 : U32), 1073741824)), s, 0)

def Z0(+out: List<&2, U32>) -> {Nat.is_lt(Pk.lenn(out), U32.to_nat(0)) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Pk.lenn(out), U32.to_nat(0)), Nat.is_lt(Pk.lenn(out), 0n), False{},
    Equal.cong(Nat, Bool, k => Nat.is_lt(Pk.lenn(out), k), U32.to_nat(0), 0n, Arr.BP.U.zero()),
    Nt.lt0(Pk.lenn(out)))

def PK0(c: Bool, +s: U32, +out: List<&2, U32>, +hs: {Nat.is_lt(Pk.lenn(out), U32.to_nat(s)) == False{} : Bool}) -> {Nat.is_lt(Pk.lenn(out), U32.to_nat(Gz.pick(c, s, 0))) == False{} : Bool}:
  match c:
    case True{}:
      hs
    case False{}:
      Z0(out)

def IV0(+out: List<&2, U32>, +ok: {BL.large(out) == True{} : Bool}, +s: U32, +n: U32, +hs: {Nat.is_lt(Pk.lenn(out), U32.to_nat(s)) == False{} : Bool}) -> Y13.Iv<out, Y4.d0(s, n), U64.zero(), 0>:
  +e = e0(s, n)
  +hE = PK0(U32.is_le(s, 1073741824) && U32.is_le(s, Gz.pick(U32.is_lt(n, 1040000), ((n * 1032) + 258 : U32), 1073741824)), s, out, hs)
  +h2 = Y9.D2B(out, ok, e, hE)
  +he0 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(e), U32.to_nat(0)), Nat.is_lt(U32.to_nat(e), 0n), False{},
    Equal.cong(Nat, Bool, k => Nat.is_lt(U32.to_nat(e), k), U32.to_nat(0), 0n, Arr.BP.U.zero()),
    Nt.lt0(U32.to_nat(e)))
  Y13.Iv{Z0(out), {==}, Y9.DTT(out, ok, e, hE), Arr.BP.le.lt.trans(U32.to_nat(0), U32.to_nat(e), Lk.Bd(Y4.d0(s, n)), he0, Y9.DBD(out, ok, e, hE)), Y13.LT2(Y4.d0(s, n), h2), h2}

def TK0(+xs: List<&2, U32>) -> {List.take(&2, U32, xs, 0n) == [] : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      {==}

# the empty array decode_verified starts with, as out's first 0 bytes
def AZ0(+out: List<&2, U32>, +D: Nat, +iv: Y13.Iv<out, D, U64.zero(), 0>) -> {Arr.AR.toArr(Pk.Zt(D)) == Y10.A(out, D, U32.to_nat(0)) : Array<U32>}:
  match iv:
    case Y13.Iv{+hPo, +hBP, +hdT, +hPd, +hd, +h2}:
      +hb = Equal.trans(Bool, Nat.is_lt(0n, Lk.Bd(D)), Nat.is_lt(U32.to_nat(0), Lk.Bd(D)), True{},
        Equal.cong(Nat, Bool, k => Nat.is_lt(k, Lk.Bd(D)), 0n, U32.to_nat(0), Equal.sym(Nat, U32.to_nat(0), 0n, Arr.BP.U.zero())), hPd)
      Equal.trans(Array<U32>, Arr.AR.toArr(Pk.Zt(D)), Array.new(U32, D, 0), Y10.A(out, D, U32.to_nat(0)),
        Equal.sym(Array<U32>, Array.new(U32, D, 0), Arr.AR.toArr(Pk.Zt(D)), Pk.Zt.new(D)),
        Equal.trans(Array<U32>, Array.new(U32, D, 0), Arr.AR.toArr(Pk.packr(D, [])), Y10.A(out, D, U32.to_nat(0)),
          Y2.DPB0([], D, hd, h2, hb),
          Equal.trans(Array<U32>, Arr.AR.toArr(Pk.packr(D, [])), Y10.A(out, D, 0n), Y10.A(out, D, U32.to_nat(0)),
            Equal.cong(List<&2, U32>, Array<U32>, l => Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(l, []))), [], List.take(&2, U32, out, 0n), Equal.sym(List<&2, U32>, List.take(&2, U32, out, 0n), [], TK0(out))),
            Equal.cong(Nat, Array<U32>, k => Y10.A(out, D, k), 0n, U32.to_nat(0), Equal.sym(Nat, U32.to_nat(0), 0n, Arr.BP.U.zero())))))

def QOK(-q: Rr.Gq, qb: Y11.QB<q>) -> {Y11.qok(q) == True{} : Bool}:
  match qb:
    case Y11.QB{q2, +he, +hq}:
      Equal.trans(Bool, Y11.qok(q), Y11.qok(q2), True{}, Equal.cong(Rr.Gq, Bool, x => Y11.qok(x), q, q2, Equal.sym(Rr.Gq, q2, q, he)), hq)

def GOALE(+out: List<&2, U32>) -> {Y13.GOAL(out) == Gz.GzOk{Arr.AR.toArr(Pk.packr(Y13.TT(out), Lk.rev_onto(out, []))), BL.len(out)} : Gz.Gv}:
  Equal.cong(List<&2, U32>, Gz.Gv, l => Gz.GzOk{Arr.AR.toArr(Pk.packr(Y13.TT(out), Lk.rev_onto(l, []))), BL.len(out)}, List.take(&2, U32, out, Pk.lenn(out)), out, Y8.TALL(out))

def UT.s(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat}, +out: List<&2, U32>, +ok: {BL.large(out) == True{} : Bool}, +v: G.Gzip<z, out>, +iz: Y0.Isz<H2.AZ(d, z), n, out>) -> {Gz.decode_verified(H2.AZ(d, z), n) == Gz.GzOk{Arr.AR.toArr(Pk.packr(Words.depth_for(((BL.len(out) >> 2n) + 3 : U32)), Lk.rev_onto(out, []))), BL.len(out)} : Gz.Gv}:
  match iz:
    case Y0.Isz{+s, +he, +hs}:
      +room = Arr.V.Lt.mono(Pk.lenn(z), 8n, Lk.Bd(d), hL)
      +D0 = Y4.d0(s, n)
      +F = Gz.dv_fuel(n)
      -inp = Y2.AZ(d, z)
      +iv = IV0(out, ok, s, n, hs)
      +hok0 = Equal.trans(Bool, Dr.ok(out, Dr.drive(F, Dr.DQ{Y4.q0(z, n), [], U64.zero(), []}, z, Rr.out_lim())), Dr.ok(out, Dr.run(F, z, [], 18n, 1048576, 18n)), True{},
        Equal.cong(Dr.Dv, Bool, x => Dr.ok(out, x), Dr.drive(F, Dr.DQ{Y4.q0(z, n), [], U64.zero(), []}, z, Rr.out_lim()), Dr.run(F, z, [], 18n, 1048576, 18n), Equal.sym(Dr.Dv, Dr.run(F, z, [], 18n, 1048576, 18n), Dr.drive(F, Dr.DQ{Y4.q0(z, n), [], U64.zero(), []}, z, Rr.out_lim()), Y4.RQ(F, z, n, hn))),
        Gt.SC(z, out, v, Y4.HZ(z, n, hn), Y4.HZ(out, BL.len(out), Lk.OUT.n(out, ok)), [], {==}, 18n, 1048576, 18n, Y4.INP(z), Gz.p2(20n), Y4.P2E(20n), F, Y4.HF(z, n, hn)))
      +hq0 = QOK(Y4.q0(z, n), Y11.QSTART(Y4.w0(z, n), Y4.k0(n), U64.from_u32(n), 1048576, Rr.out_lim()))
      +hinv0 = Y14.INVB(out, D0, U64.zero(), 0, iv)
      +r = Y14.SG(F, Y4.q0(z, n), [], U64.zero(), out, ok, d, hd, h2, z, room, n, hn, D0, 0, hq0, hinv0, hok0, Y14.STEPG(Y4.q0(z, n), F, [], U64.zero(), out, ok, d, hd, h2, z, room, n, hn, D0, 0, hq0, hinv0, hok0))
      Equal.trans(Gz.Gv, Gz.decode_verified(inp, n), Gz.dv_go(F, Gz.DvQ{Y4.q0(z, n), inp, Arr.AR.toArr(Pk.Zt(D0)), D0, U64.zero(), 0}, n), Gz.GzOk{Arr.AR.toArr(Pk.packr(Y13.TT(out), Lk.rev_onto(out, []))), BL.len(out)},
        Y4.ST(d, hd, h2, z, room, n, hn, s, he),
        Equal.trans(Gz.Gv, Gz.dv_go(F, Gz.DvQ{Y4.q0(z, n), inp, Arr.AR.toArr(Pk.Zt(D0)), D0, U64.zero(), 0}, n), Gz.dv_go(F, Gz.DvQ{Y4.q0(z, n), inp, Y10.A(out, D0, U32.to_nat(0)), D0, U64.zero(), 0}, n), Gz.GzOk{Arr.AR.toArr(Pk.packr(Y13.TT(out), Lk.rev_onto(out, []))), BL.len(out)},
          Equal.cong(Array<U32>, Gz.Gv, x => Gz.dv_go(F, Gz.DvQ{Y4.q0(z, n), inp, x, D0, U64.zero(), 0}, n), Arr.AR.toArr(Pk.Zt(D0)), Y10.A(out, D0, U32.to_nat(0)), AZ0(out, D0, iv)),
          Equal.trans(Gz.Gv, Gz.dv_go(F, Gz.DvQ{Y4.q0(z, n), inp, Y10.A(out, D0, U32.to_nat(0)), D0, U64.zero(), 0}, n), Y13.GOAL(out), Gz.GzOk{Arr.AR.toArr(Pk.packr(Y13.TT(out), Lk.rev_onto(out, []))), BL.len(out)},
            Y14.Sr.e(F, Y4.q0(z, n), [], U64.zero(), out, inp, D0, 0, n, r),
            GOALE(out))))

# Exported: decode_verified on a Gzip<z, out>, out large
def UTL(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat}, +out: List<&2, U32>, +ok: {BL.large(out) == True{} : Bool}, +v: G.Gzip<z, out>) -> {Gz.decode_verified(H2.AZ(d, z), n) == Gz.GzOk{Arr.AR.toArr(Pk.packr(Words.depth_for(((BL.len(out) >> 2n) + 3 : U32)), Lk.rev_onto(out, []))), BL.len(out)} : Gz.Gv}:
  UT.s(d, hd, h2, z, hL, n, hn, out, ok, v, Y6.ISZ(d, hd, h2, z, hL, n, hn, out, ok, v))
