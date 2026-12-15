# The drive's first state (law source_complete; gralha-deflate's
# PROOF-PLAN.md, "Streaming"; deflate's wtop2 CORE is the model).
# Hand-written. CORE: the drive from run's first request, the reader at
# z's first byte (AFirst, at window byte 0 of the first k bytes, the
# output window empty: gs4's RH with done = G = [], Y = z, orest = out),
# has gd1's GQ (go's measure 3 + N below N + 8; the fuel measure below
# qm(Q, fuel) as fuel >= 4 |z| + 2^20 and |out| <= qm(Q, |z|), gdz's GRAT),
# so gdr's DRV ends it ok. The mode facts on k (gdt.bend) are hypotheses.
import Base
import ../SPEC.bend as G
import ../reader.bend as Rr
import ../drive.bend as Dr
import ../../deflate/SPEC.bend as Sp
import ../../deflate/deflate.bend as D
import ../../deflate/window.bend as W
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/stream.bend as St
import ../../deflate/proof/hblock.bend as Hb
import ../../deflate/proof/hb1.bend as Hb1
import ../../deflate/proof/outbuf.bend as Ob
import ../../deflate/proof/wacc.bend as Wc
import ../../deflate/proof/wlim.bend as Wl
import ../../deflate/proof/wfill.bend as Wf
import ../../deflate/proof/wratio.bend as Wr2
import ../../deflate/proof/wtop.bend as Wt
import ../../deflate/proof/wu64.bend as Wu
import ../../u64/u64.bend as U64
import ./gch2.bend as H2
import ./gsj.bend as Gj
import ./gsf.bend as Gf
import ./gso.bend as Go
import ./gs4.bend as R4
import ./gd0.bend as Gd
import ./gd1.bend as Gq
import ./gdr.bend as Gr
import ./gdz.bend as Gz
import ./gzwd.bend as Gw
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

# Exported: a new array of zeros is the packed empty list
def ZN(+e: Nat) -> {Array.new(U32, e, 0) == Arr.AR.toArr(Pk.packr(e, [])) : Array<U32>}:
  Pk.Zt.new(e)

# Exported: Bd(d) + 2^17 < 2^32 for d < 29 (Bd(d) < 2^31)
def BK(+d: Nat, +hd29: {Nat.is_lt(d, 29n) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Lk.Bd(d), 131072n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  +X = Lk.Bd(d)
  +Y = Arr.C4.Nat.up(31n, 1n)
  +hX = Lk.Bd.ltk(d, 31n, hd29)
  +hK = Nt.le.trans(131072n, Arr.C4.Nat.up(17n, 1n), Y, {==}, Wf.RWR(Arr.C4.Nat.up(17n, 1n), 1n+Y, 1n+Arr.C4.Nat.up(17n, Arr.C4.Nat.up(14n, 1n)), True{}, Equal.cong(Nat, Nat, y => 1n+y, Y, Arr.C4.Nat.up(17n, Arr.C4.Nat.up(14n, 1n)), Equal.trans(Nat, Y, Arr.C4.Nat.up(Nat.add(17n, 14n), 1n), Arr.C4.Nat.up(17n, Arr.C4.Nat.up(14n, 1n)), Equal.cong(Nat, Nat, k => Arr.C4.Nat.up(k, 1n), 31n, Nat.add(17n, 14n), {==}), Equal.sym(Nat, Arr.C4.Nat.up(17n, Arr.C4.Nat.up(14n, 1n)), Arr.C4.Nat.up(Nat.add(17n, 14n), 1n), Nt.upa(17n, 14n, 1n)))), Wt.UPLE(17n, 1n, Arr.C4.Nat.up(14n, 1n), Wt.UP1(14n))))
  +s1 = Nt.lelt(Nat.add(X, 131072n), Nat.add(X, Y), Nat.add(Y, Y), Nt.add.le.r(X, 131072n, Y, hK), Wf.RWL(Nat.add(X, Y), Nat.add(Y, X), Nat.add(Y, Y), True{}, Arr.C4.Nat.add_comm(X, Y), Nt.lt.addl(Y, X, Y, hX)))
  Wf.RWR(Nat.add(X, 131072n), Arr.C4.Nat.up(32n, 1n), Nat.add(Y, Y), True{}, Equal.trans(Nat, Arr.C4.Nat.up(32n, 1n), Nat.double(Y), Nat.add(Y, Y), Wt.UPS(31n), Nt.dbl.add(Y)), s1)

# go's measure at the start: 3 + (N - 0) < N + 8
def M38(+N: Nat) -> {Nat.is_lt(Nat.add(3n, Nat.sub(N, 0n)), Nat.add(N, 8n)) == True{} : Bool}:
  +e = Equal.trans(Nat, Nat.add(3n, Nat.sub(N, 0n)), Nat.add(3n, N), Nat.add(N, 3n), Equal.cong(Nat, Nat, x => Nat.add(3n, x), Nat.sub(N, 0n), N, Gd.SUB0(N)), Arr.C4.Nat.add_comm(3n, N))
  Wf.RWL(Nat.add(3n, Nat.sub(N, 0n)), Nat.add(N, 3n), Nat.add(N, 8n), True{}, e, Nt.lt.addl(N, 3n, 8n, {==}))

# the first window's array is z's first N bytes packed
def EA(+z: List<&2, U32>, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +N: Nat, +hNB: {Nat.is_lt(N, Lk.Bd(d)) == True{} : Bool})
    -> {Dr.put_bytes(List.take(&2, U32, z, N), Array.new(U32, d, 0), 0) == H2.AZ(d, Gj.ZW(z, 0n, N)) : Array<U32>}:
  +tN = List.take(&2, U32, z, N)
  +hb = Wf.RWL(Pk.lenn(Lk.rev_onto(tN, [])), Pk.lenn(tN), Lk.Bd(d), True{}, Lk.ro.len0(tN), Nt.lelt(Pk.lenn(tN), N, Lk.Bd(d), Wt.TKL(z, N), hNB))
  Equal.trans(Array<U32>, Dr.put_bytes(tN, Array.new(U32, d, 0), 0), Dr.put_bytes(tN, Arr.AR.toArr(Pk.packr(d, [])), 0), H2.AZ(d, Gj.ZW(z, 0n, N)),
    Equal.cong(Array<U32>, Array<U32>, a => Dr.put_bytes(tN, a, 0), Array.new(U32, d, 0), Arr.AR.toArr(Pk.packr(d, [])), ZN(d)),
    Equal.trans(Array<U32>, Dr.put_bytes(tN, Arr.AR.toArr(Pk.packr(d, [])), 0), Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(tN, []))), Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(List.take(&2, U32, List.drop(&2, U32, z, 0n), N), []))),
      Gf.DPBS(tN, d, hd, h2, [], 0, {==}, hb),
      Equal.cong(List<&2, U32>, Array<U32>, l => Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(List.take(&2, U32, l, N), []))), z, List.drop(&2, U32, z, 0n), Equal.sym(List<&2, U32>, List.drop(&2, U32, z, 0n), z, Wt.DROP0(z)))))

# Exported: the first request is go's from the reader gd1's mk describes
def HQ0(+z: List<&2, U32>, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +k: U32, +hNB: {Nat.is_lt(U32.to_nat(k), Lk.Bd(d)) == True{} : Bool}, +zn: U64.U64, +cin: U32, +lim: U32)
    -> {Rr.gs_start_l(Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(k)), Array.new(U32, d, 0), 0), k, zn, cin, lim) == Rr.gs_after(Rr.go(Nat.add(U32.to_nat(k), 8n), Gq.mk(Gq.XB{0, [], 0, 0, 0, 0, 0, Gq.KF{}, U64.eq(U64.from_u32(k), zn)}, d, z, 0n, U32.to_nat(k), k, 18n), lim), Rr.Gi{U64.zero(), zn, cin}) : Rr.Gq}:
  +N = U32.to_nat(k)
  +eof0 = U64.eq(U64.from_u32(k), zn)
  +K8 = Nat.add(N, 8n)
  +e1 = Go.MR.g(Dr.put_bytes(List.take(&2, U32, z, N), Array.new(U32, d, 0), 0), 0, k, 0, 0, Array.new(U32, 18n, 0), 0, W.PEnd{}, True{}, 0, 0, 0, 0, Rr.AFirst{}, eof0, lim)
  +e2 = Equal.cong(Array<U32>, Rr.Rd, a => Rr.go(K8, Rr.Rd{Rr.at_byte(a, 0, k, Array.new(U32, 18n, 0), 0), 0, 0, 0, 0, Rr.AFirst{}, eof0, Rr.RGo{}}, lim), Dr.put_bytes(List.take(&2, U32, z, N), Array.new(U32, d, 0), 0), H2.AZ(d, Gj.ZW(z, 0n, N)), EA(z, d, hd, h2, N, hNB))
  +e3 = Equal.cong(Array<U32>, Rr.Rd, b => Rr.go(K8, Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, 0n, N)), 0, k, b, 0), 0, 0, 0, 0, Rr.AFirst{}, eof0, Rr.RGo{}}, lim), Array.new(U32, 18n, 0), Arr.AR.toArr(Pk.packr(18n, [])), ZN(18n))
  +eM = Equal.trans(Rr.Rd, Rr.more(Rr.start(Dr.put_bytes(List.take(&2, U32, z, N), Array.new(U32, d, 0), 0), k, eof0, 18n), lim), Rr.go(K8, Rr.Rd{Rr.at_byte(Dr.put_bytes(List.take(&2, U32, z, N), Array.new(U32, d, 0), 0), 0, k, Array.new(U32, 18n, 0), 0), 0, 0, 0, 0, Rr.AFirst{}, eof0, Rr.RGo{}}, lim), Rr.go(K8, Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, 0n, N)), 0, k, Arr.AR.toArr(Pk.packr(18n, [])), 0), 0, 0, 0, 0, Rr.AFirst{}, eof0, Rr.RGo{}}, lim), e1,
    Equal.trans(Rr.Rd, Rr.go(K8, Rr.Rd{Rr.at_byte(Dr.put_bytes(List.take(&2, U32, z, N), Array.new(U32, d, 0), 0), 0, k, Array.new(U32, 18n, 0), 0), 0, 0, 0, 0, Rr.AFirst{}, eof0, Rr.RGo{}}, lim), Rr.go(K8, Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, 0n, N)), 0, k, Array.new(U32, 18n, 0), 0), 0, 0, 0, 0, Rr.AFirst{}, eof0, Rr.RGo{}}, lim), Rr.go(K8, Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, 0n, N)), 0, k, Arr.AR.toArr(Pk.packr(18n, [])), 0), 0, 0, 0, 0, Rr.AFirst{}, eof0, Rr.RGo{}}, lim), e2, e3))
  Equal.cong(Rr.Rd, Rr.Gq, r => Rr.gs_after(r, Rr.Gi{U64.zero(), zn, cin}), Rr.more(Rr.start(Dr.put_bytes(List.take(&2, U32, z, N), Array.new(U32, d, 0), 0), k, eof0, 18n), lim), Rr.go(K8, Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, 0n, N)), 0, k, Arr.AR.toArr(Pk.packr(18n, [])), 0), 0, 0, 0, 0, Rr.AFirst{}, eof0, Rr.RGo{}}, lim), eM)

# Exported: the drive from run's first request ends ok
def CORE(+KM: R4.Km, +fuel: Nat, +z: List<&2, U32>, +out: List<&2, U32>, +ch: R4.CH(KM, True{}, z, out), +hbo: {Sp.is_bytes(out) == True{} : Bool}, +ss: List<&2, U32>, +d: Nat, +cin: U32, +k: U32, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +w: Bool,
    +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +hz: {Nat.is_lt(Pk.lenn(z), W) == True{} : Bool}, +ho: {Nat.is_lt(Pk.lenn(out), W) == True{} : Bool},
    +big: {Dr.all_ge(ss, 32768) == True{} : Bool},
    +hd29: {Nat.is_lt(d, 29n) == True{} : Bool},
    +hN: {Nat.is_lt(Nat.add(16n, U32.to_nat(k)), 1n+Lk.Bd(d)) == True{} : Bool},
    +hkz: {Nat.is_lt(Pk.lenn(z), U32.to_nat(k)) == False{} : Bool},
    +mw: Gq.MW(w, U64.eq(U64.from_u32(k), zn), U32.to_nat(k), cin, d),
    +lim: U32, +hlim3: {Nat.is_lt(Nat.add(U32.to_nat(lim), 3n), Lk.Bd(18n)) == True{} : Bool}, +Q: Nat, +hlimQ: {Nat.is_lt(Nat.add(Nat.add(Q, Nat.add(Q, 3n)), 258n), U32.to_nat(lim)) == True{} : Bool},
    +hQ: {S.p2(15n) == Q : Nat}, +Q4: Nat, +hQ4: {Ob.dd(Q4) == Q : Nat},
    +dF1: Nat, +FL: Arr.D.BT, +lf: List<&2, Nat>, +ef: {St.fixlit() == lf : List<&2, Nat>}, +dF2: Nat, +FD: Arr.D.BT, +ld: List<&2, Nat>, +ed: {St.fixdst() == ld : List<&2, Nat>}, +hh: {D.hs_rich(D.fixed_tables()) == D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})} : D.Hs}, +hF1: {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}, +hF2: {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool},
    +hqo: {Nat.is_lt(Pk.lenn(out), 1n+Wc.qm(Q, Pk.lenn(z))) == True{} : Bool}, 
    +P: Nat, +hp20: {Arr.AR.P2(20n) == P : Nat}, +hf: {Nat.is_le(Nat.add(Nat.mul(4n, Pk.lenn(z)), P), fuel) == True{} : Bool})
    -> {Gq.fin(KM, out, Dr.drive(fuel, Dr.DQ{Rr.gs_start_l(Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(k)), Array.new(U32, d, 0), 0), k, zn, cin, lim), ss, U64.zero(), []}, z, lim)) == True{} : Bool}:
  +N = U32.to_nat(k)
  +L = Pk.lenn(z)
  +LO = Pk.lenn(out)
  +eof0 = U64.eq(U64.from_u32(k), zn)
  +hd = Wt.LT29(d, hd29)
  +h2 = Wt.LT29b(d, hd29)
  +hNB = Nt.lelt(N, Nat.add(15n, N), Lk.Bd(d), Nt.le.addl(15n, N), hN)
  +hE = Equal.sym(Bool, eof0, Nat.is_eq(N, L), Wu.EQ(U64.from_u32(k), zn, N, L, Wu.FROM32(k), hzn))
  +S0 = Nat.sub(L, Nat.add(0n, N))
  +M4 = Nat.mul(4n, L)
  +qS = Wc.qm(Q, S0)
  +qM = Wc.qm(Q, M4)
  +qP = Wc.qm(Q, P)
  +qL = Wc.qm(Q, L)
  +f1 = Wc.QMM(Q, S0, L, Hb1.sub.le(L, Nat.add(0n, N)))
  +f2 = hqo
  +f3 = Nt.le.trans(Nat.add(qS, LO), Nat.add(qL, LO), Nat.add(qL, qL), Nt.add.le.l(qS, qL, LO, f1), Nt.add.le.r(qL, LO, qL, f2))
  +hLL = Nt.add.le.r(L, L, Nat.mul(3n, L), Nt.le.addr(L, Nat.mul(2n, L)))
  +f4 = Nt.le.rwb(Nat.add(qS, LO), Nat.add(qL, qL), Wc.qm(Q, Nat.add(L, L)), Equal.sym(Nat, Wc.qm(Q, Nat.add(L, L)), Nat.add(qL, qL), Wl.QADD(Q, L, L)), f3)
  +f5 = Nt.le.trans(Nat.add(qS, LO), Wc.qm(Q, Nat.add(L, L)), qM, f4, Wc.QMM(Q, Nat.add(L, L), M4, hLL))
  +hQ0 = Wf.RWR(0n, Q, S.p2(15n), True{}, Equal.sym(Nat, S.p2(15n), Q, hQ), {==})
  +hP0 = Wf.RWR(0n, P, Arr.AR.P2(20n), True{}, Equal.sym(Nat, Arr.AR.P2(20n), P, hp20), {==})
  +f6 = Nt.lelt(Nat.add(qS, LO), qM, Nat.add(qM, qP), f5, Wf.RWL(qM, Nat.add(qM, 0n), Nat.add(qM, qP), True{}, Equal.sym(Nat, Nat.add(qM, 0n), qM, Arr.C4.Nat.add_zero(qM)), Nt.lt.addl(qM, 0n, qP, Wr2.QPOS(Q, P, hQ0, hP0))))
  +f7 = Wf.RWR(Nat.add(qS, LO), Wc.qm(Q, Nat.add(M4, P)), Nat.add(qM, qP), True{}, Wl.QADD(Q, M4, P), f6)
  +hfuel = Nt.LTLE(Nat.add(qS, LO), Wc.qm(Q, Nat.add(M4, P)), Wc.qm(Q, fuel), f7, Wc.QMM(Q, Nat.add(M4, P), fuel, Wt.LEL(Nat.add(M4, P), fuel, hf)))
  +hfm = Wf.RWL(Nat.add(qS, Nat.sub(LO, 0n)), Nat.add(qS, LO), Wc.qm(Q, fuel), True{}, Equal.cong(Nat, Nat, y => Nat.add(qS, y), Nat.sub(LO, 0n), LO, Gd.SUB0(LO)), hfuel)
  Gr.DRV(KM, fuel, Dr.DQ{Rr.gs_start_l(Dr.put_bytes(List.take(&2, U32, z, N), Array.new(U32, d, 0), 0), k, zn, cin, lim), ss, U64.zero(), []}, z, out, zn, hzn, W, hW, hz, cin, d, hd, h2, 18n, lim, Q, w, hbo, ho, {==}, {==}, hlim3, hlimQ, hQ, Q4, hQ4, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, BK(d, hd29),
    (Nat.add(N, 8n), (Gq.XB{0, [], 0, 0, 0, 0, 0, Gq.KF{}, eof0}, (Nat.add(3n, Nat.sub(N, 0n)), (0n, (N, (k, (eof0, (U64.zero(), ([],
      (HQ0(z, d, hd, h2, k, hNB, zn, cin, lim),
      (({==}, ({==}, (0n, (0, ([], (0, ([], (z, (out, ({==}, ({==}, ({==}, (Nt.lt0(N), (({==}, ({==}, {==})), ({==}, ({==}, (Wt.DROP0(z), (ch, {==})))))))))))))))))),
      (M38(N), ({==}, ({==}, (hkz, (hE, (hN, (mw, ({==}, ({==}, (big, hfm))))))))))))))))))))))
