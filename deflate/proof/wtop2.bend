# Step 5 of PROOF-PLAN.md's "Streaming", window_complete's first state:
# CORE, the drive from W.start over z's first k bytes (a window of 2^d
# words) has wdv's invariant DI (the model before the first block:
# MH{0, fs, ps} from the stream's derivation as cs14's; the view z's bits,
# then T: the pad, the tail's bytes, 16 zero bytes; the fuel measure under
# qm(Q, fuel) as fuel >= 4 |z| + 2^20 and |out| <= 2^30), so wdv's DRV ends
# it ok. The mode facts on k (wtop.bend) are hypotheses here.
import Base
import ./spec.bend as S
import ./stream.bend as St
import ../SPEC.bend as Sp
import ./reader.bend as Rd
import ./rbits.bend as RB
import ./decoder.bend as Dc
import ./hblock.bend as Hb
import ./hb1.bend as Hb1
import ./outbuf.bend as Ob
import ./wmodel.bend as Wm
import ./wput.bend as Wp
import ./wrun.bend as Wr
import ./wstep.bend as Ws
import ./wfill.bend as Wf
import ./wend.bend as Wn
import ./wacc.bend as Wc
import ./wdv.bend as Wv
import ./wlim.bend as Wl
import ./wtop.bend as Wt
import ./whuf.bend as Wh
import ./wmem.bend as Mw
import ./enhist.bend as Eh
import ./wratio.bend as Wr2
import ./wu64.bend as Wu
import ../../u64/u64.bend as U64
import ./topa.bend as Ta
import ./dts.bend as Ds
import ./cs1.bend as C1
import ./cs2.bend as C2
import ./cs13.bend as C13
import ./cs14.bend as C14
import ../wdrive.bend as Wd
import ../deflate.bend as D
import ../window.bend as W
import ../../byte-words/lists.bend as BL
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

# (D + 16) bytes' bits: 8 D + 128
def M8(D: Nat) -> {Nat.mul(Nat.add(D, 16n), 8n) == Nat.add(Ta.d8(D), 128n) : Nat}:
  match D:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, x => Nat.add(8n, x), Nat.mul(Nat.add(p, 16n), 8n), Nat.add(Ta.d8(p), 128n), M8(p))

# Exported: the drive from the first state ends ok
def CORE(+fuel: Nat, +z: List<&2, U32>, +out: List<&2, U32>, +tail: List<&2, U32>, +ss: List<&2, U32>, +d: Nat, +cin: U32, +k: U32, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +w: Bool,
    +n0: Nat, +pad: List<&2, Bool>, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>,
    +hz0: {Sp.bits_of(List.take(&2, U32, z, n0)) == S.app(St.encp(fs, ps, 0n), pad) : List<&2, Bool>},
    +hps: {St.padsok(fs, ps, 0n) == True{} : Bool},
    +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +Q4: Nat, +hQ4: {Ob.dd(Q4) == Q : Nat},
    +hw: {Dc.wfg(fs, St.onto([], []), Q) == True{} : Bool},
    +hne: {Dc.isnilF(fs) == False{} : Bool},
    +hs: {St.sem(fs, St.onto([], [])) == St.onto(out, []) : List<&2, U32>},
    +hob: {Sp.is_bytes(out) == True{} : Bool},
    +hp: {Nat.is_lt(List.length(&2, Bool, pad), 8n) == True{} : Bool},
    +ht: {tail == List.drop(&2, U32, z, n0) : List<&2, U32>},
    +WB: Nat, +hW: {U64.up(64n, 1n) == WB : Nat}, +hz: {Nat.is_lt(Pk.lenn(z), WB) == True{} : Bool}, +ho: {Nat.is_lt(Pk.lenn(out), WB) == True{} : Bool},
    +big: {Wd.all_ge(ss, 32768) == True{} : Bool},
    +hd29: {Nat.is_lt(d, 29n) == True{} : Bool},
    +hk17: {Nat.is_lt(Nat.add(17n, U32.to_nat(k)), 1n+Lk.Bd(d)) == True{} : Bool},
    +hkz: {Nat.is_lt(Pk.lenn(z), U32.to_nat(k)) == False{} : Bool},
    +mf: Wv.MF(w, U64.eq(U64.from_u32(k), zn), U32.to_nat(k), cin, d),
    +lim: U32, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(18n)) == True{} : Bool}, +hlim3: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(18n)) == True{} : Bool}, +hlimQ: {Nat.is_lt(Nat.add(Nat.add(Q, Nat.add(Q, 3n)), 258n), U32.to_nat(lim)) == True{} : Bool},
    +dF1: Nat, +FL: Arr.D.BT, +lf: List<&2, Nat>, +ef: {St.fixlit() == lf : List<&2, Nat>}, +dF2: Nat, +FD: Arr.D.BT, +ld: List<&2, Nat>, +ed: {St.fixdst() == ld : List<&2, Nat>}, +hh: {D.fixed_rich() == D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})} : D.Hs}, +hF1: {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}, +hF2: {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool},
    +P: Nat, +hp20: {Arr.AR.P2(20n) == P : Nat}, +hf: {Nat.is_le(Nat.add(Nat.mul(4n, Pk.lenn(z)), P), fuel) == True{} : Bool})
    -> {Wd.ok(out, Nat.sub(Pk.lenn(z), Pk.lenn(tail)), Wd.drive(fuel, Wd.DQ{W.start(Wd.put_bytes(List.take(&2, U32, z, U32.to_nat(k)), Array.new(U32, d, 0), 0), 0, k, 18n), U64.zero(), U64.eq(U64.from_u32(k), zn), ss, U64.zero(), []}, z, zn, cin, lim)) == True{} : Bool}:
  +L = Pk.lenn(z)
  +N = U32.to_nat(k)
  +rs = Lk.rev_onto(z, [])
  +LR = Pk.lenn(rs)
  +tk = List.take(&2, U32, z, n0)
  +dr = List.drop(&2, U32, z, n0)
  +tN = List.take(&2, U32, z, N)
  +D = Pk.lenn(dr)
  +E = St.encp(fs, ps, 0n)
  +B2 = S.bbits(dr)
  +Pp = S.app(pad, B2)
  +Tz = S.bbits(Rd.seg(16n, rs, Nat.add(LR, 0n)))
  +T = S.app(Pp, Tz)
  +F = St.onto(out, [])
  +LF = Pk.lenn(F)
  +LO = Pk.lenn(out)
  +eofx = U64.eq(U64.from_u32(k), zn)
  +hd = Wt.LT29(d, hd29)
  +h2 = Wt.LT29b(d, hd29)
  +EF = Equal.trans(Nat, LF, Nat.add(St.lenb(out), 0n), LO, Ta.onto.len(out, []), Equal.trans(Nat, Nat.add(St.lenb(out), 0n), St.lenb(out), LO, Arr.C4.Nat.add_zero(St.lenb(out)), Ta.lenb.lenn(out)))
  +hFU = Wf.RWL(LF, LO, WB, True{}, EF, ho)
  +hLo = Equal.trans(Nat, List.length(&2, U32, out), LO, LF, Wu.LENL(out), Equal.sym(Nat, LF, LO, EF))
  +hzY = Equal.trans(List<&2, Bool>, S.bbits(z), S.app(S.bbits(tk), B2), S.app(E, Pp), C13.bb.td(z, n0),
    Equal.trans(List<&2, Bool>, S.app(S.bbits(tk), B2), S.app(Sp.bits_of(tk), B2), S.app(E, Pp), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, B2), S.bbits(tk), Sp.bits_of(tk), Equal.sym(List<&2, Bool>, Sp.bits_of(tk), S.bbits(tk), C1.bo.eq(tk))),
      Equal.trans(List<&2, Bool>, S.app(Sp.bits_of(tk), B2), S.app(S.app(E, pad), B2), S.app(E, Pp), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, B2), Sp.bits_of(tk), S.app(E, pad), hz0), RB.app.assoc(E, pad, B2))))
  +hV = Equal.trans(List<&2, Bool>, Rd.VW(rs, Nat.add(L, 16n), 0n, 0n, 0), S.bbits(Rd.seg(Nat.sub(Nat.add(LR, 16n), 0n), rs, 0n)), S.app(E, T),
    Equal.cong(Nat, List<&2, Bool>, m => S.bbits(Rd.seg(Nat.sub(Nat.add(m, 16n), 0n), rs, 0n)), L, LR, Equal.sym(Nat, LR, L, Lk.ro.len0(z))),
    Equal.trans(List<&2, Bool>, S.bbits(Rd.seg(Nat.sub(Nat.add(LR, 16n), 0n), rs, 0n)), S.app(S.app(E, Pp), Tz), S.app(E, T), Ds.VS(d, z, 0n, [], {==}, S.app(E, Pp), hzY), RB.app.assoc(E, Pp, Tz)))
  +X8 = Nat.mul(Nat.sub(Nat.add(L, 16n), 0n), 8n)
  +hr8 = Equal.trans(Nat, Dc.r8(Nat.add(S.blen(E), S.blen(T))), Dc.r8(S.blen(S.app(E, T))), 0n, Equal.cong(Nat, Nat, x => Dc.r8(x), Nat.add(S.blen(E), S.blen(T)), S.blen(S.app(E, T)), Equal.sym(Nat, S.blen(S.app(E, T)), Nat.add(S.blen(E), S.blen(T)), Ta.blen.app(E, T))),
    Equal.trans(Nat, Dc.r8(S.blen(S.app(E, T))), Dc.r8(S.blen(Rd.VW(rs, Nat.add(L, 16n), 0n, 0n, 0))), 0n, Equal.cong(List<&2, Bool>, Nat, l => Dc.r8(S.blen(l)), S.app(E, T), Rd.VW(rs, Nat.add(L, 16n), 0n, 0n, 0), Equal.sym(List<&2, Bool>, Rd.VW(rs, Nat.add(L, 16n), 0n, 0n, 0), S.app(E, T), hV)),
      Equal.trans(Nat, Dc.r8(S.blen(Rd.VW(rs, Nat.add(L, 16n), 0n, 0n, 0))), Dc.r8(X8), 0n, Equal.cong(Nat, Nat, x => Dc.r8(x), S.blen(Rd.VW(rs, Nat.add(L, 16n), 0n, 0n, 0)), Nat.add(0n, X8), Hb.vw.len(rs, Nat.add(L, 16n), 0n, 0n, 0)),
        Equal.trans(Nat, Dc.r8(X8), Dc.r8(Nat.add(X8, 0n)), 0n, Equal.cong(Nat, Nat, x => Dc.r8(x), X8, Nat.add(X8, 0n), Equal.sym(Nat, Nat.add(X8, 0n), X8, Arr.C4.Nat.add_zero(X8))), Dc.r8.m8(Nat.sub(Nat.add(L, 16n), 0n), 0n)))))
  +eP = Equal.trans(Nat, S.blen(Pp), Nat.add(S.blen(pad), S.blen(B2)), Nat.add(S.blen(pad), Ta.d8(D)), Ta.blen.app(pad, B2), Equal.cong(Nat, Nat, x => Nat.add(S.blen(pad), x), S.blen(B2), Ta.d8(D), Ta.blen.bb(dr)))
  +eTl = Equal.trans(Nat, S.blen(T), Nat.add(S.blen(Pp), S.blen(Tz)), Nat.add(Nat.add(S.blen(pad), Ta.d8(D)), 128n), Ta.blen.app(Pp, Tz), Equal.cong(Nat, Nat, x => Nat.add(x, S.blen(Tz)), S.blen(Pp), Nat.add(S.blen(pad), Ta.d8(D)), eP))
  +hTl = Equal.trans(Nat, S.blen(T), Nat.add(Nat.add(S.blen(pad), Ta.d8(D)), 128n), Nat.add(S.blen(pad), Nat.mul(Nat.add(D, 16n), 8n)), eTl,
    Equal.trans(Nat, Nat.add(Nat.add(S.blen(pad), Ta.d8(D)), 128n), Nat.add(S.blen(pad), Nat.add(Ta.d8(D), 128n)), Nat.add(S.blen(pad), Nat.mul(Nat.add(D, 16n), 8n)), Arr.C4.Nat.add_assoc(S.blen(pad), Ta.d8(D), 128n),
      Equal.cong(Nat, Nat, x => Nat.add(S.blen(pad), x), Nat.add(Ta.d8(D), 128n), Nat.mul(Nat.add(D, 16n), 8n), Equal.sym(Nat, Nat.mul(Nat.add(D, 16n), 8n), Nat.add(Ta.d8(D), 128n), M8(D)))))
  +hT = Wf.RWL(S.blen(T), Nat.add(S.blen(Pp), S.blen(Tz)), 128n, False{}, Ta.blen.app(Pp, Tz), Lk.ge.addl(S.blen(Pp), S.blen(Tz), 128n, {==}))
  +hpd = Wf.RWL(S.blen(pad), List.length(&2, Bool, pad), 8n, True{}, Equal.sym(Nat, List.length(&2, Bool, pad), S.blen(pad), C1.len.eq(pad)), hp)
  +eTD = Wt.TKD(z, n0)
  +hEB = Equal.trans(Nat, Nat.add(Pk.lenn(tk), Nat.add(D, 16n)), Nat.add(Nat.add(Pk.lenn(tk), D), 16n), Nat.add(L, 16n), Equal.sym(Nat, Nat.add(Nat.add(Pk.lenn(tk), D), 16n), Nat.add(Pk.lenn(tk), Nat.add(D, 16n)), Arr.C4.Nat.add_assoc(Pk.lenn(tk), D, 16n)),
    Equal.cong(Nat, Nat, x => Nat.add(x, 16n), Nat.add(Pk.lenn(tk), D), L, eTD))
  +hDz = Nt.le.rwb(D, Nat.add(Pk.lenn(tk), D), L, eTD, Nt.le.addl(Pk.lenn(tk), D))
  +hEu = Equal.trans(Nat, Nat.sub(L, Pk.lenn(tail)), Nat.sub(L, D), Pk.lenn(tk), Equal.cong(List<&2, U32>, Nat, t => Nat.sub(L, Pk.lenn(t)), tail, dr, ht), Equal.trans(Nat, Nat.sub(L, D), Nat.sub(Nat.add(Pk.lenn(tk), D), D), Pk.lenn(tk), Equal.cong(Nat, Nat, x => Nat.sub(x, D), L, Nat.add(Pk.lenn(tk), D), Equal.sym(Nat, Nat.add(Pk.lenn(tk), D), L, eTD)), Wn.SUBADD(D, Pk.lenn(tk))))
  +hTk = Nt.le.rwb(Pk.lenn(tk), Nat.add(Pk.lenn(tk), D), L, eTD, Nt.le.addr(Pk.lenn(tk), D))
  +hBW = Nt.lelt(Pk.lenn(tk), L, WB, hTk, hz)
  +hB64 = Wt.B64(d, hd29)
  +hE = Equal.sym(Bool, eofx, Nat.is_eq(N, L), Wu.EQ(U64.from_u32(k), zn, N, L, Wu.FROM32(k), hzn))
  +hEd = Wt.EWL(eofx, N, Lk.Bd(d), hk17)
  +hNB = Nt.lelt(N, Nat.add(16n, N), Lk.Bd(d), Nt.le.addl(16n, N), hk17)
  +hb = Wf.RWL(Pk.lenn(Lk.rev_onto(tN, [])), Pk.lenn(tN), Lk.Bd(d), True{}, Lk.ro.len0(tN), Nt.lelt(Pk.lenn(tN), N, Lk.Bd(d), Wt.TKL(z, N), hNB))
  +S0 = Nat.sub(L, Nat.add(0n, N))
  +M4 = Nat.mul(4n, L)
  +qS = Wc.qm(Q, S0)
  +qM = Wc.qm(Q, M4)
  +qP = Wc.qm(Q, P)
  +qL = Wc.qm(Q, L)
  +f1 = Wc.QMM(Q, S0, L, Hb1.sub.le(L, Nat.add(0n, N)))
  +f2 = Wr2.RAT(z, out, n0, pad, fs, ps, hz0, Q, hQ, hw, hs, L, hTk)
  +f3 = Nt.le.trans(Nat.add(qS, LF), Nat.add(qL, LF), Nat.add(qL, qL), Nt.add.le.l(qS, qL, LF, f1), Nt.add.le.r(qL, LF, qL, f2))
  +hLL = Nt.add.le.r(L, L, Nat.mul(3n, L), Nt.le.addr(L, Nat.mul(2n, L)))
  +f4 = Nt.le.rwb(Nat.add(qS, LF), Nat.add(qL, qL), Wc.qm(Q, Nat.add(L, L)), Equal.sym(Nat, Wc.qm(Q, Nat.add(L, L)), Nat.add(qL, qL), Wl.QADD(Q, L, L)), f3)
  +f5 = Nt.le.trans(Nat.add(qS, LF), Wc.qm(Q, Nat.add(L, L)), qM, f4, Wc.QMM(Q, Nat.add(L, L), M4, hLL))
  +hQ0 = Wf.RWR(0n, Q, S.p2(15n), True{}, Equal.sym(Nat, S.p2(15n), Q, hQ), {==})
  +hP0 = Wf.RWR(0n, P, Arr.AR.P2(20n), True{}, Equal.sym(Nat, Arr.AR.P2(20n), P, hp20), {==})
  +f6 = Nt.lelt(Nat.add(qS, LF), qM, Nat.add(qM, qP), f5, Wf.RWL(qM, Nat.add(qM, 0n), Nat.add(qM, qP), True{}, Equal.sym(Nat, Nat.add(qM, 0n), qM, Arr.C4.Nat.add_zero(qM)), Nt.lt.addl(qM, 0n, qP, Wr2.QPOS(Q, P, hQ0, hP0))))
  +f7 = Wf.RWR(Nat.add(qS, LF), Wc.qm(Q, Nat.add(M4, P)), Nat.add(qM, qP), True{}, Wl.QADD(Q, M4, P), f6)
  +hfuel = Nt.LTLE(Nat.add(qS, LF), Wc.qm(Q, Nat.add(M4, P)), Wc.qm(Q, fuel), f7, Wc.QMM(Q, Nat.add(M4, P), fuel, Wt.LEL(Nat.add(M4, P), fuel, hf)))
  Wv.DRV(fuel, Wd.DQ{W.start(Wd.put_bytes(tN, Array.new(U32, d, 0), 0), 0, k, 18n), U64.zero(), eofx, ss, U64.zero(), []}, z, out, F, WB, hW, {==}, hob, hFU, hLo, d, 18n, lim, cin, w, Q, Q4, T, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, hd, h2, {==}, {==}, hlim, hlim3, hlimQ, hQ, hQ4, hT, hB64, zn, hzn, hz, Pk.lenn(tk), hBW, Nat.add(D, 16n), S.blen(pad), hpd, hEB, hTl, Nat.sub(L, Pk.lenn(tail)), hEu,
    (0n, (N, (k, ([], (0, (Ws.SH{Hb.RS{0, 0, 0, 0n, 0n}, 0n, fs, ps, False{}}, ([], (LF,
      (Equal.trans(W.Wz, W.start(Wd.put_bytes(tN, Array.new(U32, d, 0), 0), 0, k, 18n), W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, 0n, N))), 0, k, 0, 0}, Array.new(U32, 18n, 0), 0, W.PHead{}, False{}}, Ws.wz(d, Wp.win(z, 0n, N), k, 18n, [], 0, Ws.SH{Hb.RS{0, 0, 0, 0n, 0n}, 0n, fs, ps, False{}}, Ws.KL{}),
         Equal.cong(Array<U32>, W.Wz, a => W.Wz{D.Br{a, 0, k, 0, 0}, Array.new(U32, 18n, 0), 0, W.PHead{}, False{}}, Wd.put_bytes(tN, Array.new(U32, d, 0), 0), Arr.AR.toArr(Pk.packr(d, Wp.win(z, 0n, N))),
           Equal.trans(Array<U32>, Wd.put_bytes(tN, Array.new(U32, d, 0), 0), Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(tN, []))), Arr.AR.toArr(Pk.packr(d, Wp.win(z, 0n, N))), Wp.PB0(tN, d, hd, h2, hb),
             Equal.cong(List<&2, U32>, Array<U32>, l => Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(List.take(&2, U32, l, N), []))), z, List.drop(&2, U32, z, 0n), Equal.sym(List<&2, U32>, List.drop(&2, U32, z, 0n), z, Wt.DROP0(z))))),
         Equal.cong(Array<U32>, W.Wz, b => W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, 0n, N))), 0, k, 0, 0}, b, 0, W.PHead{}, False{}}, Array.new(U32, 18n, 0), Arr.AR.toArr(Pk.Zt(18n)), Pk.Zt.new(18n))),
      ({==}, ({==}, (hkz, (hE, (hEd, (mf,
        ((({==}, (Wt.ANDF(Bool.not(eofx), Nat.is_lt(N, 0n), Wc.NL0(N)), (hV, ({==}, ({==}, (Eh.and.tt(Wm.mwf(Wm.MH{0n, fs, ps}, Lk.lapp([], []), Q), Mw.mwm(Wm.MH{0n, fs, ps}, [], 0, Q), hw, Wh.MW0(Wm.MH{0n, fs, ps}, [], [], Q, hQ, {==}, hw)), hs)))))), (hps, (hr8, Equal.cong(Bool, Bool, b => Bool.not(b), Dc.isnilF(fs), False{}, hne)))),
        ({==}, ({==}, ({==}, ({==}, (big, hfuel))))))))))))))))))))))
