# The first region's window (PAR-PLAN.md 10, step 4): lful3's HT.n / HT.c
# give FULT's table T0 for the chain's window then lcut's junk WJ; the
# region's key (lmt4's MTKP, lrun4's FRR) takes the reader's invariant
# over a window os and any J with |os| + |J| = Q and TW(T0, os ++ J). Not
# cut: os is RM's own window, J = WJ(packr(e1, os), 8192, pos - hist, os)
# (WSN.l). Cut: the window is the last P bytes tk(P, os), the rest goes to
# the history (gd6's OSLX at the floor mem_floor(hist, seen), WSC.i; WSC.d
# the history's bytes), J = WJ(packr(13, tk(P, os)), 8192, 0, tk(P, os))
# (WSC.l). The J's are FULT's own terms, so hT0 is HT.n's / HT.c's TW.
import Base
import ../../../deflate/proof/outbuf.bend as Ob
import ../../../deflate/proof/wout.bend as Wo
import ../../../deflate/proof/wstep.bend as Ws
import ../../../deflate/proof/spec.bend as S
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/proof/gmf.bend as Mf
import ../../../gzip-frame/proof/gd6.bend as Gw
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../chain.bend as C
import ./lcut.bend as Lc
import ./lmove.bend as Lm
import ./lmt4.bend as Lm4
import ../../../deflate/proof/hblock.bend as Hb
import ../../../deflate/proof/stream.bend as St
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../proof-kit/array.bend as Arr
import ./lgr.bend as Lg1
import ./ltab.bend as Tb
import ./lrep.bend as Rep
import ./lres.bend as Rs
import ./lacc.bend as Lacc
import ./lja.bend as Lj
import ./lfin.bend as Lfin
import ./lac.bend as La
import ./lhit1.bend as Lh1
import ./lhit2.bend as Lh2
import ./ljr1.bend as Ljr
import ./ljr3.bend as Ljr3
import ./lar.bend as Lar
import ./lrs.bend as Lrs
import ./lrs2.bend as Lrs2
import ./lrg.bend as Lrg
import ../../../crc32/crc32.bend as Crc32
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../deflate/proof/reader.bend as Rd
import ../../chk.bend as CK
import ./lkey.bend as Lky
import ./lmt2.bend as Lm2
import ./lkh.bend as Lkh
import ./lrun1.bend as Lrn1
import ./lrun2.bend as Lrn2
import ./lrun3.bend as Lrn3
import ./lrs3.bend as Lrs3
import ../../../byte-words/lists.bend as BL
import ../../../deflate/SPEC.bend as Sp
import ../../../deflate/proof/wput.bend as Wp
import ../../../deflate/proof/wrun.bend as Wr
import ../../../gzip-frame/proof/gsb.bend as Gb
import ../../../gzip-frame/proof/gsj.bend as Gj
import ./lround.bend as Lr
import ./lchk.bend as Lck
import ./lrun4.bend as Lrn4

# the junk's count
def HWP(+P: Nat, +hP: {U32.to_nat(C.hist()) == P : Nat}) -> {Ob.dd(8192n) == P : Nat}:
  Equal.trans(Nat, Ob.dd(8192n), U32.to_nat(C.hist()), P, Lc.HW(), hP)

# Exported: not cut (pos <= hist): os and FULT's J fill Q (the history's
# size hw and the junk's word count nW as variables, no closed 2^15 here)
def WSN.l(+e1: Nat, +os: List<&2, U32>, +pos: U32, +hw: U32, +nW: Nat, +P: Nat, +hn: {Ob.dd(nW) == P : Nat}, +Q: Nat, +hPQ: {P == Q : Nat}, +hOP: {Nat.is_lt(Pk.lenn(os), 1n+P) == True{} : Bool})
    -> {Nat.add(Pk.lenn(os), Pk.lenn(Lc.WJ(Pk.packr(e1, os), nW, (pos - hw : U32), os))) == Q : Nat}:
  Equal.trans(Nat, Nat.add(Pk.lenn(os), Pk.lenn(Lc.WJ(Pk.packr(e1, os), nW, (pos - hw : U32), os))), P, Q, Lc.WJ.len(Pk.packr(e1, os), nW, (pos - hw : U32), os, P, hn, hOP), hPQ)

# cut: more than P bytes
def WSC.o(+os: List<&2, U32>, +P: Nat, +hl: {Nat.is_lt(P, Pk.lenn(os)) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(os), P) == False{} : Bool}:
  Nt.le.flip(P, Pk.lenn(os), Nt.lt.le1(P, Pk.lenn(os), hl))

# the window's P bytes
def WSC.t(+hw: U32, +os: List<&2, U32>, +P: Nat, +hP: {U32.to_nat(hw) == P : Nat}, +hoP: {Nat.is_lt(Pk.lenn(os), P) == False{} : Bool}) -> {U32.to_nat(hw) == Pk.lenn(Wo.tk(P, os)) : Nat}:
  Equal.trans(Nat, U32.to_nat(hw), P, Pk.lenn(Wo.tk(P, os)), hP, Equal.sym(Nat, Pk.lenn(Wo.tk(P, os)), P, Wo.tk.len(P, os, hoP)))

# Exported: cut: the last P bytes and FULT's J fill Q
def WSC.l(+hw: U32, +nW: Nat, +os: List<&2, U32>, +P: Nat, +hn: {Ob.dd(nW) == P : Nat}, +Q: Nat, +hPQ: {P == Q : Nat}, +hoP: {Nat.is_lt(Pk.lenn(os), P) == False{} : Bool})
    -> {Nat.add(Pk.lenn(Wo.tk(P, os)), Pk.lenn(Lc.WJ(Pk.packr(13n, Wo.tk(P, os)), nW, (hw - hw : U32), Wo.tk(P, os)))) == Q : Nat}:
  +hOP = Nt.le.rw(Pk.lenn(Wo.tk(P, os)), P, P, Wo.tk.len(P, os, hoP), Nt.le.refl(P))
  Equal.trans(Nat, Nat.add(Pk.lenn(Wo.tk(P, os)), Pk.lenn(Lc.WJ(Pk.packr(13n, Wo.tk(P, os)), nW, (hw - hw : U32), Wo.tk(P, os)))), P, Q, Lc.WJ.len(Pk.packr(13n, Wo.tk(P, os)), nW, (hw - hw : U32), Wo.tk(P, os), P, hn, hOP), hPQ)

# Exported: cut: the reader's invariant over the last P bytes, the rest
# moved to the history (the floor mem_floor(hist, seen), as lmove's MV.RM)
def WSC.i(+hw: U32, +seen: U32, +z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +T: List<&2, Bool>, +Q: Nat, +F: List<&2, U32>, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp,
    +hI: Ws.INV(Rr.mem_floor(pos, seen), 8n, z, I, N, eof, T, Q, F, G, os, pos, s), +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat},
    +P: Nat, +hP: {U32.to_nat(hw) == P : Nat}, +hPQ: {P == Q : Nat}, +e15: Nat, +h15: {e15 == 15n : Nat}, +hQ: {S.p2(e15) == Q : Nat}, +hoP: {Nat.is_lt(Pk.lenn(os), P) == False{} : Bool})
    -> Ws.INV(Rr.mem_floor(hw, seen), 8n, z, I, N, eof, T, Q, F, Lk.lapp(Wo.dp(P, os), G), Wo.tk(P, os), hw, s):
  +hp2 = WSC.t(hw, os, P, hP, hoP)
  +hk = Lm.TKQ(os, Q, P, hPQ, hoP)
  Gw.OSLX(Rr.mem_floor(pos, seen), Rr.mem_floor(hw, seen), 8n, z, I, N, eof, T, Q, F, G, os, pos, s, hI, P, hw, hp2, hk,
    Mf.DROPM(Ws.smod(s), os, Wo.tk(P, os), pos, hw, seen, Q, Lm4.Q15(Q, e15, h15, hQ), hp, hp2, hk, Mf.INV.m(Rr.mem_floor(pos, seen), 8n, z, I, N, eof, T, Q, F, G, os, pos, s, hI)))

# Exported: cut: the history's bytes are the same
def WSC.d(+P: Nat, +os: List<&2, U32>, +G: List<&2, U32>, +L: List<&2, U32>, +hD: {Lk.lapp(os, G) == L : List<&2, U32>}) -> {Lk.lapp(Wo.tk(P, os), Lk.lapp(Wo.dp(P, os), G)) == L : List<&2, U32>}:
  Equal.trans(List<&2, U32>, Lk.lapp(Wo.tk(P, os), Lk.lapp(Wo.dp(P, os), G)), Lk.lapp(os, G), L, Lm.HEQ(P, os, G), hD)
# --- generated by gen_lws.py: FRR at FULT's window ---

# Exported: not cut: FRR over RM's window os, J = FULT's WJ
def FRN(+K: R4.Km, +hok: {R4.isok(K) == True{} : Bool}, +out: List<&2, U32>, +z: List<&2, U32>, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +h1: {Nat.is_lt(e0, 2n) == False{} : Bool}, +e15: Nat, +h15: {e15 == 15n : Nat}, +hQ: {S.p2(e15) == Q : Nat}, +p: U32, +hp: {U32.to_nat(p) == Q : Nat}, +hp32: {p == 32768 : U32}, +e32: Nat, +h32e: {e32 == 32n : Nat}, +I: Nat, +N: Nat, +n: U32, +d: Nat, +T0: Arr.D.BT, +ev: Lg1.EV<z, I, N, n, d, Q, lim, e0, m, P, Q6>, +stop: U32, +inb: U32, +veof: Bool, +vs: U32, +mfl: U32, +eof: Bool, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +oN: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +done: List<&2, U32>, +D: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +pad: List<&2, Bool>, +B: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h6: {Nat.is_lt(6n+d, 32n) == True{} : Bool}, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hEd: {Nat.is_lt(Wr.ew(8n, eof, N), Lk.Bd(d)) == True{} : Bool}, +hI: Ws.INV(mfl, 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os, pos, Ws.SH{r, oN, fs, ps, False{}}), +hpd: {Nat.is_lt(S.blen(pad), 8n) == True{} : Bool}, +hT: {Nat.is_lt(S.blen(Gb.TM(pad, List.drop(&2, U32, z, B), z)), 128n) == False{} : Bool}, +hBz: {Nat.is_lt(Pk.lenn(z), B) == False{} : Bool}, +hIB: {Nat.is_lt(B, I) == False{} : Bool}, +htl: {List.drop(&2, U32, z, B) == BL.app(Gj.T8(R4.tc(K, tl, o), R4.ts(K, tl, o)), tl) : List<&2, U32>}, +hob: {Sp.is_bytes(o) == True{} : Bool}, +hD: {Lk.lapp(os, G) == St.onto(D, St.onto(done, [])) : List<&2, U32>}, +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, +gz: R4.NX(K, o, tl, o2), +hbn: {Nat.is_lt(U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), N) == True{} : Bool}, +hck: {Lck.okb(Pk.packr(d, Wp.win(z, I, N)), Hb.rpos(r), Hb.rbuf(r), Hb.rcnt(r)) == True{} : Bool}, +e1: Nat, +Pw: Nat, +hPh: {U32.to_nat(C.hist()) == Pw : Nat}, +hPQ: {Pw == Q : Nat}, +hOP: {Nat.is_lt(Pk.lenn(os), 1n+Pw) == True{} : Bool}, +hT0: {Tb.TW(T0, Lk.lapp(os, Lc.WJ(Pk.packr(e1, os), 8192n, (pos - C.hist() : U32), os))) == True{} : Bool}, -sx: C.Sx, +hs: {C.spec_go(True{}, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), CK.ck_q(Hb.rpos(r), Hb.rcnt(r)), n, inb, veof, vs, stop, m, e0) == sx : C.Sx}, +vt: List<&2, Lrg.Vd>, +hEdF: {Nat.is_lt(Wr.ew(8n, False{}, N), Lk.Bd(d)) == True{} : Bool}, +hV0: {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(inb), N)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}, +vc: Lrg.VC<z, Q, lim, e0, m, P, Q6, e32, I, N, n, d, inb, vt>)
    -> Lrg.RN<K, List.append(&2, U32, Lk.rev_onto(Lc.WJ(Pk.packr(e1, os), 8192n, (pos - C.hist() : U32), os), []), out), z, Q, lim, e0, m, P, Q6, T0, Lk.lapp(os, Lc.WJ(Pk.packr(e1, os), 8192n, (pos - C.hist() : U32), os)), G, List.append(&2, U32, Lk.rev_onto(Lc.WJ(Pk.packr(e1, os), 8192n, (pos - C.hist() : U32), os), []), done), D, (U32.shln(inb, 3n) + CK.ck_q(Hb.rpos(r), Hb.rcnt(r)) : U32), [], Con{Lrg.Vd{I, N, n, d, True{}, CK.ck_q(Hb.rpos(r), Hb.rcnt(r)), inb, veof, vs, stop}, vt}>:
  Lrn4.FRR(K, hok, out, z, Q, lim, e0, m, P, Q6, h1, e15, h15, hQ, p, hp, hp32, e32, h32e, I, N, n, d, T0, ev, stop, inb, veof, vs, mfl, eof, G, os, pos, r, oN, fs, ps, done, D, o, tl, o2, pad, B, hd, h2, h6, hn, hzI, hE, hEd, hI, hpd, hT, hBz, hIB, htl, hob, hD, hout, gz, hbn, hck, Lc.WJ(Pk.packr(e1, os), 8192n, (pos - C.hist() : U32), os), WSN.l(e1, os, pos, C.hist(), 8192n, Pw, HWP(Pw, hPh), Q, hPQ, hOP), hT0, sx, hs, vt, hEdF, hV0, vc)

# Exported: cut: FRR over the last P bytes of RM's window os (the rest in
# the history), J = FULT's WJ
def FRC(+K: R4.Km, +hok: {R4.isok(K) == True{} : Bool}, +out: List<&2, U32>, +z: List<&2, U32>, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +h1: {Nat.is_lt(e0, 2n) == False{} : Bool}, +e15: Nat, +h15: {e15 == 15n : Nat}, +hQ: {S.p2(e15) == Q : Nat}, +p: U32, +hp: {U32.to_nat(p) == Q : Nat}, +hp32: {p == 32768 : U32}, +e32: Nat, +h32e: {e32 == 32n : Nat}, +I: Nat, +N: Nat, +n: U32, +d: Nat, +T0: Arr.D.BT, +ev: Lg1.EV<z, I, N, n, d, Q, lim, e0, m, P, Q6>, +stop: U32, +inb: U32, +veof: Bool, +vs: U32, +eof: Bool, +G: List<&2, U32>, +os: List<&2, U32>, +r: Hb.RS, +oN: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +done: List<&2, U32>, +D: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +pad: List<&2, Bool>, +B: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h6: {Nat.is_lt(6n+d, 32n) == True{} : Bool}, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hEd: {Nat.is_lt(Wr.ew(8n, eof, N), Lk.Bd(d)) == True{} : Bool}, +seen: U32, +pos: U32, +hI: Ws.INV(Rr.mem_floor(pos, seen), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os, pos, Ws.SH{r, oN, fs, ps, False{}}), +hpo: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hpd: {Nat.is_lt(S.blen(pad), 8n) == True{} : Bool}, +hT: {Nat.is_lt(S.blen(Gb.TM(pad, List.drop(&2, U32, z, B), z)), 128n) == False{} : Bool}, +hBz: {Nat.is_lt(Pk.lenn(z), B) == False{} : Bool}, +hIB: {Nat.is_lt(B, I) == False{} : Bool}, +htl: {List.drop(&2, U32, z, B) == BL.app(Gj.T8(R4.tc(K, tl, o), R4.ts(K, tl, o)), tl) : List<&2, U32>}, +hob: {Sp.is_bytes(o) == True{} : Bool}, +hD: {Lk.lapp(os, G) == St.onto(D, St.onto(done, [])) : List<&2, U32>}, +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, +gz: R4.NX(K, o, tl, o2), +hbn: {Nat.is_lt(U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), N) == True{} : Bool}, +hck: {Lck.okb(Pk.packr(d, Wp.win(z, I, N)), Hb.rpos(r), Hb.rbuf(r), Hb.rcnt(r)) == True{} : Bool}, +Pw: Nat, +hPh: {U32.to_nat(C.hist()) == Pw : Nat}, +hPQ: {Pw == Q : Nat}, +hoP: {Nat.is_lt(Pk.lenn(os), Pw) == False{} : Bool}, +hT0: {Tb.TW(T0, Lk.lapp(Wo.tk(Pw, os), Lc.WJ(Pk.packr(13n, Wo.tk(Pw, os)), 8192n, (C.hist() - C.hist() : U32), Wo.tk(Pw, os)))) == True{} : Bool}, -sx: C.Sx, +hs: {C.spec_go(True{}, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), CK.ck_q(Hb.rpos(r), Hb.rcnt(r)), n, inb, veof, vs, stop, m, e0) == sx : C.Sx}, +vt: List<&2, Lrg.Vd>, +hEdF: {Nat.is_lt(Wr.ew(8n, False{}, N), Lk.Bd(d)) == True{} : Bool}, +hV0: {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(inb), N)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}, +vc: Lrg.VC<z, Q, lim, e0, m, P, Q6, e32, I, N, n, d, inb, vt>)
    -> Lrg.RN<K, List.append(&2, U32, Lk.rev_onto(Lc.WJ(Pk.packr(13n, Wo.tk(Pw, os)), 8192n, (C.hist() - C.hist() : U32), Wo.tk(Pw, os)), []), out), z, Q, lim, e0, m, P, Q6, T0, Lk.lapp(Wo.tk(Pw, os), Lc.WJ(Pk.packr(13n, Wo.tk(Pw, os)), 8192n, (C.hist() - C.hist() : U32), Wo.tk(Pw, os))), Lk.lapp(Wo.dp(Pw, os), G), List.append(&2, U32, Lk.rev_onto(Lc.WJ(Pk.packr(13n, Wo.tk(Pw, os)), 8192n, (C.hist() - C.hist() : U32), Wo.tk(Pw, os)), []), done), D, (U32.shln(inb, 3n) + CK.ck_q(Hb.rpos(r), Hb.rcnt(r)) : U32), [], Con{Lrg.Vd{I, N, n, d, True{}, CK.ck_q(Hb.rpos(r), Hb.rcnt(r)), inb, veof, vs, stop}, vt}>:
  Lrn4.FRR(K, hok, out, z, Q, lim, e0, m, P, Q6, h1, e15, h15, hQ, p, hp, hp32, e32, h32e, I, N, n, d, T0, ev, stop, inb, veof, vs, Rr.mem_floor(C.hist(), seen), eof, Lk.lapp(Wo.dp(Pw, os), G), Wo.tk(Pw, os), C.hist(), r, oN, fs, ps, done, D, o, tl, o2, pad, B, hd, h2, h6, hn, hzI, hE, hEd, WSC.i(C.hist(), seen, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os, pos, Ws.SH{r, oN, fs, ps, False{}}, hI, hpo, Pw, hPh, hPQ, e15, h15, hQ, hoP), hpd, hT, hBz, hIB, htl, hob, WSC.d(Pw, os, G, St.onto(D, St.onto(done, [])), hD), hout, gz, hbn, hck, Lc.WJ(Pk.packr(13n, Wo.tk(Pw, os)), 8192n, (C.hist() - C.hist() : U32), Wo.tk(Pw, os)), WSC.l(C.hist(), 8192n, os, Pw, HWP(Pw, hPh), Q, hPQ, hoP), hT0, sx, hs, vt, hEdF, hV0, vc)
