# lok's SPGO fed by lnx3's NXS and lmt4's MTSP (PAR-PLAN.md 10, item 2):
# in the mode KOk the next region (NXO) and the first region (MTSO) that
# spec_go finds are good, lok's GO.
import Base
import ../../../byte-words/lists.bend as BL
import ../../../deflate/SPEC.bend as Sp
import ../../../deflate/proof/cs2.bend as C2
import ../../../deflate/proof/hblock.bend as Hb
import ../../../deflate/proof/hufflens.bend as Hl
import ../../../deflate/proof/reader.bend as Rd
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/stream.bend as St
import ../../../deflate/proof/whuf.bend as Wh
import ../../../deflate/proof/wout.bend as Wo
import ../../../deflate/proof/wput.bend as Wp
import ../../../deflate/proof/wrun.bend as Wr
import ../../../deflate/proof/wstep.bend as Ws
import ../../../gzip-frame/proof/gmf.bend as Mf
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../gzip-frame/proof/gsb.bend as Gb
import ../../../gzip-frame/proof/gsj.bend as Gj
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/packed.bend as Pk
import ../../chk.bend as CK
import ../../proof/aseg.bend as As
import ../chain.bend as C
import ./lchk.bend as Lck
import ./lft.bend as Lft
import ./lgr.bend as Lg1
import ./linvx.bend as Lix
import ./lkey.bend as Lky
import ./lmt1.bend as Lm1
import ./lnx2.bend as Lx2
import ./ltab.bend as Tb
import ./lnx3.bend as Lx3
import ./lmt4.bend as Lm4
import ./lok.bend as Ok

# Exported: lnx3's NXS, the region good
def NXO(+K: R4.Km, +hok: {R4.isok(K) == True{} : Bool}, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +oN: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +done: List<&2, U32>, +D: List<&2, U32>,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h6: {Nat.is_lt(6n+d, 32n) == True{} : Bool}, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hEd: {Nat.is_lt(Wr.ew(8n, False{}, N), Lk.Bd(d)) == True{} : Bool}, +hNd: {Nat.is_lt(N, Lk.Bd(d)) == True{} : Bool}, +e15: Nat, +h15: {e15 == 15n : Nat}, +hQ: {S.p2(e15) == Q : Nat},
    +hbn: {Nat.is_lt(U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), N) == True{} : Bool}, +hck: {Lck.okb(Pk.packr(d, Wp.win(z, I, N)), Hb.rpos(r), Hb.rbuf(r), Hb.rcnt(r)) == True{} : Bool},
    +hB: {Nat.is_lt(Pk.lenn(os), Q) == False{} : Bool}, +p: U32, +hp: {U32.to_nat(p) == Q : Nat}, +hp32: {p == 32768 : U32},
    +Sx: Nat, +N2: Nat, +sw: U32, +hs: {U32.to_nat(sw) == Sx : Nat}, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool},
    +hq: {Nat.is_lt(Hb.rP(Lm1.rk(z, I, N, r)), Nat.add(C2.halfk(3n, Hb.rC(Lm1.rk(z, I, N, r))), Sx)) == False{} : Bool},
    +hge: {Nat.is_lt(U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), Sx) == False{} : Bool}, +hb2: {Nat.is_lt(Nat.sub(U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), Sx), N2) == True{} : Bool}, +e32: Nat, +h32e: {e32 == 32n : Nat}, +h32: {Nat.is_lt(Nat.add(U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), 1n), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +n2: U32, +d2: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +ev2: Lg1.EV<z, Nat.add(I, Sx), N2, n2, d2, Q, lim, e0, m, P, Q6>, +h1: {Nat.is_lt(e0, 2n) == False{} : Bool}, +stop: U32,
    +inb: U32, +inb2: U32, +eof2: Bool, +vs2: U32, +k2: U32, +hT0: {Tb.TW(T0, Lk.lapp(Wo.tk(Q, os), [])) == True{} : Bool},
    +hk: {U32.is_eq(((inb2 << 3n) + k2 : U32), (((Hb.rpos(r) + inb) << 3n) - Hb.rcnt(r) : U32)) == True{} : Bool},
    +hI2: {U32.to_nat(inb2) == Nat.add(U32.to_nat(inb), U32.to_nat(sw)) : Nat},
    +hX: {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(Hb.rpos(r)), U32.to_nat(inb))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hX2: {Nat.is_lt(Rd.e8(U32.to_nat(inb2)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +mt: Lg1.MT<K, out, z, I, N, Q, G, os, pos, Ws.SH{r, oN, fs, ps, False{}}, done, D>)
    -> Ok.GO<K, out, z, Nat.add(I, Sx), N2, n2, d2, Q, lim, e0, m, P, Q6, T0, Lk.lapp(Wo.tk(Q, os), []), Lk.lapp(Wo.dp(Q, os), G), done, D, n2, inb2, eof2, vs2, (U32.shln(inb2, 3n) + k2 : U32), C.spec_go(True{}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), k2, n2, inb2, eof2, vs2, stop, m, e0)>:
  +bp = Hb.rpos(r)
  +cnt = Hb.rcnt(r)
  +cb = CK.ck_b(bp, cnt)
  +cj = CK.ck_j(bp, cnt)
  +b2 = (cb - sw : U32)
  +I2 = Nat.add(I, Sx)
  +hgs = Equal.trans(Bool, Nat.is_lt(U32.to_nat(cb), U32.to_nat(sw)), Nat.is_lt(U32.to_nat(cb), Sx), False{}, Equal.cong(Nat, Bool, v => Nat.is_lt(U32.to_nat(cb), v), U32.to_nat(sw), Sx, hs), hge)
  +hQC = Lx3.QCM(K, out, z, I, N, d, Q, G, os, pos, r, oN, fs, ps, done, D, h6, hNd, hbn, mt)
  +hkb = Lky.KEYB(inb, inb2, sw, k2, bp, cnt, e32, h32e, hk, hI2, hX, hX2, hQC, hgs)
  +hkj = Lky.KEYJ(inb, inb2, sw, k2, bp, cnt, e32, h32e, hk, hI2, hX, hX2, hQC, hgs)
  +eb2 = Equal.trans(Nat, U32.to_nat(b2), Nat.sub(U32.to_nat(cb), U32.to_nat(sw)), Nat.sub(U32.to_nat(cb), Sx), Arr.BP.U.sub(cb, sw, hgs), Equal.cong(Nat, Nat, v => Nat.sub(U32.to_nat(cb), v), U32.to_nat(sw), Sx, hs))
  +hbn2 = Nt.lt.rw(U32.to_nat(b2), Nat.sub(U32.to_nat(cb), Sx), N2, eb2, hb2)
  Ok.SPGO(K, hok, out, z, I2, N2, n2, d2, Q, lim, e0, m, P, Q6, T0, Lk.lapp(Wo.tk(Q, os), []), Lk.lapp(Wo.dp(Q, os), G), done, D, ev2, h1, stop, k2, inb2, eof2, vs2, Lx3.W0L(Q, os, hB), hT0, b2, cj, hkb, hkj, hbn2, oN, fs, ps,
    (%hp32 : Lg1.MT<K, out, z, I2, N2, Q, Lk.lapp(Wo.dp(Q, os), G), Lk.lapp(Wo.tk(Q, os), []), _, Ws.SH{As.r0(b2, U32.to_nat(b2), cj, U32.to_nat((8 - cj : U32)), Pk.Sp(Wp.win(z, I2, N2), U32.to_nat(b2))), oN, fs, ps, False{}}, done, D>;
     Lx2.MTX(K, out, z, I, N, n, d, Q, G, os, pos, r, oN, fs, ps, done, D, hd, h2, h6, hn, hzI, hEd, e15, h15, hQ, hbn, hck, hB, p, hp, Sx, N2, sw, hs, hN, hq, hge, hb2, e32, h32e, h32, mt)))

# Exported: lmt4's MTSP, the region good
def MTSO(+K: R4.Km, +hok: {R4.isok(K) == True{} : Bool}, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +ev: Lg1.EV<z, I, N, n, d, Q, lim, e0, m, P, Q6>, +h1: {Nat.is_lt(e0, 2n) == False{} : Bool}, +stop: U32, +inb: U32, +veof: Bool, +vs: U32,
    +mfl: U32, +eof: Bool, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +oN: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +done: List<&2, U32>, +D: List<&2, U32>,
    +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +pad: List<&2, Bool>, +B: Nat,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h6: {Nat.is_lt(6n+d, 32n) == True{} : Bool}, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hEd: {Nat.is_lt(Wr.ew(8n, eof, N), Lk.Bd(d)) == True{} : Bool}, +e15: Nat, +h15: {e15 == 15n : Nat}, +hQ: {S.p2(e15) == Q : Nat},
    +hI: Ws.INV(mfl, 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os, pos, Ws.SH{r, oN, fs, ps, False{}}),
    +hpd: {Nat.is_lt(S.blen(pad), 8n) == True{} : Bool}, +hT: {Nat.is_lt(S.blen(Gb.TM(pad, List.drop(&2, U32, z, B), z)), 128n) == False{} : Bool}, +hBz: {Nat.is_lt(Pk.lenn(z), B) == False{} : Bool}, +hIB: {Nat.is_lt(B, I) == False{} : Bool},
    +htl: {List.drop(&2, U32, z, B) == BL.app(Gj.T8(R4.tc(K, tl, o), R4.ts(K, tl, o)), tl) : List<&2, U32>}, +hob: {Sp.is_bytes(o) == True{} : Bool}, +hD: {Lk.lapp(os, G) == St.onto(D, St.onto(done, [])) : List<&2, U32>},
    +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, +gz: R4.NX(K, o, tl, o2),
    +hbn: {Nat.is_lt(U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), N) == True{} : Bool}, +hck: {Lck.okb(Pk.packr(d, Wp.win(z, I, N)), Hb.rpos(r), Hb.rbuf(r), Hb.rcnt(r)) == True{} : Bool},
    +J: List<&2, U32>, +hl: {Nat.add(Pk.lenn(os), Pk.lenn(J)) == Q : Nat}, +hT0: {Tb.TW(T0, Lk.lapp(os, J)) == True{} : Bool}, +p: U32, +hp: {U32.to_nat(p) == Q : Nat}, +hp32: {p == 32768 : U32}, -sx: C.Sx, +hs: {C.spec_go(True{}, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), CK.ck_q(Hb.rpos(r), Hb.rcnt(r)), n, inb, veof, vs, stop, m, e0) == sx : C.Sx})
    -> Ok.GO<K, List.append(&2, U32, Lk.rev_onto(J, []), out), z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, Lk.lapp(os, J), G, List.append(&2, U32, Lk.rev_onto(J, []), done), D, n, inb, veof, vs, (U32.shln(inb, 3n) + CK.ck_q(Hb.rpos(r), Hb.rcnt(r)) : U32), sx>:
  %hs : Ok.GO<K, List.append(&2, U32, Lk.rev_onto(J, []), out), z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, Lk.lapp(os, J), G, List.append(&2, U32, Lk.rev_onto(J, []), done), D, n, inb, veof, vs, (U32.shln(inb, 3n) + CK.ck_q(Hb.rpos(r), Hb.rcnt(r)) : U32), _>
  +hW0 = Equal.trans(Nat, Pk.lenn(Lk.lapp(os, J)), Nat.add(Pk.lenn(os), Pk.lenn(J)), Q, Lm1.LLEN(os, J), hl)
  Ok.SPGO(K, hok, List.append(&2, U32, Lk.rev_onto(J, []), out), z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, Lk.lapp(os, J), G, List.append(&2, U32, Lk.rev_onto(J, []), done), D, ev, h1, stop, CK.ck_q(Hb.rpos(r), Hb.rcnt(r)), inb, veof, vs, hW0, hT0,
    CK.ck_b(Hb.rpos(r), Hb.rcnt(r)), CK.ck_j(Hb.rpos(r), Hb.rcnt(r)), {==}, {==}, hbn, oN, fs, ps,
    (%hp32 : Lg1.MT<K, List.append(&2, U32, Lk.rev_onto(J, []), out), z, I, N, Q, G, Lk.lapp(os, J), _, Ws.SH{Lm1.rk(z, I, N, r), oN, fs, ps, False{}}, List.append(&2, U32, Lk.rev_onto(J, []), done), D>; Lm4.MTKP(K, out, z, I, N, n, d, Q, mfl, eof, G, os, pos, r, oN, fs, ps, done, D, o, tl, o2, pad, B, hd, h2, h6, hn, hzI, hE, hEd, e15, h15, hQ, hI, hpd, hT, hBz, hIB, htl, hob, hD, hout, gz, hbn, hck, J, hl, p, hp)))
