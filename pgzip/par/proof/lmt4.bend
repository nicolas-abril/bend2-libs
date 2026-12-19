# lmt1's MTK and lmt3's MTS (and H32) with no closed 2^15 in their
# contexts: the window's size p is a parameter (U32.to_nat(p) == Q) and
# 2^15 is p2(e15) with e15 == 15n. The checker prints an error's context
# and types in strong normal form, where U32.to_nat(32768) or p2(15n) is a
# numeral 32768 deep: a wrong use then overflowed its stack; now it is
# rejected with a type error.
import Base
import ../../../deflate/SPEC.bend as Sp
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/stream.bend as St
import ../../../deflate/proof/hblock.bend as Hb
import ../../../deflate/proof/wput.bend as Wp
import ../../../deflate/proof/whuf.bend as Wh
import ../../../deflate/proof/wrun.bend as Wr
import ../../../deflate/proof/wstep.bend as Ws
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../gzip-frame/proof/gsb.bend as Gb
import ../../../gzip-frame/proof/gsj.bend as Gj
import ../../../gzip-frame/proof/gmf.bend as Mf
import ../../../byte-words/lists.bend as BL
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../../chk.bend as CK
import ../../proof/aseg.bend as As
import ./lgr.bend as Lg1
import ./linvx.bend as Lix
import ./lchk.bend as Lck
import ./lkey.bend as Lky
import ./lmk.bend as Lmk
import ./lmt1.bend as Lm1
import ../../../deflate/proof/hufflens.bend as Hl
import ../chain.bend as C
import ./ltab.bend as Tb
import ./lft.bend as Lft


# 2^15 from a variable exponent that is 15 (the proof of 15 stays small
# in the checker's messages, unlike 2^15 itself)
def Q15(+Q: Nat, +e15: Nat, +h15: {e15 == 15n : Nat}, +hQ: {S.p2(e15) == Q : Nat}) -> {S.p2(15n) == Q : Nat}:
  Equal.trans(Nat, S.p2(15n), S.p2(e15), Q, Equal.cong(Nat, Nat, k => S.p2(k), 15n, e15, Equal.sym(Nat, e15, 15n, h15)), hQ)

# Exported: lmt1's H32 with no literal: a word p that is 2^e (e < 32) is
# p2(e) as a number (the caller passes p = 32768, e = 15 and {==})
def H32P(+Q: Nat, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +hQ: {S.p2(e) == Q : Nat}, +p: U32, +hp: {p == Arr.AR.A.pow(e) : U32}) -> {U32.to_nat(p) == Q : Nat}:
  %Equal.sym(U32, p, Arr.AR.A.pow(e), hp) : {U32.to_nat(_) == Q : Nat}
  Equal.trans(Nat, U32.to_nat(Arr.AR.A.pow(e)), Arr.AR.P2(e), Q, Arr.AR.pow.val(e, he), Equal.trans(Nat, Arr.AR.P2(e), S.p2(e), Q, Hl.PP(e), hQ))

# Exported: MTK at the window's size p
def MTKP(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +mfl: U32, +eof: Bool, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +oN: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +done: List<&2, U32>, +D: List<&2, U32>,
    +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +pad: List<&2, Bool>, +B: Nat,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h6: {Nat.is_lt(6n+d, 32n) == True{} : Bool}, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hEd: {Nat.is_lt(Wr.ew(8n, eof, N), Lk.Bd(d)) == True{} : Bool}, +e15: Nat, +h15: {e15 == 15n : Nat}, +hQ: {S.p2(e15) == Q : Nat},
    +hI: Ws.INV(mfl, 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os, pos, Ws.SH{r, oN, fs, ps, False{}}),
    +hpd: {Nat.is_lt(S.blen(pad), 8n) == True{} : Bool}, +hT: {Nat.is_lt(S.blen(Gb.TM(pad, List.drop(&2, U32, z, B), z)), 128n) == False{} : Bool}, +hBz: {Nat.is_lt(Pk.lenn(z), B) == False{} : Bool}, +hIB: {Nat.is_lt(B, I) == False{} : Bool},
    +htl: {List.drop(&2, U32, z, B) == BL.app(Gj.T8(R4.tc(K, tl, o), R4.ts(K, tl, o)), tl) : List<&2, U32>}, +hob: {Sp.is_bytes(o) == True{} : Bool}, +hD: {Lk.lapp(os, G) == St.onto(D, St.onto(done, [])) : List<&2, U32>},
    +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, +gz: R4.NX(K, o, tl, o2),
    +hbn: {Nat.is_lt(U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), N) == True{} : Bool}, +hck: {Lck.okb(Pk.packr(d, Wp.win(z, I, N)), Hb.rpos(r), Hb.rbuf(r), Hb.rcnt(r)) == True{} : Bool},
    +J: List<&2, U32>, +hl: {Nat.add(Pk.lenn(os), Pk.lenn(J)) == Q : Nat}, +p: U32, +hp: {U32.to_nat(p) == Q : Nat})
    -> Lg1.MT<K, List.append(&2, U32, Lk.rev_onto(J, []), out), z, I, N, Q, G, Lk.lapp(os, J), p, Ws.SH{Lm1.rk(z, I, N, r), oN, fs, ps, False{}}, List.append(&2, U32, Lk.rev_onto(J, []), done), D>:
  +T = Gb.TM(pad, List.drop(&2, U32, z, B), z)
  +F = St.onto(o, St.onto(done, []))
  +i1 = Lck.RESTB(mfl, 8n, {==}, z, I, N, d, eof, Q, T, F, G, os, pos, r, oN, fs, ps, hd, h2, h6, hzI, hE, hEd, n, hn, hT, hI, hbn, hck)
  +i2 = Mf.INV.z(mfl, 8n, z, I, N, eof, T, Q, Q15(Q, e15, h15, hQ), F, G, os, pos, Ws.SH{Lm1.rk(z, I, N, r), oN, fs, ps, False{}}, i1)
  +i3 = Lm1.INVF(0, 8n, z, I, N, eof, T, Q, F, G, os, pos, Lm1.rk(z, I, N, r), oN, fs, ps, False{}, Nt.lt.nsucc(U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), N, hbn), i2)
  Lm1.MTW(K, out, z, I, N, Q, G, os, pos, p, Lm1.rk(z, I, N, r), oN, fs, ps, False{}, done, D, J, hl, hp, Lg1.MT{o, tl, o2, pad, B, i3, hpd, hT, hBz, hIB, htl, hob, hD, hout, gz, Lmk.RKM(CK.ck_b(Hb.rpos(r), Hb.rcnt(r)), CK.ck_j(Hb.rpos(r), Hb.rcnt(r)), Pk.Sp(Wp.win(z, I, N), U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r)))), Lky.DEC8L(CK.ck_q(Hb.rpos(r), Hb.rcnt(r))))})

# Exported: MTS at the window's size p, spec_go's region sx
def MTSP(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +ev: Lg1.EV<z, I, N, n, d, Q, lim, e0, m, P, Q6>, +h1: {Nat.is_lt(e0, 2n) == False{} : Bool}, +stop: U32, +inb: U32, +veof: Bool, +vs: U32,
    +mfl: U32, +eof: Bool, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +oN: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +done: List<&2, U32>, +D: List<&2, U32>,
    +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +pad: List<&2, Bool>, +B: Nat,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h6: {Nat.is_lt(6n+d, 32n) == True{} : Bool}, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hEd: {Nat.is_lt(Wr.ew(8n, eof, N), Lk.Bd(d)) == True{} : Bool}, +e15: Nat, +h15: {e15 == 15n : Nat}, +hQ: {S.p2(e15) == Q : Nat},
    +hI: Ws.INV(mfl, 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os, pos, Ws.SH{r, oN, fs, ps, False{}}),
    +hpd: {Nat.is_lt(S.blen(pad), 8n) == True{} : Bool}, +hT: {Nat.is_lt(S.blen(Gb.TM(pad, List.drop(&2, U32, z, B), z)), 128n) == False{} : Bool}, +hBz: {Nat.is_lt(Pk.lenn(z), B) == False{} : Bool}, +hIB: {Nat.is_lt(B, I) == False{} : Bool},
    +htl: {List.drop(&2, U32, z, B) == BL.app(Gj.T8(R4.tc(K, tl, o), R4.ts(K, tl, o)), tl) : List<&2, U32>}, +hob: {Sp.is_bytes(o) == True{} : Bool}, +hD: {Lk.lapp(os, G) == St.onto(D, St.onto(done, [])) : List<&2, U32>},
    +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, +gz: R4.NX(K, o, tl, o2),
    +hbn: {Nat.is_lt(U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), N) == True{} : Bool}, +hck: {Lck.okb(Pk.packr(d, Wp.win(z, I, N)), Hb.rpos(r), Hb.rbuf(r), Hb.rcnt(r)) == True{} : Bool},
    +J: List<&2, U32>, +hl: {Nat.add(Pk.lenn(os), Pk.lenn(J)) == Q : Nat}, +hT0: {Tb.TW(T0, Lk.lapp(os, J)) == True{} : Bool}, +p: U32, +hp: {U32.to_nat(p) == Q : Nat}, +hp32: {p == 32768 : U32}, -sx: C.Sx, +hs: {C.spec_go(True{}, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), CK.ck_q(Hb.rpos(r), Hb.rcnt(r)), n, inb, veof, vs, stop, m, e0) == sx : C.Sx})
    -> Lft.SG<K, List.append(&2, U32, Lk.rev_onto(J, []), out), z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, Lk.lapp(os, J), G, List.append(&2, U32, Lk.rev_onto(J, []), done), D, n, inb, veof, vs, (U32.shln(inb, 3n) + CK.ck_q(Hb.rpos(r), Hb.rcnt(r)) : U32), sx>:
  %hs : Lft.SG<K, List.append(&2, U32, Lk.rev_onto(J, []), out), z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, Lk.lapp(os, J), G, List.append(&2, U32, Lk.rev_onto(J, []), done), D, n, inb, veof, vs, (U32.shln(inb, 3n) + CK.ck_q(Hb.rpos(r), Hb.rcnt(r)) : U32), _>
  +hW0 = Equal.trans(Nat, Pk.lenn(Lk.lapp(os, J)), Nat.add(Pk.lenn(os), Pk.lenn(J)), Q, Lm1.LLEN(os, J), hl)
  Lft.SPGK(K, List.append(&2, U32, Lk.rev_onto(J, []), out), z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, Lk.lapp(os, J), G, List.append(&2, U32, Lk.rev_onto(J, []), done), D, ev, h1, stop, CK.ck_q(Hb.rpos(r), Hb.rcnt(r)), inb, veof, vs, hW0, hT0,
    CK.ck_b(Hb.rpos(r), Hb.rcnt(r)), CK.ck_j(Hb.rpos(r), Hb.rcnt(r)), {==}, {==}, hbn, oN, fs, ps,
    (%hp32 : Lg1.MT<K, List.append(&2, U32, Lk.rev_onto(J, []), out), z, I, N, Q, G, Lk.lapp(os, J), _, Ws.SH{Lm1.rk(z, I, N, r), oN, fs, ps, False{}}, List.append(&2, U32, Lk.rev_onto(J, []), done), D>; MTKP(K, out, z, I, N, n, d, Q, mfl, eof, G, os, pos, r, oN, fs, ps, done, D, o, tl, o2, pad, B, hd, h2, h6, hn, hzI, hE, hEd, e15, h15, hQ, hI, hpd, hT, hBz, hIB, htl, hob, hD, hout, gz, hbn, hck, J, hl, p, hp)))
