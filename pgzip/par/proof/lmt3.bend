# The region from the chain's key (PAR-PLAN.md 10): lmt1's MTK (MT at the
# key's restart snapshot, the window os then J filled to Q bytes) is lft's
# SPGK's MT at k = ck_q (so its b, j are ck_b, ck_j): the region spec_go
# finds from the key is SG over the window W0 = os ++ J.
import Base
import ../../../byte-words/lists.bend as BL
import ../../../deflate/SPEC.bend as Sp
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/stream.bend as St
import ../../../deflate/proof/hblock.bend as Hb
import ../../../deflate/proof/wput.bend as Wp
import ../../../deflate/proof/wrun.bend as Wr
import ../../../deflate/proof/wstep.bend as Ws
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../gzip-frame/proof/gsb.bend as Gb
import ../../../gzip-frame/proof/gsj.bend as Gj
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/lists.bend as Lk
import ../chain.bend as C
import ../../chk.bend as CK
import ./lgr.bend as Lg1
import ./ltab.bend as Tb
import ./lchk.bend as Lck
import ./lft.bend as Lft
import ./lmt1.bend as Lm1

# Exported: the chain's member state at a block head whose buffer check
# passed, the key's byte in the view, the window os then J (Q bytes): the
# region from its key ck_q
def MTS(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +ev: Lg1.EV<z, I, N, n, d, Q, lim, e0, m, P, Q6>, +h1: {Nat.is_lt(e0, 2n) == False{} : Bool}, +stop: U32, +inb: U32, +veof: Bool, +vs: U32,
    +mfl: U32, +eof: Bool, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +oN: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +done: List<&2, U32>, +D: List<&2, U32>,
    +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +pad: List<&2, Bool>, +B: Nat,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h6: {Nat.is_lt(6n+d, 32n) == True{} : Bool}, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hEd: {Nat.is_lt(Wr.ew(8n, eof, N), Lk.Bd(d)) == True{} : Bool}, +hQ: {S.p2(15n) == Q : Nat},
    +hI: Ws.INV(mfl, 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os, pos, Ws.SH{r, oN, fs, ps, False{}}),
    +hpd: {Nat.is_lt(S.blen(pad), 8n) == True{} : Bool}, +hT: {Nat.is_lt(S.blen(Gb.TM(pad, List.drop(&2, U32, z, B), z)), 128n) == False{} : Bool}, +hBz: {Nat.is_lt(Pk.lenn(z), B) == False{} : Bool}, +hIB: {Nat.is_lt(B, I) == False{} : Bool},
    +htl: {List.drop(&2, U32, z, B) == BL.app(Gj.T8(R4.tc(K, tl, o), R4.ts(K, tl, o)), tl) : List<&2, U32>}, +hob: {Sp.is_bytes(o) == True{} : Bool}, +hD: {Lk.lapp(os, G) == St.onto(D, St.onto(done, [])) : List<&2, U32>},
    +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, +gz: R4.NX(K, o, tl, o2),
    +hbn: {Nat.is_lt(U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), N) == True{} : Bool}, +hck: {Lck.okb(Pk.packr(d, Wp.win(z, I, N)), Hb.rpos(r), Hb.rbuf(r), Hb.rcnt(r)) == True{} : Bool},
    +J: List<&2, U32>, +hl: {Nat.add(Pk.lenn(os), Pk.lenn(J)) == Q : Nat}, +hT0: {Tb.TW(T0, Lk.lapp(os, J)) == True{} : Bool})
    -> Lft.SG<K, List.append(&2, U32, Lk.rev_onto(J, []), out), z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, Lk.lapp(os, J), G, List.append(&2, U32, Lk.rev_onto(J, []), done), D, n, inb, veof, vs, (U32.shln(inb, 3n) + CK.ck_q(Hb.rpos(r), Hb.rcnt(r)) : U32), C.spec_go(True{}, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), CK.ck_q(Hb.rpos(r), Hb.rcnt(r)), n, inb, veof, vs, stop, m, e0)>:
  +hW0 = Equal.trans(Nat, Pk.lenn(Lk.lapp(os, J)), Nat.add(Pk.lenn(os), Pk.lenn(J)), Q, Lm1.LLEN(os, J), hl)
  Lft.SPGK(K, List.append(&2, U32, Lk.rev_onto(J, []), out), z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, Lk.lapp(os, J), G, List.append(&2, U32, Lk.rev_onto(J, []), done), D, ev, h1, stop, CK.ck_q(Hb.rpos(r), Hb.rcnt(r)), inb, veof, vs, hW0, hT0,
    CK.ck_b(Hb.rpos(r), Hb.rcnt(r)), CK.ck_j(Hb.rpos(r), Hb.rcnt(r)), {==}, {==}, hbn, oN, fs, ps,
    Lm1.MTK(K, out, z, I, N, n, d, Q, mfl, eof, G, os, pos, r, oN, fs, ps, done, D, o, tl, o2, pad, B, hd, h2, h6, hn, hzI, hE, hEd, hQ, hI, hpd, hT, hBz, hIB, htl, hob, hD, hout, gz, hbn, hck, J, hl))
