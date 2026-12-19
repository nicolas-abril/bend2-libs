# The next region read from its key (PAR-PLAN.md 10, item 1): lnx2's MTX
# (MT in the next view at the moved restart snapshot) and lkey's KEYB/KEYJ
# (a hit: the next region's key word k2 is that snapshot's byte and bit)
# fed to lft's SPGK at k2 with the window size 32768: the region spec_go
# finds in the next view is lft's SG over the window's last Q bytes.
# QCM: the end reader's key does not wrap (lchk's QV from MT's INV).
import Base
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/stream.bend as St
import ../../../deflate/proof/reader.bend as Rd
import ../../../deflate/proof/hblock.bend as Hb
import ../../../deflate/proof/wput.bend as Wp
import ../../../deflate/proof/wrun.bend as Wr
import ../../../deflate/proof/wstep.bend as Ws
import ../../../deflate/proof/wout.bend as Wo
import ../../../deflate/proof/cs2.bend as C2
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../gzip-frame/proof/gsb.bend as Gb
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../../chk.bend as CK
import ../../proof/aseg.bend as As
import ../chain.bend as C
import ./lgr.bend as Lg1
import ./lchk.bend as Lck
import ./lmt1.bend as Lm1
import ./ltab.bend as Tb
import ./lft.bend as Lft
import ./lnx2.bend as Lx2
import ./lkey.bend as Lky

# The end reader's key does not wrap
# -----------------------------------

# Exported: from lgr's MT at a region's end (the key's byte in the view)
def QCM(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +d: Nat, +Q: Nat, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +oN: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +done: List<&2, U32>, +D: List<&2, U32>,
    +h6: {Nat.is_lt(6n+d, 32n) == True{} : Bool}, +hNd: {Nat.is_lt(N, Lk.Bd(d)) == True{} : Bool}, +hbn: {Nat.is_lt(U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), N) == True{} : Bool},
    mt: Lg1.MT<K, out, z, I, N, Q, G, os, pos, Ws.SH{r, oN, fs, ps, False{}}, done, D>)
    -> {Nat.add(U32.to_nat(CK.ck_q(Hb.rpos(r), Hb.rcnt(r))), U32.to_nat(Hb.rcnt(r))) == Rd.e8(U32.to_nat(Hb.rpos(r))) : Nat}:
  match mt:
    case Lg1.MT{+o, +tl, +o2, +pad, +B, +hI, +hpd, +hT, +hBz, +hIB, +htl, +hob, +hD, +hout, +gz, +hxm}:
      Lky.QCM.i(z, I, N, d, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os, pos, r, oN, fs, ps, h6, hNd, hbn, hI)

# The next region
# ---------------

def W0L(+Q: Nat, +os: List<&2, U32>, +hB: {Nat.is_lt(Pk.lenn(os), Q) == False{} : Bool}) -> {Pk.lenn(Lk.lapp(Wo.tk(Q, os), [])) == Q : Nat}:
  Equal.trans(Nat, Pk.lenn(Lk.lapp(Wo.tk(Q, os), [])), Nat.add(Pk.lenn(Wo.tk(Q, os)), 0n), Q, Lm1.LLEN(Wo.tk(Q, os), []),
    Equal.trans(Nat, Nat.add(Pk.lenn(Wo.tk(Q, os)), 0n), Pk.lenn(Wo.tk(Q, os)), Q, Arr.C4.Nat.add_zero(Pk.lenn(Wo.tk(Q, os))), Wo.tk.len(Q, os, hB)))

# Exported: a region's end reader (block head, not last, MT over the
# chunk's bytes os, at least Q of them, the buffer check passed) and the
# next region taken at the chain's key xq: what spec_go found from the
# next region's key word k2 in its view (Sx bytes on) is lft's SG over
# the window's last Q bytes. The view facts (hq, hge, hb2, h32, hI2, hX,
# hX2, hN) and the table's (hT0) are hypotheses.
def NXS(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +oN: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +done: List<&2, U32>, +D: List<&2, U32>,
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
    -> Lft.SG<K, out, z, Nat.add(I, Sx), N2, n2, d2, Q, lim, e0, m, P, Q6, T0, Lk.lapp(Wo.tk(Q, os), []), Lk.lapp(Wo.dp(Q, os), G), done, D, n2, inb2, eof2, vs2, (U32.shln(inb2, 3n) + k2 : U32), C.spec_go(True{}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), k2, n2, inb2, eof2, vs2, stop, m, e0)>:
  +bp = Hb.rpos(r)
  +cnt = Hb.rcnt(r)
  +cb = CK.ck_b(bp, cnt)
  +cj = CK.ck_j(bp, cnt)
  +b2 = (cb - sw : U32)
  +I2 = Nat.add(I, Sx)
  +hgs = Equal.trans(Bool, Nat.is_lt(U32.to_nat(cb), U32.to_nat(sw)), Nat.is_lt(U32.to_nat(cb), Sx), False{}, Equal.cong(Nat, Bool, v => Nat.is_lt(U32.to_nat(cb), v), U32.to_nat(sw), Sx, hs), hge)
  +hQC = QCM(K, out, z, I, N, d, Q, G, os, pos, r, oN, fs, ps, done, D, h6, hNd, hbn, mt)
  +hkb = Lky.KEYB(inb, inb2, sw, k2, bp, cnt, e32, h32e, hk, hI2, hX, hX2, hQC, hgs)
  +hkj = Lky.KEYJ(inb, inb2, sw, k2, bp, cnt, e32, h32e, hk, hI2, hX, hX2, hQC, hgs)
  +eb2 = Equal.trans(Nat, U32.to_nat(b2), Nat.sub(U32.to_nat(cb), U32.to_nat(sw)), Nat.sub(U32.to_nat(cb), Sx), Arr.BP.U.sub(cb, sw, hgs), Equal.cong(Nat, Nat, v => Nat.sub(U32.to_nat(cb), v), U32.to_nat(sw), Sx, hs))
  +hbn2 = Nt.lt.rw(U32.to_nat(b2), Nat.sub(U32.to_nat(cb), Sx), N2, eb2, hb2)
  Lft.SPGK(K, out, z, I2, N2, n2, d2, Q, lim, e0, m, P, Q6, T0, Lk.lapp(Wo.tk(Q, os), []), Lk.lapp(Wo.dp(Q, os), G), done, D, ev2, h1, stop, k2, inb2, eof2, vs2, W0L(Q, os, hB), hT0, b2, cj, hkb, hkj, hbn2, oN, fs, ps,
    (%hp32 : Lg1.MT<K, out, z, I2, N2, Q, Lk.lapp(Wo.dp(Q, os), G), Lk.lapp(Wo.tk(Q, os), []), _, Ws.SH{As.r0(b2, U32.to_nat(b2), cj, U32.to_nat((8 - cj : U32)), Pk.Sp(Wp.win(z, I2, N2), U32.to_nat(b2))), oN, fs, ps, False{}}, done, D>;
     Lx2.MTX(K, out, z, I, N, n, d, Q, G, os, pos, r, oN, fs, ps, done, D, hd, h2, h6, hn, hzI, hEd, e15, h15, hQ, hbn, hck, hB, p, hp, Sx, N2, sw, hs, hN, hq, hge, hb2, e32, h32e, h32, mt)))
