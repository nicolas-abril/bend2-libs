# Step 11's lemma for lrg, its use (PAR-PLAN.md 10): lrs2's NRJ with the
# view facts in place of vf. The key's byte is in the region's own view
# when the end reader holds bits (lvf's HBN, then lnx2's MTX); with no
# bits it may be the view's end, and the reader moves to the next view
# first (MTV), its snapshot taken there (MTE, MTZ). NXOM/NRJM: lok2's NXO
# and lrs2's NRJ over the next view's MT, whichever way it came.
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
import ../../../deflate/proof/wfill.bend as Wf
import ../../../deflate/fast.bend as F
import ../../../crc32/proof/crcl.bend as Cl
import ../../../gzip-frame/proof/gmf.bend as Mf
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../gzip-frame/proof/gsb.bend as Gb
import ../../../gzip-frame/proof/gsj.bend as Gj
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/divmod.bend as DM
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/packed.bend as Pk
import ../../chk.bend as CK
import ../../proof/aseg.bend as As
import ../chain.bend as C
import ./lchk.bend as Lck
import ./lft.bend as Lft
import ./lgr.bend as Lg1
import ./lkey.bend as Lky
import ./lmk.bend as Lmk
import ./lmt1.bend as Lm1
import ./lnx1.bend as Lx1
import ./lnx2.bend as Lx2
import ./lnx3.bend as Lx3
import ./lok.bend as Ok
import ./ltab.bend as Tb
import ./lfin.bend as Lfin
import ./ljr1.bend as Ljr
import ./lrs2.bend as Lrs2
import ./lvf.bend as Lvf

# EV's parts
def EVhd(+z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +ev: Lg1.EV<z, I, N, n, d, Q, lim, e0, m, P, Q6>) -> {Nat.is_lt(d, 32n) == True{} : Bool}:
  match ev:
    case Lg1.EV{+v_hd, +v_h2, +v_hn, +v_hzI, +v_hN15, +v_hNd, +v_hN64, +v_hNU, +v_hK, +v_hlim, +v_h3, +v_hQ, +v_hQl, +v_em, +v_hm, +v_hh32, +v_hQ6, +v_hP, +v_hme, +v_hq, +v_hqp, +v_hPb, +v_hlE, +v_dF1, +v_FL, +v_lf, +v_ef, +v_dF2, +v_FD, +v_ld, +v_ed, +v_hh, +v_hF1, +v_hF2}:
      v_hd

def EVh2(+z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +ev: Lg1.EV<z, I, N, n, d, Q, lim, e0, m, P, Q6>) -> {Nat.is_lt(2n+d, 32n) == True{} : Bool}:
  match ev:
    case Lg1.EV{+v_hd, +v_h2, +v_hn, +v_hzI, +v_hN15, +v_hNd, +v_hN64, +v_hNU, +v_hK, +v_hlim, +v_h3, +v_hQ, +v_hQl, +v_em, +v_hm, +v_hh32, +v_hQ6, +v_hP, +v_hme, +v_hq, +v_hqp, +v_hPb, +v_hlE, +v_dF1, +v_FL, +v_lf, +v_ef, +v_dF2, +v_FD, +v_ld, +v_ed, +v_hh, +v_hF1, +v_hF2}:
      v_h2

def EVhn(+z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +ev: Lg1.EV<z, I, N, n, d, Q, lim, e0, m, P, Q6>) -> {U32.to_nat(n) == N : Nat}:
  match ev:
    case Lg1.EV{+v_hd, +v_h2, +v_hn, +v_hzI, +v_hN15, +v_hNd, +v_hN64, +v_hNU, +v_hK, +v_hlim, +v_h3, +v_hQ, +v_hQl, +v_em, +v_hm, +v_hh32, +v_hQ6, +v_hP, +v_hme, +v_hq, +v_hqp, +v_hPb, +v_hlE, +v_dF1, +v_FL, +v_lf, +v_ef, +v_dF2, +v_FD, +v_ld, +v_ed, +v_hh, +v_hF1, +v_hF2}:
      v_hn

def EVhzI(+z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +ev: Lg1.EV<z, I, N, n, d, Q, lim, e0, m, P, Q6>) -> {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}:
  match ev:
    case Lg1.EV{+v_hd, +v_h2, +v_hn, +v_hzI, +v_hN15, +v_hNd, +v_hN64, +v_hNU, +v_hK, +v_hlim, +v_h3, +v_hQ, +v_hQl, +v_em, +v_hm, +v_hh32, +v_hQ6, +v_hP, +v_hme, +v_hq, +v_hqp, +v_hPb, +v_hlE, +v_dF1, +v_FL, +v_lf, +v_ef, +v_dF2, +v_FD, +v_ld, +v_ed, +v_hh, +v_hF1, +v_hF2}:
      v_hzI

def EVhNd(+z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +ev: Lg1.EV<z, I, N, n, d, Q, lim, e0, m, P, Q6>) -> {Nat.is_lt(N, Lk.Bd(d)) == True{} : Bool}:
  match ev:
    case Lg1.EV{+v_hd, +v_h2, +v_hn, +v_hzI, +v_hN15, +v_hNd, +v_hN64, +v_hNU, +v_hK, +v_hlim, +v_h3, +v_hQ, +v_hQl, +v_em, +v_hm, +v_hh32, +v_hQ6, +v_hP, +v_hme, +v_hq, +v_hqp, +v_hPb, +v_hlE, +v_dF1, +v_FL, +v_lf, +v_ef, +v_dF2, +v_FD, +v_ld, +v_ed, +v_hh, +v_hF1, +v_hF2}:
      v_hNd

# lvf's records, their parts
def RFi(+r: Hb.RS, +N: Nat, +rf: Lvf.RF<r, N>) -> {Hb.rinv(r) == True{} : Bool}:
  match rf:
    case Lvf.RF{+hi, +hP}:
      hi

def RFp(+r: Hb.RS, +N: Nat, +rf: Lvf.RF<r, N>) -> {Nat.is_lt(N, Hb.rP(r)) == False{} : Bool}:
  match rf:
    case Lvf.RF{+hi, +hP}:
      hP

def HFq(+bp: U32, +cnt: U32, +Sx: Nat, +N2: Nat, +e32: Nat, +hf: Lvf.HF<bp, cnt, Sx, N2, e32>) -> {Nat.add(U32.to_nat(CK.ck_q(bp, cnt)), U32.to_nat(cnt)) == Rd.e8(U32.to_nat(bp)) : Nat}:
  match hf:
    case Lvf.HF{+hQC, +hge, +hb2, +h32}:
      hQC

def HFg(+bp: U32, +cnt: U32, +Sx: Nat, +N2: Nat, +e32: Nat, +hf: Lvf.HF<bp, cnt, Sx, N2, e32>) -> {Nat.is_lt(U32.to_nat(CK.ck_b(bp, cnt)), Sx) == False{} : Bool}:
  match hf:
    case Lvf.HF{+hQC, +hge, +hb2, +h32}:
      hge

def HFb(+bp: U32, +cnt: U32, +Sx: Nat, +N2: Nat, +e32: Nat, +hf: Lvf.HF<bp, cnt, Sx, N2, e32>) -> {Nat.is_lt(Nat.sub(U32.to_nat(CK.ck_b(bp, cnt)), Sx), N2) == True{} : Bool}:
  match hf:
    case Lvf.HF{+hQC, +hge, +hb2, +h32}:
      hb2

def HF3(+bp: U32, +cnt: U32, +Sx: Nat, +N2: Nat, +e32: Nat, +hf: Lvf.HF<bp, cnt, Sx, N2, e32>) -> {Nat.is_lt(Nat.add(U32.to_nat(CK.ck_b(bp, cnt)), 1n), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}:
  match hf:
    case Lvf.HF{+hQC, +hge, +hb2, +h32}:
      h32

# A reader with no bits
# ---------------------

def UA0(+a: U32) -> {U32.and(a, 0) == 0 : U32}:
  match a:
    case U32{+x}:
      Equal.cong(Word(32n), U32, v => U32{v}, Word.and(32n, x, Word.zero(32n)), Word.zero(32n), Cl.w.a0(32n, x))

# the buffer check passes with no bits and an empty buffer
def OKV0(+lo: U32, +hi: U32, +q: U32) -> {Lck.okv(lo, hi, q, 0, 0) == True{} : Bool}:
  Equal.cong(U32, Bool, v => Bool.and(U32.is_eq(0, v), U32.is_le(0, 32)), U32.and(F.fun(lo, hi, U32.and(q, 31)), Lck.msk(0)), 0, UA0(F.fun(lo, hi, U32.and(q, 31))))

def OKB0(+t: Arr.D.BT, +bp: U32) -> {Lck.okb(t, bp, 0, 0) == True{} : Bool}:
  OKV0(Arr.D.bt.get(t, Lck.q5(CK.ck_q(bp, 0))), Arr.D.bt.get(t, (Lck.q5(CK.ck_q(bp, 0)) + 1 : U32)), CK.ck_q(bp, 0))

# with no bits the key is 8 bp: its byte bp, its bit 0
def CK0Q(+x: U32, +cnt: U32, +e32: Nat, +h32e: {e32 == 32n : Nat}, +hc: {U32.to_nat(cnt) == 0n : Nat}, +h8: {Nat.is_lt(Rd.e8(U32.to_nat(x)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool})
    -> {U32.to_nat(CK.ck_q(x, cnt)) == Rd.e8(U32.to_nat(x)) : Nat}:
  +X = U32.to_nat(x)
  +Cn = U32.to_nat(cnt)
  +sh = Lky.SHL3(x, X, {==}, e32, h32e, h8)
  +nl = Equal.trans(Bool, Nat.is_lt(U32.to_nat((x << 3n : U32)), Cn), Nat.is_lt(Rd.e8(X), 0n), False{},
    Equal.trans(Bool, Nat.is_lt(U32.to_nat((x << 3n : U32)), Cn), Nat.is_lt(Rd.e8(X), Cn), Nat.is_lt(Rd.e8(X), 0n), Equal.cong(Nat, Bool, v => Nat.is_lt(v, Cn), U32.to_nat((x << 3n : U32)), Rd.e8(X), sh), Equal.cong(Nat, Bool, v => Nat.is_lt(Rd.e8(X), v), Cn, 0n, hc)),
    Nt.lt0(Rd.e8(X)))
  Equal.trans(Nat, U32.to_nat(CK.ck_q(x, cnt)), Nat.sub(U32.to_nat((x << 3n : U32)), Cn), Rd.e8(X), Arr.BP.U.sub((x << 3n : U32), cnt, nl),
    Equal.trans(Nat, Nat.sub(U32.to_nat((x << 3n : U32)), Cn), Nat.sub(Rd.e8(X), 0n), Rd.e8(X),
      Equal.trans(Nat, Nat.sub(U32.to_nat((x << 3n : U32)), Cn), Nat.sub(Rd.e8(X), Cn), Nat.sub(Rd.e8(X), 0n), Equal.cong(Nat, Nat, v => Nat.sub(v, Cn), U32.to_nat((x << 3n : U32)), Rd.e8(X), sh), Equal.cong(Nat, Nat, v => Nat.sub(Rd.e8(X), v), Cn, 0n, hc)),
      Arr.AR.sub0(Rd.e8(X))))

def CK0E(+x: U32, +cnt: U32, +e32: Nat, +h32e: {e32 == 32n : Nat}, +hc: {U32.to_nat(cnt) == 0n : Nat}, +h8: {Nat.is_lt(Rd.e8(U32.to_nat(x)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool})
    -> {Nat.add(Rd.e8(U32.to_nat(CK.ck_b(x, cnt))), U32.to_nat(CK.ck_j(x, cnt))) == Nat.add(Rd.e8(U32.to_nat(x)), 0n) : Nat}:
  +q = CK.ck_q(x, cnt)
  +bq = Rd.e8(U32.to_nat(CK.ck_b(x, cnt)))
  +jq = U32.to_nat(CK.ck_j(x, cnt))
  +X8 = Rd.e8(U32.to_nat(x))
  Equal.trans(Nat, Nat.add(bq, jq), Nat.add(jq, bq), Nat.add(X8, 0n), Nt.add.comm(bq, jq),
    Equal.trans(Nat, Nat.add(jq, bq), U32.to_nat(q), Nat.add(X8, 0n), Equal.sym(Nat, U32.to_nat(q), Nat.add(jq, bq), Lky.DEC8(q)),
      Equal.trans(Nat, U32.to_nat(q), X8, Nat.add(X8, 0n), CK0Q(x, cnt, e32, h32e, hc, h8), Equal.sym(Nat, Nat.add(X8, 0n), X8, Arr.C4.Nat.add_zero(X8)))))

def CK0B(+x: U32, +cnt: U32, +e32: Nat, +h32e: {e32 == 32n : Nat}, +hc: {U32.to_nat(cnt) == 0n : Nat}, +h8: {Nat.is_lt(Rd.e8(U32.to_nat(x)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool})
    -> {U32.to_nat(CK.ck_b(x, cnt)) == U32.to_nat(x) : Nat}:
  Lky.U8(U32.to_nat(CK.ck_b(x, cnt)), U32.to_nat(x), U32.to_nat(CK.ck_j(x, cnt)), 0n, {==}, Lky.DEC8L(CK.ck_q(x, cnt)), CK0E(x, cnt, e32, h32e, hc, h8))

def CK0J(+x: U32, +cnt: U32, +e32: Nat, +h32e: {e32 == 32n : Nat}, +hc: {U32.to_nat(cnt) == 0n : Nat}, +h8: {Nat.is_lt(Rd.e8(U32.to_nat(x)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool})
    -> {U32.to_nat(CK.ck_j(x, cnt)) == 0n : Nat}:
  +X = U32.to_nat(x)
  +jq = U32.to_nat(CK.ck_j(x, cnt))
  Arr.V.Cancel(Rd.e8(X), jq, 0n, Equal.trans(Nat, Nat.add(Rd.e8(X), jq), Nat.add(Rd.e8(U32.to_nat(CK.ck_b(x, cnt))), jq), Nat.add(Rd.e8(X), 0n),
    Equal.cong(Nat, Nat, v => Nat.add(Rd.e8(v), jq), X, U32.to_nat(CK.ck_b(x, cnt)), Equal.sym(Nat, U32.to_nat(CK.ck_b(x, cnt)), X, CK0B(x, cnt, e32, h32e, hc, h8))),
    CK0E(x, cnt, e32, h32e, hc, h8)))

# Exported: with no bits, MT at the next view's snapshot by way of the
# next view (MTV, then MTE there), in MTX's form
def MTZ(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +Q: Nat, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +oN: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +done: List<&2, U32>, +D: List<&2, U32>,
    +Sx: Nat, +N2: Nat, +sw: U32, +hs: {U32.to_nat(sw) == Sx : Nat}, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool},
    +n2: U32, +d2: Nat, +hd2: {Nat.is_lt(d2, 32n) == True{} : Bool}, +h2_2: {Nat.is_lt(2n+d2, 32n) == True{} : Bool}, +h6_2: {Nat.is_lt(6n+d2, 32n) == True{} : Bool}, +hn2: {U32.to_nat(n2) == N2 : Nat}, +hzI2: {Nat.is_lt(Pk.lenn(z), Nat.add(Nat.add(I, Sx), N2)) == False{} : Bool}, +hEd2: {Nat.is_lt(Wr.ew(8n, False{}, N2), Lk.Bd(d2)) == True{} : Bool},
    +e15: Nat, +h15: {e15 == 15n : Nat}, +hQ: {S.p2(e15) == Q : Nat}, +hB: {Nat.is_lt(Pk.lenn(os), Q) == False{} : Bool}, +p: U32, +hp: {U32.to_nat(p) == Q : Nat}, +e32: Nat, +h32e: {e32 == 32n : Nat}, +inb: U32,
    +hi: {Hb.rinv(r) == True{} : Bool}, +hc0: {U32.to_nat(Hb.rcnt(r)) == 0n : Nat}, +hX: {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(Hb.rpos(r)), U32.to_nat(inb))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}, +hge: {Nat.is_lt(U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), Sx) == False{} : Bool}, +hb2: {Nat.is_lt(Nat.sub(U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), Sx), N2) == True{} : Bool},
    +mt: Lg1.MT<K, out, z, I, N, Q, G, os, pos, Ws.SH{r, oN, fs, ps, False{}}, done, D>) -> Lg1.MT<K, out, z, Nat.add(I, Sx), N2, Q, Lk.lapp(Wo.dp(Q, os), G), Lk.lapp(Wo.tk(Q, os), []), p, Ws.SH{As.r0((CK.ck_b(Hb.rpos(r), Hb.rcnt(r)) - sw : U32), U32.to_nat((CK.ck_b(Hb.rpos(r), Hb.rcnt(r)) - sw : U32)), CK.ck_j(Hb.rpos(r), Hb.rcnt(r)), U32.to_nat((8 - CK.ck_j(Hb.rpos(r), Hb.rcnt(r)) : U32)), Pk.Sp(Wp.win(z, Nat.add(I, Sx), N2), U32.to_nat((CK.ck_b(Hb.rpos(r), Hb.rcnt(r)) - sw : U32)))), oN, fs, ps, False{}}, done, D>:
  +bp = Hb.rpos(r)
  +cnt = Hb.rcnt(r)
  +Bn = U32.to_nat(bp)
  +Sn = U32.to_nat(sw)
  +I2 = Nat.add(I, Sx)
  +cb = CK.ck_b(bp, cnt)
  +b = U32.to_nat(cb)
  +h8 = Nt.le.lt(Rd.e8(Bn), Rd.e8(Nat.add(Bn, U32.to_nat(inb))), Arr.C4.Nat.up(e32, 1n), Lvf.E8L(Bn, U32.to_nat(inb)), hX)
  +hbB = CK0B(bp, cnt, e32, h32e, hc0, h8)
  +hgB = Equal.trans(Bool, Nat.is_lt(Bn, Sx), Nat.is_lt(b, Sx), False{}, Equal.cong(Nat, Bool, v => Nat.is_lt(v, Sx), Bn, b, Equal.sym(Nat, b, Bn, hbB)), hge)
  +hgS = Equal.trans(Bool, Nat.is_lt(Bn, Sn), Nat.is_lt(Bn, Sx), False{}, Equal.cong(Nat, Bool, v => Nat.is_lt(Bn, v), Sn, Sx, hs), hgB)
  +bp2 = (bp - sw : U32)
  +esub = Arr.BP.U.sub(bp, sw, hgS)
  +hle = Nt.le.rwb(Nat.sub(Bn, Sn), Nat.add(Sn, Nat.sub(Bn, Sn)), Bn, DM.add_sub(Sn, Bn, hgS), Nt.le.addl(Sn, Nat.sub(Bn, Sn)))
  +h8s = Nt.le.lt(Rd.e8(U32.to_nat(bp2)), Rd.e8(Bn), Arr.C4.Nat.up(e32, 1n), Lvf.E8M(U32.to_nat(bp2), Bn, Nt.le.flip(U32.to_nat(bp2), Bn, Nt.le.rw(U32.to_nat(bp2), Nat.sub(Bn, Sn), Bn, esub, hle))), h8)
  +hbB2 = CK0B(bp2, cnt, e32, h32e, hc0, h8s)
  +esb = Equal.trans(Nat, Nat.sub(Bn, Sn), Nat.sub(b, Sn), Nat.sub(b, Sx), Equal.cong(Nat, Nat, v => Nat.sub(v, Sn), Bn, b, Equal.sym(Nat, b, Bn, hbB)), Equal.cong(Nat, Nat, v => Nat.sub(b, v), Sn, Sx, hs))
  +hbn2 = Nt.lt.rw(U32.to_nat(CK.ck_b(bp2, cnt)), Nat.sub(b, Sx), N2, Equal.trans(Nat, U32.to_nat(CK.ck_b(bp2, cnt)), U32.to_nat(bp2), Nat.sub(b, Sx), hbB2, Equal.trans(Nat, U32.to_nat(bp2), Nat.sub(Bn, Sn), Nat.sub(b, Sx), esub, esb)), hb2)
  +erC0 = Equal.trans(Nat, Hb.rC(r), U32.to_nat(cnt), 0n, Equal.sym(Nat, U32.to_nat(cnt), Hb.rC(r), Hb.ri.C(r, hi)), hc0)
  +hq0 = Equal.trans(Bool, Nat.is_lt(Hb.rP(r), Nat.add(C2.halfk(3n, Hb.rC(r)), Sx)), Nat.is_lt(Bn, Nat.add(C2.halfk(3n, 0n), Sx)), False{},
    Equal.trans(Bool, Nat.is_lt(Hb.rP(r), Nat.add(C2.halfk(3n, Hb.rC(r)), Sx)), Nat.is_lt(Bn, Nat.add(C2.halfk(3n, Hb.rC(r)), Sx)), Nat.is_lt(Bn, Nat.add(C2.halfk(3n, 0n), Sx)),
      Equal.cong(Nat, Bool, v => Nat.is_lt(v, Nat.add(C2.halfk(3n, Hb.rC(r)), Sx)), Hb.rP(r), Bn, Equal.sym(Nat, Bn, Hb.rP(r), Hb.ri.P(r, hi))),
      Equal.cong(Nat, Bool, v => Nat.is_lt(Bn, Nat.add(C2.halfk(3n, v), Sx)), Hb.rC(r), 0n, erC0)),
    hgB)
  +mtv = Lx1.MTV(K, out, z, I, N, Q, G, os, pos, Ws.SH{r, oN, fs, ps, False{}}, done, D, Sx, N2, sw, hs, hN, hq0, Lmk.MID0(Wf.rsh(r, sw, Sx), erC0), mt)
  +ebuf = Equal.trans(U32, Hb.rbuf(r), U32.shrn(Hb.rbuf(r), Hb.rC(r)), 0, Equal.cong(Nat, U32, v => U32.shrn(Hb.rbuf(r), v), 0n, Hb.rC(r), Equal.sym(Nat, Hb.rC(r), 0n, erC0)), Hb.ri.z(r, hi))
  +ecnt = Nt.uinj(cnt, 0, Equal.trans(Nat, U32.to_nat(cnt), 0n, U32.to_nat(0), hc0, {==}))
  +hck2 = Equal.trans(Bool, Lck.okb(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2)), bp2, Hb.rbuf(r), cnt), Lck.okb(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2)), bp2, 0, 0), True{},
    Equal.trans(Bool, Lck.okb(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2)), bp2, Hb.rbuf(r), cnt), Lck.okb(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2)), bp2, 0, cnt), Lck.okb(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2)), bp2, 0, 0),
      Equal.cong(U32, Bool, v => Lck.okb(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2)), bp2, v, cnt), Hb.rbuf(r), 0, ebuf),
      Equal.cong(U32, Bool, v => Lck.okb(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2)), bp2, 0, v), cnt, 0, ecnt)),
    OKB0(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2)), bp2))
  +mte = Lx1.MTE(K, out, z, I2, N2, n2, d2, Q, G, os, pos, Wf.rsh(r, sw, Sx), oN, fs, ps, done, D, hd2, h2_2, h6_2, hn2, hzI2, hEd2, e15, h15, hQ, hbn2, hck2, hB, p, hp, mtv)
  +hbS = Equal.trans(Bool, Nat.is_lt(b, Sn), Nat.is_lt(b, Sx), False{}, Equal.cong(Nat, Bool, v => Nat.is_lt(b, v), Sn, Sx, hs), hge)
  +G1 = Nt.uinj(CK.ck_b((Hb.rpos(r) - sw : U32), Hb.rcnt(r)), (CK.ck_b(Hb.rpos(r), Hb.rcnt(r)) - sw : U32), Equal.trans(Nat, U32.to_nat(CK.ck_b((Hb.rpos(r) - sw : U32), Hb.rcnt(r))), U32.to_nat(bp2), U32.to_nat((CK.ck_b(Hb.rpos(r), Hb.rcnt(r)) - sw : U32)), hbB2,
    Equal.trans(Nat, U32.to_nat(bp2), Nat.sub(Bn, Sn), U32.to_nat((CK.ck_b(Hb.rpos(r), Hb.rcnt(r)) - sw : U32)), esub,
      Equal.trans(Nat, Nat.sub(Bn, Sn), Nat.sub(b, Sn), U32.to_nat((CK.ck_b(Hb.rpos(r), Hb.rcnt(r)) - sw : U32)), Equal.cong(Nat, Nat, v => Nat.sub(v, Sn), Bn, b, Equal.sym(Nat, b, Bn, hbB)),
        Equal.sym(Nat, U32.to_nat((CK.ck_b(Hb.rpos(r), Hb.rcnt(r)) - sw : U32)), Nat.sub(b, Sn), Arr.BP.U.sub(cb, sw, hbS))))))
  +G2 = Nt.uinj(CK.ck_j((Hb.rpos(r) - sw : U32), Hb.rcnt(r)), CK.ck_j(Hb.rpos(r), Hb.rcnt(r)), Equal.trans(Nat, U32.to_nat(CK.ck_j((Hb.rpos(r) - sw : U32), Hb.rcnt(r))), 0n, U32.to_nat(CK.ck_j(Hb.rpos(r), Hb.rcnt(r))), CK0J(bp2, cnt, e32, h32e, hc0, h8s), Equal.sym(Nat, U32.to_nat(CK.ck_j(Hb.rpos(r), Hb.rcnt(r))), 0n, CK0J(bp, cnt, e32, h32e, hc0, h8))))
  (%G2 : Lg1.MT<K, out, z, Nat.add(I, Sx), N2, Q, Lk.lapp(Wo.dp(Q, os), G), Lk.lapp(Wo.tk(Q, os), []), p, Ws.SH{As.r0((CK.ck_b(Hb.rpos(r), Hb.rcnt(r)) - sw : U32), U32.to_nat((CK.ck_b(Hb.rpos(r), Hb.rcnt(r)) - sw : U32)), _, U32.to_nat((8 - _ : U32)), Pk.Sp(Wp.win(z, Nat.add(I, Sx), N2), U32.to_nat((CK.ck_b(Hb.rpos(r), Hb.rcnt(r)) - sw : U32)))), oN, fs, ps, False{}}, done, D>; (%G1 : Lg1.MT<K, out, z, Nat.add(I, Sx), N2, Q, Lk.lapp(Wo.dp(Q, os), G), Lk.lapp(Wo.tk(Q, os), []), p, Ws.SH{As.r0(_, U32.to_nat(_), CK.ck_j((Hb.rpos(r) - sw : U32), Hb.rcnt(r)), U32.to_nat((8 - CK.ck_j((Hb.rpos(r) - sw : U32), Hb.rcnt(r)) : U32)), Pk.Sp(Wp.win(z, Nat.add(I, Sx), N2), U32.to_nat(_))), oN, fs, ps, False{}}, done, D>; mte))

# Exported: lok2's NXO, over the next view's MT however it came
def NXOM(+K: R4.Km, +hok: {R4.isok(K) == True{} : Bool}, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +Q: Nat, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +oN: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +done: List<&2, U32>, +D: List<&2, U32>,
    +hB: {Nat.is_lt(Pk.lenn(os), Q) == False{} : Bool}, +p: U32, +hp32: {p == 32768 : U32},
    +Sx: Nat, +N2: Nat, +sw: U32, +hs: {U32.to_nat(sw) == Sx : Nat}, +hge: {Nat.is_lt(U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), Sx) == False{} : Bool}, +hb2: {Nat.is_lt(Nat.sub(U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), Sx), N2) == True{} : Bool}, +e32: Nat, +h32e: {e32 == 32n : Nat},
    +n2: U32, +d2: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +ev2: Lg1.EV<z, Nat.add(I, Sx), N2, n2, d2, Q, lim, e0, m, P, Q6>, +h1: {Nat.is_lt(e0, 2n) == False{} : Bool}, +stop: U32,
    +inb: U32, +inb2: U32, +eof2: Bool, +vs2: U32, +k2: U32, +hT0: {Tb.TW(T0, Lk.lapp(Wo.tk(Q, os), [])) == True{} : Bool},
    +hk: {U32.is_eq(((inb2 << 3n) + k2 : U32), (((Hb.rpos(r) + inb) << 3n) - Hb.rcnt(r) : U32)) == True{} : Bool},
    +hI2: {U32.to_nat(inb2) == Nat.add(U32.to_nat(inb), U32.to_nat(sw)) : Nat},
    +hX: {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(Hb.rpos(r)), U32.to_nat(inb))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hX2: {Nat.is_lt(Rd.e8(U32.to_nat(inb2)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hQC: {Nat.add(U32.to_nat(CK.ck_q(Hb.rpos(r), Hb.rcnt(r))), U32.to_nat(Hb.rcnt(r))) == Rd.e8(U32.to_nat(Hb.rpos(r))) : Nat},
    +mt2: Lg1.MT<K, out, z, Nat.add(I, Sx), N2, Q, Lk.lapp(Wo.dp(Q, os), G), Lk.lapp(Wo.tk(Q, os), []), p, Ws.SH{As.r0((CK.ck_b(Hb.rpos(r), Hb.rcnt(r)) - sw : U32), U32.to_nat((CK.ck_b(Hb.rpos(r), Hb.rcnt(r)) - sw : U32)), CK.ck_j(Hb.rpos(r), Hb.rcnt(r)), U32.to_nat((8 - CK.ck_j(Hb.rpos(r), Hb.rcnt(r)) : U32)), Pk.Sp(Wp.win(z, Nat.add(I, Sx), N2), U32.to_nat((CK.ck_b(Hb.rpos(r), Hb.rcnt(r)) - sw : U32)))), oN, fs, ps, False{}}, done, D>)
    -> Ok.GO<K, out, z, Nat.add(I, Sx), N2, n2, d2, Q, lim, e0, m, P, Q6, T0, Lk.lapp(Wo.tk(Q, os), []), Lk.lapp(Wo.dp(Q, os), G), done, D, n2, inb2, eof2, vs2, (U32.shln(inb2, 3n) + k2 : U32), C.spec_go(True{}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), k2, n2, inb2, eof2, vs2, stop, m, e0)>:
  +bp = Hb.rpos(r)
  +cnt = Hb.rcnt(r)
  +cb = CK.ck_b(bp, cnt)
  +cj = CK.ck_j(bp, cnt)
  +b2 = (cb - sw : U32)
  +I2 = Nat.add(I, Sx)
  +hgs = Equal.trans(Bool, Nat.is_lt(U32.to_nat(cb), U32.to_nat(sw)), Nat.is_lt(U32.to_nat(cb), Sx), False{}, Equal.cong(Nat, Bool, v => Nat.is_lt(U32.to_nat(cb), v), U32.to_nat(sw), Sx, hs), hge)
  +hkb = Lky.KEYB(inb, inb2, sw, k2, bp, cnt, e32, h32e, hk, hI2, hX, hX2, hQC, hgs)
  +hkj = Lky.KEYJ(inb, inb2, sw, k2, bp, cnt, e32, h32e, hk, hI2, hX, hX2, hQC, hgs)
  +eb2 = Equal.trans(Nat, U32.to_nat(b2), Nat.sub(U32.to_nat(cb), U32.to_nat(sw)), Nat.sub(U32.to_nat(cb), Sx), Arr.BP.U.sub(cb, sw, hgs), Equal.cong(Nat, Nat, v => Nat.sub(U32.to_nat(cb), v), U32.to_nat(sw), Sx, hs))
  +hbn2 = Nt.lt.rw(U32.to_nat(b2), Nat.sub(U32.to_nat(cb), Sx), N2, eb2, hb2)
  Ok.SPGO(K, hok, out, z, I2, N2, n2, d2, Q, lim, e0, m, P, Q6, T0, Lk.lapp(Wo.tk(Q, os), []), Lk.lapp(Wo.dp(Q, os), G), done, D, ev2, h1, stop, k2, inb2, eof2, vs2, Lx3.W0L(Q, os, hB), hT0, b2, cj, hkb, hkj, hbn2, oN, fs, ps,
    (%hp32 : Lg1.MT<K, out, z, I2, N2, Q, Lk.lapp(Wo.dp(Q, os), G), Lk.lapp(Wo.tk(Q, os), []), _, Ws.SH{As.r0(b2, U32.to_nat(b2), cj, U32.to_nat((8 - cj : U32)), Pk.Sp(Wp.win(z, I2, N2), U32.to_nat(b2))), oN, fs, ps, False{}}, done, D>;
     mt2))

# Exported: lrs2's NRJ, over the next view's MT however it came
def NRJM(+K: R4.Km, +hok: {R4.isok(K) == True{} : Bool}, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +Q: Nat, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +oN: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +done: List<&2, U32>, +D: List<&2, U32>,
    +hB: {Nat.is_lt(Pk.lenn(os), Q) == False{} : Bool}, +p: U32, +hp32: {p == 32768 : U32},
    +Sx: Nat, +N2: Nat, +sw: U32, +hs: {U32.to_nat(sw) == Sx : Nat}, +hge: {Nat.is_lt(U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), Sx) == False{} : Bool}, +hb2: {Nat.is_lt(Nat.sub(U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), Sx), N2) == True{} : Bool}, +e32: Nat, +h32e: {e32 == 32n : Nat},
    +n2: U32, +d2: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +ev2: Lg1.EV<z, Nat.add(I, Sx), N2, n2, d2, Q, lim, e0, m, P, Q6>, +h1: {Nat.is_lt(e0, 2n) == False{} : Bool}, +stop: U32,
    +inb: U32, +inb2: U32, +eof2: Bool, +vs2: U32, +k2: U32, +hT0: {Tb.TW(T0, Lk.lapp(Wo.tk(Q, os), [])) == True{} : Bool},
    +hk: {U32.is_eq(((inb2 << 3n) + k2 : U32), (((Hb.rpos(r) + inb) << 3n) - Hb.rcnt(r) : U32)) == True{} : Bool},
    +hI2: {U32.to_nat(inb2) == Nat.add(U32.to_nat(inb), U32.to_nat(sw)) : Nat},
    +hX: {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(Hb.rpos(r)), U32.to_nat(inb))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hX2: {Nat.is_lt(Rd.e8(U32.to_nat(inb2)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hQC: {Nat.add(U32.to_nat(CK.ck_q(Hb.rpos(r), Hb.rcnt(r))), U32.to_nat(Hb.rcnt(r))) == Rd.e8(U32.to_nat(Hb.rpos(r))) : Nat},
    +t: Arr.D.BT, +k: Ws.Sk, +rs0: List<&2, Ljr.Rg>,
    +mt2: Lg1.MT<K, out, z, Nat.add(I, Sx), N2, Q, Lk.lapp(Wo.dp(Q, os), G), Lk.lapp(Wo.tk(Q, os), []), p, Ws.SH{As.r0((CK.ck_b(Hb.rpos(r), Hb.rcnt(r)) - sw : U32), U32.to_nat((CK.ck_b(Hb.rpos(r), Hb.rcnt(r)) - sw : U32)), CK.ck_j(Hb.rpos(r), Hb.rcnt(r)), U32.to_nat((8 - CK.ck_j(Hb.rpos(r), Hb.rcnt(r)) : U32)), Pk.Sp(Wp.win(z, Nat.add(I, Sx), N2), U32.to_nat((CK.ck_b(Hb.rpos(r), Hb.rcnt(r)) - sw : U32)))), oN, fs, ps, False{}}, done, D>)
    -> Lrs2.NR<K, out, z, Nat.add(I, Sx), N2, n2, d2, Q, lim, e0, m, P, Q6, T0, Lk.lapp(Wo.tk(Q, os), []), Lk.lapp(Wo.dp(Q, os), G), done, D, n2, inb2, eof2, vs2, (U32.shln(inb2, 3n) + k2 : U32), Lfin.xq(Lg1.XL{t, pos, Ws.SH{r, oN, fs, ps, False{}}, k}, inb), rs0, C.spec_go(True{}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), k2, n2, inb2, eof2, vs2, stop, m, e0)>:
  Lrs2.GOR(K, out, z, Nat.add(I, Sx), N2, n2, d2, Q, lim, e0, m, P, Q6, T0, Lk.lapp(Wo.tk(Q, os), []), Lk.lapp(Wo.dp(Q, os), G), done, D, ev2, n2, inb2, eof2, vs2, (U32.shln(inb2, 3n) + k2 : U32), Lfin.xq(Lg1.XL{t, pos, Ws.SH{r, oN, fs, ps, False{}}, k}, inb), Nt.ueq((U32.shln(inb2, 3n) + k2 : U32), Lfin.xq(Lg1.XL{t, pos, Ws.SH{r, oN, fs, ps, False{}}, k}, inb), hk), rs0, C.spec_go(True{}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), k2, n2, inb2, eof2, vs2, stop, m, e0),
    NXOM(K, hok, out, z, I, N, Q, G, os, pos, r, oN, fs, ps, done, D, hB, p, hp32, Sx, N2, sw, hs, hge, hb2, e32, h32e, n2, d2, lim, e0, m, P, Q6, T0, ev2, h1, stop, inb, inb2, eof2, vs2, k2, hT0, hk, hI2, hX, hX2, hQC, mt2))

# the reader holds bits (c) or none
def NRJV.c(c: Bool, +K: R4.Km, +hok: {R4.isok(K) == True{} : Bool}, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +oN: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +done: List<&2, U32>, +D: List<&2, U32>,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h6: {Nat.is_lt(6n+d, 32n) == True{} : Bool}, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hEd: {Nat.is_lt(Wr.ew(8n, False{}, N), Lk.Bd(d)) == True{} : Bool}, +e15: Nat, +h15: {e15 == 15n : Nat}, +hQ: {S.p2(e15) == Q : Nat},
    +hck: {Lck.okb(Pk.packr(d, Wp.win(z, I, N)), Hb.rpos(r), Hb.rbuf(r), Hb.rcnt(r)) == True{} : Bool},
    +hB: {Nat.is_lt(Pk.lenn(os), Q) == False{} : Bool}, +p: U32, +hp: {U32.to_nat(p) == Q : Nat}, +hp32: {p == 32768 : U32},
    +Sx: Nat, +N2: Nat, +sw: U32, +hs: {U32.to_nat(sw) == Sx : Nat}, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +e32: Nat, +h32e: {e32 == 32n : Nat},
    +n2: U32, +d2: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +ev2: Lg1.EV<z, Nat.add(I, Sx), N2, n2, d2, Q, lim, e0, m, P, Q6>, +h6_2: {Nat.is_lt(6n+d2, 32n) == True{} : Bool}, +hEd2: {Nat.is_lt(Wr.ew(8n, False{}, N2), Lk.Bd(d2)) == True{} : Bool}, +h1: {Nat.is_lt(e0, 2n) == False{} : Bool}, +stop: U32,
    +inb: U32, +inb2: U32, +eof2: Bool, +vs2: U32, +k2: U32, +hT0: {Tb.TW(T0, Lk.lapp(Wo.tk(Q, os), [])) == True{} : Bool},
    +hk: {U32.is_eq(((inb2 << 3n) + k2 : U32), (((Hb.rpos(r) + inb) << 3n) - Hb.rcnt(r) : U32)) == True{} : Bool},
    +hI2: {U32.to_nat(inb2) == Nat.add(U32.to_nat(inb), U32.to_nat(sw)) : Nat},
    +hX2: {Nat.is_lt(Rd.e8(U32.to_nat(inb2)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hV0: {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(inb), N)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hV1: {Nat.is_lt(U32.to_nat(U32.shrn(k2, 3n)), N2) == True{} : Bool},
    +hV2: {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(inb2), N2)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hV3: {Nat.is_lt(Nat.add(Rd.e8(Nat.add(Sx, N2)), 64n), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +t: Arr.D.BT, +k: Ws.Sk, +rs0: List<&2, Ljr.Rg>,
    +hi: {Hb.rinv(r) == True{} : Bool}, +hP: {Nat.is_lt(N, Hb.rP(r)) == False{} : Bool}, +hX: {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(Hb.rpos(r)), U32.to_nat(inb))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hQC: {Nat.add(U32.to_nat(CK.ck_q(Hb.rpos(r), Hb.rcnt(r))), U32.to_nat(Hb.rcnt(r))) == Rd.e8(U32.to_nat(Hb.rpos(r))) : Nat}, +hge: {Nat.is_lt(U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), Sx) == False{} : Bool}, +hb2: {Nat.is_lt(Nat.sub(U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), Sx), N2) == True{} : Bool},
    +h32: {Nat.is_lt(Nat.add(U32.to_nat(CK.ck_b(Hb.rpos(r), Hb.rcnt(r))), 1n), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hc: {Nat.is_lt(0n, U32.to_nat(Hb.rcnt(r))) == c : Bool},
    +mt: Lg1.MT<K, out, z, I, N, Q, G, os, pos, Ws.SH{r, oN, fs, ps, False{}}, done, D>)
    -> Lrs2.NR<K, out, z, Nat.add(I, Sx), N2, n2, d2, Q, lim, e0, m, P, Q6, T0, Lk.lapp(Wo.tk(Q, os), []), Lk.lapp(Wo.dp(Q, os), G), done, D, n2, inb2, eof2, vs2, (U32.shln(inb2, 3n) + k2 : U32), Lfin.xq(Lg1.XL{t, pos, Ws.SH{r, oN, fs, ps, False{}}, k}, inb), rs0, C.spec_go(True{}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), k2, n2, inb2, eof2, vs2, stop, m, e0)>:
  match c:
    case True{}:
      +hbn = Lvf.HBN(r, N, hi, hP, hc, hQC)
      +hq = Lvf.HQ(z, I, N, r, Sx, hge)
      NRJM(K, hok, out, z, I, N, Q, G, os, pos, r, oN, fs, ps, done, D, hB, p, hp32, Sx, N2, sw, hs, hge, hb2, e32, h32e, n2, d2, lim, e0, m, P, Q6, T0, ev2, h1, stop, inb, inb2, eof2, vs2, k2, hT0, hk, hI2, hX, hX2, hQC, t, k, rs0,
        Lx2.MTX(K, out, z, I, N, n, d, Q, G, os, pos, r, oN, fs, ps, done, D, hd, h2, h6, hn, hzI, hEd, e15, h15, hQ, hbn, hck, hB, p, hp, Sx, N2, sw, hs, hN, hq, hge, hb2, e32, h32e, h32, mt))
    case False{}:
      +hc0 = Nt.antisym(U32.to_nat(Hb.rcnt(r)), 0n, Nt.lt0(U32.to_nat(Hb.rcnt(r))), hc)
      NRJM(K, hok, out, z, I, N, Q, G, os, pos, r, oN, fs, ps, done, D, hB, p, hp32, Sx, N2, sw, hs, hge, hb2, e32, h32e, n2, d2, lim, e0, m, P, Q6, T0, ev2, h1, stop, inb, inb2, eof2, vs2, k2, hT0, hk, hI2, hX, hX2, hQC, t, k, rs0,
        MTZ(K, out, z, I, N, Q, G, os, pos, r, oN, fs, ps, done, D, Sx, N2, sw, hs, hN, n2, d2, EVhd(z, Nat.add(I, Sx), N2, n2, d2, Q, lim, e0, m, P, Q6, ev2), EVh2(z, Nat.add(I, Sx), N2, n2, d2, Q, lim, e0, m, P, Q6, ev2), h6_2, EVhn(z, Nat.add(I, Sx), N2, n2, d2, Q, lim, e0, m, P, Q6, ev2), EVhzI(z, Nat.add(I, Sx), N2, n2, d2, Q, lim, e0, m, P, Q6, ev2), hEd2,
          e15, h15, hQ, hB, p, hp, e32, h32e, inb, hi, hc0, hX, hge, hb2, mt))

# Exported: lrs2's NRJ from the view facts (V0: this view ends below 2^32
# bits; V1: spec_at's ok in the next; V2: the next ends below 2^32 bits;
# V3: its start and length well below): no vf
def NRJV(+K: R4.Km, +hok: {R4.isok(K) == True{} : Bool}, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +oN: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +done: List<&2, U32>, +D: List<&2, U32>,
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h6: {Nat.is_lt(6n+d, 32n) == True{} : Bool}, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hEd: {Nat.is_lt(Wr.ew(8n, False{}, N), Lk.Bd(d)) == True{} : Bool}, +e15: Nat, +h15: {e15 == 15n : Nat}, +hQ: {S.p2(e15) == Q : Nat},
    +hck: {Lck.okb(Pk.packr(d, Wp.win(z, I, N)), Hb.rpos(r), Hb.rbuf(r), Hb.rcnt(r)) == True{} : Bool},
    +hB: {Nat.is_lt(Pk.lenn(os), Q) == False{} : Bool}, +p: U32, +hp: {U32.to_nat(p) == Q : Nat}, +hp32: {p == 32768 : U32},
    +Sx: Nat, +N2: Nat, +sw: U32, +hs: {U32.to_nat(sw) == Sx : Nat}, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +e32: Nat, +h32e: {e32 == 32n : Nat},
    +n2: U32, +d2: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +ev2: Lg1.EV<z, Nat.add(I, Sx), N2, n2, d2, Q, lim, e0, m, P, Q6>, +h6_2: {Nat.is_lt(6n+d2, 32n) == True{} : Bool}, +hEd2: {Nat.is_lt(Wr.ew(8n, False{}, N2), Lk.Bd(d2)) == True{} : Bool}, +h1: {Nat.is_lt(e0, 2n) == False{} : Bool}, +stop: U32,
    +inb: U32, +inb2: U32, +eof2: Bool, +vs2: U32, +k2: U32, +hT0: {Tb.TW(T0, Lk.lapp(Wo.tk(Q, os), [])) == True{} : Bool},
    +hk: {U32.is_eq(((inb2 << 3n) + k2 : U32), (((Hb.rpos(r) + inb) << 3n) - Hb.rcnt(r) : U32)) == True{} : Bool},
    +hI2: {U32.to_nat(inb2) == Nat.add(U32.to_nat(inb), U32.to_nat(sw)) : Nat},
    +hX2: {Nat.is_lt(Rd.e8(U32.to_nat(inb2)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hV0: {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(inb), N)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hV1: {Nat.is_lt(U32.to_nat(U32.shrn(k2, 3n)), N2) == True{} : Bool},
    +hV2: {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(inb2), N2)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hV3: {Nat.is_lt(Nat.add(Rd.e8(Nat.add(Sx, N2)), 64n), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +t: Arr.D.BT, +k: Ws.Sk, +rs0: List<&2, Ljr.Rg>,
    +mt: Lg1.MT<K, out, z, I, N, Q, G, os, pos, Ws.SH{r, oN, fs, ps, False{}}, done, D>)
    -> Lrs2.NR<K, out, z, Nat.add(I, Sx), N2, n2, d2, Q, lim, e0, m, P, Q6, T0, Lk.lapp(Wo.tk(Q, os), []), Lk.lapp(Wo.dp(Q, os), G), done, D, n2, inb2, eof2, vs2, (U32.shln(inb2, 3n) + k2 : U32), Lfin.xq(Lg1.XL{t, pos, Ws.SH{r, oN, fs, ps, False{}}, k}, inb), rs0, C.spec_go(True{}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), k2, n2, inb2, eof2, vs2, stop, m, e0)>:
  +rf = Lvf.MRF(K, out, z, I, N, Q, G, os, pos, r, oN, fs, ps, done, D, mt)
  +hi = RFi(r, N, rf)
  +hP = RFp(r, N, rf)
  +hX = Lvf.HXB(r, inb, N, e32, hi, hP, hV0)
  +hC = Nt.lt.rw(U32.to_nat(Hb.rcnt(r)), Hb.rC(r), 33n, Hb.ri.C(r, hi), Hb.ri.c33(r, hi))
  +hf = Lvf.HIT(inb, inb2, sw, k2, Hb.rpos(r), Hb.rcnt(r), Sx, N2, e32, h32e, hs, hk, hI2, hX, hV1, hV2, hV3, hC)
  NRJV.c(Nat.is_lt(0n, U32.to_nat(Hb.rcnt(r))), K, hok, out, z, I, N, n, d, Q, G, os, pos, r, oN, fs, ps, done, D, hd, h2, h6, hn, hzI, hEd, e15, h15, hQ, hck, hB, p, hp, hp32, Sx, N2, sw, hs, hN, e32, h32e, n2, d2, lim, e0, m, P, Q6, T0, ev2, h6_2, hEd2, h1, stop, inb, inb2, eof2, vs2, k2, hT0, hk, hI2, hX2, hV0, hV1, hV2, hV3, t, k, rs0, hi, hP, hX,
    HFq(Hb.rpos(r), Hb.rcnt(r), Sx, N2, e32, hf), HFg(Hb.rpos(r), Hb.rcnt(r), Sx, N2, e32, hf), HFb(Hb.rpos(r), Hb.rcnt(r), Sx, N2, e32, hf), HF3(Hb.rpos(r), Hb.rcnt(r), Sx, N2, e32, hf), {==}, mt)
