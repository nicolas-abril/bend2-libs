# Writes lhr.bend: the hit at flag True, its run (PAR-PLAN.md 10, step 6
# (c), part 2 (2)). python3 gen_lhr.py   (from pgzip/par/proof)
import os
here = os.path.dirname(os.path.abspath(__file__))
p = os.path.join(here, "lhr.bend")

out = []
w = out.append

w("""# The hit at flag True, its run (PAR-PLAN.md 10, step 6 (c)). A chain at a
# hit whose `ready` flag is True takes the regions from the hit view on
# (ch_hit's True branch: ch_full, win_copy, ch_res). Not cut (pos <= hist):
# lws's FRN gives lrg's run RN from RM's records at the chain's head (lht's
# HTW, HTN), with lht's HB3 for the reader at the key; lrun4's FIRST glues
# it to ch_res with ljk's BIJ as its start (the junk J = lcut's WJ that
# win_copy reads past the window: out' = rev(J) ++ out, Wb' = Wb ++ J), and
# lwin's RCX reads the chain the run leaves (FTO). RPN: the reader is
# inside its view (P <= N) even at the input's end (eof), since the bits
# it has not read are at least 128 (whuf's SBD). Written by gen_lhr.py.
import Base
import ../../../deflate/SPEC.bend as Sp
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/stream.bend as St
import ../../../deflate/proof/wput.bend as Wp
import ../../../deflate/proof/wstep.bend as Ws
import ../../../deflate/proof/wmodel.bend as Wm
import ../../../deflate/proof/whuf.bend as Wh
import ../../../deflate/proof/rbits.bend as Rb
import ../../../deflate/proof/hblock.bend as Hb
import ../../../deflate/proof/wrun.bend as Wr
import ../../../deflate/proof/reader.bend as Rd
import ../../../deflate/proof/topa.bend as Ta
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/proof/gsb.bend as Gb
import ../../../gzip-frame/proof/gsj.bend as Gj
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../crc32/crc32.bend as Crc32
import ../../../byte-words/lists.bend as BL
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/array.bend as Arr
import ../../proof/accs.bend as As2
import ../../chk.bend as CK
import ../chain.bend as C
import ./lplace.bend as Lp
import ./lround.bend as Lr
import ./lmove.bend as Lm
import ./lcut.bend as Lc
import ./ltab.bend as Tb
import ./lchk.bend as Lck
import ./lgr.bend as Lg1
import ./lrg.bend as Lrg
import ./lrun1.bend as Lrn1
import ./lrun3.bend as Lrn3
import ./lrun4.bend as Lrn4
import ./lrun6.bend as Lrn6
import ./lkey2.bend as Lk2
import ./lws.bend as Lws
import ./lwin.bend as Lw
import ./lcr2.bend as Lcr2
import ./lht.bend as Lht
import ./lhj.bend as Lhj
import ./lhf.bend as Lhf
import ./lcw1.bend as Lcw1
import ./lswp2.bend as Lsw2
import ./ladvn.bend as Ladvn
import ./ljk.bend as Ljk
import ./lres.bend as Rs
import ./lful1.bend as Lf1
import ../../../deflate/proof/wout.bend as Wo
import ../../../deflate/proof/wdi.bend as Wi
import ../../../gzip-frame/proof/gsr.bend as Gr
import ../../../gzip-frame/proof/gd7.bend as G7
""")

# ------------------------------------------------------------------ RPN
w("""
# The reader inside its view
# --------------------------

# k + a <= k + b gives a <= b
def LEC(+k: Nat, +a: Nat, +b: Nat, +h: {Nat.is_lt(Nat.add(k, a), 1n+Nat.add(k, b)) == True{} : Bool}) -> {Nat.is_lt(a, 1n+b) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n+q:
      LEC(q, a, b, h)

# the bits at I + P are at least 128 (T's), so 8 + I + P <= |z| + 8
def RPN.e(+z: List<&2, U32>, +I: Nat, +N: Nat, +r: Hb.RS, +T: List<&2, Bool>, +m: Wm.Mp, +hEq: {Nat.add(I, N) == Pk.lenn(z) : Nat}, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool}, +hi: {Hb.rinv(r) == True{} : Bool},
    +hV: {Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), 8n), Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r)) == S.app(Wm.menc(m), T) : List<&2, Bool>}) -> {Nat.is_lt(N, Hb.rP(r)) == False{} : Bool}:
  +h128 = Nt.ge.lt(S.blen(T), 128n, hT)
  +hS = Nt.le.trans(128n, S.blen(T), Nat.add(S.blen(Wm.menc(m)), S.blen(T)), h128, Nt.le.addl(S.blen(Wm.menc(m)), S.blen(T)))
  +hS2 = Nt.le.rwb(128n, Nat.add(S.blen(Wm.menc(m)), S.blen(T)), S.blen(S.app(Wm.menc(m), T)), Equal.sym(Nat, S.blen(S.app(Wm.menc(m), T)), Nat.add(S.blen(Wm.menc(m)), S.blen(T)), Rb.app.len(Wm.menc(m), T)), hS)
  +hS3 = Nt.le.flip(128n, S.blen(S.app(Wm.menc(m), T)), hS2)
  +hb = (%Equal.sym(List<&2, Bool>, Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), 8n), Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r)), S.app(Wm.menc(m), T), hV) : {Nat.is_lt(S.blen(_), 128n) == False{} : Bool}; hS3)
  +h8 = Wh.SBD(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), 8n), Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r), Hb.ri.c33(r, hi), hb)
  +eZ = Equal.trans(Nat, Nat.add(Pk.lenn(z), 8n), Nat.add(Nat.add(I, N), 8n), Nat.add(8n, Nat.add(I, N)), Equal.cong(Nat, Nat, v => Nat.add(v, 8n), Pk.lenn(z), Nat.add(I, N), Equal.sym(Nat, Nat.add(I, N), Pk.lenn(z), hEq)), Nt.add.comm(Nat.add(I, N), 8n))
  +h9 = Nt.le.rwb(Nat.add(8n, Nat.add(I, Hb.rP(r))), Nat.add(Pk.lenn(z), 8n), Nat.add(8n, Nat.add(I, N)), eZ, h8)
  Nt.le.flip(Hb.rP(r), N, LEC(I, Hb.rP(r), N, LEC(8n, Nat.add(I, Hb.rP(r)), Nat.add(I, N), h9)))

# Exported: a reader with the invariant has P <= N (at eof by RPN.e, since
# I + N = |z| there and T has at least 128 bits)
def RPN(eof: Bool, +mfl: U32, +z: List<&2, U32>, +I: Nat, +N: Nat, +T: List<&2, Bool>, +Q: Nat, +F: List<&2, U32>, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp,
    +hI: Ws.INV(mfl, 8n, z, I, N, eof, T, Q, F, G, os, pos, s), +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool})
    -> {Nat.is_lt(N, Hb.rP(Ws.srd(s))) == False{} : Bool}:
  match eof:
    case True{}:
      RPN.e(z, I, N, Ws.srd(s), T, Ws.smod(s), Pk.eq.true(Nat.add(I, N), Pk.lenn(z), hE), hT, Ws.INV.R(mfl, 8n, z, I, N, True{}, T, Q, F, os, G, pos, s, hI), Ws.INV.V(mfl, 8n, z, I, N, True{}, T, Q, F, os, G, pos, s, hI))
    case False{}:
      Ws.INV.P(mfl, 8n, z, I, N, False{}, T, Q, F, os, G, pos, s, hI)

# Small facts
# -----------

# the history's words fit 2^e (OW, CF's lim bound)
def OWB(+os: List<&2, U32>, +pos: U32, +G: List<&2, U32>, +lim: U32, +Q: Nat, +e: Nat, +ow: R4.OW(os, pos, G, lim, Q), +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(e)) == True{} : Bool}:
  match ow:
    case (+hp, +ow1):
      match ow1:
        case (+hol, +hg):
          Nt.lt.succ(Pk.lenn(os), Lk.Bd(e), Nt.le.lt(Pk.lenn(os), U32.to_nat(lim), Lk.Bd(e), hol, Nt.le.lt(U32.to_nat(lim), Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e), Nt.le.addr(U32.to_nat(lim), 15n), hlim)))

# Exported: ENV's bound on the view's bits
def ENVD(+z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +env: As2.ENV(8n, {==}, z, I, N, n, d, eof, e, lim, Q)) -> {Nat.is_lt(Wr.ew(8n, eof, N), Lk.Bd(d)) == True{} : Bool}:
  match env:
    case (+a0, +b0):
      match b0:
        case (+a1, +b1):
          match b1:
            case (+a2, +b2):
              match b2:
                case (+a3, +b3):
                  match b3:
                    case (+a4, +b4):
                      match b4:
                        case (+a5, +b5):
                          a5
""")

# ------------------------------------------------------------------ FTO
OUTJ = "List.append(&2, U32, Lk.rev_onto(J, []), out)"
WBJ = "Lk.lapp(Wb, J)"
FTOT = ("Sigma<&2, &2, List<&2, U32>, J => Sigma<&2, &2, {Lcr2.obn(%s, %s, Q) == Lcr2.obn(out, Wb, Q) : Nat}, _ => " % (OUTJ, WBJ) +
        "Sigma<&2, &2, Arr.D.BT, T0 => Sigma<&2, &2, List<&2, U32>, W0 => Sigma<&2, &2, List<&2, U32>, G0 => Sigma<&2, &2, List<&2, U32>, done0 => Sigma<&2, &2, List<&2, U32>, D0 => Sigma<&2, &2, U32, kc => "
        "Sigma<&2, &2, Lrg.RN<K, %s, z, Q, lim, e0, ml, Pv, Q6, T0, W0, G0, done0, D0, kc, [], vds>, r => " % OUTJ +
        "Lw.RCR(lhs, K, z, e, lim, Q, %s, %s, Lrg.vsxs(z, Lrn1.rvt(K, %s, z, Q, lim, e0, ml, Pv, Q6, T0, W0, G0, done0, D0, kc, [], vds, r), ml, e0), Lrn1.rlh(K, %s, z, Q, lim, e0, ml, Pv, Q6, T0, W0, G0, done0, D0, kc, [], vds, r))>>>>>>>>>" % (OUTJ, WBJ, OUTJ, OUTJ))
w(f"""
# The run at a hit
# ----------------

# Exported: a flag-True hit's outcome lhs: the junk J (the views' bound
# obn kept), the run r over the views vds from the hit view on, and the
# chain it leaves (lwin's RCR, the views after the run's rest rvt(r))
def FTO(lhs: C.Cr, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +vds: List<&2, Lrg.Vd>) -> Data:
  {FTOT}
""")

A = "Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N)))"
RP = "Hb.rpos(r)"
RC = "Hb.rcnt(r)"
RB_ = "Hb.rbuf(r)"
CKQ = f"CK.ck_q({RP}, {RC})"
OC = "Lp.ocd(l)"


def CH(br, o, pos, frm, em, oc):
    return f"C.Ch{{Rr.Rd{{W.Wz{{{br}, {o}, {pos}, W.PHead{{}}, False{{}}}}, crc, cnt, total, {frm}, Rr.AMem{{seen}}, eofr, Rr.RGo{{}}}}, {em}, {oc}}}"


C0 = CH(f"D.Br{{{A}, {RP}, n, {RB_}, {RC}}}", "Arr.AR.toArr(Pk.packr(e, os))", "pos", "from", "em", OC)
C1 = CH(f"D.Br{{Array.new(U32, 0n, 0), {RP}, n, {RB_}, {RC}}}", "Arr.AR.toArr(Pk.packr(e, os))", "pos", "from", "em", OC)
TV = "Lrg.vsxs(z, vt, ml, e0)"
SG = f"C.SGot{{C.Vw{{{A}, n, inb, eof, stop}}, xs, key}}"
CRES = f"C.ch_res(C.ja_loop(Con{{{SG}, {TV}}}, C.Ja{{[], Arr.AR.toArr(T0), key, True{{}}, []}}), {C1}, inb, fuel, lim, e)"
CHT = f"C.ch_hit(True{{}}, {C0}, xs, n, inb, eof, stop, key, {TV}, fuel, lim, e)"
JN = "Lc.WJ(Pk.packr(e, os), 8192n, (pos - C.hist() : U32), os)"
OUTN = f"List.append(&2, U32, Lk.rev_onto({JN}, []), out)"
WBN = f"Lk.lapp(Wb, {JN})"
DNN = f"List.append(&2, U32, Lk.rev_onto({JN}, []), done)"
W0N = f"Lk.lapp(os, {JN})"
KC = f"(U32.shln(inb, 3n) + {CKQ} : U32)"
VDK = f"Con{{Lrg.Vd{{I, N, n, d, True{{}}, {CKQ}, inb, eof, stop, vs2}}, vt}}"
VDS2 = "Con{Lrg.Vd{I, N, n, d, True{}, k2, inb, eof, stop, vs2}, vt}"
TM = "Gb.TM(pad, List.drop(&2, U32, z, B), z)"
FF = "St.onto(o, St.onto(done, []))"
SH = "Ws.SH{r, oN, fs, ps, False{}}"
MFL = "Rr.mem_floor(pos, seen)"
SGK = f"C.spec_go(True{{}}, {A}, {CKQ}, n, inb, eof, stop, vs2, ml, e0)"
SG2 = f"C.spec_go(True{{}}, {A}, k2, n, inb, eof, stop, vs2, ml, e0)"
RN1 = f"Lrg.RN<K, {OUTN}, z, Q, lim, e0, ml, Pv, Q6, T0, {W0N}, G, {DNN}, D, {KC}, [], {VDK}>"
VSR = f"Lrg.vsxs(z, Lrn1.rvt(K, {OUTN}, z, Q, lim, e0, ml, Pv, Q6, T0, {W0N}, G, {DNN}, D, {KC}, [], {VDK}, r1), ml, e0)"
LHN = f"Lrn1.rlh(K, {OUTN}, z, Q, lim, e0, ml, Pv, Q6, T0, {W0N}, G, {DNN}, D, {KC}, [], {VDK}, r1)"
EVA = "z, I, N, n, d, Q, C.pl_lim(e0), e0, ml, Pv, Q6, ev"
FTNP = ("-xs: C.Xs, +K: R4.Km, +hok: {R4.isok(K) == True{} : Bool}, +out: List<&2, U32>, +Wb: List<&2, U32>, +z: List<&2, U32>, +Q: Nat, +lim: U32, +e0: Nat, +ml: Nat, +Pv: Nat, +Q6: Nat, "
        "+h1: {Nat.is_lt(e0, 2n) == False{} : Bool}, +e15: Nat, +h15: {e15 == 15n : Nat}, +hQ: {S.p2(e15) == Q : Nat}, +p: U32, +hp: {U32.to_nat(p) == Q : Nat}, +hp32: {p == 32768 : U32}, +e32: Nat, +h32e: {e32 == 32n : Nat}, +e: Nat, +fuel: Nat, "
        "+I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +inb: U32, +stop: U32, +key: U32, +k2: U32, +vs2: U32, +vt: List<&2, Lrg.Vd>, +P2: Nat, +vv2: Nat, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P2, vv2, inb, stop), "
        "+ev: Lg1.EV<z, I, N, n, d, Q, lim, e0, ml, Pv, Q6>, +h6: {Nat.is_lt(6n+d, 32n) == True{} : Bool}, +hEdF: {Nat.is_lt(Wr.ew(8n, False{}, N), Lk.Bd(d)) == True{} : Bool}, "
        "+hV0: {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(inb), N)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}, +hX0: {Nat.is_lt(Rd.e8(U32.to_nat(inb)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}, "
        "+hK2: {Nat.is_lt(U32.to_nat(U32.shrn(k2, 3n)), N) == True{} : Bool}, +vc: Lrg.VC<z, Q, lim, e0, ml, Pv, Q6, e32, I, N, n, d, inb, vt>, +hLL: {U32.is_lt(lim, C.pl_lim(e0)) == False{} : Bool}, "
        f"+hsg: {{{SG2} == {SG} : C.Sx}}, "
        "+seen: U32, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +oN: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +done: List<&2, U32>, +D: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +pad: List<&2, Bool>, +B: Nat, "
        "+crc: U32, +cnt: U32, +total: U32, +from: U32, +eofr: Bool, +em: U32, +l: List<&2, Lp.Od>, +G: List<&2, U32>, "
        f"+ow: R4.OW(os, pos, G, lim, Q), +hI: Ws.INV({MFL}, 8n, z, I, N, eof, {TM}, Q, {FF}, G, os, pos, {SH}), "
        "+hpd: {Nat.is_lt(S.blen(pad), 8n) == True{} : Bool}, "
        f"+hT: {{Nat.is_lt(S.blen({TM}), 128n) == False{{}} : Bool}}, +hBz: {{Nat.is_lt(Pk.lenn(z), B) == False{{}} : Bool}}, +hIB: {{Nat.is_lt(B, I) == False{{}} : Bool}}, "
        "+htl: {List.drop(&2, U32, z, B) == BL.app(Gj.T8(R4.tc(K, tl, o), R4.ts(K, tl, o)), tl) : List<&2, U32>}, +hob: {Sp.is_bytes(o) == True{} : Bool}, "
        "+hD: {Lk.lapp(os, G) == St.onto(D, St.onto(done, [])) : List<&2, U32>}, +hc: {crc == Crc32.list(0, D) : U32}, +hcn: {cnt == U32.from_nat(List.length(&2, U32, D)) : U32}, "
        "+hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, +gz: R4.NX(K, o, tl, o2), "
        f"+hu: Lr.OUP(U32.to_nat(em), {OC}, out, G, Wb), +hem: {{Nat.is_lt(U32.to_nat(pos), U32.to_nat(em)) == False{{}} : Bool}}, "
        f"+hsk: {{Nat.is_lt(Ta.d8(U32.to_nat({RP})), U32.to_nat({RC})) == False{{}} : Bool}}, +hit: {{U32.is_eq(((({RP} + inb) << 3n) - {RC} : U32), key) == True{{}} : Bool}}, "
        f"+efp: {{from == pos : U32}}, +eg: {{Bool.and(U32.is_lt(C.hist(), pos), U32.is_eq(from, pos)) == False{{}} : Bool}}, +hck: {{Lck.okb(Pk.packr(d, Wp.win(z, I, N)), {RP}, {RB_}, {RC}) == True{{}} : Bool}}, "
        f"+T0: Arr.D.BT, +hT0: {{Tb.TW(T0, Lk.lapp(os, {JN})) == True{{}} : Bool}}, +eq: {{{CHT} == {CRES} : C.Cr}}")
FTNV = ("xs, K, hok, out, Wb, z, Q, lim, e0, ml, Pv, Q6, h1, e15, h15, hQ, p, hp, hp32, e32, h32e, e, fuel, I, N, n, d, eof, inb, stop, key, k2, vs2, vt, P2, vv2, hy, ev, h6, hEdF, hV0, hX0, hK2, vc, hLL, hsg, "
        "seen, os, pos, r, oN, fs, ps, done, D, o, tl, o2, pad, B, crc, cnt, total, from, eofr, em, l, G, ow, hI, hpd, hT, hBz, hIB, htl, hob, hD, hc, hcn, hout, gz, hu, hem, hsk, hit, efp, eg, hck, T0, hT0, eq")
FTOR = f"FTO({CHT}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, {VDS2})"
FTOK = f"FTO({CHT}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, Con{{Lrg.Vd{{I, N, n, d, True{{}}, _, inb, eof, stop, vs2}}, vt}})"
w(f"""
# FTN with HB3 at the key
def FTN2({FTNP}, +hb: Lht.HB3<r, inb, k2, N, e32>) -> {FTOR}:
  match ow:
    case (+hpo, +ow1):
      match ow1:
        case (+hol, +hgk):
          match hb:
            case Lht.HB3{{+hX, +hQC, +hbn, +ek}}:
              +hcf = Lp.HY.cf(d, z, I, N, n, eof, e, lim, Q, P2, vv2, inb, stop, hy)
              +env = Lp.HY.env(d, z, I, N, n, eof, e, lim, Q, P2, vv2, inb, stop, hy)
              +hPh = Lr.CF.hP(P2, e, lim, Q, hcf)
              +hPQ = Lr.CF.hQ(P2, e, lim, Q, hcf)
              +hE = Lp.ENV.hE(z, I, N, n, d, eof, e, lim, Q, env)
              +hOP = (%hpo : {{Nat.is_lt(_, 1n+P2) == True{{}} : Bool}}; Lr.NOC(C.hist(), P2, pos, from, hPh, efp, eg))
              +hlim = Lr.CF.hlim(P2, e, lim, Q, hcf)
              +hO = Nt.lt.succ(Pk.lenn(os), Lk.Bd(e), Nt.le.lt(Pk.lenn(os), U32.to_nat(lim), Lk.Bd(e), hol, Nt.le.lt(U32.to_nat(lim), Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e), Nt.le.addr(U32.to_nat(lim), 15n), hlim)))
              +hemo = (%hpo : {{Nat.is_lt(_, U32.to_nat(em)) == False{{}} : Bool}}; hem)
              +hl = Lws.WSN.l(e, os, pos, C.hist(), 8192n, P2, Lws.HWP(P2, hPh), Q, hPQ, hOP)
              +hsgk = (%ek : {{C.spec_go(True{{}}, {A}, _, n, inb, eof, stop, vs2, ml, e0) == {SG} : C.Sx}}; hsg)
              +hx = Equal.cong(C.Sx, List<&1, C.Sx>, s => Con{{s, {TV}}}, {SG}, {SGK}, Equal.sym(C.Sx, {SGK}, {SG}, hsgk))
              +hkey = Lk2.KEYQ(inb, key, {RP}, {RC}, e32, h32e, hit, hX, hQC)
              +r1 = Lws.FRN(K, hok, out, z, Q, lim, e0, ml, Pv, Q6, h1, e15, h15, hQ, p, hp, hp32, e32, h32e, I, N, n, d, T0, ev, vs2, inb, eof, stop, {MFL}, eof, G, os, pos, r, oN, fs, ps, done, D, o, tl, o2, pad, B,
                Lrg.EV.hd({EVA}), Lrg.EV.h2({EVA}), h6, Lrg.EV.hn({EVA}), Lrg.EV.hzI({EVA}), hE, ENVD(z, I, N, n, d, eof, e, lim, Q, env), hI, hpd, hT, hBz, hIB, htl, hob, hD, hout, gz, hbn, hck,
                e, P2, hPh, hPQ, hOP, hT0, {SGK}, {{==}}, vt, hEdF, hV0, vc)
              +hn = Lrn6.HN(K, {OUTN}, z, Q, lim, e0, ml, Pv, Q6, T0, {W0N}, G, {DNN}, D, {KC}, {VDK}, r1, e32, h32e, I, N, n, d, True{{}}, {CKQ}, inb, eof, stop, vs2, vt, {{==}}, vc, hX0)
              +bi0 = Ljk.BIJ({RP}, n, {RB_}, {RC}, Pk.packr(e, os), pos, D, total, from, eofr, em, inb, l, out, Wb, os, G, {JN}, e, Rs.OB.mk(e, Lr.CF.h2(P2, e, lim, Q, hcf), Pk.packr(e, os), Pk.packr.perf(e, os), os, hO, Lm.BAP(e, os, hO)), hpo, hemo, hu)
              +cf = Lrn4.FIRST(K, {OUTN}, z, Q, lim, e0, ml, Pv, Q6, T0, {W0N}, G, {DNN}, D, {VDK}, seen, {RP}, n, {RB_}, {RC}, Pk.packr(e, os), pos, crc, cnt, D, total, from, eofr, em, {OC}, inb, r1, {A}, n, eof, stop, xs, key, {TV}, fuel, lim, e, e32, h32e,
                hn, hX, hQC, {{==}}, hc, hcn, C.hist(), {{==}}, Equal.trans(Nat, U32.to_nat(C.hist()), P2, Q, hPh, hPQ), e15, h15, hQ, {WBN}, bi0, hx, hkey)
              +hll = Nt.nlt.le(U32.to_nat(C.pl_lim(e0)), U32.to_nat(lim), Nt.u.nlt(lim, C.pl_lim(e0), hLL))
              +rcr = Lw.RCX(K, {OUTN}, Q, C.pl_lim(e0), {WBN}, z, e, fuel, lim, hll, {OC}, {CRES}, {VSR}, {LHN}, P2, hcf, cf)
              %Equal.sym(U32, k2, {CKQ}, ek) : {FTOK}
              ({JN}, (Ljk.JOB(U32.to_nat(em), l, out, G, Wb, os, {JN}, Q, hu, hgk, hemo, hl), (T0, ({W0N}, (G, ({DNN}, (D, ({KC}, (r1, (%Equal.sym(C.Cr, {CHT}, {CRES}, eq) : Lw.RCR(_, K, z, e, lim, Q, {OUTN}, {WBN}, {VSR}, {LHN}); rcr))))))))))

# Exported: the run at a flag-True hit that is not cut (lht's HTN): the
# chain at its head C0 (RM's records, lht's HTW / RMH), the hit view's facts
# (its HY, lrg's EV and VN facts, VC of the views vt after it: lvr's VRC),
# spec_go's region at the key 8 inb + k2 (hsg) and the reader there (hit)
def FTN({FTNP}) -> {FTOR}:
  +hcf = Lp.HY.cf(d, z, I, N, n, eof, e, lim, Q, P2, vv2, inb, stop, hy)
  +env = Lp.HY.env(d, z, I, N, n, eof, e, lim, Q, P2, vv2, inb, stop, hy)
  +hE = Lp.ENV.hE(z, I, N, n, d, eof, e, lim, Q, env)
  +hRP = RPN(eof, {MFL}, z, I, N, {TM}, Q, {FF}, G, os, pos, {SH}, hI, hE, hT)
  +hri = Ws.INV.R({MFL}, 8n, z, I, N, eof, {TM}, Q, {FF}, os, G, pos, {SH}, hI)
  +sk = Lht.SGK(True{{}}, {A}, k2, n, inb, eof, stop, vs2, ml, e0, C.Vw{{{A}, n, inb, eof, stop}}, xs, key, hsg)
  +hitk = (%sk : {{U32.is_eq(((({RP} + inb) << 3n) - {RC} : U32), _) == True{{}} : Bool}}; hit)
  FTN2({FTNV}, Lht.HBK(r, inb, k2, N, e32, h32e, hri, hRP, hV0, hsk, hK2, hitk))
""")

# ------------------------------------------------------------------ cut
TK = "Wo.tk(P2, os)"
DPG = "Lk.lapp(Wo.dp(P2, os), G)"
JC = f"Lc.WJ(Pk.packr(13n, {TK}), 8192n, (C.hist() - C.hist() : U32), {TK})"
OUTC = f"List.append(&2, U32, Lk.rev_onto({JC}, []), out)"
WBC = f"Lk.lapp(Wb, {JC})"
DNC = f"List.append(&2, U32, Lk.rev_onto({JC}, []), done)"
W0C = f"Lk.lapp({TK}, {JC})"
L2 = "Con{Lp.Od{y, em, (pos - em : U32)}, l}"
C0Y = CH(f"D.Br{{{A}, {RP}, n, {RB_}, {RC}}}", "Arr.AR.toArr(y)", "pos", "from", "em", OC)
CHTY = f"C.ch_hit(True{{}}, {C0Y}, xs, n, inb, eof, stop, key, {TV}, fuel, lim, e)"
FTORY = f"FTO({CHTY}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, {VDS2})"
FTOKY = f"FTO({CHTY}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, Con{{Lrg.Vd{{I, N, n, d, True{{}}, _, inb, eof, stop, vs2}}, vt}})"
OC2 = f"Lp.ocd({L2})"
C1C = CH(f"D.Br{{Array.new(U32, 0n, 0), {RP}, n, {RB_}, {RC}}}", f"Arr.AR.toArr(Pk.packr(13n, {TK}))", "C.hist()", "C.hist()", "C.hist()", OC2)
CRESC = f"C.ch_res(C.ja_loop(Con{{{SG}, {TV}}}, C.Ja{{[], Arr.AR.toArr(T0), key, True{{}}, []}}), {C1C}, inb, fuel, lim, e)"
VSRC = f"Lrg.vsxs(z, Lrn1.rvt(K, {OUTC}, z, Q, lim, e0, ml, Pv, Q6, T0, {W0C}, {DPG}, {DNC}, D, {KC}, [], {VDK}, r1), ml, e0)"
LHC = f"Lrn1.rlh(K, {OUTC}, z, Q, lim, e0, ml, Pv, Q6, T0, {W0C}, {DPG}, {DNC}, D, {KC}, [], {VDK}, r1)"
FTCP = (FTNP.replace("+efp: {from == pos : U32}, +eg: {Bool.and(U32.is_lt(C.hist(), pos), U32.is_eq(from, pos)) == False{} : Bool}, ",
                     "+efp: {from == pos : U32}, +eg: {Bool.and(U32.is_lt(C.hist(), pos), U32.is_eq(from, pos)) == True{} : Bool}, ")
        .replace(f"+hT0: {{Tb.TW(T0, Lk.lapp(os, {JN})) == True{{}} : Bool}}", f"+hT0: {{Tb.TW(T0, Lk.lapp({TK}, {JC})) == True{{}} : Bool}}")
        .replace(f"+T0: Arr.D.BT, ", "+ey: Nat, +y: Arr.D.BT, +hby: {Rs.OB(ey, y, os) == True{} : Bool}, +T0: Arr.D.BT, ")
        .replace(f"+eq: {{{CHT} == {CRES} : C.Cr}}", f"+eq: {{{CHTY} == {CRESC} : C.Cr}}"))
FTCV = FTNV.replace("T0, hT0, eq", "ey, y, hby, T0, hT0, eq")
assert FTCP != FTNP
w(f"""
# The cut
# -------

# the reader's region is 2^15 long, so a full window does not go on
def GKC(+T: List<&2, U32>, G: List<&2, U32>, +Q: Nat, +h: {{Pk.lenn(T) == Q : Nat}}) -> {{Wh.gok(T, G, Q) == False{{}} : Bool}}:
  match G:
    case Nil{{}}:
      {{==}}
    case Con{{+g, +q}}:
      (%Equal.sym(Nat, Pk.lenn(T), Q, h) : {{Nat.is_lt(_, Q) == False{{}} : Bool}}; Pk.lt.irrefl(Q))

# the cut window's length is the history's
def HEMT(+T: List<&2, U32>, +P: Nat, +hw: U32, +tl: {{Pk.lenn(T) == P : Nat}}, +hP: {{U32.to_nat(hw) == P : Nat}}) -> {{Nat.is_lt(Pk.lenn(T), U32.to_nat(hw)) == False{{}} : Bool}}:
  (%Equal.sym(Nat, Pk.lenn(T), P, tl) : {{Nat.is_lt(_, U32.to_nat(hw)) == False{{}} : Bool}}; %Equal.sym(Nat, U32.to_nat(hw), P, hP) : {{Nat.is_lt(P, _) == False{{}} : Bool}}; Pk.lt.irrefl(P))

# the piece put out, as ocd's (its P a variable: OUP's unfolding at a closed
# 2^15 overflows the checker)
def OCU(+y: Arr.D.BT, +em: U32, +pos: U32, +l: List<&2, Lp.Od>, +P: Nat, +out: List<&2, U32>, +G: List<&2, U32>, +Wb: List<&2, U32>, +h: Lr.OUP(P, Con{{C.Oc{{Arr.AR.toArr(y), em, (pos - em : U32)}}, Lp.ocd(l)}}, out, G, Wb)) -> Lr.OUP(P, Lp.ocd(Con{{Lp.Od{{y, em, (pos - em : U32)}}, l}}), out, G, Wb):
  h

# the history and what follows it after the cut
def TKG(+P: Nat, +os: List<&2, U32>, +G: List<&2, U32>) -> {{Lk.lapp(Wo.tk(P, os), Lk.lapp(Wo.dp(P, os), G)) == Lk.lapp(os, G) : List<&2, U32>}}:
  Equal.trans(List<&2, U32>, Lk.lapp(Wo.tk(P, os), Lk.lapp(Wo.dp(P, os), G)), Lk.lapp(Lk.lapp(Wo.tk(P, os), Wo.dp(P, os)), G), Lk.lapp(os, G),
    Equal.sym(List<&2, U32>, Lk.lapp(Lk.lapp(Wo.tk(P, os), Wo.dp(P, os)), G), Lk.lapp(Wo.tk(P, os), Lk.lapp(Wo.dp(P, os), G)), Lk.lapp.assoc(Wo.tk(P, os), Wo.dp(P, os), G)),
    Equal.cong(List<&2, U32>, List<&2, U32>, x => Lk.lapp(x, G), Lk.lapp(Wo.tk(P, os), Wo.dp(P, os)), os, Wo.tk.dp(P, os)))

# FTC with HB3 at the key: the piece os put out (lround's PUT) and the run
# from the cut window packr(13, tk(P, os)) (lws's FRC)
def FTC2({FTCP}, +hb: Lht.HB3<r, inb, k2, N, e32>) -> {FTORY}:
  match ow:
    case (+hpo, +ow1):
      match ow1:
        case (+hol, +hgk):
          match hb:
            case Lht.HB3{{+hX, +hQC, +hbn, +ek}}:
              +hcf = Lp.HY.cf(d, z, I, N, n, eof, e, lim, Q, P2, vv2, inb, stop, hy)
              +env = Lp.HY.env(d, z, I, N, n, eof, e, lim, Q, P2, vv2, inb, stop, hy)
              +hPh = Lr.CF.hP(P2, e, lim, Q, hcf)
              +hPQ = Lr.CF.hQ(P2, e, lim, Q, hcf)
              +hE = Lp.ENV.hE(z, I, N, n, d, eof, e, lim, Q, env)
              +l1 = Nt.u.lt(C.hist(), pos, Arr.BP.and.l(U32.is_lt(C.hist(), pos), U32.is_eq(from, pos), eg))
              +hPO = Nt.le.flip(P2, Pk.lenn(os), Nt.lt.le1(P2, Pk.lenn(os), (%hPh : {{Nat.is_lt(_, Pk.lenn(os)) == True{{}} : Bool}}; %hpo : {{Nat.is_lt(U32.to_nat(C.hist()), _) == True{{}} : Bool}}; l1)))
              +tl1 = Wo.tk.len(P2, os, hPO)
              +hO13 = Nt.le.rw(Pk.lenn({TK}), P2, Lk.Bd(13n), tl1, Lf1.H13(P2, Lws.HWP(P2, hPh)))
              +hemo = (%hpo : {{Nat.is_lt(_, U32.to_nat(em)) == False{{}} : Bool}}; hem)
              +hpT = Equal.trans(Nat, U32.to_nat(C.hist()), P2, Pk.lenn({TK}), hPh, Equal.sym(Nat, Pk.lenn({TK}), P2, tl1))
              +hemT = HEMT({TK}, P2, C.hist(), tl1, hPh)
              +hG = (%Equal.sym(Nat, U32.to_nat(C.hist()), P2, hPh) : {{Pk.lenn(Lk.lapp(os, G)) == Nat.add(_, Pk.lenn({DPG})) : Nat}}; Lr.SUMG(os, os, G, {DPG}, P2, {{==}}, hPO, TKG(P2, os, G)))
              +sv = G7.OUTS(out, done, o, o2, hout, os, G, Wi.FSFX(St.onto(o, St.onto(done, [])), Ws.smod({SH}), Lk.lapp(os, G), Gr.INV.S({MFL}, 8n, z, I, N, eof, {TM}, Q, {FF}, G, os, pos, {SH}, hI)))
              +hu2 = Lr.PUT(ey, y, os, hby, pos, em, {OC}, G, {DPG}, U32.to_nat(C.hist()), out, Wb, hpo, hemo, hG, sv, hu)
              +hlC = Lws.WSC.l(C.hist(), 8192n, os, P2, Lws.HWP(P2, hPh), Q, hPQ, hPO)
              +hgC = GKC({TK}, {DPG}, Q, Equal.trans(Nat, Pk.lenn({TK}), P2, Q, tl1, hPQ))
              +hsgk = (%ek : {{C.spec_go(True{{}}, {A}, _, n, inb, eof, stop, vs2, ml, e0) == {SG} : C.Sx}}; hsg)
              +hx = Equal.cong(C.Sx, List<&1, C.Sx>, s => Con{{s, {TV}}}, {SG}, {SGK}, Equal.sym(C.Sx, {SGK}, {SG}, hsgk))
              +hkey = Lk2.KEYQ(inb, key, {RP}, {RC}, e32, h32e, hit, hX, hQC)
              +r1 = Lws.FRC(K, hok, out, z, Q, lim, e0, ml, Pv, Q6, h1, e15, h15, hQ, p, hp, hp32, e32, h32e, I, N, n, d, T0, ev, vs2, inb, eof, stop, eof, G, os, r, oN, fs, ps, done, D, o, tl, o2, pad, B,
                Lrg.EV.hd({EVA}), Lrg.EV.h2({EVA}), h6, Lrg.EV.hn({EVA}), Lrg.EV.hzI({EVA}), hE, ENVD(z, I, N, n, d, eof, e, lim, Q, env), seen, pos, hI, hpo, hpd, hT, hBz, hIB, htl, hob, hD, hout, gz, hbn, hck,
                P2, hPh, hPQ, hPO, hT0, {SGK}, {{==}}, vt, hEdF, hV0, vc)
              +hn = Lrn6.HN(K, {OUTC}, z, Q, lim, e0, ml, Pv, Q6, T0, {W0C}, {DPG}, {DNC}, D, {KC}, {VDK}, r1, e32, h32e, I, N, n, d, True{{}}, {CKQ}, inb, eof, stop, vs2, vt, {{==}}, vc, hX0)
              +bi0 = Ljk.BIJ({RP}, n, {RB_}, {RC}, Pk.packr(13n, {TK}), C.hist(), D, total, C.hist(), eofr, C.hist(), inb, {L2}, out, Wb, {TK}, {DPG}, {JC}, 13n, Rs.OB.mk(13n, {{==}}, Pk.packr(13n, {TK}), Pk.packr.perf(13n, {TK}), {TK}, hO13, Lm.BAP(13n, {TK}, hO13)), hpT, hemT, OCU(y, em, pos, l, U32.to_nat(C.hist()), out, {DPG}, Wb, hu2))
              +cf = Lrn4.FIRST(K, {OUTC}, z, Q, lim, e0, ml, Pv, Q6, T0, {W0C}, {DPG}, {DNC}, D, {VDK}, seen, {RP}, n, {RB_}, {RC}, Pk.packr(13n, {TK}), C.hist(), crc, cnt, D, total, C.hist(), eofr, C.hist(), {OC2}, inb, r1, {A}, n, eof, stop, xs, key, {TV}, fuel, lim, e, e32, h32e,
                hn, hX, hQC, {{==}}, hc, hcn, C.hist(), {{==}}, Equal.trans(Nat, U32.to_nat(C.hist()), P2, Q, hPh, hPQ), e15, h15, hQ, {WBC}, bi0, hx, hkey)
              +hll = Nt.nlt.le(U32.to_nat(C.pl_lim(e0)), U32.to_nat(lim), Nt.u.nlt(lim, C.pl_lim(e0), hLL))
              +rcr = Lw.RCX(K, {OUTC}, Q, C.pl_lim(e0), {WBC}, z, e, fuel, lim, hll, {OC2}, {CRESC}, {VSRC}, {LHC}, P2, hcf, cf)
              %Equal.sym(U32, k2, {CKQ}, ek) : {FTOKY}
              ({JC}, (Ljk.JOB(U32.to_nat(C.hist()), {L2}, out, {DPG}, Wb, {TK}, {JC}, Q, OCU(y, em, pos, l, U32.to_nat(C.hist()), out, {DPG}, Wb, hu2), hgC, hemT, hlC), (T0, ({W0C}, ({DPG}, ({DNC}, (D, ({KC}, (r1, (%Equal.sym(C.Cr, {CHTY}, {CRESC}, eq) : Lw.RCR(_, K, z, e, lim, Q, {OUTC}, {WBC}, {VSRC}, {LHC}); rcr))))))))))

# Exported: the run at a flag-True hit that is cut (lht's HTC, lhj's HTY):
# as FTN, with the chain's window y holding os (BA)
def FTC({FTCP}) -> {FTORY}:
  +hcf = Lp.HY.cf(d, z, I, N, n, eof, e, lim, Q, P2, vv2, inb, stop, hy)
  +env = Lp.HY.env(d, z, I, N, n, eof, e, lim, Q, P2, vv2, inb, stop, hy)
  +hE = Lp.ENV.hE(z, I, N, n, d, eof, e, lim, Q, env)
  +hRP = RPN(eof, {MFL}, z, I, N, {TM}, Q, {FF}, G, os, pos, {SH}, hI, hE, hT)
  +hri = Ws.INV.R({MFL}, 8n, z, I, N, eof, {TM}, Q, {FF}, os, G, pos, {SH}, hI)
  +sk = Lht.SGK(True{{}}, {A}, k2, n, inb, eof, stop, vs2, ml, e0, C.Vw{{{A}, n, inb, eof, stop}}, xs, key, hsg)
  +hitk = (%sk : {{U32.is_eq(((({RP} + inb) << 3n) - {RC} : U32), _) == True{{}} : Bool}}; hit)
  FTC2({FTCV}, Lht.HBK(r, inb, k2, N, e32, h32e, hri, hRP, hV0, hsk, hK2, hitk))
""")

# ------------------------------------------------------------------ HTW
PRE = FTNP[:FTNP.index("+seen:")]
PREV = FTNV[:FTNV.index("seen,")]
HTWT = f"Lht.HTW<K, c, crc, cnt, total, from, eofr, em, {OC}, eof, d, z, I, N, n, e, lim, Q, G, out, m, Wb, P2, xs, n, inb, eof, stop, key, {TV}, fuel>"
FTWP = (PRE + f"-c: C.Ch, +crc: U32, +cnt: U32, +total: U32, +from: U32, +eofr: Bool, +em: U32, +l: List<&2, Lp.Od>, +G: List<&2, U32>, +m: Nat, +hw: {HTWT}, "
        "+hsk: {Lp.stk(c) == False{} : Bool}, +hit: {U32.is_eq(Ladvn.pq(c, inb), key) == True{} : Bool}")
CHTc = f"C.ch_hit(True{{}}, c, xs, n, inb, eof, stop, key, {TV}, fuel, lim, e)"
CHT_ = f"C.ch_hit(True{{}}, _, xs, n, inb, eof, stop, key, {TV}, fuel, lim, e)"
TAILV = "seen, os, pos, r, oN, fs, ps, done, D, o, tl, o2, pad, B, crc, cnt, total, from, eofr, em, l, G, ow, hI, hpd, hT, hBz, hIB, htl, hob, hD, hc, hcn, hout, gz, hu, hem, hsk0, hit0, efp, eg, hck"
w(f"""
# The chain at its head
# ---------------------

# Exported: the run at a flag-True hit from lht's HTW (a chain with CI):
# FTN when it is not cut, FTC when it is (its window packr(e, os))
def FTW({FTWP}) -> FTO({CHTc}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, {VDS2}):
  match hw:
    case Lht.HTW{{+seen, +os, +pos, +r, +oN, +fs, +ps, +done, +D, +o, +tl, +o2, +pad, +B, +efp, +ow, +hI, +hpd, +hT, +hBz, +hIB, +htl, +hob, +hD, +hc, +hcn, +hout, +gz, +hm, +ec, +ht, +hem, +hu}}:
      match ht:
        case Lht.HTN{{+T0, +hT0, +eq, +eg, +hck}}:
          +hsk0 = (%ec : {{Lp.stk(_) == False{{}} : Bool}}; hsk)
          +hit0 = (%ec : {{U32.is_eq(Ladvn.pq(_, inb), key) == True{{}} : Bool}}; hit)
          %Equal.sym(C.Ch, c, {C0}, ec) : FTO({CHT_}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, {VDS2})
          FTN({PREV}{TAILV}, T0, hT0, eq)
        case Lht.HTC{{+T0, +hT0, +eq, +eg, +hck}}:
          +hsk0 = (%ec : {{Lp.stk(_) == False{{}} : Bool}}; hsk)
          +hit0 = (%ec : {{U32.is_eq(Ladvn.pq(_, inb), key) == True{{}} : Bool}}; hit)
          +hO = OWB(os, pos, G, lim, Q, e, ow, Lr.CF.hlim(P2, e, lim, Q, Lp.HY.cf(d, z, I, N, n, eof, e, lim, Q, P2, vv2, inb, stop, hy)))
          %Equal.sym(C.Ch, c, {C0}, ec) : FTO({CHT_}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, {VDS2})
          FTC({PREV}{TAILV}, e, Pk.packr(e, os), Rs.OB.mk(e, Lr.CF.h2(P2, e, lim, Q, Lp.HY.cf(d, z, I, N, n, eof, e, lim, Q, P2, vv2, inb, stop, hy)), Pk.packr(e, os), Pk.packr.perf(e, os), os, hO, Lm.BAP(e, os, hO)), T0, hT0, eq)
""")

# ------------------------------------------------------------------ HTY
HTYT = f"Lhj.HTY<K, c, crc, cnt, total, from, eofr, em, {OC}, eof, d, z, I, N, n, e, lim, Q, G, out, Wb, m, P2, xs, n, inb, eof, stop, key, {TV}, fuel>"
FTJP = FTWP.replace(f"+hw: {HTWT}", f"+hy3: {HTYT}")
w(f"""
# Exported: the run at a flag-True hit from lhj's HTY (a chain with CJ, its
# window the resolved y holding os): always cut, FTC
def FTJ({FTJP}) -> FTO({CHTc}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, {VDS2}):
  match hy3:
    case Lhj.HTY{{+seen, +os, +pos, +r, +oN, +fs, +ps, +done, +D, +o, +tl, +o2, +pad, +B, +efp, +ow, +hI, +hpd, +hT, +hBz, +hIB, +htl, +hob, +hD, +hc, +hcn, +hout, +gz, +hm, +y, +ey, +h2y, +hyy, +hOy, +hby, +hu, +hem, +ec, +eg, +T0, +hT0, +eq, +hck}}:
      +hsk0 = (%ec : {{Lp.stk(_) == False{{}} : Bool}}; hsk)
      +hit0 = (%ec : {{U32.is_eq(Ladvn.pq(_, inb), key) == True{{}} : Bool}}; hit)
      %Equal.sym(C.Ch, c, {C0Y}, ec) : FTO({CHT_}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, {VDS2})
      FTC({PREV}{TAILV}, ey, y, Rs.OB.mk(ey, h2y, y, hyy, os, hOy, hby), T0, hT0, eq)
""")

# ------------------------------------------------------------------ CW
HCF = "Lp.HY.cf(d, z, I, N, n, eof, e, lim, Q, P2, vv2, inb, stop, hy)"
CWH = ("-c: C.Ch, +G: List<&2, U32>, +m: Nat, "
       "+hk: {Lp.stk(c) == False{} : Bool}, +hat: {Ladvn.pat(c) == True{} : Bool}, +hgo: {Ladvn.pgo(c) == True{} : Bool}, +hf: {Lhf.rfl(c) == True{} : Bool}, +hit: {U32.is_eq(Ladvn.pq(c, inb), key) == True{} : Bool}")
FTOC = f"FTO({CHTc}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, {VDS2})"
CJL = "Lcw1.Cj{x, pj, l, y, crc, cnt, total, from, em, eofr}"
CSL = "Lsw2.Cs{x, pj, l, crc, cnt, total, from, em, eofr, s}"
CHSL = f"Lsw2.chs({CSL}, d, z, I, N, n, e)"
w(f"""
# The chain's window
# ------------------

# CJ's case (lcw1's CJD gives its data): lhj's HTJ, FTJ
def FTOJ({PRE}{CWH}, +hcw: Lw.CJ(c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), r: Sigma<&2, &2, Lcw1.Cj, cj => {{c == Lcw1.chj(cj, d, z, I, N, n, e) : C.Ch}}>) -> {FTOC}:
  match r:
    case (+cj, +ec):
      match cj:
        case {CJL.replace("{", "{+").replace(", ", ", +")}:
          FTJ({PREV}c, crc, cnt, total, from, eofr, em, l, G, m, Lhj.HTJ(c, K, eof, d, z, I, N, n, e, lim, Q, out, Wb, G, m, P2, {HCF}, xs, n, inb, eof, stop, key, {TV}, fuel, hcw, hat, hf, {CJL}, ec), hk, hit)

# CI's case (lswp2's DESCK gives its data): lht's HTI, FTW
def FTOI({PRE}{CWH}, +hcw: Lr.CI(c, c, c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), r: Sigma<&2, &2, Lsw2.Cs, cs => {{c == Lsw2.chs(cs, d, z, I, N, n, e) : C.Ch}}>) -> {FTOC}:
  match r:
    case (+cs, +ec):
      match cs:
        case {CSL.replace("{", "{+").replace(", ", ", +")}:
          %Equal.sym(C.Ch, c, {CHSL}, ec) : FTO({CHT_}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, {VDS2})
          FTW({PREV}{CHSL}, crc, cnt, total, from, eofr, em, l, G, m,
            Lht.HTI(x, pj, l, crc, cnt, total, from, em, eofr, s, K, eof, d, z, I, N, n, e, lim, Q, out, Wb, G, m, P2, {HCF}, xs, n, inb, eof, stop, key, {TV}, fuel,
              (%ec : Lr.CI(_, _, _, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m); hcw), (%ec : {{Ladvn.pat(_) == True{{}} : Bool}}; hat), (%ec : {{Ladvn.pgo(_) == True{{}} : Bool}}; hgo), (%ec : {{Lhf.rfl(_) == True{{}} : Bool}}; hf)),
            (%ec : {{Lp.stk(_) == False{{}} : Bool}}; hk), (%ec : {{U32.is_eq(Ladvn.pq(_, inb), key) == True{{}} : Bool}}; hit))

# Exported: the run at a flag-True hit (ladvn's pat, pgo, the key at pq;
# lhf's rfl) from a chain with CW (lwin) that is not stk
def FTOW(j: Bool, {PRE}{CWH.replace("-c: C.Ch", "c: C.Ch")}, +hcw: Lw.CW(j, c, c, c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m)) -> {FTOC}:
  match j:
    case True{{}}:
      FTOJ({PREV}c, G, m, hk, hat, hgo, hf, hit, hcw, Lcw1.CJD(c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, hcw))
    case False{{}}:
      FTOI({PREV}c, G, m, hk, hat, hgo, hf, hit, hcw, Lsw2.DESCK(c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, hok, hcw))
""")


# the regions run at their own lim pl_lim(e0) (run.bend's chain at its lim
# >= that, VX's hLL): the region's terms (its EV and VC, the run, its rest
# and stops) are at pl_lim(e0), the chain's at lim
REG = r"(Lg1\.EV<|Lrg\.VC<|Lws\.FRN\(|Lws\.FRC\(|Lrn6\.HN\(|Lrn4\.FIRST\(|Lrg\.RN<|Lrn1\.rvt\(|Lrn1\.rlh\()([^;]*?)Q, lim, e0"


def region_lim(text):
    import re
    return re.sub(REG, lambda m: m.group(1) + m.group(2) + "Q, C.pl_lim(e0), e0", text)


# a let of a rewrite (%e : T; x) can't be inferred: inline it at its uses
def inline_rw(text):
    import re
    res = []
    for blk in re.split(r"(?m)^(?=def )", text):
        lines = blk.split("\n")
        subs = {}
        outl = []
        for ln in lines:
            m = re.match(r"^\s*\+(\w+) = (\(%.*\))$", ln)
            if m:
                v0 = m.group(2)
                for k, v in subs.items():
                    v0 = re.sub(r"\b%s\b" % k, lambda _m: v, v0)
                subs[m.group(1)] = v0
                continue
            for k, v in subs.items():
                ln = re.sub(r"\b%s\b" % k, lambda _m: v, ln)
            outl.append(ln)
        res.append("\n".join(outl))
    return "".join(res)


with open(p, "w") as f:
    f.write(region_lim(inline_rw("".join(out))))
