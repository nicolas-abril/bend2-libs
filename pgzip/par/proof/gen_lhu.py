# Writes lhu.bend: the round at a hit whose `ready` flag is True
# (PAR-PLAN.md 10, step 6 (c)). From CRI with hitr True and the flag True
# (lhf's hflr), the round is lhr's FTO over the state's views: the junk J,
# the run r from the hit view on and the chain it leaves (lwin's RCR).
# python3 gen_lhu.py   (from pgzip/par/proof)
import os
here = os.path.dirname(os.path.abspath(__file__))
p = os.path.join(here, "lhu.bend")

out = []
w = out.append

# lhf's names (gen_lhf.py)
GP = "+K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Lcr2.Vq, +fuel: Nat"
GV = "K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel"
GH = "+hk: {R4.isok(K) == True{} : Bool}, +hB0: {Nat.is_lt(0n, B) == True{} : Bool}"
GHV = "hk, hB0"
CRV = "K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq"
# the constants FIRST takes (lrun4)
XP = ("+h1: {Nat.is_lt(e0, 2n) == False{} : Bool}, +e15: Nat, +h15: {e15 == 15n : Nat}, +hQ: {S.p2(e15) == Q : Nat}, +p: U32, +hp: {U32.to_nat(p) == Q : Nat}, "
      "+hp32: {p == 32768 : U32}, +h32e: {e32 == 32n : Nat}")
XV = "h1, e15, h15, hQ, p, hp, hp32, h32e"

CZF = ["w", "j", "d", "I", "N", "n", "eof", "P", "v", "base", "stop", "G", "m", "son", "vds"]


def CZ(**kw):
    return "Lcr2.Cz{" + ", ".join(kw.get(f, f) for f in CZF) + "}"


CW0 = "Lcw2.chw(w, d, z, I, N, n, e)"
I2 = "Nat.add(I, Sx)"
A2 = f"Arr.AR.toArr(Pk.packr(d2, Wp.win(z, {I2}, N2)))"
TV = "Lrg.vsxs(z, vt, ml, e0)"
SW = f"C.swap({CW0}, {A2}, n2, (inb2 - base : U32), eof2)"
P1 = f"C.adv(1n, C.adv_go(C.place({SW}, inb2), key), lim, e, key, inb2)"
C1 = f"Lp.pc({P1})"
VW2 = f"C.Vw{{{A2}, n2, inb2, eof2, stop2}}"
CR = f"C.Cr{{{CW0}, base, Con{{C.SGot{{{VW2}, x, key}}, {TV}}}, h}}"

V1P = (f"+w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, "
       f"+hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +hcw: Lw.CW(j, {CW0}, {CW0}, {CW0}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), "
       f"+hsk: {{Lp.stk({CW0}) == False{{}} : Bool}}, +hnf: {{Lnf.nfc({CW0}) == True{{}} : Bool}}, +hdn: {{Lp.dn(C.place({CW0}, base), stop) == True{{}} : Bool}}")
V1V = "w, j, d, I, N, n, eof, P, v, base, stop, G, m, hy, hcw, hsk, hnf, hdn"
V2P = (f"+vt: List<&2, Lrg.Vd>, +inb2: U32, +Sx: Nat, +hs: {{U32.to_nat((inb2 - base : U32)) == Sx : Nat}}, +hib: {{Nat.is_lt(U32.to_nat(inb2), U32.to_nat(base)) == False{{}} : Bool}}, "
       f"+hst: {{stop == (inb2 << 3n : U32) : U32}}, +hSN: {{Nat.is_lt(Sx, 1n+N) == True{{}} : Bool}}, +hr: {{Bool.or(eof, Bool.not(Nat.is_lt(N, Nat.add(Nat.add(3n, Sx), 1024n)))) == True{{}} : Bool}}, "
       f"+N2: Nat, +d2: Nat, +n2: U32, +eof2: Bool, +hN: {{Nat.is_lt(Nat.add(Sx, N2), N) == False{{}} : Bool}}, +he: Lv.EOK(eof, eof2, N, Sx, N2), +P2: Nat, +vv2: Nat, +stop2: U32, "
       f"+hy2: Lp.HY(d2, z, {I2}, N2, n2, eof2, e, lim, Q, P2, vv2, inb2, stop2), +hB: {{Nat.is_lt(Nat.add(4n+N2, Lcr2.obn(out, Wb, Q)), B) == True{{}} : Bool}}, +key: U32, "
       f"+hyk: Lp.HY(d2, z, {I2}, N2, n2, eof2, e, lim, Q, P2, vv2, inb2, key), +pv: Lcr2.VR<z, e, lim, Q, ml, e0, Pv, Q6, e32, Lcr2.obn(out, Wb, Q), B, False{{}}, {I2}, N2, eof2, inb2, stop2, vt, Tq>, +h: Bool")
V2V = "vt, inb2, Sx, hs, hib, hst, hSN, hr, N2, d2, n2, eof2, hN, he, P2, vv2, stop2, hy2, hB, key, hyk, pv, h"
# the hit view's facts FTN takes (lcr2's VX)
SGK2 = f"C.spec_go(True{{}}, {A2}, k2, n2, inb2, eof2, stop2, vs2, ml, e0)"
VFP = (f"+k2: U32, +vs2: U32, +ev: Lg1.EV<z, {I2}, N2, n2, d2, Q, C.pl_lim(e0), e0, ml, Pv, Q6>, +h6: {{Nat.is_lt(6n+d2, 32n) == True{{}} : Bool}}, "
       f"+hEdF: {{Nat.is_lt(Wr.ew(8n, False{{}}, N2), Lk.Bd(d2)) == True{{}} : Bool}}, +hV0: {{Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(inb2), N2)), Arr.C4.Nat.up(e32, 1n)) == True{{}} : Bool}}, "
       f"+hX0: {{Nat.is_lt(Rd.e8(U32.to_nat(inb2)), Arr.C4.Nat.up(e32, 1n)) == True{{}} : Bool}}, +hK2: {{Nat.is_lt(U32.to_nat(U32.shrn(k2, 3n)), N2) == True{{}} : Bool}}, "
       f"+hLL: {{U32.is_lt(lim, C.pl_lim(e0)) == False{{}} : Bool}}")
VFV = "k2, vs2, ev, h6, hEdF, hV0, hX0, hK2, hLL"
VDT = f"Con{{Lrg.Vd{{{I2}, N2, n2, d2, True{{}}, k2, inb2, eof2, stop2, vs2}}, vt}}"


def FTO(lhs, vds=VDT):
    return f"Lhr.FTO({lhs}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, {vds})"


TLX = f"x, n2, inb2, eof2, stop2, key, {TV}, fuel, lim, e"
EGT = f"{{C.ch_round({CR}, fuel, lim, e) == C.ch_hit(Lsw2.hitf({P1}, key), {C1}, {TLX}) : C.Cr}}"
RGT = (f"Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {{Nat.is_lt(m2, 4n+N2) == True{{}} : Bool}}, _ => Sigma<&2, &2, Lcw1.AQW({P1}, {SW}, K, d2, z, {I2}, N2, n2, eof2, e, lim, Q, out, Wb, inb2, key, G, m2), _ => "
       f"{{Lnf.nfc({C1}) == True{{}} : Bool}}>>>")
HHP = f"+hh2: {{Lsw2.hitf({P1}, key) == True{{}} : Bool}}, +hfl2: {{Lhf.rfl({C1}) == True{{}} : Bool}}"
HX = (f"(%Equal.trans(C.Pp, {P1}, C.place({C1}, inb2), C.Pp{{{C1}, Ladvn.pq({C1}, inb2), Ladvn.pat({C1}), Ladvn.pgo({C1})}}, hpe1, Ladvn.PLG({C1}, inb2)) : "
      f"{{Lsw2.hitf(_, key) == True{{}} : Bool}}; hh2)")
GA = f"Bool.and(Ladvn.pgo({C1}), Ladvn.pat({C1}))"
EK = f"U32.is_eq(Ladvn.pq({C1}, inb2), key)"
HGA = f"Lhq.ANDL({GA}, {EK}, {HX})"
HGO = f"Lhq.ANDL(Ladvn.pgo({C1}), Ladvn.pat({C1}), {HGA})"
HAT = f"Lhq.ANDR(Ladvn.pgo({C1}), Ladvn.pat({C1}), {HGA})"
HIT = f"Lhq.ANDR({GA}, {EK}, {HX})"
VC = f"Lvr.VRC(z, e, lim, Q, ml, e0, Pv, Q6, e32, Lcr2.obn(out, Wb, Q), B, {I2}, N2, eof2, inb2, stop2, vt, Tq, pv, n2, d2, {I2}, {{==}}, inb2, {{==}})"
EQT = (f"Equal.sym(C.Cr, C.ch_round({CR}, fuel, lim, e), C.ch_hit(True{{}}, {C1}, {TLX}), Equal.trans(C.Cr, C.ch_round({CR}, fuel, lim, e), C.ch_hit(Lsw2.hitf({P1}, key), {C1}, {TLX}), C.ch_hit(True{{}}, {C1}, {TLX}), eg, "
       f"Equal.cong(Bool, C.Cr, bb => C.ch_hit(bb, {C1}, {TLX}), Lsw2.hitf({P1}, key), True{{}}, hh2)))")
FTOWV = (f"x, K, hk, out, Wb, z, Q, lim, e0, ml, Pv, Q6, h1, e15, h15, hQ, p, hp, hp32, e32, h32e, e, fuel, {I2}, N2, n2, d2, eof2, inb2, stop2, key, k2, vs2, vt, P2, vv2, hy2, "
         f"ev, h6, hEdF, hV0, hX0, hK2, {VC}, hLL, hsg2")


def nest(names, body, ind, h="h"):
    s = ""
    for i, k in enumerate(names[:-1]):
        nxt = names[-1] if i == len(names) - 2 else f"{h}{i+1}"
        cur = h if i == 0 else f"{h}{i}"
        s += " " * ind + f"match {cur}:\n" + " " * (ind + 2) + f"case (+{k}, +{nxt}):\n"
        ind += 4
    return s + " " * ind + body + "\n"


w("""# The round at a hit whose `ready` flag is True (PAR-PLAN.md 10, step 6
# (c)). At a hit (lcr2's hitr) whose flag is True (lhf's hflr), ch_hit
# takes the regions from the hit view on (ch_full's True branch): lhr's
# FTOW from the chain after the hit's step (lcw2's EGOT, RGOTW: CW, not stk,
# pat, pgo, the key at pq) and the hit view's facts (lcr2's RG with VX, the
# views after it by lvr's VRC). ROUNDT: from CRI with hitr True and the flag
# True, the round is lhr's FTO over the state's views (czv).
# Written by gen_lhu.py.
import Base
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/wput.bend as Wp
import ../../../deflate/proof/wrun.bend as Wr
import ../../../deflate/proof/reader.bend as Rd
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/lists.bend as Lk
import ../chain.bend as C
import ./lplace.bend as Lp
import ./ladvn.bend as Ladvn
import ./lnfl.bend as Lnf
import ./lview.bend as Lv
import ./lhq.bend as Lhq
import ./lswp2.bend as Lsw2
import ./lwin.bend as Lw
import ./lcw1.bend as Lcw1
import ./lcw2.bend as Lcw2
import ./lcr2.bend as Lcr2
import ./lgr.bend as Lg1
import ./lrg.bend as Lrg
import ./lvr.bend as Lvr
import ./lhf.bend as Lhf
import ./lhr.bend as Lhr
import ./lrun1.bend as Lrn1
import ./lja.bend as Lj
import ./lfin.bend as Lfin
import ./ljr1.bend as Ljr
import ../../../deflate/proof/wout.bend as Wo

# Exported: the state's views
def czv(+cz: Lcr2.Cz) -> List<&2, Lrg.Vd>:
  match cz:
    case Lcr2.Cz{+w, +j, +d, +I, +N, +n, +eof, +P, +v, +base, +stop, +G, +m, +son, +vds}:
      vds
""")

w(f"""
# The round at the SGot view
# --------------------------

def RHT2(-x: C.Xs, {GP}, {GH}, {XP}, {V1P}, {V2P}, {VFP}, +hsg2: {{{SGK2} == C.SGot{{{VW2}, x, key}} : C.Sx}}, {HHP}, +eg: {EGT}, +r: {RGT}) -> {FTO(f"C.ch_round({CR}, fuel, lim, e)")}:
""")
w(nest(["m1s", "hm", "aqw1", "nf1"], "match aqw1:\n" + " " * 16 + "case (+G1, +a1):\n" + nest(["m1", "j1", "hcw1", "hsk1", "hpe1", "hor1"],
   f"%{EQT} : {FTO('_')}\n" + " " * 38 + f"Lhr.FTOW(j1, {FTOWV}, {C1}, G1, m1, hsk1, {HAT}, {HGO}, hfl2, {HIT}, hcw1)", 18, "a1"), 2, "r"))

w(f"""
def RHT1(-x: C.Xs, {GP}, {GH}, {XP}, {V1P}, {V2P}, {VFP}, +hsg2: {{{SGK2} == C.SGot{{{VW2}, x, key}} : C.Sx}}, {HHP}) -> {FTO(f"C.ch_round({CR}, fuel, lim, e)")}:
  RHT2(x, {GV}, {GHV}, {XV}, {V1V}, {V2V}, {VFV}, hsg2, hh2, hfl2, Lcw2.EGOT({CW0}, {A2}, n2, inb2, eof2, stop2, x, key, base, {TV}, h, fuel, lim, e), Lcw2.RGOTW(j, {CW0}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, P, v, base, stop, hy, inb2, Sx, hs, hib, hst, hSN, hr, hk, N2, d2, n2, eof2, hN, he, P2, vv2, key, hyk, hcw, hdn, hnf, hsk))
""")


def CRS(s):
    return f"C.Cr{{{CW0}, base, Con{{{s}, {TV}}}, h}}"


def RND(s, vds=VDT):
    return FTO(f"C.ch_round({CRS(s)}, fuel, lim, e)", vds)


w(f"""
# Exported: the round at an SGot view s = spec_go(True, ..) that is a hit
# at flag True
def RTS(s: C.Sx, {GP}, {GH}, {XP}, {V1P}, {V2P}, {VFP}, +hs2: {{{SGK2} == s : C.Sx}}, +hsg: Lcr2.SGE(s, {A2}, n2, inb2, eof2, stop2, key), +hh: {{Lcr2.hitv(s, {CW0}, base, lim, e) == True{{}} : Bool}}, +hfl: {{Lhf.hflv(s, {CW0}, base, lim, e) == True{{}} : Bool}}) -> {RND('s')}:
  match s:
    case C.SNone{{vw}}:
      Nt.clash.ft({RND('C.SNone{vw}')}, hsg)
    case C.SOn{{+st}}:
      Nt.clash.ft({RND('C.SOn{st}')}, hsg)
    case C.SGot{{vw, x, +k}}:
      match hsg:
        case (+evw, +ek):
          %Equal.sym(C.Vw, vw, {VW2}, evw) : {RND('C.SGot{_, x, k}')}
          %Equal.sym(U32, k, key, ek) : {RND(f'C.SGot{{{VW2}, x, _}}')}
          RHT1(x, {GV}, {GHV}, {XV}, {V1V}, {V2V}, {VFV}, (%ek : {{{SGK2} == C.SGot{{{VW2}, x, _}} : C.Sx}}; (%evw : {{{SGK2} == C.SGot{{_, x, k}} : C.Sx}}; hs2)),
            (%ek : {{Lcr2.hitv(C.SGot{{{VW2}, x, _}}, {CW0}, base, lim, e) == True{{}} : Bool}}; (%evw : {{Lcr2.hitv(C.SGot{{_, x, k}}, {CW0}, base, lim, e) == True{{}} : Bool}}; hh)),
            (%ek : {{Lhf.hflv(C.SGot{{{VW2}, x, _}}, {CW0}, base, lim, e) == True{{}} : Bool}}; (%evw : {{Lhf.hflv(C.SGot{{_, x, k}}, {CW0}, base, lim, e) == True{{}} : Bool}}; hfl)))
""")

SGO = f"C.spec_go(ok2, {A2}, k2, n2, inb2, eof2, stop2, vs2, ml, e0)"
VDO = f"Con{{Lrg.Vd{{{I2}, N2, n2, d2, ok2, k2, inb2, eof2, stop2, vs2}}, vt}}"
VXT = f"Lcr2.OX(False{{}}, ok2, z, Q, lim, e0, ml, Pv, Q6, e32, {I2}, Sx, N2, n2, d2, k2, inb2)"
w(f"""
# the hit view runs spec_go (ok2): its VX facts
def RTK(ok2: Bool, {GP}, {GH}, {XP}, {V1P}, {V2P}, +k2: U32, +vs2: U32, +hsg: Lcr2.SGE({SGO}, {A2}, n2, inb2, eof2, stop2, key), +hh: {{Lcr2.hitv({SGO}, {CW0}, base, lim, e) == True{{}} : Bool}}, +hfl: {{Lhf.hflv({SGO}, {CW0}, base, lim, e) == True{{}} : Bool}}, +vx: {VXT}) -> {RND(SGO, VDO)}:
  match ok2:
    case True{{}}:
      match vx:
        case Lcr2.VX{{+hP1, +hX2, +hK2, +hE2, +hS2, +ev2, +h6, +hEd, +hLL}}:
          RTS({SGK2}, {GV}, {GHV}, {XV}, {V1V}, {V2V}, k2, vs2, ev2, h6, hEd, hE2, hX2, hK2, hLL, {{==}}, hsg, hh, hfl)
    case False{{}}:
      Nt.clash.ft({RND(SGO.replace('ok2', 'False{}'), VDO.replace('ok2', 'False{}'))}, hsg)
""")

# ------------------------------------------------------------------ from CRI
VDL = f"Lrg.Vd{{{I2}, N2, n2, d2, ok2, k2, inb2, eof2, stop2, vs2}}"


def RT(cz):
    return FTO(f"C.ch_round(Lcr2.crz({cz}, z, e, ml, e0, h), fuel, lim, e)", f"czv({cz})")


CZF_ = CZ(son="False{}")
w(f"""
# The round from the state
# ------------------------

# Exported: the round from CRI at a hit whose flag is True: lhr's FTO over
# the state's views
def ROUNDT(+cz: Lcr2.Cz, +h: Bool, {GP}, {GH}, {XP}, +hh: {{Lcr2.hitr(cz, z, e, lim, ml, e0) == True{{}} : Bool}}, +hf: {{Lhf.hflr(cz, z, e, lim, ml, e0) == True{{}} : Bool}}, +cri: Lcr2.CRI(cz, {CRV})) -> {RT('cz')}:
  match cz:
    case Lcr2.Cz{{+w, +j, +d, +I, +N, +n, +eof, +P, +v, +base, +stop, +G, +m, +son, +vds}}:
      match son:
        case True{{}}:
          Nt.clash.ft({RT(CZ(son="True{}"))}, hh)
        case False{{}}:
          match cri:
            case (+hy, +cri1):
              match cri1:
                case (+hcw, +cri2):
                  match cri2:
                    case (+hsk, +cri3):
                      match cri3:
                        case (+hnf, +cri4):
                          match cri4:
                            case (+hdn, +vr):
                              match vr:
                                case Lcr2.RE{{+ev, +et}}:
                                  %Equal.sym(List<&2, Lrg.Vd>, vds, [], ev) : {RT(CZ(son="False{}", vds="_"))}
                                  Nt.clash.ft({RT(CZ(son="False{}", vds="[]"))}, (%ev : {{Lcr2.hitr({CZ(son="False{}", vds="_")}, z, e, lim, ml, e0) == True{{}} : Bool}}; hh))
                                case Lcr2.RZ{{+vd2, +vt, +ev, +hz, +pv, +zI, +zN, +zn, +zd, +zk, +zinb, +zeof, +zvs, +zstop, +hvd}}:
                                  %Equal.sym(List<&2, Lrg.Vd>, vds, Con{{vd2, vt}}, ev) : {RT(CZ(son="False{}", vds="_"))}
                                  Nt.clash.ft({RT(CZ(son="False{}", vds="Con{vd2, vt}"))}, Lhf.ZHC(Lrg.vsx(z, vd2, ml, e0), {CW0}, base, lim, e, hz, (%ev : {{Lcr2.hitr({CZ(son="False{}", vds="_")}, z, e, lim, ml, e0) == True{{}} : Bool}}; hh)))
                                case Lcr2.RN{{+vd2, +vt, +ev, +inb2, +Sx, +hs, +hib, +hst, +hSN, +hr, +N2, +d2, +n2, +eof2, +hN, +he, +P2, +vv2, +stop2, +hy2, +hB, +hsx, +hne, +pv, +ok2, +k2, +vs2, +hvd, +vx}}:
                                  %Equal.sym(List<&2, Lrg.Vd>, vds, Con{{vd2, vt}}, ev) : {RT(CZ(son="False{}", vds="_"))}
                                  Nt.clash.ft({RT(CZ(son="False{}", vds="Con{vd2, vt}"))}, (%hsx : {{Lcr2.hitv(_, {CW0}, base, lim, e) == True{{}} : Bool}}; (%ev : {{Lcr2.hitr({CZ(son="False{}", vds="_")}, z, e, lim, ml, e0) == True{{}} : Bool}}; hh)))
                                case Lcr2.RG{{+vd2, +vt, +ev, +inb2, +Sx, +hs, +hib, +hst, +hSN, +hr, +N2, +d2, +n2, +eof2, +hN, +he, +P2, +vv2, +stop2, +hy2, +hB, +key, +hyk, +hsg, +pv, +ok2, +k2, +vs2, +hvd, +vx}}:
                                  %Equal.sym(List<&2, Lrg.Vd>, vds, Con{{vd2, vt}}, ev) : {RT(CZ(son="False{}", vds="_"))}
                                  %Equal.sym(Lrg.Vd, vd2, {VDL}, hvd) : {RT(CZ(son="False{}", vds="Con{_, vt}"))}
                                  RTK(ok2, {GV}, {GHV}, {XV}, {V1V}, {V2V}, k2, vs2, (%hvd : Lcr2.SGE(Lrg.vsx(z, _, ml, e0), {A2}, n2, inb2, eof2, stop2, key); hsg),
                                    (%hvd : {{Lcr2.hitv(Lrg.vsx(z, _, ml, e0), {CW0}, base, lim, e) == True{{}} : Bool}}; (%ev : {{Lcr2.hitr({CZ(son="False{}", vds="_")}, z, e, lim, ml, e0) == True{{}} : Bool}}; hh)),
                                    (%hvd : {{Lhf.hflv(Lrg.vsx(z, _, ml, e0), {CW0}, base, lim, e) == True{{}} : Bool}}; (%ev : {{Lhf.hflr({CZ(son="False{}", vds="_")}, z, e, lim, ml, e0) == True{{}} : Bool}}; hf)), vx)
""")

RNP = ("+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, "
       "+done0: List<&2, U32>, +D0: List<&2, U32>, +kc: U32, +rs0: List<&2, Ljr.Rg>, +vds: List<&2, Lrg.Vd>")
RNV = "K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, rs0, vds"
RVT = f"Lrn1.rvt({RNV}, r)"
VDF = "Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}"
RXV = ("K, out, z, Q, lim, e0, m, P, Q6, T2, Lk.lapp(Wo.tk(Q, os), []), Lk.lapp(Wo.dp(Q, os), G), done, Dz, Lfin.xq(x, inb), "
       "Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}, vt")
RSB = "+I, +N, +n, +d, +ok, +k, +inb, +eof, +vs, +stop, +vt, +evd, +x, +ks, +ms, +kk, +hs, +hk, +hW0, +ev, +T, +W, +G, +os, +done1, +D1, +done, +Dz, +cs, +hT, +hr, +hO, +hB, +hat, +ps, +jl, +key, +T2, +hT2, +jr, +es, +xm, +xa"
w(f"""
# The measure
# -----------

# Exported: a run takes at least one view: B + mesv(rvt(r)) <= mesv(vds)
def RVM(+B: Nat, {RNP.replace("+", "-")}, r: Lrg.RN<{RNV}>) -> {{Nat.is_lt(Nat.add(B, Lcr2.mesv(B, {RVT})), 1n+Lcr2.mesv(B, vds)) == True{{}} : Bool}}:
  match r:
    case Lrg.RS{{{RSB}, +en}}:
      %Equal.sym(List<&2, Lrg.Vd>, vds, Con{{{VDF}, vt}}, evd) : {{Nat.is_lt(Nat.add(B, Lcr2.mesv(B, vt)), 1n+Lcr2.mesv(B, _)) == True{{}} : Bool}}
      Nt.le.refl(Nat.add(B, Lcr2.mesv(B, vt)))
    case Lrg.RX{{{RSB}, +hb, +pv}}:
      %Equal.sym(List<&2, Lrg.Vd>, vds, Con{{{VDF}, vt}}, evd) : {{Nat.is_lt(Nat.add(B, Lcr2.mesv(B, Lrn1.rvt({RXV}, pv))), 1n+Lcr2.mesv(B, _)) == True{{}} : Bool}}
      Nt.le.trans(Nat.add(B, Lcr2.mesv(B, Lrn1.rvt({RXV}, pv))), Lcr2.mesv(B, vt), Nat.add(B, Lcr2.mesv(B, vt)), RVM(B, {RXV}, pv), Nt.le.addl(B, Lcr2.mesv(B, vt)))
""")

with open(p, "w") as f:
    f.write("".join(out))
