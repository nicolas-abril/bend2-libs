#!/usr/bin/env python3
# Writes pgzip/par/proof/lrnx.bend (a round into a new view):
#   python3 pgzip/par/proof/gen_lrnx.py pgzip/par/proof/lrnx.bend
import sys

o = []
w = o.append

VW = "+K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat"
VWV = "K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m"
OLD = "+P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +inb: U32, +Sx: Nat, +hs: {U32.to_nat((inb - base : U32)) == Sx : Nat}, +hib: {Nat.is_lt(U32.to_nat(inb), U32.to_nat(base)) == False{} : Bool}, +hst: {stop == (inb << 3n : U32) : U32}, +hSN: {Nat.is_lt(Sx, 1n+N) == True{} : Bool}, +hr: {Bool.or(eof, Bool.not(Nat.is_lt(N, Nat.add(Nat.add(3n, Sx), 1024n)))) == True{} : Bool}, +hk: {R4.isok(K) == True{} : Bool}"
OLDV = "P, v, base, stop, hy, inb, Sx, hs, hib, hst, hSN, hr, hk"
HQV = "P, v, base, stop, hy, inb, Sx, hs, hib, hst, hSN, hr, hk"
NW = "+N2: Nat, +d2: Nat, +n2: U32, +eof2: Bool, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +he: Lv.EOK(eof, eof2, N, Sx, N2), +P2: Nat, +v2: Nat, +stop2: U32"
NWV = "N2, d2, n2, eof2, hN, he, P2, v2, stop2"
A2 = "Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2)))"
V2 = "K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb"
HY2 = lambda s: "Lp.HY(d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, P2, v2, inb, %s)" % s
CS = "Lsw2.chs(cs, d, z, I, N, n, e)"
def SW(c):
    return "C.swap(%s, %s, n2, (inb - base : U32), eof2)" % (c, A2)
def ADV(c, s):
    return "C.adv(1n, C.adv_go(C.place(%s, inb), %s), lim, e, %s, inb)" % (c, s, s)
def q(x, k):
    return ", ".join([x] * k)
HYPS = lambda c: "+hdn: {Lp.dn(C.place(%s, base), stop) == True{} : Bool}, +hnf: {Lnf.nfc(%s) == True{} : Bool}, +hsk: {Lp.stk(%s) == False{} : Bool}" % (c, c, c)
HYPV = "hdn, hnf, hsk"

def none_res(c):
    pp = ADV(SW(c), "stop2")
    return ("Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {Nat.is_lt(m2, 4n+N2) == True{} : Bool}, _ => "
            "Sigma<&2, &2, {C.ch_round(C.Cr{%s, base, Con{C.SNone{C.Vw{%s, n2, inb, eof2, stop2}}, t}, h}, fuel, lim, e) == C.ch_if(Lp.dn(%s, stop2), Lp.pc(%s), inb, stop2, t) : C.Cr}, _ => "
            "Sigma<&2, &2, Lrnd.AQ1(%s, %s, %s, inb, stop2, G, m2), _ => {Lnf.nfc(Lp.pc(%s)) == True{} : Bool}>>>>") % (c, A2, pp, pp, q(pp, 8), SW(c), V2, pp)

def got_res(c):
    pk = ADV(SW(c), "key")
    pp = ADV("Lp.pc(%s)" % pk, "stop2")
    return ("Sigma<&2, &2, List<&2, U32>, G1 => Sigma<&2, &2, Nat, m1 => "
            "Sigma<&2, &2, {C.ch_round(C.Cr{%s, base, Con{C.SGot{C.Vw{%s, n2, inb, eof2, stop2}, x, key}, t}, h}, fuel, lim, e) == C.ch_if(Lp.dn(%s, stop2), Lp.pc(%s), inb, stop2, t) : C.Cr}, _ => "
            "Sigma<&2, &2, Lrnd.AQ1(%s, Lp.pc(%s), %s, inb, stop2, G1, m1), _ => {Lnf.nfc(Lp.pc(%s)) == True{} : Bool}>>>>") % (c, A2, pp, pp, q(pp, 8), pk, V2, pp)

HHIT = lambda c: "+hhit: {Lsw2.hitf(%s, key) == False{} : Bool}" % ADV(SW(c), "key")

w("""# A round into a new view (chain.bend's ch_round at SNone and at SGot when
# the region is not hit; PAR-PLAN.md 10): from where the last region left
# the chain (dn at its stop 8 inb, CI, not stk, not RFull, in a gzip file's
# mode), the round is ch_if after its steps in the new view, with AQ1
# there and the chain still not at RFull. Written by gen_lrnx.py.
import Base
import ../../../deflate/proof/wput.bend as Wp
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../chain.bend as C
import ./lround.bend as Lr
import ./lplace.bend as Lp
import ./lview.bend as Lv
import ./lrnd.bend as Lrnd
import ./lswp2.bend as Lsw2
import ./lnfl.bend as Lnf
import ./lhq.bend as Lhq
""")

# NONE
w("def RNONE3(+cs: Lsw2.Cs, %s, %s, %s, +hy2: %s, +hne: {U32.is_eq(n2, 0) == False{} : Bool}, +hnf: {Lnf.nfc(%s) == True{} : Bool}, -t: List<&1, C.Sx>, -h: Bool, +fuel: Nat, +r: %s) -> %s:" % (
    VW, OLD, NW, HY2("stop2"), CS,
    "Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {Nat.is_lt(m2, 4n+N2) == True{} : Bool}, _ => Sigma<&2, &2, {C.ch_none(False{}, %s, %s, n2, inb, eof2, stop2, base, t, fuel, lim, e) == C.ch_if(Lp.dn(%s, stop2), Lp.pc(%s), inb, stop2, t) : C.Cr}, _ => Lrnd.AQ1(%s, %s, %s, inb, stop2, G, m2)>>>" % (CS, A2, ADV(SW(CS), "stop2"), ADV(SW(CS), "stop2"), q(ADV(SW(CS), "stop2"), 8), SW(CS), V2),
    none_res(CS)))
w("  match r:")
w("    case (+m2, +r1):")
w("      match r1:")
w("        case (+hm, +r2):")
w("          match r2:")
w("            case (+eq, +aq):")
w("              (m2, (hm, ((%%Equal.sym(Bool, U32.is_eq(n2, 0), False{}, hne) : {C.ch_none(_, %s, %s, n2, inb, eof2, stop2, base, t, fuel, lim, e) == C.ch_if(Lp.dn(%s, stop2), Lp.pc(%s), inb, stop2, t) : C.Cr}; eq), (aq, Lnf.NFA(%s, lim, e, stop2, inb, Lnf.NFS(%s, %s, n2, (inb - base : U32), eof2, hnf))))))" % (
    CS, A2, ADV(SW(CS), "stop2"), ADV(SW(CS), "stop2"), SW(CS), CS, A2))
w("")
w("def RNONE2(+cs: Lsw2.Cs, %s, %s, %s, +hy2: %s, +hne: {U32.is_eq(n2, 0) == False{} : Bool}, +hci: Lr.CI(%s, %s), %s, t: List<&1, C.Sx>, -h: Bool, +fuel: Nat) -> %s:" % (
    VW, OLD, NW, HY2("stop2"), q(CS, 3), VWV, HYPS(CS), none_res(CS)))
w("  RNONE3(cs, %s, %s, %s, hy2, hne, hnf, t, h, fuel, Lsw2.NONE(%s, %s, Sx, N2, d2, n2, eof2, base, inb, hs, hN, he, P2, v2, stop2, hy2, Lhq.HBK(%s, %s, hk, hci), Lhq.HQ(%s, %s, %s, hci, %s), hci, t, fuel))" % (
    VWV, OLDV, NWV, CS, VWV, CS, VWV, CS, VWV, HQV, HYPV))
w("")
RW = lambda c: "(%ec : {Lp.dn(C.place(_, base), stop) == True{} : Bool}; hdn), (%ec : {Lnf.nfc(_) == True{} : Bool}; hnf), (%ec : {Lp.stk(_) == False{} : Bool}; hsk)"
w("def RNONE1(-c: C.Ch, %s, %s, %s, +hy2: %s, +hne: {U32.is_eq(n2, 0) == False{} : Bool}, +hci: Lr.CI(c, c, c, %s), %s, t: List<&1, C.Sx>, -h: Bool, +fuel: Nat, +r: Sigma<&2, &2, Lsw2.Cs, cs => {c == %s : C.Ch}>) -> %s:" % (
    VW, OLD, NW, HY2("stop2"), VWV, HYPS("c"), CS, none_res("c")))
w("  match r:")
w("    case (+cs, +ec):")
w("      %%Equal.sym(C.Ch, c, %s, ec) : %s" % (CS, none_res("_")))
w("      RNONE2(cs, %s, %s, %s, hy2, hne, (%%ec : Lr.CI(_, _, _, %s); hci), %s, t, h, fuel)" % (VWV, OLDV, NWV, VWV, RW("c")))
w("")
w("""# Exported: the round at SNone{view} (not empty) from where the last region
# left the chain: ch_if after one step of the chain swapped into the view
def RNONE(c: C.Ch, %s, %s, %s, +hy2: %s, +hne: {U32.is_eq(n2, 0) == False{} : Bool}, +hci: Lr.CI(c, c, c, %s), %s, t: List<&1, C.Sx>, -h: Bool, +fuel: Nat) -> %s:
  RNONE1(c, %s, %s, %s, hy2, hne, hci, %s, t, h, fuel, Lsw2.DESCK(c, %s, hk, hci))
""" % (VW, OLD, NW, HY2("stop2"), VWV, HYPS("c"), none_res("c"), VWV, OLDV, NWV, HYPV, VWV))

# GOT (miss)
PK = ADV(SW(CS), "key")
PP = ADV("Lp.pc(%s)" % PK, "stop2")
SGR = ("Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {Nat.is_lt(m2, 4n+N2) == True{} : Bool}, _ => Sigma<&2, &2, {C.ch_round(C.Cr{%s, base, Con{C.SGot{C.Vw{%s, n2, inb, eof2, stop2}, x, key}, t}, h}, fuel, lim, e) == C.ch_hit(Lsw2.hitf(%s, key), Lp.pc(%s), x, n2, inb, eof2, stop2, key, t, fuel, lim, e) : C.Cr}, _ => Lrnd.AQ1(%s, %s, %s, inb, key, G, m2)>>>") % (CS, A2, PK, PK, q(PK, 8), SW(CS), V2)
HTR = ("Sigma<&2, &2, {C.ch_hit(False{}, Lp.pc(%s), x, n2, inb, eof2, stop2, key, t, fuel, lim, e) == C.ch_if(Lp.dn(%s, stop2), Lp.pc(%s), inb, stop2, t) : C.Cr}, _ => Lrnd.AQ1(%s, Lp.pc(%s), %s, inb, stop2, G1, m1)>") % (PK, PP, PP, q(PP, 8), PK, V2)
KEYP = "+key: U32, +hyk: %s, +hy2: %s" % (HY2("key"), HY2("stop2"))
KEYV = "key, hyk, hy2"
w("def RGOT4(+cs: Lsw2.Cs, %s, %s, %s, %s, %s, +hnf: {Lnf.nfc(%s) == True{} : Bool}, -x: C.Xs, -t: List<&1, C.Sx>, -h: Bool, +fuel: Nat, +G1: List<&2, U32>, +m1: Nat, +eqr: {C.ch_round(C.Cr{%s, base, Con{C.SGot{C.Vw{%s, n2, inb, eof2, stop2}, x, key}, t}, h}, fuel, lim, e) == C.ch_hit(Lsw2.hitf(%s, key), Lp.pc(%s), x, n2, inb, eof2, stop2, key, t, fuel, lim, e) : C.Cr}, +r: %s) -> %s:" % (
    VW, OLD, NW, KEYP, HHIT(CS), CS, CS, A2, PK, PK, HTR, got_res(CS)))
w("  match r:")
w("    case (+eqh, +aq):")
w("      (G1, (m1, ((%%eqh : {C.ch_round(C.Cr{%s, base, Con{C.SGot{C.Vw{%s, n2, inb, eof2, stop2}, x, key}, t}, h}, fuel, lim, e) == _ : C.Cr}; %%hhit : {C.ch_round(C.Cr{%s, base, Con{C.SGot{C.Vw{%s, n2, inb, eof2, stop2}, x, key}, t}, h}, fuel, lim, e) == C.ch_hit(_, Lp.pc(%s), x, n2, inb, eof2, stop2, key, t, fuel, lim, e) : C.Cr}; eqr), (aq, Lnf.NFA(Lp.pc(%s), lim, e, stop2, inb, Lnf.NFA(%s, lim, e, key, inb, Lnf.NFS(%s, %s, n2, (inb - base : U32), eof2, hnf)))))))" % (
    CS, A2, CS, A2, PK, PK, SW(CS), CS, A2))
w("")
w("def RGOT3(+cs: Lsw2.Cs, %s, %s, %s, %s, %s, +hnf: {Lnf.nfc(%s) == True{} : Bool}, -x: C.Xs, t: List<&1, C.Sx>, -h: Bool, +fuel: Nat, +r: %s) -> %s:" % (
    VW, OLD, NW, KEYP, HHIT(CS), CS, SGR, got_res(CS)))
w("  match r:")
w("    case (+m2, +r1):")
w("      match r1:")
w("        case (+hm, +r2):")
w("          match r2:")
w("            case (+eqr, +aq):")
w("              match aq:")
w("                case (+G1, +a1):")
w("                  match a1:")
w("                    case (+m1, +a2):")
w("                      match a2:")
w("                        case (+ci1, +a3):")
w("                          match a3:")
w("                            case (+hk1, +a4):")
w("                              RGOT4(cs, %s, %s, %s, %s, hhit, hnf, x, t, h, fuel, G1, m1, eqr, Lsw2.HIT0(Lp.pc(%s), %s, G1, m1, P2, v2, inb, stop2, hy2, hk, ci1, hk1, x, n2, eof2, key, t, fuel))" % (
    VWV, OLDV, NWV, KEYV, PK, V2))
w("")
w("def RGOT2(+cs: Lsw2.Cs, %s, %s, %s, %s, %s, +hci: Lr.CI(%s, %s), %s, -x: C.Xs, t: List<&1, C.Sx>, -h: Bool, +fuel: Nat) -> %s:" % (
    VW, OLD, NW, KEYP, HHIT(CS), q(CS, 3), VWV, HYPS(CS), got_res(CS)))
w("  RGOT3(cs, %s, %s, %s, %s, hhit, hnf, x, t, h, fuel, Lsw2.SGOT(%s, %s, Sx, N2, d2, n2, eof2, base, inb, hs, hN, he, P2, v2, stop2, key, hyk, Lhq.HBK(%s, %s, hk, hci), Lhq.HQ(%s, %s, %s, hci, %s), hci, x, t, h, fuel))" % (
    VWV, OLDV, NWV, KEYV, CS, VWV, CS, VWV, CS, VWV, HQV, HYPV))
w("")
w("def RGOT1(-c: C.Ch, %s, %s, %s, %s, %s, +hci: Lr.CI(c, c, c, %s), %s, -x: C.Xs, t: List<&1, C.Sx>, -h: Bool, +fuel: Nat, +r: Sigma<&2, &2, Lsw2.Cs, cs => {c == %s : C.Ch}>) -> %s:" % (
    VW, OLD, NW, KEYP, HHIT("c"), VWV, HYPS("c"), CS, got_res("c")))
w("  match r:")
w("    case (+cs, +ec):")
w("      %%Equal.sym(C.Ch, c, %s, ec) : %s" % (CS, got_res("_")))
w("      RGOT2(cs, %s, %s, %s, %s, (%%ec : {Lsw2.hitf(%s, key) == False{} : Bool}; hhit), (%%ec : Lr.CI(_, _, _, %s); hci), %s, x, t, h, fuel)" % (VWV, OLDV, NWV, KEYV, ADV(SW("_"), "key"), VWV, RW("c")))
w("")
w("""# Exported: the round at SGot{view, x, key} from where the last region left
# the chain, the region not hit (hitf after the step to the key is False):
# ch_if after one more step to the view's stop
def RGOT(c: C.Ch, %s, %s, %s, %s, %s, +hci: Lr.CI(c, c, c, %s), %s, -x: C.Xs, t: List<&1, C.Sx>, -h: Bool, +fuel: Nat) -> %s:
  RGOT1(c, %s, %s, %s, %s, hhit, hci, %s, x, t, h, fuel, Lsw2.DESCK(c, %s, hk, hci))
""" % (VW, OLD, NW, KEYP, HHIT("c"), VWV, HYPS("c"), got_res("c"), VWV, OLDV, NWV, KEYV, HYPV, VWV))
open(sys.argv[1], "w").write("\n".join(o))
