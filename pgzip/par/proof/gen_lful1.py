# Writes lful1.bend's FULF section (after the marker line) from templates:
# the chain terms are long, so they are spelled once here.
import sys, os
here = os.path.dirname(os.path.abspath(__file__))
p = os.path.join(here, "lful1.bend")
MARK = "# FULF (written by gen_lful1.py)\n"
top = open(p).read().split(MARK)[0]

WZ = "W.Wz{On.zbr(x, d, z, I, N, n, e), On.zo(x, e), On.zps(x), On.zph(x), On.zla(x)}"
WZo = "W.Wz{On.zbr(x, d, z, I, N, n, e), _, On.zps(x), On.zph(x), On.zla(x)}"
RD = "Rr.Rd{%s, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}"
CH = "C.Ch{%s, em, Lp.ocd(l)}" % (RD % WZ)
CHo = "C.Ch{%s, em, Lp.ocd(l)}" % (RD % WZo)
RB = "C.rebase(%s, e)" % CH
A1 = "C.adv(1n, C.adv_go(C.place(%s, inb), stop), lim, e, stop, inb)" % RB
ENV = "K, d, z, I, N, n, eof, e, lim, Q, out, Wb"
CFn = "Lp.HY.cf(d, z, I, N, n, eof, e, lim, Q, P, v, inb, stop, hy)"
def cf(f): return "Lr.CF.%s(P, e, lim, Q, %s)" % (f, CFn)

EQ = "{C.ch_full((C.rebase(%s, 13n), False{}), xs, nv, inb, eofv, stop, key, t, fuel, lim, e) == C.ch_if(Lp.dn(%s, stop), Lp.pc(%s), inb, stop, t) : C.Cr}" % (CH, A1, A1)
AQ = "Lrnd.AQ1(%s, %s, %s, inb, stop, G2, m)" % (", ".join([A1] * 8), RB, ENV)
RES = "Sigma<&2, &2, List<&2, U32>, G2 => Sigma<&2, &2, %s, _ => %s>>" % (EQ, AQ)
EQH0 = "{C.ch_hit(False{}, %s, xs, nv, inb, eofv, stop, key, t, fuel, lim, e) == C.ch_if(Lp.dn(%s, stop), Lp.pc(%s), inb, stop, t) : C.Cr}" % (RB, A1, A1)
H0 = "Sigma<&2, &2, %s, _ => %s>" % (EQH0, AQ)
RRT = "{C.roomy(C.rebase(%s, 13n), e) == %s : C.Ch}" % (CH, RB)

COMMON = "+K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +v: Nat, +inb: U32, +stop: U32, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, inb, stop), +hko: {R4.isok(K) == True{} : Bool}, +G: List<&2, U32>, +m: Nat, +x: Lp.Zf, +p: Lr.Pl, +l: List<&2, Lp.Od>, +crc: U32, +cnt: U32, +total: U32, +from: U32, +em: U32, +eofr: Bool"
COMMONa = "K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, v, inb, stop, hy, hko, G, m, x, p, l, crc, cnt, total, from, em, eofr"
TAIL = "-xs: C.Xs, +nv: U32, +eofv: Bool, +key: U32, t: List<&1, C.Sx>, +fuel: Nat"
TAILa = "xs, nv, eofv, key, t, fuel"
TAIL4 = TAIL.replace(" t: List", " -t: List")
HK = "+hk: {Lp.stk(%s) == False{} : Bool}" % CH

out = []
w = out.append
w(MARK)
w("""
# the equation and AQ1 put together
def FULF4(%s, %s, +G2: List<&2, U32>, +rr: %s, h0: %s) -> %s:
  match h0:
    case (+eq0, +aq):
      (G2, (Equal.trans(C.Cr, C.ch_full((C.rebase(%s, 13n), False{}), xs, nv, inb, eofv, stop, key, t, fuel, lim, e), C.ch_hit(False{}, %s, xs, nv, inb, eofv, stop, key, t, fuel, lim, e), C.ch_if(Lp.dn(%s, stop), Lp.pc(%s), inb, stop, t), Equal.cong(C.Ch, C.Cr, c => C.ch_hit(False{}, c, xs, nv, inb, eofv, stop, key, t, fuel, lim, e), C.roomy(C.rebase(%s, 13n), e), %s, rr), eq0), aq))
""" % (COMMON, TAIL4, RRT, H0, RES, CH, RB, A1, A1, CH, RB))

w("""
# the window read off WF: roomy after the short rebase is rebase (RR), and
# the rebased chain has CI (lround's RB.W) and is not stk (lmstep's RBK)
def FULF3(%(COMMON)s, %(HK)s, %(TAIL)s, +G2: List<&2, U32>, +ci: Lr.CI(%(RB)s, %(RB)s, %(RB)s, %(ENV)s, G2, m), wf: Lr.WF(%(WZ)s, %(WZ)s, %(WZ)s, from, G, out, d, z, I, N, n, e, lim)) -> %(RES)s:
  match wf:
    case (+os, +w0):
      match w0:
        case (+es, +w1):
          match w1:
            case (+hfo, +w2):
              match w2:
                case (+efp, +w3):
                  match w3:
                    case (+hO, +sv):
                      +eo = Equal.cong(W.Wz, Array<U32>, q => Lr.warr(q), %(WZ)s, Lr.sa(%(WZ)s, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), Arr.AR.toArr(Pk.packr(e, os)), n), es)
                      +hk2 = Equal.trans(Bool, Lp.stk(%(RB)s), Lp.stk(%(CH)s), False{}, Lms.RBK(%(CH)s, e), hk)
                      FULF4(%(COMMONa)s, %(TAILa)s, G2, (%%Equal.sym(Array<U32>, On.zo(x, e), Arr.AR.toArr(Pk.packr(e, os)), eo) : {C.roomy(C.rebase(%(CHo)s, 13n), e) == C.rebase(%(CHo)s, e) : C.Ch}; RR(e, %(h2)s, %(he)s, %(hdW)s, P, %(hP)s, os, Lr.BND(os, e, lim, hO, %(hlim)s), On.zbr(x, d, z, I, N, n, e), On.zph(x), On.zla(x), crc, cnt, total, Lr.pa(p), eofr, Rr.RGo{}, em, Lp.ocd(l), On.zps(x), (%%efp : {U32.to_nat(_) == Pk.lenn(os) : Nat}; hfo), from)), Lsw2.HIT0(%(RB)s, %(ENV)s, G2, m, P, v, inb, stop, hy, hko, ci, hk2, %(TAILa)s))
""" % dict(COMMON=COMMON, HK=HK, TAIL=TAIL, RB=RB, ENV=ENV, WZ=WZ, RES=RES, CH=CH, CHo=CHo, COMMONa=COMMONa, TAILa=TAILa,
           h2=cf("h2"), he=cf("he"), hdW=cf("hdW"), hP=cf("hP"), hlim=cf("hlim")))

RBR = "Lr.RBR(%s, %s, %s, %s, %s, %s, %s, P, Nat.add(U32.to_nat(On.zps(x)), Pk.lenn(G)), m)" % (RB, RB, RB, RB, RB, RB, ENV)
w("""
def FULF2(%s, %s, %s, +wf: Lr.WF(%s, %s, %s, from, G, out, d, z, I, N, n, e, lim), rb: %s) -> %s:
  match rb:
    case (+G2, +r0):
      match r0:
        case (+ci, +r1):
          FULF3(%s, hk, %s, G2, ci, wf)
""" % (COMMON, HK, TAIL, WZ, WZ, WZ, RBR, RES, COMMONa, TAILa))

w("""
# Exported: ch_full when `ready` fails, from a live chain at a key with CI
# (as lons's ONS3 takes it: Zf data x, its place p, pieces l), not stk: ch_if
# after one step of the chain rebased to 2^e words, with AQ1 (lswp2's HIT0)
def FULF(%s, +he2: {eofr == eof : Bool}, +hs: {R4.sok(K, Rr.RGo{}, eof, N, lim, %s) == True{} : Bool}, +ra: R4.RA(K, Lr.pa(p), %s, crc, cnt, from, eof, Rr.RGo{}, d, z, I, N, n, e, lim, Q, G, out, m), +cie: {Nat.is_lt(U32.to_nat(Ln.rpos(%s)), U32.to_nat(em)) == False{} : Bool}, +cio: Lr.OUP(U32.to_nat(em), Lp.ocd(l), out, G, Wb), %s, %s) -> %s:
  +wf = Lr.WFL(K, Lr.pa(p), %s, from, crc, cnt, eof, d, z, I, N, n, e, lim, Q, G, out, m, ra)
  FULF2(%s, hk, %s, wf, Lr.RB.W(K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, %s, G, m, p, On.zbr(x, d, z, I, N, n, e), On.zps(x), On.zph(x), On.zla(x), crc, cnt, total, from, eofr, em, Lp.ocd(l), On.zo(x, e), cie, cio, (he2, (hs, ra)), wf))
""" % (COMMON, WZ, WZ, RD % WZ, HK, TAIL, RES, WZ, COMMONa, TAILa, CFn))

open(p, "w").write(top + "".join(out))
