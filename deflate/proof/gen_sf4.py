# Generates sf4.bend: python3 gen_sf4.py > sf4.bend (run from this
# directory). Reuses floop's generator for the names of its states.
# python3 gen_sf4.py c > sf4c.bend: the same walk on fviewc's cyclic list
# (floopc's steps, sf3c's exit), the view kept near (fnear's NR) while 81
# bits or more come before the bytes from B0; below that it stops (LFar).
import os, re, sys
from gen_lib import *
os.chdir(os.path.dirname(os.path.abspath(__file__)))
CYC = sys.argv[1:2] == ["c"]
G_ = {"__name__": "gen_floop", "print": lambda *a, **k: None, "CYC": CYC}
exec(open("gen_floop.py").read(), G_)
for k_, v_ in G_.items():
    if not k_.startswith("__") and k_ not in ("print", "os", "re"):
        globals()[k_] = v_
o.clear()
FLN = set(re.findall(r"^def ([^(\s]+)\(", open("floop.bend").read(), re.M)) | {"WS", "LS", "LA", "LB"}
def qual(t, names, pre):
    return re.sub(r"(?<![\w.])(" + "|".join(re.escape(n) for n in sorted(names, key=len, reverse=True)) + r")(?=[({<])", lambda m: pre + m.group(1), t)
w('''# The fast loop on any bits (S4's G3): from floop's state STT with p
# symbols left, a view V of 128 + 48p bits or more and room for 258 bytes
# a symbol, the loop takes valid tokens (sf2's TIW, floop's LT.S / CT.S)
# until p are taken (LAll, floop's NIL), the end of block (LEnd, EF.S) or
# bits that begin no valid token (LBad: sf3's G2, the loop leaves to the
# checked step).
import Base
import ./spec.bend as S
import ./stream.bend as St
import ./rbits.bend as RB
import ./hblock.bend as Hb
import ./wcodes.bend as Wc
import ./wbud.bend as Wb
import ./wfl.bend as Mf
import ./floop.bend as Fl
import ./sf2.bend as F2
import ./sf3.bend as F3
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../fast.bend as F
import ../deflate.bend as D

''')
TK = "List<&2, St.Tk>"
# CYC: LR also has the symbols left to take (pk): LAll / LEnd take at most pk
LRC = CA + [("E", N)] + ([("B0", N)] if CYC else []) + [("os", LU), ("pos", U), ("Mo", LU), ("V", LB)] + ([("pk", N)] if CYC else [])
LRx = lambda x="x", os="os", pos="pos", Mo="Mo", V="V", pk="p": f"LR<mfl, {x}, {args(CA)}, E, {'B0, ' if CYC else ''}{os}, {pos}, {Mo}, {V}{', ' + pk if CYC else ''}>"
RESx = lambda eb, ts, R: f"RES(x, {args(CA)}, E, {eb}, St.tsem({ts}, os), Hb.tsa({ts}, pos), {R})"
w(f'''# Sizes
# -----
# the view a state with p symbols left has
def W48(+p: Nat) -> Nat:
  match p:
    case 0n:
      128n
    case 1n+(+q):
      Nat.add(48n, W48(q))

# the bits TIW leaves after the next token
def J(+p: Nat) -> Nat:
  match p:
    case 0n:
      80n
    case 1n+(+q):
      W48(q)

# the room p symbols need
def R258(+p: Nat) -> Nat:
  match p:
    case 0n:
      0n
    case 1n+(+q):
      Nat.add(258n, R258(q))

def W128(+p: Nat) -> {isF("Nat.is_lt(W48(p), 128n)")}:
  match p:
    case 0n:
      {{==}}
    case 1n+(+q):
      Lk.ge.addl(48n, W48(q), 128n, W128(q))

def GEW(+V: {LB}, +p: Nat, +h: {isF("Nat.is_lt(S.blen(V), W48(p))")}) -> {R128("V")}:
  Lk.ge.trans(S.blen(V), W48(p), 128n, h, W128(p))

def W176(+q: Nat, +V: {LB}, +h: {isF("Nat.is_lt(S.blen(V), Nat.add(48n, W48(q)))")}) -> {isF("Nat.is_lt(S.blen(V), 176n)")}:
  Lk.ge.trans(S.blen(V), Nat.add(48n, W48(q)), 176n, h, W128(q))

def JW(+p: Nat, +V: {LB}, +h: {isF("Nat.is_lt(S.blen(V), W48(p))")}) -> {isF("Nat.is_lt(S.blen(V), Nat.add(48n, J(p)))")}:
  match p:
    case 0n:
      h
    case 1n+(+q):
      h

# 15 + y below B from 15 + (R + y)
def HB(+R: Nat, +y: Nat, +B: Nat, +h: {lt("15n+Nat.add(R, y)", "B")}) -> {lt("15n+y", "B")}:
  Nt.lelt(15n+y, 15n+Nat.add(R, y), B, Nt.le.addl(R, y), h)

# a token of z <= 258 bytes takes its room
def ROOM(+R: Nat, +y: Nat, +z: Nat, +B: Nat, +hz: {lt("z", "259n")}, +h: {lt("15n+Nat.add(Nat.add(258n, R), y)", "B")}) -> {lt("15n+Nat.add(R, Nat.add(z, y))", "B")}:
  +e = {chain(N, "Nat.add(R, Nat.add(z, y))", ("<Arr.C4.Nat.add_assoc(R, z, y)", "Nat.add(Nat.add(R, z), y)"), (cong(N, N, "u => Nat.add(u, y)", "Nat.add(R, z)", "Nat.add(z, R)", "Nt.add.comm(R, z)"), "Nat.add(Nat.add(z, R), y)"), ("Arr.C4.Nat.add_assoc(z, R, y)", "Nat.add(z, Nat.add(R, y))"))}
  +l1 = Nt.nlt.le(Nat.add(z, Nat.add(R, y)), Nat.add(258n, Nat.add(R, y)), Nt.nlt.addr(z, 258n, Nat.add(R, y), hz))
  +l2 = {tr(BO, "Nat.is_lt(Nat.add(R, Nat.add(z, y)), 1n+Nat.add(258n, Nat.add(R, y)))", "Nat.is_lt(Nat.add(z, Nat.add(R, y)), 1n+Nat.add(258n, Nat.add(R, y)))", "True{}", cong(N, BO, "u => Nat.is_lt(u, 1n+Nat.add(258n, Nat.add(R, y)))", "Nat.add(R, Nat.add(z, y))", "Nat.add(z, Nat.add(R, y))", "e"), "l1")}
  +h2 = {tr(BO, "Nat.is_lt(15n+Nat.add(258n, Nat.add(R, y)), B)", "Nat.is_lt(15n+Nat.add(Nat.add(258n, R), y), B)", "True{}", cong(N, BO, "u => Nat.is_lt(15n+u, B)", "Nat.add(258n, Nat.add(R, y))", "Nat.add(Nat.add(258n, R), y)", sym(N, "Nat.add(Nat.add(258n, R), y)", "Nat.add(258n, Nat.add(R, y))", "Arr.C4.Nat.add_assoc(258n, R, y)")), "h")}
  Nt.lelt(15n+Nat.add(R, Nat.add(z, y)), 15n+Nat.add(258n, Nat.add(R, y)), B, l2, h2)

# a = n from n <= a < 1 + n
def LTEQ(+a: Nat, +n: Nat, +h1: {isF("Nat.is_lt(a, n)")}, +h2: {lt("a", "1n+n")}) -> {eq("a", "n", N)}:
  match a n:
    case 0n 0n:
      {{==}}
    case 0n 1n+(+m):
      Nt.clash.ft({eq("0n", "1n+m", N)}, Equal.sym(Bool, True{{}}, False{{}}, h1))
    case 1n+(+b) 0n:
      Nt.clash.lt0({eq("1n+b", "0n", N)}, b, h2)
    case 1n+(+b) 1n+(+m):
      Equal.cong(Nat, Nat, u => 1n+u, b, m, LTEQ(b, m, h1, h2))

# the window's positions are below 2^31
def PB31.c(c: Bool, +K: Nat, +e: Nat, +h2e: {lt("2n+e", "1n+K")}, +x: Nat, +hx: {lt("x", BD)}, +hc: {eq("Nat.is_lt(2n+e, K)", "c", BO)}) -> {lt("x", "Arr.AR.P2(K)")}:
  match c:
    case True{{}}:
      Arr.BP.lt.trans(x, {BD}, Arr.AR.P2(K), hx, Arr.AR.p2.lt(2n+e, K, hc))
    case False{{}}:
      +eK = LTEQ(2n+e, K, hc, h2e)
      {tr(BO, "Nat.is_lt(x, Arr.AR.P2(K))", "Nat.is_lt(x, Arr.AR.P2(2n+e))", "True{}", cong(N, BO, "u => Nat.is_lt(x, Arr.AR.P2(u))", "K", "2n+e", sym(N, "2n+e", "K", "eK")), "hx")}

def PB31(+e: Nat, +h2e: {lt("2n+e", "32n")}, +x: Nat, +hx: {lt("x", BD)}) -> {lt("x", "Arr.AR.P2(31n)")}:
  PB31.c(Nat.is_lt(2n+e, 31n), 31n, e, h2e, x, hx, {{==}})

# the window holds the member's floor: pos >= mfl
def MFL(+pos: U32, +os: {LU}, +Mo: {LU}, +hP: {eq("U32.to_nat(pos)", ln("os"), N)}, +hMl: {eq(ln("os"), "Nat.add(" + ln("Mo") + ", U32.to_nat(mfl))", N)}) -> {isF("Nat.is_lt(U32.to_nat(pos), U32.to_nat(mfl))")}:
  {tr(BO, "Nat.is_lt(U32.to_nat(pos), U32.to_nat(mfl))", "Nat.is_lt(Nat.add(" + ln("Mo") + ", U32.to_nat(mfl)), U32.to_nat(mfl))", "False{}", cong(N, BO, "z => Nat.is_lt(z, U32.to_nat(mfl))", "U32.to_nat(pos)", "Nat.add(" + ln("Mo") + ", U32.to_nat(mfl))", tr(N, "U32.to_nat(pos)", ln("os"), "Nat.add(" + ln("Mo") + ", U32.to_nat(mfl))", "hP", "hMl")), "Arr.BP.lt.succ.flip(U32.to_nat(mfl), Nat.add(" + ln("Mo") + ", U32.to_nat(mfl)), Nt.le.addl(" + ln("Mo") + ", U32.to_nat(mfl)))")}

''')
# ---------------------------------------------------------------- results
GRt = lambda q, ts, Vb: f"F3.GR(x, {args(CA)}, E, {q}, St.tsem({ts}, os), Hb.tsa({ts}, pos), {Vb})"
# CYC: LBad's view is near with 81 bits before B0 (sf5c moves it to the
# input list); LFar: the view Vf has fewer than 81 bits before B0, the
# state STT at it (the reader has taken more than 8 B0 - 81 bits)
TBY = f"Fv.byt(rs, E, B0)"
LBN = f", hN: Fn2.NR81({LCY}, E, B0, Vb)" if CYC else ""
LFAR = (f"""
  LFar{{ts: {TK}, Vf: {LB}, q: Nat, Y: {LB}, hv: {eq("V", ap("Wc.enctl(l1, l2, ts)", "Vf"), LB)}, hw: {isT("Wc.tswl(ts, l1, l2, os)")}, hm: {isT("Wc.tswl(ts, l1, l2, Mo)")}, hx: {isT("St.tsx(ts)")}, hP: {eq("U32.to_nat(Hb.tsa(ts, pos))", ln("St.tsem(ts, os)"), N)}, hO: {lt("15n+Nat.add(R258(1n+q), " + ln("St.tsem(ts, os)") + ")", BD)}, hF: {isF("Nat.is_lt(U32.to_nat(Hb.tsa(ts, pos)), U32.to_nat(mfl))")}, eY: {eq("Vf", ap("Y", TBY), LB)}, hY: {isT("Nat.is_lt(S.blen(Y), 81n)")}, hR: {isF("Nat.is_lt(S.blen(Vf), W48(1n+q))")}, st: {STx("x", "1n+q", "St.tsem(ts, os)", "Hb.tsa(ts, pos)", "Vf")}}}""" if CYC else "")
# CYC: LAll / LEnd also carry the rest's 128 bits (S5 bounds the reader by it)
RRF = f", hRr: {isF('Nat.is_lt(S.blen(R), 128n)')}, hk: {lt('Hb.lent(ts)', '1n+pk')}" if CYC else ""
w(f'''# Results
# -------
type LR<-mfl: U32, -x: D.Cd, {", ".join("-" + n + ": " + t for n, t in LRC)}> is Data:
  LAll{{ts: {TK}, R: {LB}, hv: {eq("V", ap("Wc.enctl(l1, l2, ts)", "R"), LB)}, hw: {isT("Wc.tswl(ts, l1, l2, os)")}, hm: {isT("Wc.tswl(ts, l1, l2, Mo)")}, hx: {isT("St.tsx(ts)")}, res: {RESx("False{}", "ts", "R")}{RRF}}}
  LEnd{{ts: {TK}, R: {LB}, hv: {eq("V", ap("St.encts(l1, l2, ts)", "R"), LB)}, hw: {isT("Hb.tsw(ts, l1, l2, os)")}, hm: {isT("Hb.tsw(ts, l1, l2, Mo)")}, hx: {isT("St.tsx(ts)")}, res: {RESx("True{}", "ts", "R")}{RRF}}}
  LBad{{ts: {TK}, Vb: {LB}, q: Nat, hv: {eq("V", ap("Wc.enctl(l1, l2, ts)", "Vb"), LB)}, hw: {isT("Wc.tswl(ts, l1, l2, os)")}, hm: {isT("Wc.tswl(ts, l1, l2, Mo)")}, hx: {isT("St.tsx(ts)")}, hP: {eq("U32.to_nat(Hb.tsa(ts, pos))", ln("St.tsem(ts, os)"), N)}, hO: {lt("15n+" + ln("St.tsem(ts, os)"), BD)}, hF: {isF("Nat.is_lt(U32.to_nat(Hb.tsa(ts, pos)), U32.to_nat(mfl))")}, hR: {isF("Nat.is_lt(S.blen(Vb), 176n)")}, w: F2.BW<l1, l2, Vb, Hb.tsa(ts, pos), mfl>, g: {GRt("q", "ts", "Vb")}{LBN}}}{LFAR}

''')
# consing a token onto a result
FARC = lambda t, a1, b1_, c1, vq: f"""    case LFar{{+ts, +Vf, +q, +Y, +hv, +hw, +hm, +hx, +hPf, +hOf, +hFf, +eY, +hY, +hRf, +st}}:
      LFar{{Con{{{t}, ts}}, Vf, q, Y, {vq}, {a1}, {b1_}, {c1}, hPf, hOf, hFf, eY, hY, hRf, st}}
"""
def cons(nm, KX, a, tk, os2, pos2, Mo2, wt, wtM, xt, hx0, doc):
    t = tk
    def veq(enc, R):
        ee = f"{enc}(l1, l2, ts)"
        return tr(LB, "V", ap(a, "V2"), ap(ap(a, ee), R), "hv0", tr(LB, ap(a, "V2"), ap(a, ap(ee, R)), ap(ap(a, ee), R), cong(LB, LB, f"z => {ap(a, 'z')}", "V2", ap(ee, R), "hv"), sym(LB, ap(ap(a, ee), R), ap(a, ap(ee, R)), f"RB.app.assoc({a}, {ee}, {R})")))
    mk = lambda A, B, ha, hb: f"Arr.BP.and.mk({A}, {B}, {ha}, {hb})"
    def flds(wf):
        return (mk(wt, f"{wf}(ts, l1, l2, {os2})", "hw0", "hw"), mk(wtM, f"{wf}(ts, l1, l2, {Mo2})", "hm0", "hm"), mk(xt, "St.tsx(ts)", hx0, "hx"))
    a1, b1_, c1 = flds("Wc.tswl"); a2, b2_, c2_ = flds("Hb.tsw")
    w(f'''# {doc}
def {nm}(-x: D.Cd, {params(ALL + [("os", LU), ("pos", U), ("Mo", LU), ("V", LB)] + ([("pq", N)] if CYC else []) + KX + [("V2", LB), ("hv0", eq("V", ap(a, "V2"), LB))])}, r: {LRx(os=os2, pos=pos2, Mo=Mo2, V="V2", pk="pq")}) -> {LRx(pk="1n+pq")}:
  match r:
    case LAll{{+ts, +R, +hv, +hw, +hm, +hx, +res{", +hRr, +hk" if CYC else ""}}}:
      LAll{{Con{{{t}, ts}}, R, {veq("Wc.enctl", "R")}, {a1}, {b1_}, {c1}, res{", hRr, hk" if CYC else ""}}}
    case LEnd{{+ts, +R, +hv, +hw, +hm, +hx, +res{", +hRr, +hk" if CYC else ""}}}:
      LEnd{{Con{{{t}, ts}}, R, {veq("St.encts", "R")}, {a2}, {b2_}, {c2_}, res{", hRr, hk" if CYC else ""}}}
    case LBad{{+ts, +Vb, +q, +hv, +hw, +hm, +hx, +hPb, +hOb, +hFb, +hRb, +w, +g{", +hN" if CYC else ""}}}:
      LBad{{Con{{{t}, ts}}, Vb, q, {veq("Wc.enctl", "Vb")}, {a1}, {b1_}, {c1}, hPb, hOb, hFb, hRb, w, g{", hN" if CYC else ""}}}
{FARC(t, a1, b1_, c1, veq("Wc.enctl", "Vf")) if CYC else ""}
''')
sb = "U32.to_nat(b)"
cons("LR.L", [("b", U), ("hw0", isT("Hb.tkL(l1, b)")), ("hm0", isT("Hb.tkL(l1, b)"))], f"S.hbits(l1, {sb})", "St.TL{b}", "Con{b, os}", "(pos + 1 : U32)", "Con{b, Mo}", "Hb.tkL(l1, b)", "Hb.tkL(l1, b)", "True{}", "{==}", "a literal")
s1 = "Nat.add(257n, U32.to_nat(lc))"; k1 = "U32.to_nat(D.len_extra(lc))"; s2 = "U32.to_nat(dc)"; k2 = "U32.to_nat(D.dist_extra(dc))"
ENC = ap(f"S.hbits(l1, {s1})", ap(f"S.bitsn({k1}, lx)", ap(f"S.hbits(l2, {s2})", f"S.bitsn({k2}, dx)")))
Lc = "St.tlen(lc, lx)"; Dc = "St.tdist(dc, dx)"; LEN = "(D.len_base(lc) + lx : U32)"
XT = "Bool.not(Bool.and(U32.is_eq(lc, 27), U32.is_eq(lx, 31)))"
cons("LR.C", [("lc", U), ("lx", U), ("dc", U), ("dx", U), ("hw0", isT("Hb.tkC(l1, l2, lc, lx, dc, dx, os)")), ("hm0", isT("Hb.tkC(l1, l2, lc, lx, dc, dx, Mo)")), ("hx0", isT(XT))], ENC, "St.TC{lc, lx, dc, dx}",
     f"St.rep({Lc}, {Dc}, os)", f"(pos + {LEN} : U32)", f"St.rep({Lc}, {Dc}, Mo)", "Hb.tkC(l1, l2, lc, lx, dc, dx, os)", "Hb.tkC(l1, l2, lc, lx, dc, dx, Mo)", XT, "hx0", "a copy")
# tkC on the member's bytes
TKX_ = [f"Nat.is_lt(U32.to_nat(lc), 29n)", f"Nat.is_lt(U32.to_nat(dc), 30n)", f"Nat.is_lt(U32.to_nat(lx), S.p2({k1}))", f"Nat.is_lt(U32.to_nat(dx), S.p2({k2}))", f"Hb.live(l1, {s1})", f"Hb.live(l2, {s2})", f"Bool.not(Nat.is_lt({ln('os')}, {Dc}))"]
TKM = TKX_[:6] + [f"Bool.not(Nat.is_lt({ln('Mo')}, {Dc}))"]
cj = lambda ys: ys[0] if len(ys) == 1 else f"Bool.and({ys[0]}, {cj(ys[1:])})"
def mkc(ys, hs):
    if len(ys) == 1: return hs[0]
    return f"Arr.BP.and.mk({ys[0]}, {cj(ys[1:])}, {hs[0]}, {mkc(ys[1:], hs[1:])})"
w(f'''def TKM(+l1: {LN}, +l2: {LN}, +lc: U32, +lx: U32, +dc: U32, +dx: U32, +os: {LU}, +Mo: {LU}, +hw: {isT("Hb.tkC(l1, l2, lc, lx, dc, dx, os)")}, +hM: {isF(f"Nat.is_lt({ln('Mo')}, {Dc})")}) -> {isT("Hb.tkC(l1, l2, lc, lx, dc, dx, Mo)")}:
  {mkc(TKM, [prj(TKX_, i, "hw") for i in range(6)] + [cong(BO, BO, "z => Bool.not(z)", f"Nat.is_lt({ln('Mo')}, {Dc})", "False{}", "hM")])}

''')
# ---------------------------------------------------------------- the loop
LP_ = ALL + [("os", LU), ("pos", U), ("V", LB), ("Mo", LU), ("hP", eq("U32.to_nat(pos)", ln("os"), N)), ("hMl", eq(ln("os"), f"Nat.add({ln('Mo')}, U32.to_nat(mfl))", N)),
       ("hO", lt(f"15n+Nat.add(R258(p), {ln('os')})", BD)), ("hR", isF("Nat.is_lt(S.blen(V), W48(p))"))] + ([("Y", LB), ("eY", eq("V", ap("Y", TBY), LB))] if CYC else [])
# CYC: V = Y ++ (the bytes from B0); each token's rest is near again with
# Y less the token's bits (fnear2's NSE / NSN: a token is at most 48 of
# the 81 bits Y has)
NS = lambda a, tkl: (f"        +hN2 = Fn2.NSN({LCY}, E, B0, {a}, V2, V, Y, hv, eY, {tkl}, hc)\n"
                     f"        +eY2 = Fn2.NSE({LCY}, E, B0, {a}, V2, V, Y, hv, eY, {tkl}, hc)\n") if CYC else ""
HN2 = ", hN2" if CYC else ""
Y2 = lambda a: f"RB.suf(S.blen({a}), Y)"
G3P = lambda a: f"Nat.is_lt(S.blen({Y2(a)}), 81n), " if CYC else ""
HCA = "{==}, " if CYC else ""
TKA = "dl1, Lt1, l1, nU1, Q, ht1"
TB2a = "dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, Q, hQ, ht1, ht2"
def tiw(os_, pos_, Mo_, hP_, hMl_, hb_, q, V_, hR_):
    return f"F2.TIW({TB2a}, {os_}, {pos_}, mfl, {ln(Mo_)}, {hP_}, {hMl_}, PB31(e, h2e, U32.to_nat({pos_}), Nt.lt.rw(U32.to_nat({pos_}), {ln(os_)}, {BD}, {hP_}, Nt.lt.k(15n, {ln(os_)}, {BD}, {hb_}))), J({q}), {V_}, JW({q}, {V_}, {hR_}))"
def lp(**kw): return args(LP_, **kw)
stv = lambda V2: f"STV(x, {args(STC, p='1n+q', V='V')}, {V2}, hv, h)"
RQ = "R258(q)"; R1 = f"Nat.add(258n, {RQ})"
# literal
osL = "Con{b, os}"; MoL = "Con{b, Mo}"; posL = "(pos + 1 : U32)"
aL = f"S.hbits(l1, {sb})"
litc = f'''      case F2.ILit{{+b, +V2, +hw, +hv, +hR2}}:
        +hO2 = ROOM({RQ}, {ln('os')}, 1n, {BD}, {{==}}, hO)
        +hb2 = HB({RQ}, {ln(osL)}, {BD}, hO2)
        +hP2 = PS1(os, pos, e, h2e, hP, hb2)
        +hM2 = Equal.cong(Nat, Nat, u => 1n+u, {ln('os')}, Nat.add({ln('Mo')}, U32.to_nat(mfl)), hMl)
{NS(aL, f"Fn2.TKLl({TKA}, b)")}        +hS = LT.S(x, {args(ALL)}, q, os, pos, b, hw, V2, hP, hb2, GEW(V2, q, hR2){HN2}, {stv(ap(aL, "V2"))})
        LR.L(x, {args(ALL)}, os, pos, Mo, V, {"q, " if CYC else ""}b, hw, hw, V2, hv, G3(q, {G3P(aL)}x, {lp(os=osL, pos=posL, V="V2", Mo=MoL, hP="hP2", hMl="hM2", hO="hO2", hR="hR2", Y=Y2(aL), eY="eY2")}, {HCA}{tiw(osL, posL, MoL, "hP2", "hM2", "hb2", "q", "V2", "hR2")}, hS))
'''
# end of block
eobc = f'''      case F2.IEnd{{+V2, +hle, +hv, +hR2}}:
        +hb2 = HB({R1}, {ln('os')}, {BD}, hO)
{NS("S.hbits(l1, 256n)", f"Fn2.TKLe({TKA})")}        LEnd{{[], V2, hv, hle, hle, {{==}}, EF.S(x, {args(ALL)}, q, os, pos, hle, V2, hP, hb2, GEW(V2, q, hR2){HN2}, {stv(ap("S.hbits(l1, 256n)", "V2"))}){", GEW(V2, q, hR2), {==}" if CYC else ""}}}
'''
# copy
REPo = f"St.rep({Lc}, {Dc}, os)"; REPM = f"St.rep({Lc}, {Dc}, Mo)"; posC = f"(pos + {LEN} : U32)"
CW = lambda i: prj(TKX_, i, "hw")
hml2 = tr(N, ln(REPo), f"Nat.add({Lc}, {ln('os')})", f"Nat.add({ln(REPM)}, U32.to_nat(mfl))", f"Hb.rep.len({Lc}, {Dc}, os)",
          tr(N, f"Nat.add({Lc}, {ln('os')})", f"Nat.add(Nat.add({Lc}, {ln('Mo')}), U32.to_nat(mfl))", f"Nat.add({ln(REPM)}, U32.to_nat(mfl))", f"Mf.MLS({Lc}, {ln('os')}, {ln('Mo')}, mfl, hMl)",
             cong(N, N, "z => Nat.add(z, U32.to_nat(mfl))", f"Nat.add({Lc}, {ln('Mo')})", ln(REPM), sym(N, ln(REPM), f"Nat.add({Lc}, {ln('Mo')})", f"Hb.rep.len({Lc}, {Dc}, Mo)"))))
hO2c = tr(BO, f"Nat.is_lt(15n+Nat.add({RQ}, {ln(REPo)}), {BD})", f"Nat.is_lt(15n+Nat.add({RQ}, Nat.add({Lc}, {ln('os')})), {BD})", "True{}",
          cong(N, BO, f"u => Nat.is_lt(15n+Nat.add({RQ}, u), {BD})", ln(REPo), f"Nat.add({Lc}, {ln('os')})", f"Hb.rep.len({Lc}, {Dc}, os)"),
          f"ROOM({RQ}, {ln('os')}, {Lc}, {BD}, Wb.tlen.le(lc, lx, {CW(0)}, {CW(2)}), hO)")
copyc = f'''      case F2.ICopy{{+lc, +lx, +dc, +dx, +V2, +hw, +hx, +hm, +hM, +hv, +hR2}}:
        +hO2 = {hO2c}
        +hb2 = HB({RQ}, {ln(REPo)}, {BD}, hO2)
        +hP2 = ATC(l1, l2, lc, lx, dc, dx, os, hw, e, h2e, hb2, pos, hP)
        +hM2 = {hml2}
{NS("St.enct(l1, l2, St.TC{lc, lx, dc, dx})", "Fn2.TKLc(dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, Q, ht1, ht2, lc, lx, dc, dx, os, hw)")}        +hS = CT.S(x, {args(ALL)}, q, os, pos, lc, lx, dc, dx, hw, hx, hm, V2, hP, hb2, GEW(V2, q, hR2){HN2}, {stv(ap(ENC, "V2"))})
        LR.C(x, {args(ALL)}, os, pos, Mo, V, {"q, " if CYC else ""}lc, lx, dc, dx, hw, TKM(l1, l2, lc, lx, dc, dx, os, Mo, hw, hM), hx, V2, hv, G3(q, {G3P("St.enct(l1, l2, St.TC{lc, lx, dc, dx})")}x, {lp(os=REPo, pos=posC, V="V2", Mo=REPM, hP="hP2", hMl="hM2", hO="hO2", hR="hR2", Y=Y2("St.enct(l1, l2, St.TC{lc, lx, dc, dx})"), eY="eY2")}, {HCA}{tiw(REPo, posC, REPM, "hP2", "hM2", "hb2", "q", "V2", "hR2")}, hS))
'''
badc = f'''      case F2.IBad{{+w}}:
        +hb2 = HB({R1}, {ln('os')}, {BD}, hO)
        LBad{{[], V, q, {{==}}, {{==}}, {{==}}, {{==}}, hP, hb2, MFL(pos, os, Mo, hP, hMl), W176(q, V, hR), w, F3.G2(x, {args(ALL)}, q, os, pos, V, hP, hb2, W176(q, V, hR), w, h){", (Y, (eY, hc))" if CYC else ""}}}
'''
import textwrap
if not CYC:
    G3BODY = f"""    case 1n+(+q):
      match ti:
{litc}{eobc}{copyc}{badc}"""
else:
    G3BODY = f"""    case 1n+(+q) True{{}}:
      LFar{{[], V, q, Y, {{==}}, {{==}}, {{==}}, {{==}}, hP, hO, MFL(pos, os, Mo, hP, hMl), eY, hc, hR, h}}
    case 1n+(+q) False{{}}:
      match ti:
{litc}{eobc}{copyc}{badc}"""
G3C_ = "c: Bool, " if CYC else ""
G3H = f"+hc: {eq('Nat.is_lt(S.blen(Y), 81n)', 'c', BO)}, " if CYC else ""
w(f'''# The loop
# --------
# p symbols left (the fuel), ti the next token's inversion (sf2's TIW)
def G3(+p: Nat, {G3C_}-x: D.Cd, {params(LP_)}, {G3H}+ti: F2.TI<l1, l2, V, os, pos, mfl, {ln("Mo")}, J(p)>, h: {STx("x", "p", "os", "pos", "V")}) -> {LRx()}:
  match p{" c" if CYC else ""}:
    case 0n{" c0" if CYC else ""}:
      LAll{{[], V, {{==}}, {{==}}, {{==}}, {{==}}, NIL(x, {args(ALL)}, os, pos, V, hP, hO, hR, h){", hR, {==}" if CYC else ""}}}
{G3BODY}
# from a state with p symbols left: G3 with TIW on its view
def G3S(+p: Nat, {G3C_}-x: D.Cd, {params(LP_)}, {G3H}h: {STx("x", "p", "os", "pos", "V")}) -> {LRx()}:
  G3(p, {"c, " if CYC else ""}x, {lp()}, {"hc, " if CYC else ""}{tiw("os", "pos", "Mo", "hP", "hMl", "HB(R258(p), " + ln("os") + ", " + BD + ", hO)", "p", "V", "hR")}, h)

''')
# ---- F.codes on any bits
ALLk = [c for c in ALL if c[0] != "cap"] + [("k", U)]
Xk = f"F.codes(k, {BR('r')}, {TA('os')}, pos, {HS}, last)"
CDK = CDA("1n+U32.to_nat(k)", "U32.to_nat(k)", "r", "os", "pos").replace("cap", "k")
LPk = [c for c in LP_ if c[0] not in [a for a, _ in ALL]]
LPk = [(n_, t_.replace("R258(p)", "R258(U32.to_nat(k))").replace("W48(p)", "W48(U32.to_nat(k))")) for n_, t_ in LPk]
w(f"""# Exported: F.codes(k, ..) on any view V of 128 + 48k bits or more, with
# room for 258k bytes past the window (floop's FCK on any input)
def G4E({params(ALLk + [("r", "Hb.RS"), ("hi", isT("Hb.rinv(r)"))] + LPk + [("hv", eq("Hb.rview(rs, E, r)", "V", LB))])}) -> {LRx(x=Xk, pk="U32.to_nat(k)").replace("cap", "k")}:
  G3S(U32.to_nat(k), {"Nat.is_lt(S.blen(Y), 81n), " if CYC else ""}{Xk}, {args(ALL, cap="k")}, {args(LPk)}, {HCA}(LA{{r}}, (1n+U32.to_nat(k), ({{==}}, (Nt.lt.self(U32.to_nat(k)), {HFW("Nt.lt.self(U32.to_nat(k))", "(hi, hv)")})))))

""")
text = "".join(o)
mine = set(re.findall(r"^def ([^(\s]+)\(", text, re.M))
assert not (mine & FLN), mine & FLN
if CYC:
    FLC = set(re.findall(r"^def ([^(\s]+)\(", open("floopc.bend").read(), re.M))
    text = qual(text, FLC, "Flc.")
    FLN = FLN - FLC
    text = text.replace("F3.GR(", "F3c.GR(").replace("F3.G2(", "F3c.G2(")
text = qual(text, FLN, "Fl.")
text = re.sub(r"(?<![\w.])(WS|LA|LB)\{", r"Fl.\1{", text)
text = re.sub(r"(?<![\w.])(WS|LS)\b(?![{(])", r"Fl.\1", text)
import mbparam
if not CYC:
    print(mbparam.generic(mbparam.prog(text, "sf4.bend"), "sf4.bend"), end="")
else:
    import cycgen
    text = text.replace("import ./sf3.bend as F3\n", "import ./sf3.bend as F3\nimport ./sf3c.bend as F3c\nimport ./fviewc.bend as Fc\nimport ./fnear.bend as Fn\nimport ./fnear2.bend as Fn2\nimport ./floopc.bend as Flc\nimport ./sf4.bend as F4\nimport ./fview.bend as Fv\n")
    text = mbparam.generic(mbparam.prog(cycgen.views(text, LCY), "sf4c.bend"), "sf4c.bend")
    body, _ = cycgen.reuse(text, open("sf4.bend").read(), "F4", {"LAll": "LR", "LEnd": "LR", "LBad": "LR", "LFar": "LR"})
    hdr = cycgen.blocks(text)[0]
    hdr = hdr[:hdr.index("import Base")].rstrip("\n") + "\n# On fviewc's cyclic list: floopc's steps (Flc.), sf3c's exit (F3c.), the\n# views on cy(d, rs, E), kept near (fnear's NR) while 81 bits or more come\n# before the bytes from B0, else the walk stops (LFar); what is the same\n# as in sf4.bend is sf4's (F4.). python3 gen_sf4.py c > sf4c.bend\n" + hdr[hdr.index("import Base"):]
    print((hdr + body).rstrip("\n"))
