# Generates sf5.bend: python3 gen_sf5.py > sf5.bend (run from this
# directory). Reuses floop's generator for its contexts. python3
# gen_sf5.py c > sf5c.bend: the same on fviewc's cyclic list (sf4c's walk):
# at the exit the view is near, so the checked step runs on the input
# list's view (fnear's XF) and its token is the cyclic view's (fnear2's
# TOK); the walk's far stop (LFar) is passed on (FFar).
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
w('''# The fast loop's slow exit on any bits (S4's G4): where sf4's G3 leaves
# the loop (LBad: bits that begin no valid token, sf2's BW, and the
# checked decoder's call there, sf3's GR), the checked decoder ends bad.
# sv6's CSD (code_stepc) and DSD (dist_symc after a length) say it is bad
# or the bits begin a valid token; a valid token is refuted against BW by
# code uniqueness (su1's sym.core, hdec's walk on a live code against
# sv1's gp, the floor compare against DFar), and fl_loop leaves a bad
# state as it is (FLB). G4F: F.codes(k, ..) on any view (as sf4's G4E)
# takes valid tokens, then all k (FAll), the end of block (FEnd) or ends
# bad (FBad).
import Base
import ./spec.bend as S
import ./stream.bend as St
import ./rbits.bend as RB
import ./hbits.bend as B
import ./hmath.bend as H
import ./hdec.bend as Wd
import ./hft.bend as Ft
import ./cs3.bend as C3
import ./su1.bend as Su1
import ./hblock.bend as Hb
import ./wcodes.bend as Wc
import ./sv1.bend as Sv1
import ./sv6.bend as V6
import ./floop.bend as Fl
import ./sf1.bend as F1
import ./sf2.bend as F2
import ./sf3.bend as F3
import ./sf4.bend as F4
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/divmod.bend as DM
import ../fast.bend as F
import ../deflate.bend as D

''')
FF = isF("Nat.is_lt(S.blen(V), 15n)")
nb = "U32.to_nat(b)"
FT = "{False{} == True{} : Bool}"
def clash(F, a, b, c, p1, p2):
    # False == c == True from p1: a == False (as a == False) and p2: a == True
    return tr(BO, "False{}", a, "True{}", sym(BO, a, "False{}", p1), p2)
w(f'''# Bits
# ----
# n bits taken past a prefix
def TKA(+a: {LB}, +b: {LB}, +m: Nat) -> {eq("F1.tkb(Nat.add(S.blen(a), m), S.app(a, b))", "S.app(a, F1.tkb(m, b))", LB)}:
  match a:
    case Nil{{}}:
      {{==}}
    case Con{{+h, +t}}:
      Equal.cong({LB}, {LB}, z => Con{{h, z}}, F1.tkb(Nat.add(S.blen(t), m), S.app(t, b)), S.app(t, F1.tkb(m, b)), TKA(t, b, m))

# a list after a prefix is as long
def GEAPP(+A: {LB}, +R: {LB}, +k: Nat, +h: {isF("Nat.is_lt(S.blen(R), k)")}) -> {isF("Nat.is_lt(S.blen(S.app(A, R)), k)")}:
  {tr(BO, "Nat.is_lt(S.blen(S.app(A, R)), k)", "Nat.is_lt(Nat.add(S.blen(A), S.blen(R)), k)", "False{}", cong(N, BO, "z => Nat.is_lt(z, k)", "S.blen(S.app(A, R))", "Nat.add(S.blen(A), S.blen(R))", "RB.app.len(A, R)"), "Lk.ge.addl(S.blen(A), S.blen(R), k, h)")}

def GE15(+V: {LB}, +h: {isF("Nat.is_lt(S.blen(V), 128n)")}) -> {FF}:
  Lk.ge.trans(S.blen(V), 128n, 15n, h, {{==}})

# k + x is not below j when k is not
def NGE(+k: Nat, +x: Nat, +j: Nat, +h: {isF("Nat.is_lt(k, j)")}) -> {isF("Nat.is_lt(Nat.add(k, x), j)")}:
  {tr(BO, "Nat.is_lt(Nat.add(k, x), j)", "Nat.is_lt(Nat.add(x, k), j)", "False{}", cong(N, BO, "z => Nat.is_lt(z, j)", "Nat.add(k, x)", "Nat.add(x, k)", "Nt.add.comm(k, x)"), "Lk.ge.addl(x, k, j, h)")}

# 257 + x below 286 for x below 29
def L286(+x: Nat, +h: {lt("x", "29n")}) -> {lt("Nat.add(257n, x)", "286n")}:
  {tr(BO, "Nat.is_lt(Nat.add(257n, x), 286n)", "Nat.is_lt(x, 29n)", "True{}", "F2.ADDLT(257n, x, 29n)", "h")}

# k bits read one value below 2^k
def BINJ(+K: Nat, +a: U32, +b: U32, +ha: {lt("U32.to_nat(a)", "S.p2(K)")}, +hb: {lt("U32.to_nat(b)", "S.p2(K)")}, +e: {eq("S.bitsn(K, a)", "S.bitsn(K, b)", LB)}) -> {eq("a", "b", U)}:
  +na = {tr(N, "U32.to_nat(a)", "S.val(B.lsb(K, U32.to_nat(a)))", "S.val(S.bitsn(K, a))", sym(N, "S.val(B.lsb(K, U32.to_nat(a)))", "U32.to_nat(a)", "Ft.VL(K, U32.to_nat(a), ha)"), cong(LB, N, "z => S.val(z)", "B.lsb(K, U32.to_nat(a))", "S.bitsn(K, a)", sym(LB, "S.bitsn(K, a)", "B.lsb(K, U32.to_nat(a))", "B.bitsn.lsb(K, a)")))}
  +nb = {tr(N, "U32.to_nat(b)", "S.val(B.lsb(K, U32.to_nat(b)))", "S.val(S.bitsn(K, b))", sym(N, "S.val(B.lsb(K, U32.to_nat(b)))", "U32.to_nat(b)", "Ft.VL(K, U32.to_nat(b), hb)"), cong(LB, N, "z => S.val(z)", "B.lsb(K, U32.to_nat(b))", "S.bitsn(K, b)", sym(LB, "S.bitsn(K, b)", "B.lsb(K, U32.to_nat(b))", "B.bitsn.lsb(K, b)")))}
  Nt.uinj(a, b, {tr(N, "U32.to_nat(a)", "S.val(S.bitsn(K, a))", "U32.to_nat(b)", "na", tr(N, "S.val(S.bitsn(K, a))", "S.val(S.bitsn(K, b))", "U32.to_nat(b)", cong(LB, N, "z => S.val(z)", "S.bitsn(K, a)", "S.bitsn(K, b)", "e"), sym(N, "U32.to_nat(b)", "S.val(S.bitsn(K, b))", "nb")))})

# Codes
# -----
# a code's length is at most 15
def K15(+l: {LN}, +P: Nat, +hv: {isT("S.hvalid(l, P)")}, +s: Nat, +K: Nat, +hL: {eq("S.nth(l, s)", "1n+K", N)}) -> {lt("K", "15n")}:
  +a15 = Arr.BP.and.l(S.all_le15(l), Nat.is_le(S.kraft_go(l), P), hv)
  {tr(BO, "Nat.is_lt(K, 15n)", "Nat.is_le(1n+K, 15n)", "True{}", sym(BO, "Nat.is_le(1n+K, 15n)", "Nat.is_lt(K, 15n)", "Su1.le.s(K, 15n)"), tr(BO, "Nat.is_le(1n+K, 15n)", "Nat.is_le(S.nth(l, s), 15n)", "True{}", cong(N, BO, "z => Nat.is_le(z, 15n)", "1n+K", "S.nth(l, s)", sym(N, "S.nth(l, s)", "1n+K", "hL")), "C3.le15.nth(l, a15, s)"))}

# no live code begins bits whose canonical walk misses (sv1's gp)
def NOGP(+l: {LN}, +P: Nat, +hP: {eq("S.p2(15n)", "P", N)}, +hv: {isT("S.hvalid(l, P)")}, +s: Nat, +hl: {isT("Hb.live(l, s)")}, +R: {LB}, +V: {LB}, +hV: {eq("V", ap("S.hbits(l, s)", "R"), LB)}, +h15: {FF}, +hg: {isT("Sv1.gp(l, U32.to_nat(F1.ub(15n, V)), 15n)")}) -> {FT}:
  +hs = Arr.BP.and.l(Nat.is_lt(s, S.lenl(l)), Bool.not(Nat.is_eq(S.nth(l, s), 0n)), hl)
  +hL = Hb.nzp(S.nth(l, s), Arr.BP.and.r(Nat.is_lt(s, S.lenl(l)), Bool.not(Nat.is_eq(S.nth(l, s), 0n)), hl))
  +hK = K15(l, P, hv, s, RB.npred(S.nth(l, s)), hL)
  +e15 : {eq("Nat.add(1n+RB.npred(S.nth(l, s)), Nat.sub(14n, RB.npred(S.nth(l, s))))", "15n", N)} = Equal.cong(Nat, Nat, z => 1n+z, Nat.add(RB.npred(S.nth(l, s)), Nat.sub(14n, RB.npred(S.nth(l, s)))), 14n, DM.add_sub(RB.npred(S.nth(l, s)), 14n, H.lt.le(RB.npred(S.nth(l, s)), 15n, hK)))
  +eb : {eq("S.blen(S.hbits(l, s))", "1n+RB.npred(S.nth(l, s))", N)} = Equal.trans(Nat, S.blen(S.hbits(l, s)), S.nth(l, s), 1n+RB.npred(S.nth(l, s)), Wd.blen.msb(S.nth(l, s), S.hcode(l, s)), hL)
  +e1 : {eq("S.bitsn(15n, F1.ub(15n, V))", "F1.tkb(15n, V)", LB)} = F1.UB(15n, V, {{==}}, h15)
  +e2 : {eq("F1.tkb(15n, V)", "F1.tkb(15n, S.app(S.hbits(l, s), R))", LB)} = Equal.cong({LB}, {LB}, z => F1.tkb(15n, z), V, S.app(S.hbits(l, s), R), hV)
  +e3 : {eq("Nat.add(S.blen(S.hbits(l, s)), Nat.sub(14n, RB.npred(S.nth(l, s))))", "15n", N)} = Equal.trans(Nat, Nat.add(S.blen(S.hbits(l, s)), Nat.sub(14n, RB.npred(S.nth(l, s)))), Nat.add(1n+RB.npred(S.nth(l, s)), Nat.sub(14n, RB.npred(S.nth(l, s)))), 15n, Equal.cong(Nat, Nat, z => Nat.add(z, Nat.sub(14n, RB.npred(S.nth(l, s)))), S.blen(S.hbits(l, s)), 1n+RB.npred(S.nth(l, s)), eb), e15)
  +e4 : {eq("F1.tkb(15n, S.app(S.hbits(l, s), R))", "F1.tkb(Nat.add(S.blen(S.hbits(l, s)), Nat.sub(14n, RB.npred(S.nth(l, s)))), S.app(S.hbits(l, s), R))", LB)} = Equal.cong(Nat, {LB}, z => F1.tkb(z, S.app(S.hbits(l, s), R)), 15n, Nat.add(S.blen(S.hbits(l, s)), Nat.sub(14n, RB.npred(S.nth(l, s)))), Equal.sym(Nat, Nat.add(S.blen(S.hbits(l, s)), Nat.sub(14n, RB.npred(S.nth(l, s)))), 15n, e3))
  +e5 = TKA(S.hbits(l, s), R, Nat.sub(14n, RB.npred(S.nth(l, s))))
  +hb : {eq("S.bitsn(15n, F1.ub(15n, V))", "S.app(S.hbits(l, s), F1.tkb(Nat.sub(14n, RB.npred(S.nth(l, s))), R))", LB)} = Equal.trans({LB}, S.bitsn(15n, F1.ub(15n, V)), F1.tkb(15n, V), S.app(S.hbits(l, s), F1.tkb(Nat.sub(14n, RB.npred(S.nth(l, s))), R)), e1, Equal.trans({LB}, F1.tkb(15n, V), F1.tkb(15n, S.app(S.hbits(l, s), R)), S.app(S.hbits(l, s), F1.tkb(Nat.sub(14n, RB.npred(S.nth(l, s))), R)), e2, Equal.trans({LB}, F1.tkb(15n, S.app(S.hbits(l, s), R)), F1.tkb(Nat.add(S.blen(S.hbits(l, s)), Nat.sub(14n, RB.npred(S.nth(l, s)))), S.app(S.hbits(l, s), R)), S.app(S.hbits(l, s), F1.tkb(Nat.sub(14n, RB.npred(S.nth(l, s))), R)), e4, e5)))
  +wk = Wd.WALK.bits(l, P, hP, hv, s, hs, RB.npred(S.nth(l, s)), Nat.sub(14n, RB.npred(S.nth(l, s))), hL, hK, e15, F1.ub(15n, V), F1.tkb(Nat.sub(14n, RB.npred(S.nth(l, s))), R), hb)
  +g15 = Sv1.GP15(l, U32.to_nat(F1.ub(15n, V)), hg, RB.npred(S.nth(l, s)), hK)
  +cw = H.code.lt.W(l, s, RB.npred(S.nth(l, s)), hs, hL)
  {tr(BO, "False{}", "Nat.is_lt(Wd.rv(1n+RB.npred(S.nth(l, s)), U32.to_nat(F1.ub(15n, V))), H.Wd(l, 1n+RB.npred(S.nth(l, s))))", "True{}", sym(BO, "Nat.is_lt(Wd.rv(1n+RB.npred(S.nth(l, s)), U32.to_nat(F1.ub(15n, V))), H.Wd(l, 1n+RB.npred(S.nth(l, s))))", "False{}", "g15"), tr(BO, "Nat.is_lt(Wd.rv(1n+RB.npred(S.nth(l, s)), U32.to_nat(F1.ub(15n, V))), H.Wd(l, 1n+RB.npred(S.nth(l, s))))", "Nat.is_lt(S.hcode(l, s), H.Wd(l, 1n+RB.npred(S.nth(l, s))))", "True{}", cong(N, BO, "z => Nat.is_lt(z, H.Wd(l, 1n+RB.npred(S.nth(l, s))))", "Wd.rv(1n+RB.npred(S.nth(l, s)), U32.to_nat(F1.ub(15n, V)))", "S.hcode(l, s)", "wk"), "cw"))}

''')
# ---------------------------------------------------------------- refutations
TBc = [("l1", LN), ("l2", LN), ("P", N), ("hP", eq("S.p2(15n)", "P", N)), ("hv1", isT("S.hvalid(l1, P)")), ("h91", lt("S.lenl(l1)", "1n+Arr.AR.P2(9n)")), ("hv2", isT("S.hvalid(l2, P)")), ("h92", lt("S.lenl(l2)", "1n+Arr.AR.P2(9n)"))]
BWc = [("Vb", LB), ("at", U), ("mfl", U), ("h15", isF("Nat.is_lt(S.blen(Vb), 15n)"))]
BWt = "F2.BW<l1, l2, Vb, at, mfl>"
def sc(l, hv, h9, n1, hl1, R1, n2, hl2, R2, V, e1, e2):
    return f"Su1.sym.core({l}, P, hP, {hv}, {h9}, {n1}, {hl1}, {R1}, {n2}, {hl2}, {R2}, {tr(LB, ap(f'S.hbits({l}, {n1})', R1), V, ap(f'S.hbits({l}, {n2})', R2), sym(LB, V, ap(f'S.hbits({l}, {n1})', R1), e1), e2)})"
def fst(n1, n2, R1, R2, p): return f"Su1.fst({eq(n1, n2, N)}, {eq(R1, R2, LB)}, {p})"
def snd(n1, n2, R1, R2, p): return f"Su1.snd({eq(n1, n2, N)}, {eq(R1, R2, LB)}, {p})"
X5 = "S.app(S.bitsn(5n, 31), wV)"
s1 = "Nat.add(257n, U32.to_nat(lc))"; k1 = "U32.to_nat(D.len_extra(lc))"; s2 = "U32.to_nat(dc)"; k2 = "U32.to_nat(D.dist_extra(dc))"
w1 = "Nat.add(257n, U32.to_nat(wlc))"; wk1 = "U32.to_nat(D.len_extra(wlc))"
XDV = lambda lx_, V_: ap(f"S.bitsn({k1}, {lx_})", V_)
BDX = lambda V3: ap(f"S.hbits(l1, {w1})", ap(f"S.bitsn({wk1}, wlx)", V3))
# a literal against BW
lit_tk = [f"U32.is_eq(U32.shrn(b, 8n), 0)", f"Nat.is_lt({nb}, 256n)", f"Hb.live(l1, {nb})"]
w(f'''# Refutations
# -----------
# a literal's code does not begin BW's bits
def RLB.w({params(TBc + BWc)}, +b: U32, +h256: {lt(nb, "256n")}, +hlb: {isT(f"Hb.live(l1, {nb})")}, +R: {LB}, +hv: {eq("Vb", ap(f"S.hbits(l1, {nb})", "R"), LB)}, +w: {BWt}) -> {FT}:
  match w:
    case F2.BNo{{+wg}}:
      NOGP(l1, P, hP, hv1, {nb}, hlb, R, Vb, hv, h15, wg)
    case F2.BBig{{+ws, +wV, +wl, +wb, +wv}}:
      +en = {fst(nb, "ws", "R", "wV", sc("l1", "hv1", "h91", nb, "hlb", "R", "ws", "wl", "wV", "Vb", "hv", "wv"))}
      {tr(BO, "False{}", "Nat.is_lt(ws, 286n)", "True{}", sym(BO, "Nat.is_lt(ws, 286n)", "False{}", "wb"), tr(BO, "Nat.is_lt(ws, 286n)", f"Nat.is_lt({nb}, 286n)", "True{}", cong(N, BO, "z => Nat.is_lt(z, 286n)", "ws", nb, sym(N, nb, "ws", "en")), f"Arr.BP.lt.trans({nb}, 256n, 286n, h256, {{==}})"))}
    case F2.B284{{+wV, +wl, +wv}}:
      +en = {fst(nb, "284n", "R", X5, sc("l1", "hv1", "h91", nb, "hlb", "R", "284n", "wl", X5, "Vb", "hv", "wv"))}
      {tr(BO, "False{}", "Nat.is_lt(284n, 256n)", "True{}", "{==}", tr(BO, "Nat.is_lt(284n, 256n)", f"Nat.is_lt({nb}, 256n)", "True{}", cong(N, BO, "z => Nat.is_lt(z, 256n)", "284n", nb, sym(N, nb, "284n", "en")), "h256"))}
    case F2.BDst{{+wlc, +wlx, +wV3, +whc, +whl, +whx, +whn, +wv, +wdw}}:
      +en = {fst(nb, w1, "R", ap(f"S.bitsn({wk1}, wlx)", "wV3"), sc("l1", "hv1", "h91", nb, "hlb", "R", w1, "whl", ap(f"S.bitsn({wk1}, wlx)", "wV3"), "Vb", "hv", "wv"))}
      {tr(BO, "False{}", f"Nat.is_lt({w1}, 256n)", "True{}", sym(BO, f"Nat.is_lt({w1}, 256n)", "False{}", f"NGE(257n, U32.to_nat(wlc), 256n, {{==}})"), tr(BO, f"Nat.is_lt({w1}, 256n)", f"Nat.is_lt({nb}, 256n)", "True{}", cong(N, BO, "z => Nat.is_lt(z, 256n)", w1, nb, sym(N, nb, w1, "en")), "h256"))}

def RLB({params(TBc + BWc)}, +b: U32, +hw: {isT("Hb.tkL(l1, b)")}, +R: {LB}, +hv: {eq("Vb", ap(f"S.hbits(l1, {nb})", "R"), LB)}, +w: {BWt}) -> {FT}:
  RLB.w({args(TBc + BWc)}, b, {prj(lit_tk, 1, "hw")}, {prj(lit_tk, 2, "hw")}, R, hv, w)

# the end of block's code does not begin BW's bits
def REB({params(TBc + BWc)}, +hlv: {isT("Hb.live(l1, 256n)")}, +R: {LB}, +hv: {eq("Vb", ap("S.hbits(l1, 256n)", "R"), LB)}, +w: {BWt}) -> {FT}:
  match w:
    case F2.BNo{{+wg}}:
      NOGP(l1, P, hP, hv1, 256n, hlv, R, Vb, hv, h15, wg)
    case F2.BBig{{+ws, +wV, +wl, +wb, +wv}}:
      +en = {fst("256n", "ws", "R", "wV", sc("l1", "hv1", "h91", "256n", "hlv", "R", "ws", "wl", "wV", "Vb", "hv", "wv"))}
      {tr(BO, "False{}", "Nat.is_lt(ws, 286n)", "True{}", sym(BO, "Nat.is_lt(ws, 286n)", "False{}", "wb"), tr(BO, "Nat.is_lt(ws, 286n)", "Nat.is_lt(256n, 286n)", "True{}", cong(N, BO, "z => Nat.is_lt(z, 286n)", "ws", "256n", sym(N, "256n", "ws", "en")), "{==}"))}
    case F2.B284{{+wV, +wl, +wv}}:
      +en = {fst("256n", "284n", "R", X5, sc("l1", "hv1", "h91", "256n", "hlv", "R", "284n", "wl", X5, "Vb", "hv", "wv"))}
      {tr(BO, "False{}", "Nat.is_eq(284n, 256n)", "True{}", "{==}", tr(BO, "Nat.is_eq(284n, 256n)", "Nat.is_eq(256n, 256n)", "True{}", cong(N, BO, "z => Nat.is_eq(z, 256n)", "284n", "256n", sym(N, "256n", "284n", "en")), "{==}"))}
    case F2.BDst{{+wlc, +wlx, +wV3, +whc, +whl, +whx, +whn, +wv, +wdw}}:
      +en = {fst("256n", w1, "R", ap(f"S.bitsn({wk1}, wlx)", "wV3"), sc("l1", "hv1", "h91", "256n", "hlv", "R", w1, "whl", ap(f"S.bitsn({wk1}, wlx)", "wV3"), "Vb", "hv", "wv"))}
      {tr(BO, "False{}", f"Nat.is_lt({w1}, 257n)", "True{}", sym(BO, f"Nat.is_lt({w1}, 257n)", "False{}", f"NGE(257n, U32.to_nat(wlc), 257n, {{==}})"), tr(BO, f"Nat.is_lt({w1}, 257n)", "Nat.is_lt(256n, 257n)", "True{}", cong(N, BO, "z => Nat.is_lt(z, 257n)", w1, "256n", sym(N, "256n", w1, "en")), "{==}"))}

''')
# DWX: a distance that DW refutes
DWc = [("l2", LN), ("P", N), ("hP", eq("S.p2(15n)", "P", N)), ("hv2", isT("S.hvalid(l2, P)")), ("h92", lt("S.lenl(l2)", "1n+Arr.AR.P2(9n)")),
       ("V3", LB), ("at", U), ("mfl", U), ("dw", "F2.DW<l2, V3, at, mfl>"), ("dc", U), ("dx", U), ("R", LB),
       ("h30", lt(s2, "30n")), ("hlv", isT(f"Hb.live(l2, {s2})")), ("hdx", lt("U32.to_nat(dx)", f"S.p2({k2})")),
       ("h15", isF("Nat.is_lt(S.blen(V3), 15n)")), ("hv", eq("V3", ap(f"S.hbits(l2, {s2})", ap(f"S.bitsn({k2}, dx)", "R")), LB)),
       ("hmb", isT("U32.is_le(((D.dist_base(dc) + dx : U32) + mfl : U32), at)"))]
DR = ap(f"S.bitsn({k2}, dx)", "R")
wk2 = "U32.to_nat(D.dist_extra(wdc))"
WR = ap(f"S.bitsn({wk2}, wdx)", "wV5")
M = lambda c, x: f"U32.is_le(((D.dist_base({c}) + {x} : U32) + mfl : U32), at)"
w(f'''# a valid distance does not begin DW's bits
def DWX({params(DWc)}) -> {FT}:
  match dw:
    case F2.DNo{{+wg}}:
      NOGP(l2, P, hP, hv2, {s2}, hlv, {DR}, V3, hv, h15, wg)
    case F2.DBig{{+ws, +wV4, +wl, +wb, +wv}}:
      +en = {fst(s2, "ws", DR, "wV4", sc("l2", "hv2", "h92", s2, "hlv", DR, "ws", "wl", "wV4", "V3", "hv", "wv"))}
      {tr(BO, "False{}", "Nat.is_lt(ws, 30n)", "True{}", sym(BO, "Nat.is_lt(ws, 30n)", "False{}", "wb"), tr(BO, "Nat.is_lt(ws, 30n)", f"Nat.is_lt({s2}, 30n)", "True{}", cong(N, BO, "z => Nat.is_lt(z, 30n)", "ws", s2, sym(N, s2, "ws", "en")), "h30"))}
    case F2.DFar{{+wdc, +wdx, +wV5, +wl, +wb, +wx, +wv, +wm}}:
      +sc5 = {sc("l2", "hv2", "h92", s2, "hlv", DR, "U32.to_nat(wdc)", "wl", WR, "V3", "hv", "wv")}
      +en = {fst(s2, "U32.to_nat(wdc)", DR, WR, "sc5")}
      +er = {snd(s2, "U32.to_nat(wdc)", DR, WR, "sc5")}
      +eU = Nt.uinj(dc, wdc, en)
      +ek = {cong(U, N, "z => U32.to_nat(D.dist_extra(z))", "dc", "wdc", "eU")}
      +hk = {tr(N, f"S.blen(S.bitsn({k2}, dx))", k2, f"S.blen(S.bitsn({wk2}, wdx))", f"RB.bits.len({k2}, dx)", tr(N, k2, wk2, f"S.blen(S.bitsn({wk2}, wdx))", "ek", sym(N, f"S.blen(S.bitsn({wk2}, wdx))", wk2, f"RB.bits.len({wk2}, wdx)")))}
      +eb = RB.cancel.l(S.bitsn({k2}, dx), R, S.bitsn({wk2}, wdx), wV5, hk, er)
      +eb2 = {tr(LB, f"S.bitsn({k2}, dx)", f"S.bitsn({wk2}, wdx)", f"S.bitsn({k2}, wdx)", "eb", cong(N, LB, "z => S.bitsn(z, wdx)", wk2, k2, sym(N, k2, wk2, "ek")))}
      +hwx = {tr(BO, f"Nat.is_lt(U32.to_nat(wdx), S.p2({k2}))", f"Nat.is_lt(U32.to_nat(wdx), S.p2({wk2}))", "True{}", cong(N, BO, "z => Nat.is_lt(U32.to_nat(wdx), S.p2(z))", k2, wk2, "ek"), "wx")}
      +exU = BINJ({k2}, dx, wdx, hdx, hwx, eb2)
      +m1 = {cong(U, BO, "z => " + M("z", "dx"), "dc", "wdc", "eU")}
      +m2 = {cong(U, BO, "z => " + M("wdc", "z"), "dx", "wdx", "exU")}
      {tr(BO, "False{}", M("wdc", "wdx"), "True{}", sym(BO, M("wdc", "wdx"), "False{}", "wm"), tr(BO, M("wdc", "wdx"), M("dc", "dx"), "True{}", sym(BO, M("dc", "dx"), M("wdc", "wdx"), tr(BO, M("dc", "dx"), M("wdc", "dx"), M("wdc", "wdx"), "m1", "m2")), "hmb"))}

''')
# RCB: a copy against BW
TKX_ = [f"Nat.is_lt(U32.to_nat(lc), 29n)", f"Nat.is_lt(U32.to_nat(dc), 30n)", f"Nat.is_lt(U32.to_nat(lx), S.p2({k1}))", f"Nat.is_lt(U32.to_nat(dx), S.p2({k2}))", f"Hb.live(l1, {s1})", f"Hb.live(l2, {s2})", f"Bool.not(Nat.is_lt({ln('os')}, St.tdist(dc, dx)))"]
CW = lambda i: prj(TKX_, i, "hw")
XT = "Bool.not(Bool.and(U32.is_eq(lc, 27), U32.is_eq(lx, 31)))"
H1 = f"S.hbits(l1, {s1})"; B1 = f"S.bitsn({k1}, lx)"; H2 = f"S.hbits(l2, {s2})"; B2 = f"S.bitsn({k2}, dx)"
RL = ap(B1, ap(H2, ap(B2, "R")))
V3e = ap(H2, ap(B2, "R"))
XTz = lambda a, b: f"Bool.not(Bool.and(U32.is_eq({a}, 27), U32.is_eq({b}, 31)))"
w(f'''# a copy's codes do not begin BW's bits
def RCB.w({params(TBc + BWc)}, +os: {LU}, +lc: U32, +lx: U32, +dc: U32, +dx: U32, +R: {LB}, +hw: {isT("Hb.tkC(l1, l2, lc, lx, dc, dx, os)")}, +hR: {isF("Nat.is_lt(S.blen(R), 128n)")}, +hvc: {eq("Vb", ap(H1, RL), LB)}, +hx: {isT(XT)}, +hmb: {isT(M("dc", "dx"))}, +c5: {isT(f"Hb.live(l1, {s1})")}, +w: {BWt}) -> {FT}:
  match w:
    case F2.BNo{{+wg}}:
      NOGP(l1, P, hP, hv1, {s1}, c5, {RL}, Vb, hvc, h15, wg)
    case F2.BBig{{+ws, +wV, +wl, +wb, +wv}}:
      +en = {fst(s1, "ws", RL, "wV", sc("l1", "hv1", "h91", s1, "c5", RL, "ws", "wl", "wV", "Vb", "hvc", "wv"))}
      {tr(BO, "False{}", "Nat.is_lt(ws, 286n)", "True{}", sym(BO, "Nat.is_lt(ws, 286n)", "False{}", "wb"), tr(BO, "Nat.is_lt(ws, 286n)", f"Nat.is_lt({s1}, 286n)", "True{}", cong(N, BO, "z => Nat.is_lt(z, 286n)", "ws", s1, sym(N, s1, "ws", "en")), f"L286(U32.to_nat(lc), {CW(0)})"))}
    case F2.B284{{+wV, +wl, +wv}}:
      +sc4 = {sc("l1", "hv1", "h91", s1, "c5", RL, "284n", "wl", X5, "Vb", "hvc", "wv")}
      +en = {fst(s1, "284n", RL, X5, "sc4")}
      +er = {snd(s1, "284n", RL, X5, "sc4")}
      +e27 = Su1.add.cancel(257n, U32.to_nat(lc), 27n, en)
      +eU = Nt.uinj(lc, 27, e27)
      +ek : {eq(k1, "5n", N)} = {cong(U, N, "z => U32.to_nat(D.len_extra(z))", "lc", "27", "eU")}
      +hk = {tr(N, f"S.blen({B1})", k1, "S.blen(S.bitsn(5n, 31))", f"RB.bits.len({k1}, lx)", tr(N, k1, "5n", "S.blen(S.bitsn(5n, 31))", "ek", sym(N, "S.blen(S.bitsn(5n, 31))", "5n", "RB.bits.len(5n, 31)")))}
      +eb = RB.cancel.l({B1}, {V3e}, S.bitsn(5n, 31), wV, hk, er)
      +eb5 = {tr(LB, "S.bitsn(5n, lx)", B1, "S.bitsn(5n, 31)", cong(N, LB, "z => S.bitsn(z, lx)", "5n", k1, sym(N, k1, "5n", "ek")), "eb")}
      +hx5 = {tr(BO, "Nat.is_lt(U32.to_nat(lx), S.p2(5n))", f"Nat.is_lt(U32.to_nat(lx), S.p2({k1}))", "True{}", cong(N, BO, "z => Nat.is_lt(U32.to_nat(lx), S.p2(z))", "5n", k1, sym(N, k1, "5n", "ek")), CW(2))}
      +exU = BINJ(5n, lx, 31, hx5, {{==}}, eb5)
      +f1 = {cong(U, BO, "z => " + XTz("z", "lx"), "lc", "27", "eU")}
      +f2 = {cong(U, BO, "z => " + XTz("27", "z"), "lx", "31", "exU")}
      {tr(BO, "False{}", XT, "True{}", sym(BO, XT, "False{}", tr(BO, XT, XTz("27", "lx"), "False{}", "f1", "f2")), "hx")}
    case F2.BDst{{+wlc, +wlx, +wV3, +whc, +whl, +whx, +whn, +wv, +wdw}}:
      +sc3 = {sc("l1", "hv1", "h91", s1, "c5", RL, w1, "whl", ap(f"S.bitsn({wk1}, wlx)", "wV3"), "Vb", "hvc", "wv")}
      +en = {fst(s1, w1, RL, ap(f"S.bitsn({wk1}, wlx)", "wV3"), "sc3")}
      +er = {snd(s1, w1, RL, ap(f"S.bitsn({wk1}, wlx)", "wV3"), "sc3")}
      +e1 = Su1.add.cancel(257n, U32.to_nat(lc), U32.to_nat(wlc), en)
      +eU = Nt.uinj(lc, wlc, e1)
      +ek = {cong(U, N, "z => U32.to_nat(D.len_extra(z))", "lc", "wlc", "eU")}
      +hk = {tr(N, f"S.blen({B1})", k1, f"S.blen(S.bitsn({wk1}, wlx))", f"RB.bits.len({k1}, lx)", tr(N, k1, wk1, f"S.blen(S.bitsn({wk1}, wlx))", "ek", sym(N, f"S.blen(S.bitsn({wk1}, wlx))", wk1, f"RB.bits.len({wk1}, wlx)")))}
      +e3 = RB.cancel.r({B1}, {V3e}, S.bitsn({wk1}, wlx), wV3, hk, er)
      +hV3 = {sym(LB, V3e, "wV3", "e3")}
      +h15b = {tr(BO, "Nat.is_lt(S.blen(wV3), 15n)", f"Nat.is_lt(S.blen({V3e}), 15n)", "False{}", cong(LB, BO, "z => Nat.is_lt(S.blen(z), 15n)", "wV3", V3e, "hV3"), f"GEAPP({H2}, {ap(B2, 'R')}, 15n, GEAPP({B2}, R, 15n, GE15(R, hR)))")}
      DWX(l2, P, hP, hv2, h92, wV3, at, mfl, wdw, dc, dx, R, {CW(1)}, {CW(5)}, {CW(3)}, h15b, hV3, hmb)

def RCB({params(TBc + BWc)}, +os: {LU}, +lc: U32, +lx: U32, +dc: U32, +dx: U32, +R: {LB}, +hw: {isT("Hb.tkC(l1, l2, lc, lx, dc, dx, os)")}, +hR: {isF("Nat.is_lt(S.blen(R), 128n)")}, +hv: {eq("Vb", ap("St.enct(l1, l2, St.TC{lc, lx, dc, dx})", "R"), LB)}, +hx: {isT(XT)}, +hmb: {isT(M("dc", "dx"))}, +w: {BWt}) -> {FT}:
  RCB.w({args(TBc + BWc)}, os, lc, lx, dc, dx, R, hw, hR, {tr(LB, "Vb", ap(ap(H1, ap(B1, ap(H2, B2))), "R"), ap(H1, RL), "hv", sym(LB, ap(H1, RL), ap(ap(H1, ap(B1, ap(H2, B2))), "R"), f"F2.CA({H1}, {B1}, {H2}, {B2}, R)"))}, hx, hmb, {CW(4)}, w)

''')
# ---------------------------------------------------------------- the exit
OUT = lambda os_: f"Arr.AR.toArr(Pk.packr(e, {os_}))"
HF1 = "Hb.RHF(Lt1, l1, nU1, False{})"; HF2 = "Hb.RHF(Lt2, l2, nU2, True{})"
BAD = lambda br, os_, at_: f"D.bad({br}, {OUT(os_)}, {at_}, {HF1}, {HF2}, last)"
w(f'''# The exit
# --------
# ended bad
type XB<-x: D.Cd, -out: Array<U32>, -at: U32, -lit: D.Huf, -dst: D.Huf, -last: Bool> is Type:
  XBad{{br: D.Br, he: {{x == D.bad(br, out, at, lit, dst, last) : D.Cd}}}}

# fl_loop leaves a bad (done) state as it is
def FLB(+f: Nat, +p: Nat, -br: D.Br, -out: Array<U32>, +at: U32, -lit: D.Huf, -dst: D.Huf, +last: Bool, +mb: U32) -> {{F.fl_loop(f, F.Fl{{D.bad(br, out, at, lit, dst, last), p}}, mb) == D.bad(br, out, at, lit, dst, last) : D.Cd}}:
  match f:
    case 0n:
      {{==}}
    case 1n+(+g):
      match g:
        case 0n:
          match p:
            case 0n:
              {{==}}
            case 1n+(+q):
              {{==}}
        case 1n+(+h):
          match p:
            case 0n:
              {{==}}
            case 1n+(+q):
              {{==}}

''')
TBa = [("dl1", N), ("Lt1", BT), ("l1", LN), ("nU1", U), ("dl2", N), ("Lt2", BT), ("l2", LN), ("nU2", U), ("Q", N), ("hQ", eq("S.p2(15n)", "Q", N)), ("ht1", isT("Hb.tbv(dl1, Lt1, l1, nU1, Q)")), ("ht2", isT("Hb.tbv(dl2, Lt2, l2, nU2, Q)"))]
EC = [("e", N), ("h2e", lt("2n+e", "32n")), ("h3e", lt("3n+e", "32n")), ("h15e", isF("Nat.is_lt(e, 15n)")), ("cap", U), ("last", BO)]
AT = [("os", LU), ("at", U), ("hat", eq("U32.to_nat(at)", ln("os"), N)), ("hos", lt(ln("os"), BD)), ("hmf", isF("Nat.is_lt(U32.to_nat(at), U32.to_nat(mfl))"))]
XC = [("Vb", LB), ("hR", isF("Nat.is_lt(S.blen(Vb), 176n)")), ("w", BWt)]
CTX = TBa + RC + EC + AT + XC
XBt = f"XB<x, {OUT('os')}, at, {HF1}, {HF2}, last>"
TBA = "l1, l2, Q, hQ, F2.TBH(dl1, Lt1, l1, nU1, Q, ht1), F2.TB9(dl1, Lt1, l1, nU1, Q, ht1), F2.TBH(dl2, Lt2, l2, nU2, Q, ht2), F2.TB9(dl2, Lt2, l2, nU2, Q, ht2)"
h15V = "Lk.ge.trans(S.blen(Vb), 176n, 15n, hR, {==})"
CSX = f"D.code_stepc(D.Inf{{{BR('r')}, {OUT('os')}, cap, at, last}}, {HS}, mfl)"
RV = "Hb.rview(@RS@, E, r)" if CYC else "Hb.rview(rs, E, r)"
CSt = f"V6.CS<{RV}, l1, l2, os, at, mfl, {OUT('os')}, {HF1}, {HF2}, last, {CSX}>"
LEN = "(D.len_base(lc) + lx : U32)"
DSX = f"D.dist_symc(D.huf_rdec({BR('r')}, {HF2}, True{{}}), {HF1}, {OUT('os')}, cap, at, {LEN}, last, mfl)"
DSt = f"V6.DS<{RV}, l2, d, rs, n, E, at, mfl, {OUT('os')}, {HF1}, {HF2}, cap, {LEN}, last, {DSX}>"
LPf = lambda y: f"F.fl_loop(f, F.Fl{{{y}, q}}, mfl)"
def badx(y, he):
    return f"XBad{{br, {tr(CDT, 'x', LPf(y), BAD('br', 'os', 'at'), 'hX', tr(CDT, LPf(y), LPf(BAD('br', 'os', 'at')), BAD('br', 'os', 'at'), cong(CDT, CDT, 'z => ' + LPf('z'), y, BAD('br', 'os', 'at'), he), f'FLB(f, q, br, {OUT(chr(111) + chr(115))}, at, {HF1}, {HF2}, last, mfl)'))}}}"
KSC = [("r", "Hb.RS"), ("f", N), ("q", N), ("hX", eq("x", LPf(CSX), CDT)), ("hvr", eq("Hb.rview(rs, E, r)", "Vb", LB))]
ctxK = CTX + KSC
vr = lambda R_: tr(LB, "Vb", "Hb.rview(rs, E, r)", R_, sym(LB, "Hb.rview(rs, E, r)", "Vb", "hvr"), "chv")
_w = w
if CYC: w = lambda *a: None
w(f'''# the checked step (sv6's CSD) on BW's bits: bad
def G4KC(+mfl: U32, -x: D.Cd, {params(ctxK)}, c: {CSt}) -> {XBt}:
  match c:
    case V6.CBad{{br, che}}:
      {badx(CSX, "che")}
    case V6.CLit{{+cb, +cR, +chw, +chR, +chv}}:
      Nt.clash.ft({XBt}, RLB({TBA}, Vb, at, mfl, {h15V}, cb, chw, cR, {vr(ap("S.hbits(l1, U32.to_nat(cb))", "cR"))}, w))
    case V6.CEob{{+cR, +chl, +chR, +chv}}:
      Nt.clash.ft({XBt}, REB({TBA}, Vb, at, mfl, {h15V}, chl, cR, {vr(ap("S.hbits(l1, 256n)", "cR"))}, w))
    case V6.CCopy{{+clc, +clx, +cdc, +cdx, +cR, +chw, +chR, +chv, +chx, +chm}}:
      Nt.clash.ft({XBt}, RCB({TBA}, Vb, at, mfl, {h15V}, os, clc, clx, cdc, cdx, cR, chw, chR, {vr(ap("St.enct(l1, l2, St.TC{clc, clx, cdc, cdx})", "cR"))}, chx, chm, w))

def G4K(+mfl: U32, -x: D.Cd, {params(ctxK + [("hi", isT("Hb.rinv(r)"))])}) -> {XBt}:
  G4KC(mfl, x, {args(ctxK)}, V6.CSD(mfl, {args(TBa)}, {args(RC)}, r, hi, e, h2e, h3e, h15e, os, at, hat, hos, hmf, cap, last, {tr(BO, "Nat.is_lt(S.blen(Hb.rview(rs, E, r)), 176n)", "Nat.is_lt(S.blen(Vb), 176n)", "False{}", cong(LB, BO, "z => Nat.is_lt(S.blen(z), 176n)", "Hb.rview(rs, E, r)", "Vb", "hvr"), "hR")}))

''')
KDC = [("lc", U), ("lx", U), ("V3", LB), ("r", "Hb.RS"), ("f", N), ("q", N), ("hX", eq("x", LPf(DSX), CDT)), ("hvr", eq("Hb.rview(rs, E, r)", "V3", LB)), ("dw", "F2.DW<l2, V3, at, mfl>"), ("h156", isF("Nat.is_lt(S.blen(V3), 156n)"))]
ctxD = CTX + KDC
w(f'''# the distance's checked step (sv6's DSD) after a length, on DW's bits: bad
def G4DC(+mfl: U32, -x: D.Cd, {params(ctxD)}, c: {DSt}) -> {XBt}:
  match c:
    case V6.DBad{{br, che}}:
      {badx(DSX, "che")}
    case V6.DOk{{+cdc, +cdx, +cR, +cr4, +ch30, +chl, +chd, +chR, +chv, +chi, +chv4, +chm, +che}}:
      Nt.clash.ft({XBt}, DWX(l2, Q, hQ, F2.TBH(dl2, Lt2, l2, nU2, Q, ht2), F2.TB9(dl2, Lt2, l2, nU2, Q, ht2), V3, at, mfl, dw, cdc, cdx, cR, ch30, chl, chd, Lk.ge.trans(S.blen(V3), 156n, 15n, h156, {{==}}), {tr(LB, "V3", "Hb.rview(rs, E, r)", ap("S.hbits(l2, U32.to_nat(cdc))", ap("S.bitsn(U32.to_nat(D.dist_extra(cdc)), cdx)", "cR")), sym(LB, "Hb.rview(rs, E, r)", "V3", "hvr"), "chv")}, chm))

def G4D(+mfl: U32, -x: D.Cd, {params(ctxD + [("hi", isT("Hb.rinv(r)"))])}) -> {XBt}:
  G4DC(mfl, x, {args(ctxD)}, V6.DSD(dl2, Lt2, l2, nU2, Q, hQ, ht2, {args(RC)}, r, hi, {tr(BO, "Nat.is_lt(S.blen(Hb.rview(rs, E, r)), 156n)", "Nat.is_lt(S.blen(V3), 156n)", "False{}", cong(LB, BO, "z => Nat.is_lt(S.blen(z), 156n)", "Hb.rview(rs, E, r)", "V3", "hvr"), "h156")}, {HF1}, {OUT('os')}, cap, at, {LEN}, last, mfl))

''')
w = (lambda *a: None) if not CYC else _w
T1 = "Fv.byt(rs, E, B0)"; T2 = "Fv.byt(@RS@, E, B0)"
NY = lambda Y, T: ap(Y, T)
KSc = [("r", "Hb.RS"), ("f", N), ("q", N), ("hX", eq("x", LPf(CSX), CDT)), ("hvr", eq("Hb.rview(rs, E, r)", "Vb", LB)), ("Y", LB), ("eY", eq("Vb", ap("Y", T1), LB)), ("hY", isF("Nat.is_lt(S.blen(Y), 81n)"))]
ctxKc = CTX + KSc
SUF = lambda a, Y="Y": f"RB.suf(S.blen({a}), {Y})"
RR = lambda a, Y="Y": ap(SUF(a, Y), T1)
TOKt = lambda a, R, Y="Y", hW="hW", V="Vb", eV="eY", hl=None: f"Fn2.TOK({a}, {R}, {Y}, {T1}, {T2}, {RV}, {V}, {hW}, chv, {eV}, {hl})"
A81 = lambda a, tkl: f"Fn2.ALE({a}, Y, 48n, 81n, {tkl}, hY, {{==}})"
aLc = "S.hbits(l1, U32.to_nat(cb))"; aEc = "S.hbits(l1, 256n)"; aCc = "St.enct(l1, l2, St.TC{clc, clx, cdc, cdx})"
TKA = "dl1, Lt1, l1, nU1, Q, ht1"
TKC = "Fn2.TKLc(dl1, Lt1, l1, nU1, dl2, Lt2, l2, nU2, Q, ht1, ht2, clc, clx, cdc, cdx, os, chw)"
w(f'''# the checked step (sv6's CSD) on the input list's view (W = Y ++ its bytes
# from B0, the cyclic view Vb = Y ++ cy's): bad, or a token that is Vb's
# too (TOK: at most 48 of Y's 81 bits), refuted against BW
def G4KC(+mfl: U32, -x: D.Cd, {params(ctxKc)}, +hW: {eq(RV, ap("Y", T2), LB)}, c: {CSt}) -> {XBt}:
  match c:
    case V6.CBad{{br, che}}:
      {badx(CSX, "che")}
    case V6.CLit{{+cb, +cR, +chw, +chR, +chv}}:
      Nt.clash.ft({XBt}, RLB({TBA}, Vb, at, mfl, {h15V}, cb, chw, {RR(aLc)}, {TOKt(aLc, "cR", hl=A81(aLc, f"Fn2.TKLl({TKA}, cb)"))}, w))
    case V6.CEob{{+cR, +chl, +chR, +chv}}:
      Nt.clash.ft({XBt}, REB({TBA}, Vb, at, mfl, {h15V}, chl, {RR(aEc)}, {TOKt(aEc, "cR", hl=A81(aEc, f"Fn2.TKLe({TKA})"))}, w))
    case V6.CCopy{{+clc, +clx, +cdc, +cdx, +cR, +chw, +chR, +chv, +chx, +chm}}:
      +hvc = {TOKt(aCc, "cR", hl=A81(aCc, TKC))}
      Nt.clash.ft({XBt}, RCB({TBA}, Vb, at, mfl, {h15V}, os, clc, clx, cdc, cdx, {RR(aCc)}, chw, F2.LENR(Vb, {aCc}, {RR(aCc)}, 48n, 128n, hvc, {TKC}, hR), hvc, chx, chm, w))

# the view near: the checked step on the input list's view (fnear's XF)
def G4K(+mfl: U32, -x: D.Cd, {params(ctxKc + [("hi", isT("Hb.rinv(r)"))])}) -> {XBt}:
  +hW = Fn.XF(d, rs, E, B0, hBd, hBE, r, hi, Y, Fn2.N81(Y, hY), {tr(LB, "Hb.rview(rs, E, r)", "Vb", ap("Y", T1), "hvr", "eY")})
  G4KC(mfl, x, {args(ctxKc)}, hW, V6.CSDg(mfl, {args(TBa)}, d, hd, dE, hdE, rs, hl, n, hn, E, hEd, r, hi, e, h2e, h3e, h15e, os, at, hat, hos, hmf, cap, last, {tr(BO, f"Nat.is_lt(S.blen({RV}), 176n)", f"Nat.is_lt(S.blen({ap('Y', T2)}), 176n)", "False{}", cong(LB, BO, "z => Nat.is_lt(S.blen(z), 176n)", RV, ap("Y", T2), "hW"), f"Fn2.RLXK(Fc.cy(d, @RS@, E), @RS@, E, B0, Y, Vb, 176n, eY, hR)")}))

''')
KDc = [("lc", U), ("lx", U), ("V3", LB), ("r", "Hb.RS"), ("f", N), ("q", N), ("hX", eq("x", LPf(DSX), CDT)), ("hvr", eq("Hb.rview(rs, E, r)", "V3", LB)), ("dw", "F2.DW<l2, V3, at, mfl>"), ("h156", isF("Nat.is_lt(S.blen(V3), 156n)"))]
ctxDc = CTX + KDc
Y3C = [("Y3", LB), ("eY3", eq("V3", ap("Y3", T1), LB)), ("hY3", isF("Nat.is_lt(S.blen(Y3), 61n)")), ("hW", eq(RV, ap("Y3", T2), LB))]
aD = "S.app(S.hbits(l2, U32.to_nat(cdc)), S.bitsn(U32.to_nat(D.dist_extra(cdc)), cdx))"
hD = "S.hbits(l2, U32.to_nat(cdc))"; bD = "S.bitsn(U32.to_nat(D.dist_extra(cdc)), cdx)"
w(f'''# the distance's checked step (sv6's DSD) on the input list's view after
# a length (W = Y3 ++ its bytes from B0, V3 = Y3 ++ cy's): bad, or a
# distance that is V3's too (at most 28 of Y3's 61 bits), refuted by DW
def G4DC(+mfl: U32, -x: D.Cd, {params(ctxDc + Y3C)}, c: {DSt}) -> {XBt}:
  match c:
    case V6.DBad{{br, che}}:
      {badx(DSX, "che")}
    case V6.DOk{{+cdc, +cdx, +cR, +cr4, +ch30, +chl, +chd, +chR, +chv0, +chi, +chv4, +chm, +che}}:
      +chv = {tr(LB, RV, ap(hD, ap(bD, "cR")), ap(aD, "cR"), "chv0", sym(LB, ap(aD, "cR"), ap(hD, ap(bD, "cR")), f"RB.app.assoc({hD}, {bD}, cR)"))}
      +hv3 = {TOKt(aD, "cR", Y="Y3", V="V3", eV="eY3", hl=f"Fn2.ALE({aD}, Y3, 28n, 61n, Fn2.DL28(dl2, Lt2, l2, nU2, Q, ht2, cdc, cdx, ch30), hY3, {{==}})")}
      Nt.clash.ft({XBt}, DWX(l2, Q, hQ, F2.TBH(dl2, Lt2, l2, nU2, Q, ht2), F2.TB9(dl2, Lt2, l2, nU2, Q, ht2), V3, at, mfl, dw, cdc, cdx, {RR(aD, "Y3")}, ch30, chl, chd, Lk.ge.trans(S.blen(V3), 156n, 15n, h156, {{==}}), {tr(LB, "V3", ap(aD, RR(aD, "Y3")), ap(hD, ap(bD, RR(aD, "Y3"))), "hv3", f"RB.app.assoc({hD}, {bD}, {RR(aD, 'Y3')})")}, chm))

''')
aL = f"S.app(S.hbits(l1, {s1}), S.bitsn({k1}, lx))"
GDc = [("Y", LB), ("eY", eq("Vb", ap("Y", T1), LB)), ("hY", isF("Nat.is_lt(S.blen(Y), 81n)")), ("hc", lt("U32.to_nat(lc)", "29n")), ("gb", eq("Vb", ap(f"S.hbits(l1, {s1})", ap(f"S.bitsn({k1}, lx)", "V3")), LB))]
w(f'''# the view after the length is near (Y3 = Y less the length's at most 20
# bits): the distance's checked step on the input list's view
def G4D(+mfl: U32, -x: D.Cd, {params(ctxDc + [("hi", isT("Hb.rinv(r)"))] + GDc)}) -> {XBt}:
  +hvL = {tr(LB, "Vb", ap(f"S.hbits(l1, {s1})", ap(f"S.bitsn({k1}, lx)", "V3")), ap(aL, "V3"), "gb", sym(LB, ap(aL, "V3"), ap(f"S.hbits(l1, {s1})", ap(f"S.bitsn({k1}, lx)", "V3")), f"RB.app.assoc(S.hbits(l1, {s1}), S.bitsn({k1}, lx), V3)"))}
  +hlL = Fn2.ALE({aL}, Y, 20n, 81n, Fn2.LL20(dl1, Lt1, l1, nU1, Q, ht1, lc, lx, hc), hY, {{==}})
  +eY3 = Fn2.CUT.r({aL}, V3, Vb, Y, {T1}, hvL, eY, hlL)
  +hY3 = F2.LENR(Y, {aL}, {SUF(aL)}, 20n, 61n, Fn2.CUT.y({aL}, V3, Vb, Y, {T1}, hvL, eY, hlL), Fn2.LL20(dl1, Lt1, l1, nU1, Q, ht1, lc, lx, hc), hY)
  +hW = Fn.XF(d, rs, E, B0, hBd, hBE, r, hi, {SUF(aL)}, Nt.lt.le2(32n, 61n, S.blen({SUF(aL)}), {{==}}, Nt.ge.lt(S.blen({SUF(aL)}), 61n, hY3)), {tr(LB, "Hb.rview(rs, E, r)", "V3", ap(SUF(aL), T1), "hvr", "eY3")})
  G4DC(mfl, x, {args(ctxDc)}, {SUF(aL)}, eY3, hY3, hW, V6.DSDg(dl2, Lt2, l2, nU2, Q, hQ, ht2, d, hd, dE, hdE, rs, hl, n, hn, E, hEd, r, hi, {tr(BO, f"Nat.is_lt(S.blen({RV}), 156n)", f"Nat.is_lt(S.blen({ap(SUF(aL), T2)}), 156n)", "False{}", cong(LB, BO, "z => Nat.is_lt(S.blen(z), 156n)", RV, ap(SUF(aL), T2), "hW"), f"Fn2.RLXK(Fc.cy(d, @RS@, E), @RS@, E, B0, {SUF(aL)}, V3, 156n, eY3, h156)")}, {HF1}, {OUT('os')}, cap, at, {LEN}, last, mfl))

''')
w = _w
# the bits after a length: 156 or more
VBD = ap(f"S.hbits(l1, {s1})", ap(f"S.bitsn({k1}, lx)", "V3"))
w(f'''# a length's code and extra bits take at most 20 of BW's 176 bits
def L156(+l1: {LN}, +P: Nat, +hv1: {isT("S.hvalid(l1, P)")}, +Vb: {LB}, +hR: {isF("Nat.is_lt(S.blen(Vb), 176n)")}, +lc: U32, +lx: U32, +V3: {LB}, +hc: {lt("U32.to_nat(lc)", "29n")}, +hl: {isT(f"Hb.live(l1, {s1})")}, +hv: {eq("Vb", VBD, LB)}) -> {isF("Nat.is_lt(S.blen(V3), 156n)")}:
  +hL = Hb.nzp(S.nth(l1, {s1}), Arr.BP.and.r(Nat.is_lt({s1}, S.lenl(l1)), Bool.not(Nat.is_eq(S.nth(l1, {s1}), 0n)), hl))
  +hA = F2.HB15(l1, {s1}, RB.npred(S.nth(l1, {s1})), hL, K15(l1, P, hv1, {s1}, RB.npred(S.nth(l1, {s1})), hL))
  +h161 = F2.LENR(Vb, S.hbits(l1, {s1}), {ap(f"S.bitsn({k1}, lx)", "V3")}, 15n, 161n, hv, hA, hR)
  +hB = {tr(BO, f"Nat.is_lt(S.blen(S.bitsn({k1}, lx)), 6n)", f"Nat.is_lt({k1}, 6n)", "True{}", cong(N, BO, "z => Nat.is_lt(z, 6n)", f"S.blen(S.bitsn({k1}, lx))", k1, f"RB.bits.len({k1}, lx)"), "F3.K1B(lc, hc)")}
  F2.LENR({ap(f"S.bitsn({k1}, lx)", "V3")}, S.bitsn({k1}, lx), V3, 5n, 156n, {{==}}, hB, h161)

''')
if CYC: w = lambda *a: None
# dispatch on GR
GRt = f"F3.GR(mfl, x, d, rs, n, e, Lt1, l1, nU1, Lt2, l2, nU2, cap, last, E, q, os, at, Vb)"
CTXq = CTX + [("q", N)]
w(f'''# at G3's exit (LBad): BW and GR on the same bits end bad
def G4B(+mfl: U32, -x: D.Cd, {params(CTXq)}, +g: {GRt}) -> {XBt}:
  match g:
    case (+k, +r1):
      match k:
        case F3.KS{{+gr, +gf}}:
          match r1:
            case (+gX, +r2):
              match r2:
                case (+gi, +gv):
                  G4K(mfl, x, {args(CTX)}, gr, gf, q, gX, gv, gi)
        case F3.KD{{+glc, +glx, +gV3, +gr, +gf}}:
          match r1:
            case (+gX, +r2):
              match r2:
                case (+gi, +r3):
                  match r3:
                    case (+gv, +r4):
                      match r4:
                        case (+gb, +r5):
                          match r5:
                            case (+gc, +r6):
                              match r6:
                                case (+gl, +gdw):
                                  G4D(mfl, x, {args(CTX)}, glc, glx, gV3, gr, gf, q, gX, gv, gdw, L156(l1, Q, F2.TBH(dl1, Lt1, l1, nU1, Q, ht1), Vb, hR, glc, glx, gV3, gc, gl, gb), gi)

''')
w = (lambda *a: None) if not CYC else _w
GRtc = f"F3c.GR(mfl, x, d, rs, n, e, Lt1, l1, nU1, Lt2, l2, nU2, cap, last, E, q, os, at, Vb)"
w(f'''# at G3's exit (LBad): BW and GR on the same bits, the view near (81
# bits before B0), end bad
def G4B(+mfl: U32, -x: D.Cd, {params(CTXq)}, +hN: Fn2.NR81({LCY}, E, B0, Vb), +g: {GRtc}) -> {XBt}:
  match hN:
    case (+Y, +rN):
      match rN:
        case (+eY, +hY):
          match g:
            case (+k, +r1):
              match k:
                case F3.KS{{+gr, +gf}}:
                  match r1:
                    case (+gX, +r2):
                      match r2:
                        case (+gi, +gv):
                          G4K(mfl, x, {args(CTX)}, gr, gf, q, gX, gv, Y, eY, hY, gi)
                case F3.KD{{+glc, +glx, +gV3, +gr, +gf}}:
                  match r1:
                    case (+gX, +r2):
                      match r2:
                        case (+gi, +r3):
                          match r3:
                            case (+gv, +r4):
                              match r4:
                                case (+gb, +r5):
                                  match r5:
                                    case (+gc, +r6):
                                      match r6:
                                        case (+gl, +gdw):
                                          G4D(mfl, x, {args(CTX)}, glc, glx, gV3, gr, gf, q, gX, gv, gdw, L156(l1, Q, F2.TBH(dl1, Lt1, l1, nU1, Q, ht1), Vb, hR, glc, glx, gV3, gc, gl, gb), gi, Y, eY, hY, gc, gb)

''')
w = _w
# ---------------------------------------------------------------- results
TK = "List<&2, St.Tk>"
LRC = CA + [("E", N)] + ([("B0", N)] if CYC else []) + [("os", LU), ("pos", U), ("Mo", LU), ("V", LB)]
B0_ = "B0, " if CYC else ""
FRx = lambda x="x": f"FR<mfl, {x}, {args(CA)}, E, {B0_}os, pos, Mo, V>"
LRx = lambda x="x": f"{'F4c' if CYC else 'F4'}.LR<mfl, {x}, {args(CA)}, E, {B0_}os, pos, Mo, V{', U32.to_nat(cap)' if CYC else ''}>"
RESx = lambda eb, ts, R: f"{'Flc' if CYC else 'Fl'}.RES(x, {args(CA)}, E, {eb}, St.tsem({ts}, os), Hb.tsa({ts}, pos), {R})"
# CYC: the walk's far stop (sf4c's LFar), as it is
FFAR = (f"""
  FFar{{ts: {TK}, Vf: {LB}, q: Nat, Y: {LB}, hv: {eq("V", ap("Wc.enctl(l1, l2, ts)", "Vf"), LB)}, hw: {isT("Wc.tswl(ts, l1, l2, os)")}, hm: {isT("Wc.tswl(ts, l1, l2, Mo)")}, hx: {isT("St.tsx(ts)")}, hP: {eq("U32.to_nat(Hb.tsa(ts, pos))", ln("St.tsem(ts, os)"), N)}, hO: {lt("15n+Nat.add(F4.R258(1n+q), " + ln("St.tsem(ts, os)") + ")", BD)}, hF: {isF("Nat.is_lt(U32.to_nat(Hb.tsa(ts, pos)), U32.to_nat(mfl))")}, eY: {eq("Vf", ap("Y", "Fv.byt(rs, E, B0)"), LB)}, hY: {isT("Nat.is_lt(S.blen(Y), 81n)")}, hR: {isF("Nat.is_lt(S.blen(Vf), F4.W48(1n+q))")}, st: Flc.STT(mfl, x, {args(CA)}, E, 1n+q, St.tsem(ts, os), Hb.tsa(ts, pos), Vf)}}""" if CYC else "")
G4RF = ("""
    case F4c.LFar{+ts, +Vf, +q, +Y, +hv, +hw, +hm, +hx, +hPf, +hOf, +hFf, +eY, +hY, +hRf, +st}:
      FFar{ts, Vf, q, Y, hv, hw, hm, hx, hPf, hOf, hFf, eY, hY, hRf, st}""" if CYC else "")
F4_ = "F4c" if CYC else "F4"
# CYC: FAll / FEnd also carry the rest's 128 bits and the token count (at
# most cap: S5 bounds the output by it)
RRF = f", hRr: {isF('Nat.is_lt(S.blen(R), 128n)')}, hk: {lt('Hb.lent(ts)', '1n+U32.to_nat(cap)')}" if CYC else ""
w(f'''# Results
# -------
# the tokens, then all k taken (FAll), the end of block (FEnd) or bad (FBad)
type FR<-mfl: U32, -x: D.Cd, {", ".join("-" + n + ": " + t for n, t in LRC)}> is Type:
  FAll{{ts: {TK}, R: {LB}, hv: {eq("V", ap("Wc.enctl(l1, l2, ts)", "R"), LB)}, hw: {isT("Wc.tswl(ts, l1, l2, os)")}, hm: {isT("Wc.tswl(ts, l1, l2, Mo)")}, hx: {isT("St.tsx(ts)")}, res: {RESx("False{}", "ts", "R")}{RRF}}}
  FEnd{{ts: {TK}, R: {LB}, hv: {eq("V", ap("St.encts(l1, l2, ts)", "R"), LB)}, hw: {isT("Hb.tsw(ts, l1, l2, os)")}, hm: {isT("Hb.tsw(ts, l1, l2, Mo)")}, hx: {isT("St.tsx(ts)")}, res: {RESx("True{}", "ts", "R")}{RRF}}}
  FBad{{ts: {TK}, Vb: {LB}, hv: {eq("V", ap("Wc.enctl(l1, l2, ts)", "Vb"), LB)}, hw: {isT("Wc.tswl(ts, l1, l2, os)")}, hm: {isT("Wc.tswl(ts, l1, l2, Mo)")}, hx: {isT("St.tsx(ts)")}, b: XB<x, {OUT("St.tsem(ts, os)")}, Hb.tsa(ts, pos), {HF1}, {HF2}, last>}}{FFAR}

# G3's result with its exit ended
def G4R(+mfl: U32, -x: D.Cd, {params(TBa + RC + EC)}, +os: {LU}, +pos: U32, +Mo: {LU}, +V: {LB}, r: {LRx()}) -> {FRx()}:
  match r:
    case {F4_}.LAll{{+ts, +R, +hv, +hw, +hm, +hx, +res{", +hRr, +hk" if CYC else ""}}}:
      FAll{{ts, R, hv, hw, hm, hx, res{", hRr, hk" if CYC else ""}}}
    case {F4_}.LEnd{{+ts, +R, +hv, +hw, +hm, +hx, +res{", +hRr, +hk" if CYC else ""}}}:
      FEnd{{ts, R, hv, hw, hm, hx, res{", hRr, hk" if CYC else ""}}}
    case {F4_}.LBad{{+ts, +Vb, +q, +hv, +hw, +hm, +hx, +hPb, +hOb, +hFb, +hRb, +w, +g{", +hN" if CYC else ""}}}:
      FBad{{ts, Vb, hv, hw, hm, hx, G4B(mfl, x, {args(TBa + RC + EC)}, St.tsem(ts, os), Hb.tsa(ts, pos), hPb, Nt.lt.k(15n, {ln("St.tsem(ts, os)")}, {BD}, hOb), hFb, Vb, hRb, w, q, {"hN, " if CYC else ""}g)}}{G4RF}

''')
# ---- the export
ALLk = [c for c in ALL if c[0] != "cap"] + [("k", U)]
ALLk = [c for c in ALLk if c[0] not in ("e", "he", "h2e", "last", "k")]
Xk = f"F.codes(k, {BR('r')}, {TA('os')}, pos, {HS}, last, mfl)"
LPk = [("os", LU), ("pos", U), ("V", LB), ("Mo", LU), ("hP", eq("U32.to_nat(pos)", ln("os"), N)), ("hMl", eq(ln("os"), f"Nat.add({ln('Mo')}, U32.to_nat(mfl))", N)),
       ("hO", lt(f"15n+Nat.add(F4.R258(U32.to_nat(k)), {ln('os')})", BD)), ("hR", isF("Nat.is_lt(S.blen(V), F4.W48(U32.to_nat(k)))"))]
EK = [("e", N), ("he", lt("e", "32n")), ("h2e", lt("2n+e", "32n")), ("h3e", lt("3n+e", "32n")), ("h15e", isF("Nat.is_lt(e, 15n)")), ("last", BO), ("k", U)]
YK = [("Y", LB), ("eY", eq("V", ap("Y", "Fv.byt(rs, E, B0)"), LB))] if CYC else []
G4Fc = [c for c in ALLk] + EK + [("r", "Hb.RS"), ("hi", isT("Hb.rinv(r)"))] + LPk + YK + [("hv", eq("Hb.rview(rs, E, r)", "V", LB))]
w(f'''# Exported (S4): F.codes(k, ..) on any view V of 128 + 48k bits or more,
# with room for 258k bytes past the window (sf4's G4E), takes valid tokens,
# then all k (FAll) or the end of block (FEnd), or ends bad (FBad). The
# window drive's output has e = 18 (2^20 bytes): e >= 15, 3 + e < 32.
def G4F(+mfl: U32, {params(G4Fc)}) -> {FRx(Xk).replace("cap", "k")}:
  G4R(mfl, {Xk}, {args(TBa + RC)}, e, h2e, h3e, h15e, k, last, os, pos, Mo, V, {F4_}.G4E(mfl, {args(TBa + RC)}, e, he, h2e, last, k, r, hi, {args(LPk + YK)}, hv))

''')
if not CYC:
    print("".join(o), end="")
else:
    import cycgen
    text = "".join(o)
    text = text.replace("import ./sf4.bend as F4\n", "import ./sf4.bend as F4\nimport ./sf3c.bend as F3c\nimport ./sf4c.bend as F4c\nimport ./sf5.bend as F5\nimport ./fview.bend as Fv\nimport ./fviewc.bend as Fc\nimport ./fnear.bend as Fn\nimport ./fnear2.bend as Fn2\nimport ./floopc.bend as Flc\n")
    text = cycgen.views(text, LCY)
    body, _ = cycgen.reuse(text, open("sf5.bend").read(), "F5", {"XBad": "XB", "FAll": "FR", "FEnd": "FR", "FBad": "FR", "FFar": "FR"})
    hdr = cycgen.blocks(text)[0]
    hdr = hdr[:hdr.index("import Base")].rstrip("\n") + "\n# On fviewc's cyclic list (sf4c's walk): the exit's view is near, so the\n# checked step runs on the input list's view (fnear's XF) and its token\n# is the cyclic view's too (fnear2's TOK); the far stop is FFar. What is\n# the same as in sf5.bend is sf5's (F5.). python3 gen_sf5.py c > sf5c.bend\n" + hdr[hdr.index("import Base"):]
    print((hdr + body).rstrip("\n"))
