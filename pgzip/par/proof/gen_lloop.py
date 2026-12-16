# writes lloop.bend: deflate/proof/floop.bend (gen_floop*.py) for lane.bend's
# loop. Run as: python3 -I gen_lloop.py OUT, from this directory. Names that
# floop.bend has and that do not speak of the output are used from there (FLN).
import sys, re
D_ = "../../../deflate/proof/"
sys.path.insert(0, D_)
from gen_lib import *
FLN = "WS RFX TKW LKW N32 CBUF P2LT B26 CW0 CW1 CW2 CW3 CW4 CW5 CW6 TLP TDP K1L K2L HDL ELN EDS ATC LTA NE8 UPL WFE XBT EXL EXV EXT CR2 CR3 CRE CA1 CA2 RDX RDB PS1 wip wlo whi wbc".split()
N = "Nat"; U = "U32"; BO = "Bool"; LN = "List<&2, Nat>"; BT = "Arr.D.BT"; AU = "Array<U32>"; CDT = "D.Cd"; FLT = "F.Fl"; FZT = "F.Fz"
o = []
w = o.append
w('''# The lanes loop decodes the tokens: Ln.codes on a reader that views the
# tokens' bits (and the end of block's) and on lanes that stand for os
# (lrep.bend) leaves a reader that views the rest and lanes that stand for
# the tokens' bytes. deflate/proof/floop.bend's proof, with a lane array
# where it has the window: a state carries the array's tree G.
# Written by gen_lloop.py.
import Base
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/stream.bend as St
import ../../../deflate/proof/rbits.bend as RB
import ../../../deflate/proof/hbits.bend as B
import ../../../deflate/proof/hcnt.bend as K
import ../../../deflate/proof/htab.bend as T
import ../../../deflate/proof/hrich.bend as Hr
import ../../../deflate/proof/tables.bend as Tb
import ../../../deflate/proof/reader.bend as Rd
import ../../../deflate/proof/outbuf.bend as Ob
import ../../../deflate/proof/hblock.bend as Hb
import ../../../deflate/proof/wcodes.bend as Wc
import ../../../deflate/proof/fview.bend as Fv
import ../../../deflate/proof/fout.bend as Fo
import ../../../deflate/proof/fsym.bend as Fs
import ../../../deflate/proof/floop.bend as Fl
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/lists.bend as Lk
import ../../../deflate/fast.bend as F
import ../../../deflate/deflate.bend as D
import ../lane.bend as Ln
import ./lrep.bend as R
import ./lcopy.bend as Lc
import ./lsym.bend as Ls

''')
def sig(ts): return ts[0] if len(ts) == 1 else f"Sigma<&2, &2, {ts[0]}, _ => {sig(ts[1:])}>"
def isT(b): return eq(b, "True{}", BO)
def isF(b): return eq(b, "False{}", BO)
ap = lambda a, b: f"S.app({a}, {b})"
ln = lambda x: f"Pk.lenn({x})"
bl = lambda x: f"S.blen({x})"
BB = "Lk.Bd(e)"; BD = "Nat.double(Arr.AR.P2(e))"
BW = lambda x, h: f"BW(e, {x}, {h})"
RC = [("d", N), ("hd", lt("d", "32n")), ("h2", lt("2n+d", "32n")), ("rs", LU), ("hl", lt(ln("rs"), "Lk.Bd(d)")), ("n", U), ("hn", eq("U32.to_nat(n)", ln("rs"), N)), ("E", N), ("hEd", lt("E", "Lk.Bd(d)"))]
TT = [("dl1", N), ("Lt1", BT), ("l1", LN), ("nU1", U), ("dl2", N), ("Lt2", BT), ("l2", LN), ("nU2", U), ("Q", N), ("hQ", eq("S.p2(15n)", "Q", N)), ("ht1", isT("Hb.tbv(dl1, Lt1, l1, nU1, Q)")), ("ht2", isT("Hb.tbv(dl2, Lt2, l2, nU2, Q)"))]
OC = [("e", N), ("he", lt("e", "32n")), ("h2e", lt("2n+e", "32n")), ("cap", U), ("last", BO), ("Tw", BT), ("hTw", isT("ids(Tw, 256n)"))]
ALL = TT + RC + OC
A_ = "Arr.AR.toArr(Pk.packr(d, rs))"
T1 = "Fs.FA(Lt1, l1, nU1, False{})"; T2 = "Fs.FA(Lt2, l2, nU2, True{})"
TB = lambda i: (f"Arr.AR.toArr(K.Cz(l{i}))", f"Arr.AR.toArr(T.SY(l{i}))")
HS = "D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}"
GA = lambda G: f"Arr.AR.toArr({G})"
OK = lambda G, os: f"Bool.and(Arr.AR.perf(e, {G}), R.rep(Tw, e, {G}, {os}))"
okl = lambda G, os, h: f"Arr.BP.and.l(Arr.AR.perf(e, {G}), R.rep(Tw, e, {G}, {os}), {h})"
okr = lambda G, os, h: f"Arr.BP.and.r(Arr.AR.perf(e, {G}), R.rep(Tw, e, {G}, {os}), {h})"
BR = lambda r: f"Hb.BR(d, rs, n, {r})"
INF = lambda r, G, pos: f"D.Inf{{{BR(r)}, {GA(G)}, cap, {pos}, last}}"
CDc = lambda r, G, pos, eb: f"D.Cd{{{INF(r, G, pos)}, {HS}, {eb}}}"
Wp = lambda v: (f"wip({v})", f"wlo({v})", f"whi({v})", f"wbc({v})")
Fz = lambda v, out, pos, st, len_: f"F.Fz{{{A_}, {', '.join(Wp(v))}, {T1}, {T2}, {out}, {pos}, {st}, {len_}}}"
RfO = lambda v: f"F.Rf{{{A_}, {', '.join(Wp(v))}}}"
OUTf = lambda fe: f"Ln.fl_out({fe}, {TB(1)[0]}, {TB(1)[1]}, {TB(2)[0]}, {TB(2)[1]}, n, cap, last)"
LPx = lambda f, x: f"Ln.fl_loop({f}, {x})"
LP = lambda f, p, z: LPx(f, OUTf(f"Ln.fz_loop({p}, {z})"))
CDA = lambda f, p, r, G, pos: LPx(f, f"F.Fl{{{CDc(r, G, pos, 'False{}')}, {p}}}")
CDB = lambda f, p, v, G, pos: LP(f, p, Fz(v, GA(G), pos, "0", "0"))
CA = [("d", N), ("rs", LU), ("n", U), ("e", N), ("Lt1", BT), ("l1", LN), ("nU1", U), ("Lt2", BT), ("l2", LN), ("nU2", U), ("cap", U), ("last", BO), ("Tw", BT)]
CQ = [("f", N), ("p", N), ("os", LU), ("pos", U)]
WF = lambda v, V: f"Fv.WF(rs, E, {', '.join(Wp(v))}, {V})"
w(f'''# States
# ------

# T holds b at each b below n
def ids(+T: {BT}, n: Nat) -> Bool:
  match n:
    case 0n:
      True{{}}
    case 1n+(+p):
      Bool.and(Nat.is_eq(U32.to_nat(Arr.AR.A.at(16n, T, p)), p), ids(T, p))

def ids.at.c(c: Bool, +T: {BT}, +p: Nat, +k: Nat, +h: {isT("ids(T, 1n+p)")}, +hk: {lt("k", "1n+p")}, +hc: {eq("Nat.is_lt(k, p)", "c", BO)}, ih: {lt("k", "p")} -> {eq("U32.to_nat(Arr.AR.A.at(16n, T, k))", "k", N)}) -> {eq("U32.to_nat(Arr.AR.A.at(16n, T, k))", "k", N)}:
  match c:
    case True{{}}:
      ih(hc)
    case False{{}}:
      %Nt.antisym(p, k, Nt.le.nlt(k, p, hk), hc) : {eq("U32.to_nat(Arr.AR.A.at(16n, T, _))", "_", N)}
      Pk.eq.true(U32.to_nat(Arr.AR.A.at(16n, T, p)), p, Arr.BP.and.l(Nat.is_eq(U32.to_nat(Arr.AR.A.at(16n, T, p)), p), ids(T, p), h))

def ids.at(+T: {BT}, n: Nat, +k: Nat, +h: {isT("ids(T, n)")}, +hk: {lt("k", "n")}) -> {eq("U32.to_nat(Arr.AR.A.at(16n, T, k))", "k", N)}:
  match n:
    case 0n:
      Nt.nolt0({eq("U32.to_nat(Arr.AR.A.at(16n, T, k))", "k", N)}, k, hk)
    case 1n+(+p):
      ids.at.c(Nat.is_lt(k, p), T, p, k, h, hk, {{==}}, hh => ids.at(T, p, k, Arr.BP.and.r(Nat.is_eq(U32.to_nat(Arr.AR.A.at(16n, T, p)), p), ids(T, p), h), hh))

# a literal's lane stands for it
def LITV(+T: {BT}, +h: {isT("ids(T, 256n)")}, +b: U32, +hb: {lt("U32.to_nat(b)", "256n")}) -> {eq("R.look(T, U32.and(b, 65535))", "U32.and(b, 255)", U)}:
  {chain(U, "R.look(T, U32.and(b, 65535))", (cong(U, U, "z => R.look(T, z)", "U32.and(b, 65535)", "b", "Fs.ANDS(16n, b, {==}, B26(U32.to_nat(b), 16n, {==}, hb))"), "R.look(T, b)"),
    ("Nt.uinj(R.look(T, b), b, ids.at(T, 256n, U32.to_nat(b), h, hb))", "b"), ("<Fs.ANDS(8n, b, {==}, hb)", "U32.and(b, 255)"))}

# 4 bytes a word, when 2 fit
def BW(+e: Nat, +x: Nat, +h: {lt("x", BD)}) -> {lt("x", BB)}:
  Nt.lt.le2(x, {BD}, {BB}, h, Nt.LE2({BD}))

type LS is Data:
  LA{{r: Hb.RS, G: {BT}}}
  LB{{w: WS, G: {BT}}}

# fl_loop with p symbols left
def CD({params(CA + [("f", N), ("p", N), ("pos", U)])}, +s: LS) -> D.Cd:
  match s:
    case LA{{+r, +G}}:
      {CDA("f", "p", "r", "G", "pos")}
    case LB{{+w, +G}}:
      {CDB("f", "p", "w", "G", "pos")}

# its lanes stand for os, its reader views V
def INV(+Tw: {BT}, +e: Nat, +rs: {LU}, +E: Nat, +os: {LU}, +V: {LB}, +s: LS) -> Data:
  match s:
    case LA{{+r, +G}}:
      {sig([isT(OK("G", "os")), isT("Hb.rinv(r)"), eq("Hb.rview(rs, E, r)", "V", LB)])}
    case LB{{+w, +G}}:
      {sig([isT(OK("G", "os")), WF("w", "V")])}

# the fuel it needs
def FU(+s: LS, +f: Nat) -> Nat:
  match s:
    case LA{{+r, +G}}:
      f
    case LB{{+w, +G}}:
      1n+f

''')
CDs = lambda f, p, pos, s: f"CD({args(CA)}, {f}, {p}, {pos}, {s})"
STC = CA + [("E", N), ("p", N), ("os", LU), ("pos", U), ("V", LB)]
w(f'''def STT(-x: D.Cd, {params(STC)}) -> Data:
  Sigma<&2, &2, LS, s => Sigma<&2, &2, Nat, f => {sig([eq("x", CDs("f", "p", "pos", "s"), CDT), lt("p", "FU(s, f)"), "INV(Tw, e, rs, E, os, V, s)"])}>>

def ST.tr(-x: D.Cd, -y: D.Cd, {params(STC)}, +q: {eq("x", "y", CDT)}, h: STT(y, {args(STC)})) -> STT(x, {args(STC)}):
  match h:
    case (+s, +r1):
      match r1:
        case (+f, +r2):
          match r2:
            case (+a, +b):
              (s, (f, ({tr(CDT, "x", "y", CDs("f", "p", "pos", "s"), "q", "a")}, b)))

# the end: lanes that stand for os and a reader that views V
def RES(-x: D.Cd, {params(CA)}, +E: Nat, +eb: Bool, +os: {LU}, +pos: U32, +V: {LB}) -> Data:
  Sigma<&2, &2, Hb.RS, r => Sigma<&2, &2, {BT}, G => {sig([eq("x", CDc("r", "G", "pos", "eb"), CDT), isT(OK("G", "os")), isT("Hb.rinv(r)"), eq("Hb.rview(rs, E, r)", "V", LB)])}>>

''')
RSC = CA + [("E", N), ("eb", BO), ("os", LU), ("pos", U), ("V", LB)]
w(f'''def RES.tr(-x: D.Cd, -y: D.Cd, {params(RSC)}, +q: {eq("x", "y", CDT)}, h: RES(y, {args(RSC)})) -> RES(x, {args(RSC)}):
  match h:
    case (+r, +r1):
      match r1:
        case (+G, +r2):
          match r2:
            case (+a, +b):
              (r, (G, ({tr(CDT, "x", "y", CDc("r", "G", "pos", "eb"), "q", "a")}, b)))

''')
STx = lambda x, p, os, pos, V: f"STT({x}, {args(CA)}, E, {p}, {os}, {pos}, {V})"
STtr = lambda x, y, p, os, pos, V, q, h: f"ST.tr({x}, {y}, {args(CA)}, E, {p}, {os}, {pos}, {V}, {q}, {h})"
RSx = lambda x, eb, os, pos, V: f"RES({x}, {args(CA)}, E, {eb}, {os}, {pos}, {V})"
RStr = lambda x, y, eb, os, pos, V, q, h: f"RES.tr({x}, {y}, {args(CA)}, E, {eb}, {os}, {pos}, {V}, {q}, {h})"
F32 = lambda v: isF(f"Nat.is_lt(U32.to_nat(wbc({v})), 32n)")
R128 = lambda V: isF(f"Nat.is_lt({bl(V)}, 128n)")
RL = lambda v, c: f"F.refill({A_}, {', '.join(Wp(v))}, {c})"
wcon = lambda a, b, c, d_: f"WS{{{a}, {b}, {c}, {d_}}}"
ip, lo, hi, bc = Wp("w")
# ---- leaving
FS = lambda st, r, G, pos, len_, p: f"Ln.fl_stop({st}, {BR(r)}, {TB(1)[0]}, {TB(1)[1]}, {T1}, {TB(2)[0]}, {TB(2)[1]}, {T2}, {GA(G)}, cap, {pos}, {len_}, last, {p})"
XX_ = lambda st, len_, p="p": OUTf(f"F.Fe{{{Fz('w', GA('G'), 'pos', st, len_)}, {p}}}")
XR_ = lambda st, len_, V, p="p": f"Sigma<&2, &2, Hb.RS, r => {sig([eq(XX_(st, len_, p), FS(st, 'r', 'G', 'pos', len_, p), FLT), isT('Hb.rinv(r)'), eq('Hb.rview(rs, E, r)', V, LB)])}>"
XC = [("w", "WS"), ("G", BT), ("pos", U), ("st", U), ("len", U), ("p", N), ("V", LB)]
R_ = f"U32.to_nat(Fv.rO({bc}))"
bp_ = f"(U32.shln({ip}, 2n) - Fv.kO({bc}) : U32)"
bf_ = f"U32.and({lo}, Rd.mask({R_}))"
OTT = f"Sigma<&2, &2, Nat, P => {sig([eq(f'U32.to_nat({bp_})', 'P', N), eq(f'U32.shrn({bf_}, {R_})', '0', U), lt(R_, '32n'), eq(ap(f'S.bitsn({R_}, {bf_})', 'Fv.byt(rs, E, P)'), 'V', LB)])}>"
RR = f"Hb.RS{{{bp_}, {bf_}, Fv.rO({bc}), P, {R_}}}"
w(f'''# Leaving
# -------
# fl_out: a plain reader of the same view
def EXIT.a({params(ALL + XC)}, h: {OTT}) -> {XR_("st", "len", "V")}:
  match h:
    case (+P, +r1):
      match r1:
        case (+q1, +r2):
          match r2:
            case (+q2, +r3):
              match r3:
                case (+q3, +q4):
                  ({RR}, ({{==}}, (Hb.ri.mk({RR}, q1, {{==}}, q2, Nt.lt.succ({R_}, 32n, q3)), q4)))

def EXIT({params(ALL + XC)}, +hR: {R128("V")}, h: {WF("w", "V")}) -> {XR_("st", "len", "V")}:
  EXIT.a({args(ALL + XC)}, Fv.OUT(d, h2, rs, hl, E, hEd, {ip}, {lo}, {hi}, {bc}, V, hR, h))

''')
for s_ in (1, 2, 3):
    z = f"F.Fz{{a, ip, lo, hi, bc, t1, t2, o, pos, {s_}, len}}"
    w(f'''def LPS{s_}(p: Nat, -a: {AU}, +ip: U32, +lo: U32, +hi: U32, +bc: U32, -t1: {AU}, -t2: {AU}, -o: {AU}, +pos: U32, +len: U32) -> {eq(f"Ln.fz_loop(p, {z})", f"F.Fe{{{z}, p}}", "F.Fe")}:
  match p:
    case 0n:
      {{==}}
    case 1n+(+q):
      {{==}}

''')
# ---- entering
ENv = lambda V: f"Sigma<&2, &2, WS, w => {sig([eq(CDA('1n+f', '1n+p', 'r', 'G', 'pos'), CDB('f', '1n+p', 'w', 'G', 'pos'), CDT), WF('w', V)])}>"
rp, rb, rc = "Hb.rpos(r)", "Hb.rbuf(r)", "Hb.rcnt(r)"
iq = f"U32.shrn({rp}, 2n)"; s8 = f"U32.shln(U32.and({rp}, 3), 3n)"
aI = f"Arr.AR.A.at(d, Pk.packr(d, rs), U32.to_nat({iq}))"
NI = wcon(f"({iq} + 1 : U32)", f"U32.or({rb}, U32.shln(U32.shrn({aI}, U32.to_nat({s8})), U32.to_nat({rc})))", f"U32.shrn(U32.shr(U32.shrn({aI}, U32.to_nat({s8}))), U32.to_nat((31 - {rc} : U32)))", f"(({rc} + 32) - {s8} : U32)")
TRY = lambda c: LPx("f", f"Ln.fl_try({c}, 1n+p, {A_}, {rp}, n, {rb}, {rc}, {HS}, {GA('G')}, cap, pos, last)")
FIN = lambda g: LPx("f", f"Ln.fl_in({g}, 1n+p, {rp}, n, {rb}, {rc}, {HS}, {GA('G')}, cap, pos, last)")
EC = [("f", N), ("p", N), ("r", "Hb.RS"), ("G", BT), ("pos", U), ("V", LB)]
w(f'''# Entering
# --------
def ENT.a({params(ALL + EC)}, +hc: {isT(f"U32.is_lt({rc}, 32)")}, h: {sig([lt(f"U32.to_nat({iq})", "Arr.AR.P2(d)"), WF(NI, "V")])}) -> {ENv("V")}:
  match h:
    case (+hq, +hw):
      ({NI}, ({chain(CDT, CDA("1n+f", "1n+p", "r", "G", "pos"), ("{==}", TRY(f"U32.is_lt({rc}, 32)")), (cong(BO, CDT, "z => " + TRY("z"), f"U32.is_lt({rc}, 32)", "True{}", "hc"), TRY("True{}")), ("{==}", FIN(f"Array.get(U32, {A_}, {iq})")),
        (cong("Array<U32> & U32", CDT, "z => " + FIN("z"), f"Array.get(U32, {A_}, {iq})", f"({A_}, {aI})", f"Fo.GET(d, hd, Pk.packr(d, rs), Pk.packr.perf(d, rs), {iq}, U32.to_nat({iq}), {{==}}, hq)"), FIN(f"({A_}, {aI})")), ("{==}", CDB("f", "1n+p", NI, "G", "pos")))}, hw))

# fl_in: the loop's reader of the same view
def ENT({params(ALL + EC)}, +hi: {isT("Hb.rinv(r)")}, +hv: {eq("Hb.rview(rs, E, r)", "V", LB)}, +hR: {R128("V")}, +hc: {isT(f"U32.is_lt({rc}, 32)")}) -> {ENv("V")}:
  +hC = Hb.ri.C(r, hi)
  ENT.a({args(ALL + EC)}, hc, Fv.IN(d, h2, rs, hl, E, hEd, {rp}, {rb}, {rc}, Hb.rP(r), Hb.rC(r), V, Hb.ri.P(r, hi), hC, Hb.ri.z(r, hi), {tr(BO, "Nat.is_lt(Hb.rC(r), 32n)", f"Nat.is_lt(U32.to_nat({rc}), 32n)", "True{}", cong(N, BO, "z => Nat.is_lt(z, 32n)", "Hb.rC(r)", f"U32.to_nat({rc})", sym(N, f"U32.to_nat({rc})", "Hb.rC(r)", "hC")), f"Nt.u.lt({rc}, 32, hc)")}, hv, hR))

''')
def prj(xs, i, h):
    cj = lambda ys: ys[0] if len(ys) == 1 else f"Bool.and({ys[0]}, {cj(ys[1:])})"
    if len(xs) == 1: return h
    if i == 0: return f"Arr.BP.and.l({xs[0]}, {cj(xs[1:])}, {h})"
    return prj(xs[1:], i - 1, f"Arr.BP.and.r({xs[0]}, {cj(xs[1:])}, {h})")
tkw = lambda v, t: wcon(Wp(v)[0], f"F.fun({Wp(v)[1]}, {Wp(v)[2]}, {t})", f"U32.shrn({Wp(v)[2]}, U32.to_nat({t}))", f"({Wp(v)[3]} - {t} : U32)")
SCa = lambda i, s, hs: f"dl{i}, Lt{i}, l{i}, nU{i}, Q, hQ, ht{i}, {s}, {hs}"
nth = "S.nth(l, s)"; hb_ = "S.hbits(l, s)"
w(f'''# no symbols left, or the end of block taken
def FL0(f: Nat, -c: D.Cd) -> {eq("Ln.fl_loop(f, F.Fl{c, 0n})", "c", CDT)}:
  match f:
    case 0n:
      {{==}}
    case 1n+(+g):
      {{==}}

def FLD(f: Nat, p: Nat, -i: D.Inf, -h: D.Hs) -> {eq("Ln.fl_loop(f, F.Fl{D.Cd{i, h, True{}}, p})", "D.Cd{i, h, True{}}", CDT)}:
  match f p:
    case 0n q:
      {{==}}
    case 1n+(+g) 0n:
      {{==}}
    case 1n+(+g) 1n+(+q):
      FL0(g, D.Cd{{i, h, True{{}}}})

# the array a copy leaves
def cfa(c: F.Cf) -> {AU}:
  match c:
    case F.Cf{{a}}:
      a

''')
RDA = "d, hd, h2, rs, hl, n, hn, E, hEd"
FREF = lambda x, G, pos: f"Ln.fz_ref({x}, {T1}, {T2}, {GA(G)}, {pos})"
RTY = lambda r, V: [("r", "Hb.RS"), ("G", BT), ("hG", isT(OK("G", "os"))), ("hi", isT("Hb.rinv(r)")), ("hv", eq("Hb.rview(rs, E, r)", V, LB))]
CSTP = f"Ln.code_step({INF('r', 'G', 'pos')}, {HS})"
CSX = lambda r, p: LPx("f", f"F.Fl{{{CSTP}, {p}}}")
def RFRv(v0, V): return f"Sigma<&2, &2, WS, v => {sig([eq(RL(v0, f'U32.is_lt(wbc({v0}), 32)'), RfO('v'), 'F.Rf'), F32('v'), WF('v', V)])}>"
class Kind:
    # nm; KX extra context; a the token's bits; tok: None for the end of block, else (os2, pos2)
    def __init__(k, nm, KX, a, tok):
        k.nm, k.KX, k.a, k.tok = nm, KX, a, tok
        k.V = ap(a, "V2")
        k.os2, k.pos2 = tok or ("os", "pos")
        k.C = [("f", N), ("p", N), ("os", LU), ("pos", U)] + KX + [("V2", LB), ("hP", eq("U32.to_nat(pos)", ln("os"), N)), ("hb2", lt(f"15n+{ln(k.os2)}", BD)), ("hR2", R128("V2"))]
        k.hf = [("hf", lt("p", "f"))] if tok else []
    def G(k, x): return STx(x, "p", k.os2, k.pos2, "V2") if k.tok else RSx(x, "True{}", k.os2, k.pos2, "V2")
    def tr(k, x, y, q, h): return STtr(x, y, "p", k.os2, k.pos2, "V2", q, h) if k.tok else RStr(x, y, "True{}", k.os2, k.pos2, "V2", q, h)
    def ca(k, **kw): return args(ALL + k.C, **kw)
    def emit(k):
        nm = k.nm; ctx = ALL + k.C + k.hf; a_ = args(ctx)
        xc = [("w", "WS"), ("G", BT), ("hG", isT(OK("G", "os")))]
        XF = XX_("2", "0")
        w(f'''def {nm}.X({params(ctx + xc)}, h: {XR_("2", "0", k.V)}) -> {k.G(LPx("f", XF))}:
  match h:
    case (+r, +r1):
      match r1:
        case (+q1, +r2):
          match r2:
            case (+hi, +hv):
              {k.tr(LPx("f", XF), CSX("r", "p"), cong(FLT, CDT, "z => " + LPx("f", "z"), XF, FS("2", "r", "G", "pos", "0", "p"), "q1"), f"{nm}.D({a_}, r, G, hG, hi, hv)")}

''')
        k.body()
        lhs = lambda x: LP("f", "p", FREF(x, "G", "pos"))
        w(f'''def {nm}.R({params(ctx + xc)}, h: {RFRv("w", k.V)}) -> {k.G(lhs(RL("w", "U32.is_lt(wbc(w), 32)")))}:
  match h:
    case (+v, +r1):
      match r1:
        case (+q1, +r2):
          match r2:
            case (+h32, +hw_):
              {k.tr(lhs(RL("w", "U32.is_lt(wbc(w), 32)")), lhs(RfO("v")), cong("F.Rf", CDT, "z => " + lhs("z"), RL("w", "U32.is_lt(wbc(w), 32)"), RfO("v"), "q1"), f"{nm}.B({a_}, v, G, hG, h32, hw_)")}

# from inside the loop
def {nm}.W({params(ctx + xc)}, h: {WF("w", k.V)}) -> {k.G(CDB("f", "1n+p", "w", "G", "pos"))}:
  {nm}.R({a_}, w, G, hG, RFX({args(RC)}, w, {k.V}, {k.hR1}, h))

def {nm}.E({params(ctx + [("r", "Hb.RS"), ("G", BT), ("hG", isT(OK("G", "os")))])}, h: {ENv(k.V)}) -> {k.G(CDA("1n+f", "1n+p", "r", "G", "pos"))}:
  match h:
    case (+w, +r1):
      match r1:
        case (+q1, +hw_):
          {k.tr(CDA("1n+f", "1n+p", "r", "G", "pos"), CDB("f", "1n+p", "w", "G", "pos"), "q1", f"{nm}.W({a_}, w, G, hG, hw_)")}

def {nm}.Ac(c: Bool, {params(ctx + RTY("r", k.V))}, +hc: {eq(f"U32.is_lt({rc}, 32)", "c", BO)}) -> {k.G(CDA("1n+f", "1n+p", "r", "G", "pos"))}:
  match c:
    case True{{}}:
      {nm}.E({a_}, r, G, hG, ENT({args(ALL)}, f, p, r, G, pos, {k.V}, hi, hv, {k.hR1}, hc))
    case False{{}}:
      {k.tr(CDA("1n+f", "1n+p", "r", "G", "pos"), CSX("r", "p"), chain(CDT, CDA("1n+f", "1n+p", "r", "G", "pos"), ("{==}", TRY(f"U32.is_lt({rc}, 32)")), (cong(BO, CDT, "z => " + TRY("z"), f"U32.is_lt({rc}, 32)", "False{}", "hc"), TRY("False{}")), ("{==}", CSX("r", "p"))), f"{nm}.D({a_}, r, G, hG, hi, hv)")}

''')
        c2 = [c for c in k.C if c[0] != "f"]
        w(f'''# from a plain reader
def {nm}.A(+f: Nat, {params(ALL + c2)}, +hf: {lt("1n+p", "f")}, {params(RTY("r", k.V))}) -> {k.G(CDA("f", "1n+p", "r", "G", "pos"))}:
  match f:
    case 0n:
      Nt.clash.lt0({k.G(CDA("0n", "1n+p", "r", "G", "pos"))}, 1n+p, hf)
    case 1n+(+g):
      {nm}.Ac(U32.is_lt({rc}, 32), {k.ca(f="g")}{", hf" if k.tok else ""}, r, G, hG, hi, hv, {{==}})

# from any state
def {nm}.S(-x: D.Cd, {params(ALL + c2)}, h: {STx("x", "1n+p", "os", "pos", k.V)}) -> {k.G("x")}:
  match h:
    case (+s, +r1):
      match s:
        case LA{{+r, +G}}:
          match r1:
            case (+f, +r2):
              match r2:
                case (+q1, +r3):
                  match r3:
                    case (+hf, +r4):
                      match r4:
                        case (+hG, +r5):
                          match r5:
                            case (+hi, +hv):
                              {k.tr("x", CDA("f", "1n+p", "r", "G", "pos"), "q1", f"{nm}.A(f, {args(ALL + c2)}, hf, r, G, hG, hi, hv)")}
        case LB{{+w, +G}}:
          match r1:
            case (+f, +r2):
              match r2:
                case (+q1, +r3):
                  match r3:
                    case (+hf, +r4):
                      match r4:
                        case (+hG, +hw_):
                          {k.tr("x", CDB("f", "1n+p", "w", "G", "pos"), "q1", f"{nm}.W({a_}, w, G, hG, hw_)")}

''')
def geapp(a, b, h): return tr(BO, f"Nat.is_lt({bl(ap(a, b))}, 128n)", f"Nat.is_lt(Nat.add({bl(a)}, {bl(b)}), 128n)", "False{}", cong(N, BO, "z => Nat.is_lt(z, 128n)", bl(ap(a, b)), f"Nat.add({bl(a)}, {bl(b)})", f"RB.app.len({a}, {b})"), f"Hb.ge.add({bl(a)}, {bl(b)}, 128n, {h})")
LOOK = lambda e, v, G: LP("f", "p", f"Ln.fz_look({e}, {A_}, {', '.join(Wp(v))}, {T2}, {GA(G)}, pos)")
PA = "Array<U32> & U32"
LUt = lambda i, s: f"Arr.AR.A.at(dl{i}, Lt{i}, {s})"
EVt = lambda c, i, s, dist: f"Fs.EV({c}, dl{i}, Lt{i}, l{i}, {dist}, {s})"
HTt = lambda i, s, dist: f"Fs.HT(l{i}, nU{i}, {dist}, {s})"
xcv = [("v", "WS"), ("G", BT), ("hG", isT(OK("G", "os"))), ("h32", F32("v"))]
def lookup(k, s, hs, V2, c, R):  # LOOK chain to the entry (c True) or the miss
    st = [("{==}", LOOK(f"Array.get(U32, {T1}, wlo(v))", "v", "G")),
          (cong(PA, CDT, "z => " + LOOK("z", "v", "G"), f"Array.get(U32, {T1}, wlo(v))", f"({T1}, {EVt(HTt(1, s, 'False{}'), 1, s, 'False{}')})", f"Fs.TE({SCa(1, s, hs)}, False{{}}, wlo(v), hbuf)"), LOOK(f"({T1}, {EVt(HTt(1, s, 'False{}'), 1, s, 'False{}')})", "v", "G")),
          (cong(BO, CDT, "z => " + LOOK(f"({T1}, {EVt('z', 1, s, 'False{}')})", "v", "G"), HTt(1, s, "False{}"), c, "hc"), LOOK(f"({T1}, {EVt(c, 1, s, 'False{}')})", "v", "G"))]
    if c == "True{}":
        st.append((cong(U, CDT, "z => " + LOOK(f"({T1}, Fs.EN(z, {LUt(1, s)}))", "v", "G"), f"D.rich(False{{}}, Hb.SV(l1, {s}))", R, "er"), LOOK(f"({T1}, Fs.EN({R}, {LUt(1, s)}))", "v", "G")))
    else:
        fz = Fz("v", GA("G"), "pos", "2", "0")
        st += [("{==}", LP("f", "p", fz)), (cong("F.Fe", CDT, "z => " + LPx("f", OUTf("z")), f"Ln.fz_loop(p, {fz})", f"F.Fe{{{fz}, p}}", f"LPS2(p, {A_}, {', '.join(Wp('v'))}, {T1}, {T2}, {GA('G')}, pos, 0)"), LPx("f", OUTf(f"F.Fe{{{fz}, p}}")))]
    return st
def Bc(k, s, hs, R, er, hit):  # the body of nm.Bc: match c
    nm = k.nm; ctx = ALL + k.C + k.hf; a_ = args(ctx)
    x0 = LP("f", "p", FREF(RfO("v"), "G", "pos"))
    miss = lookup(k, s, hs, "V2", "False{}", R)
    w(f'''def {nm}.Bc(c: Bool, {params(ctx + xcv)}, +h: {WF("v", k.V)}, +hbuf: {eq(f"S.bitsn(S.nth(l1, {s}), wlo(v))", f"S.hbits(l1, {s})", LB)}, +hc: {eq(HTt(1, s, "False{}"), "c", BO)}) -> {k.G(x0)}:
  match c:
    case True{{}}:
{hit}
    case False{{}}:
      {k.tr(x0, miss[-1][1], chain(CDT, x0, *miss), f"{nm}.X({a_}, v, G, hG, EXIT({args(ALL)}, v, G, pos, 2, 0, p, {k.V}, {k.hR1}, h))")}

def {nm}.B({params(ctx + xcv)}, +h: {WF("v", k.V)}) -> {k.G(x0)}:
  {k.Bb()}

''')
# a step of deflate.bend's kind up to the symbol: code_step == sym_run of R
SRUN = lambda l, b, br, v: f"Ln.sym_run({l}, {b}, {br}, Hb.RHF(Lt1, l1, nU1, False{{}}), Hb.RHF(Lt2, l2, nU2, True{{}}), {GA('G')}, cap, pos, {v}, last)"
SRU = lambda br, v: SRUN(f"U32.is_lt({v}, 256)", f"U32.is_eq({v}, 256)", br, v)
HF1 = "Hb.RHF(Lt1, l1, nU1, False{})"; HF2 = "Hb.RHF(Lt2, l2, nU2, True{})"
def symst(s, hs, rest, hrest, R):
    sya = f"dl1, Lt1, l1, nU1, Q, hQ, ht1, {RDA}, r, hi, {s}, {hs}, {rest}, {hrest}, hv"
    r1 = f"Hb.rk(rs, 15n, S.nth(l1, {s}), r)"
    SS = lambda h: f"Ln.sym_step({h}, {HF2}, {GA('G')}, cap, pos, last)"
    HD = f"D.Hd{{{BR(r1)}, {HF1}, D.rich(False{{}}, Hb.SV(l1, {s}))}}"
    st = [("{==}", SS(f"D.huf_rdec({BR('r')}, {HF1}, False{{}})")),
          (cong("D.Hd", CDT, "z => " + SS("z"), f"D.huf_rdec({BR('r')}, {HF1}, False{{}})", HD, f"Hb.RSY.eq({sya}, False{{}})"), SS(HD)),
          ("{==}", SRU(BR(r1), f"D.rich(False{{}}, Hb.SV(l1, {s}))")),
          (cong(U, CDT, "z => " + SRU(BR(r1), "z"), f"D.rich(False{{}}, Hb.SV(l1, {s}))", R, "er"), SRU(BR(r1), R))]
    return sya, r1, st
toFl = lambda c: LPx("f", f"F.Fl{{{c}, p}}")
def lift(a, b, q): return cong(CDT, CDT, "z => " + toFl("z"), a, b, q)
# ================ literal
sb_ = "U32.to_nat(b)"
TKL = [f"U32.is_eq(U32.shrn(b, 8n), 0)", f"Nat.is_lt({sb_}, 256n)", f"Hb.live(l1, {sb_})"]
wl = [prj(TKL, i, "hw") for i in range(3)]
L = Kind("LT", [("b", U), ("hw", isT("Hb.tkL(l1, b)"))], f"S.hbits(l1, {sb_})", ("Con{b, os}", "(pos + 1 : U32)"))
L.hR1 = geapp(L.a, "V2", "hR2")
RTb = "RS" 
RSt = lambda x, os: f"Lc.RS(Tw, e, {x}, {os})"
PUTX = f"F.Cf{{Ln.put({GA('G')}, pos, b)}}"
hbp = f"Tb.lt.pred({ln('os')}, {BD}, Nt.lt.k(15n, 1n+{ln('os')}, {BD}, hb2))"
PUTC = f"Lc.PUT(Tw, e, he, h2e, G, os, pos, b, b, hP, {okl('G','os','hG')}, {okr('G','os','hG')}, LITV(Tw, hTw, b, {wl[1]}), {hbp})"
esv = lambda s, v, hs: f"Nt.uinj(Hb.SV(l1, {s}), {v}, Fs.SVN({SCa(1, s, hs)}))"
erL = tr(U, f"D.rich(False{{}}, Hb.SV(l1, {sb_}))", "D.rich(False{}, b)", "b", cong(U, U, "z => D.rich(False{}, z)", f"Hb.SV(l1, {sb_})", "b", esv(sb_, "b", wl[2])), f"Hr.rich.lit(b, Arr.BP.lt.trans({sb_}, 256n, 257n, {wl[1]}, {{==}}))")
eltb = tr(BO, 'U32.is_lt(b, 256)', f'Nat.is_lt({sb_}, 256n)', 'True{}', 'Arr.AR.u32.lt(b, 256)', wl[1])
syaL, r1L, stL = symst(sb_, wl[2], "V2", "hR2", "b")
CDl = lambda a: f"D.Cd{{D.Inf{{{BR(r1L)}, {a}, cap, (pos + 1 : U32), last}}, {HS}, False{{}}}}"
stL += [(cong(BO, CDT, "z => " + SRUN("z", "U32.is_eq(b, 256)", BR(r1L), "b"), "U32.is_lt(b, 256)", "True{}", eltb), SRUN("True{}", "U32.is_eq(b, 256)", BR(r1L), "b")),
        ("{==}", CDl(f"cfa({PUTX})")),
        (cong("F.Cf", CDT, "z => " + CDl("cfa(z)"), PUTX, f"F.Cf{{{GA('G2')}}}", "q1"), CDl(GA("G2")))]
dctx = ALL + L.C + L.hf + RTY("r", L.V)
w(f'''# A literal
# ---------
def {L.nm}.Dp({params(dctx)}, h: {RSt(PUTX, L.os2)}) -> {L.G(CSX("r", "p"))}:
  match h:
    case (+G2, +r1):
      match r1:
        case (+q1, +hG2):
          +er = {erL}
          (LA{{{r1L}, G2}}, (f, ({lift(CSTP, CDl(GA("G2")), chain(CDT, CSTP, *stL))}, (hf, (hG2, (Hb.SY.i({syaL}), Hb.SY.v({syaL})))))))

def {L.nm}.D({params(dctx)}) -> {L.G(CSX("r", "p"))}:
  {L.nm}.Dp({args(dctx)}, {PUTC})

''')
def litbody():
    s = sb_; lu = LUt(1, s); hs = wl[2]
    V = Wp("v")
    put = f"cfa({PUTX})"
    nzf = lambda o_: f"F.Fz{{{A_}, {V[0]}, F.fun({V[1]}, {V[2]}, {lu}), U32.shrn({V[2]}, U32.to_nat({lu})), ({V[3]} - {lu} : U32), {T1}, {T2}, {o_}, (pos + 1 : U32), 0, 0}}"
    nz = lambda o_: LP("f", "p", nzf(o_))
    x0 = LP("f", "p", FREF(RfO("v"), "G", "pos"))
    st = lookup(L, s, hs, "V2", "True{}", "b")
    st += [(cong(FZT, CDT, "z => " + LP("f", "p", "z"), f"Ln.fz_look(({T1}, Fs.EN(b, {lu})), {A_}, {', '.join(V)}, {T2}, {GA('G')}, pos)", nzf(f"Ln.put({GA('G')}, pos, b)"), f"Ls.LIT({A_}, {', '.join(V)}, {T1}, {T2}, {GA('G')}, pos, b, {lu}, hR_, hl4, Tb.ueq(U32.shrn(b, 8n), 0, {wl[0]}))"), nz(put)),
           (cong("F.Cf", CDT, "z => " + nz("cfa(z)"), PUTX, f"F.Cf{{{GA('G2')}}}", "q1"), nz(GA("G2")))]
    tk = f"TKW(rs, E, v, {lu}, S.nth(l1, {s}), {L.a}, V2, Fs.LUV({SCa(1, s, hs)}), N32({SCa(1, s, hs)}), Fs.BHL(l1, {s}), h32, hR2, h)"
    cx = ALL + L.C + L.hf + xcv + [("h", WF("v", L.V)), ("hbuf", eq(f"S.bitsn(S.nth(l1, {s}), wlo(v))", f"S.hbits(l1, {s})", LB)), ("hc", eq(HTt(1, s, "False{}"), "True{}", BO))]
    w(f'''def LT.H({params(cx)}, hh: {RSt(PUTX, L.os2)}) -> {L.G(x0)}:
  match hh:
    case (+G2, +r1):
      match r1:
        case (+q1, +hG2):
          +er = {erL}
          +hl4 = Fs.LU4({SCa(1, s, hs)})
          +hR_ = B26({sb_}, 26n, {{==}}, {wl[1]})
          (LB{{{tkw("v", lu)}, G2}}, (f, ({chain(CDT, x0, *st)}, (Nt.lt.succ(p, f, hf), (hG2, {tk})))))

''')
    L.Bb = lambda: f"{L.nm}.Bc({HTt(1, s, 'False{}')}, {args(ALL + L.C + L.hf + xcv)}, h, CBUF({SCa(1, s, hs)}, rs, E, v, V2, h32, h), {{==}})"
    Bc(L, s, hs, "b", erL, f"      LT.H({args(cx)}, {PUTC})")
L.body = litbody
L.emit()
# ================ end of block
Z = Kind("EF", [("hlv", isT("Hb.live(l1, 256n)"))], "S.hbits(l1, 256n)", None)
Z.hR1 = geapp(Z.a, "V2", "hR2")
erZ = tr(U, f"D.rich(False{{}}, Hb.SV(l1, 256n))", "D.rich(False{}, 256)", "256", cong(U, U, "z => D.rich(False{}, z)", f"Hb.SV(l1, 256n)", "256", esv("256n", "256", "hlv")), "{==}")
syaZ, r1Z, stZ = symst("256n", "hlv", "V2", "hR2", "256")
stZ += [("{==}", CDc(r1Z, "G", "pos", "True{}"))]
dctx = ALL + Z.C + RTY("r", Z.V)
w(f'''# The end of block
# ----------------
def {Z.nm}.D({params(dctx)}) -> {Z.G(CSX("r", "p"))}:
  +er = {erZ}
  ({r1Z}, (G, ({chain(CDT, CSX("r", "p"), (lift(CSTP, CDc(r1Z, "G", "pos", "True{}"), chain(CDT, CSTP, *stZ)), toFl(CDc(r1Z, "G", "pos", "True{}"))), (f"FLD(f, p, {INF(r1Z, 'G', 'pos')}, {HS})", CDc(r1Z, "G", "pos", "True{}")))}, (hG, (Hb.SY.i({syaZ}), Hb.SY.v({syaZ}))))))

''')
def eobbody():
    s = "256n"; lu = LUt(1, s); hs = "hlv"; V = Wp("v"); ctx = ALL + Z.C
    x0 = LP("f", "p", FREF(RfO("v"), "G", "pos"))
    nz = lambda z: LP("f", "p", z)
    t2 = tkw("v", lu)
    fz = Fz(t2, GA("G"), "pos", "1", "0")
    st = lookup(Z, s, hs, "V2", "True{}", "256")
    st += [(cong(FZT, CDT, "z => " + nz("z"), f"Ln.fz_look(({T1}, Fs.EN(256, {lu})), {A_}, {', '.join(V)}, {T2}, {GA('G')}, pos)", fz, f"Ls.EOBT({A_}, {', '.join(V)}, {T1}, {T2}, {GA('G')}, pos, 256, {lu}, hR_, hl4, {{==}}, {{==}})"), nz(fz)),
           (cong("F.Fe", CDT, "z => " + LPx("f", OUTf("z")), f"Ln.fz_loop(p, {fz})", f"F.Fe{{{fz}, p}}", f"LPS1(p, {A_}, {', '.join(Wp(t2))}, {T1}, {T2}, {GA('G')}, pos, 0)"), LPx("f", OUTf(f"F.Fe{{{fz}, p}}")))]
    XF = XX_("1", "0")
    w(f'''def EF.Y({params(ctx + [("w", "WS"), ("G", BT), ("hG", isT(OK("G", "os")))])}, h: {XR_("1", "0", "V2")}) -> {Z.G(LPx("f", XF))}:
  match h:
    case (+r, +r1):
      match r1:
        case (+q1, +r2):
          (r, (G, ({chain(CDT, LPx("f", XF), (cong(FLT, CDT, "z => " + LPx("f", "z"), XF, FS("1", "r", "G", "pos", "0", "p"), "q1"), LPx("f", FS("1", "r", "G", "pos", "0", "p"))), (f"FL0(f, {CDc('r', 'G', 'pos', 'True{}')})", CDc("r", "G", "pos", "True{}")))}, (hG, r2))))

''')
    tk = f"TKW(rs, E, v, {lu}, S.nth(l1, {s}), {Z.a}, V2, Fs.LUV({SCa(1, s, hs)}), N32({SCa(1, s, hs)}), Fs.BHL(l1, {s}), h32, hR2, h)"
    hit = f'''      +er = {erZ}
      +hl4 = Fs.LU4({SCa(1, s, hs)})
      +hR_ = Nt.lt.rw(U32.to_nat(256), S.p2(8n), S.p2(26n), {{==}}, P2LT(8n, 26n, {{==}}))
      {Z.tr(x0, st[-1][1], chain(CDT, x0, *st), f"EF.Y({args(ctx)}, {t2}, G, hG, EXIT({args(ALL)}, {t2}, G, pos, 1, 0, p, V2, hR2, {tk}))")}'''
    Z.Bb = lambda: f"{Z.nm}.Bc({HTt(1, s, 'False{}')}, {args(ALL + Z.C + xcv)}, h, CBUF({SCa(1, s, hs)}, rs, E, v, V2, h32, h), {{==}})"
    Bc(Z, s, hs, "256", erZ, hit)
Z.body = eobbody
Z.emit()
exec(open("gen_lloop2.py").read())
t = "".join(o)
t = re.sub(r"(?<![\w.])(" + "|".join(FLN) + r")(?=[({,>\s]|$)", r"Fl.\1", t)
open(sys.argv[1], "w").write(t)
