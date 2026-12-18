# Generates floop.bend: python3 gen_floop.py > floop.bend (run from this
# directory); python3 gen_floop.py c > floopc.bend: the same loop with the
# fast reads on fviewc's cyclic list (CYC; see the end of this file)
from gen_lib import *
CYC = globals().get("CYC", None)
if CYC is None:
    CYC = __import__("sys").argv[1:2] == ["c"]
N = "Nat"; U = "U32"; BO = "Bool"; LN = "List<&2, Nat>"; BT = "Arr.D.BT"; AU = "Array<U32>"; CDT = "D.Cd"; FLT = "F.Fl"; FZT = "F.Fz"
o = []
w = o.append
w('''# The fast loop decodes the tokens: F.codes on a reader that views the
# tokens' bits (and the end of block's) gives what D.codes gives, for some
# reader that views the rest. A state STT is fl_loop at a token's start,
# either with a plain reader (LA) or inside fz_loop (LB: the two-word
# buffer, the window with garbage G past its end); a step takes one token.
import Base
import ./spec.bend as S
import ./stream.bend as St
import ./rbits.bend as RB
import ./hbits.bend as B
import ./hcnt.bend as K
import ./htab.bend as T
import ./hrich.bend as Hr
import ./tables.bend as Tb
import ./reader.bend as Rd
import ./outbuf.bend as Ob
import ./outcopy.bend as Oc
import ./hblock.bend as Hb
import ./wcodes.bend as Wc
import ./fview.bend as Fv
import ./fout.bend as Fo
import ./fsym.bend as Fs
import ./wfl.bend as Mf
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../fast.bend as F
import ../deflate.bend as D

# States
# ------

# the loop's reader: next word, buffer, bits in it
type WS is Data:
  WS{ip: U32, lo: U32, hi: U32, bc: U32}

''')
for i, f in enumerate(["ip", "lo", "hi", "bc"]):
    w(f"def w{f}(+w: WS) -> U32:\n  match w:\n    case WS{{+ip, +lo, +hi, +bc}}:\n      {f}\n\n")
def sig(ts): return ts[0] if len(ts) == 1 else f"Sigma<&2, &2, {ts[0]}, _ => {sig(ts[1:])}>"
def tup(ts): return ts[0] if len(ts) == 1 else f"({ts[0]}, {tup(ts[1:])})"
def isT(b): return eq(b, "True{}", BO)
def isF(b): return eq(b, "False{}", BO)
ap = lambda a, b: f"S.app({a}, {b})"
ln = lambda x: f"Pk.lenn({x})"
bl = lambda x: f"S.blen({x})"
BD = "Lk.Bd(e)"
RC = [("d", N), ("hd", lt("d", "32n")), ("h2", lt("2n+d", "32n")), ("rs", LU), ("hl", lt(ln("rs"), "Lk.Bd(d)")), ("n", U), ("hn", eq("U32.to_nat(n)", ln("rs"), N)), ("E", N), ("hEd", lt("E", "Lk.Bd(d)"))]
# CYC: E below Bd(dE) for any dE (the cyclic list is not bounded by the
# array), and a byte B0 up to which the cyclic list and the input agree
LCY = "Fc.cy(d, rs, E)"
if CYC:
    RC = RC[:7] + [("dE", N), ("hdE", lt("2n+dE", "32n")), ("E", N), ("hEd", lt("E", "Lk.Bd(dE)")), ("B0", N), ("hBd", lt("B0", "1n+Lk.Bd(d)")), ("hBE", lt("B0", "1n+E"))]
NRV = lambda V: f"Fn.NR({LCY}, E, B0, {V})"
HEU = "Arr.BP.lt.trans(E, Lk.Bd(dE), Arr.C4.Nat.up(32n, 1n), hEd, Lk.Bd.lt(dE, hdE))"
TT = [("dl1", N), ("Lt1", BT), ("l1", LN), ("nU1", U), ("dl2", N), ("Lt2", BT), ("l2", LN), ("nU2", U), ("Q", N), ("hQ", eq("S.p2(15n)", "Q", N)), ("ht1", isT("Hb.tbv(dl1, Lt1, l1, nU1, Q)")), ("ht2", isT("Hb.tbv(dl2, Lt2, l2, nU2, Q)"))]
OC = [("e", N), ("he", lt("e", "32n")), ("h2e", lt("2n+e", "32n")), ("cap", U), ("last", BO)]
ALL = TT + RC + OC
A_ = "Arr.AR.toArr(Pk.packr(d, rs))"
T1 = "Fs.FA(Lt1, l1, nU1, False{})"; T2 = "Fs.FA(Lt2, l2, nU2, True{})"
TB = lambda i: (f"Arr.AR.toArr(K.Cz(l{i}))", f"Arr.AR.toArr(T.SY(l{i}))")
HS = "D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}"
GA = lambda G, os: f"Arr.AR.toArr(Fo.pks(e, {G}, Pk.packr(e, {os}), {ln(os)}))"
TA = lambda os: f"Arr.AR.toArr(Pk.packr(e, {os}))"
BR = lambda r: f"Hb.BR(d, rs, n, {r})"
INF = lambda r, os, pos: f"D.Inf{{{BR(r)}, {TA(os)}, cap, {pos}, last}}"
CDc = lambda r, os, pos, eb: f"D.Cd{{{INF(r, os, pos)}, {HS}, {eb}}}"
Wp = lambda v: (f"wip({v})", f"wlo({v})", f"whi({v})", f"wbc({v})")
Fz = lambda v, out, pos, st, len_: f"F.Fz{{{A_}, {', '.join(Wp(v))}, {T1}, {T2}, {out}, {pos}, {st}, {len_}}}"
RfO = lambda v: f"F.Rf{{{A_}, {', '.join(Wp(v))}}}"
OUTf = lambda fe: f"F.fl_out({fe}, {TB(1)[0]}, {TB(1)[1]}, {TB(2)[0]}, {TB(2)[1]}, n, cap, last)"
LPx = lambda f, x: f"F.fl_loop({f}, {x})"
LP = lambda f, p, z: LPx(f, OUTf(f"F.fz_loop({p}, {z})"))
CDA = lambda f, p, r, os, pos: LPx(f, f"F.Fl{{{CDc(r, os, pos, 'False{}')}, {p}}}")
CDB = lambda f, p, v, G, os, pos: LP(f, p, Fz(v, GA(G, os), pos, "0", "0"))
CA = [("d", N), ("rs", LU), ("n", U), ("e", N), ("Lt1", BT), ("l1", LN), ("nU1", U), ("Lt2", BT), ("l2", LN), ("nU2", U), ("cap", U), ("last", BO)]
CQ = [("f", N), ("p", N), ("os", LU), ("pos", U)]
WF = lambda v, V: f"Fv.WF(rs, E, {', '.join(Wp(v))}, {V})"
w(f'''type LS is Data:
  LA{{r: Hb.RS}}
  LB{{w: WS, G: {LU}}}

# fl_loop with p symbols left, its output os
def CD({params(CA + CQ)}, +s: LS) -> D.Cd:
  match s:
    case LA{{+r}}:
      {CDA("f", "p", "r", "os", "pos")}
    case LB{{+w, +G}}:
      {CDB("f", "p", "w", "G", "os", "pos")}

# its reader views V
def INV(+rs: {LU}, +E: Nat, +V: {LB}, +s: LS) -> Data:
  match s:
    case LA{{+r}}:
      {sig([isT("Hb.rinv(r)"), eq("Hb.rview(rs, E, r)", "V", LB)])}
    case LB{{+w, +G}}:
      {sig([lt(ln("G"), "16n"), WF("w", "V")])}

# the fuel it needs
def FU(+s: LS, +f: Nat) -> Nat:
  match s:
    case LA{{+r}}:
      f
    case LB{{+w, +G}}:
      1n+f

''')
CDs = lambda f, p, os, pos, s: f"CD({args(CA)}, {f}, {p}, {os}, {pos}, {s})"
STC = CA + [("E", N), ("p", N), ("os", LU), ("pos", U), ("V", LB)]
# CYC: the fuel FU(s, f) is at most 1 + cap (F.codes starts with fuel 1 + k
# and cap k, each turn spends one): the far induction (ffw) needs the bound
HFC = [lt("FU(s, f)", "2n+U32.to_nat(cap)")] if CYC else []
# a state's tuple: its bound proof h before the rest x (CYC)
HFW = lambda h, x: f"({h}, {x})" if CYC else x
w(f'''def STT(-x: D.Cd, {params(STC)}) -> Data:
  Sigma<&2, &2, LS, s => Sigma<&2, &2, Nat, f => {sig([eq("x", CDs("f", "p", "os", "pos", "s"), CDT), lt("p", "FU(s, f)")] + HFC + ["INV(rs, E, V, s)"])}>>

def ST.tr(-x: D.Cd, -y: D.Cd, {params(STC)}, +q: {eq("x", "y", CDT)}, h: STT(y, {args(STC)})) -> STT(x, {args(STC)}):
  match h:
    case (+s, +r1):
      match r1:
        case (+f, +r2):
          match r2:
            case (+a, +b):
              (s, (f, ({tr(CDT, "x", "y", CDs("f", "p", "os", "pos", "s"), "q", "a")}, b)))

# the end: what D.codes gives, with some reader that views V
def RES(-x: D.Cd, {params(CA)}, +E: Nat, +eb: Bool, +os: {LU}, +pos: U32, +V: {LB}) -> Data:
  Sigma<&2, &2, Hb.RS, r => {sig([eq("x", CDc("r", "os", "pos", "eb"), CDT), isT("Hb.rinv(r)"), eq("Hb.rview(rs, E, r)", "V", LB)])}>

''')
RSC = CA + [("E", N), ("eb", BO), ("os", LU), ("pos", U), ("V", LB)]
w(f'''def RES.tr(-x: D.Cd, -y: D.Cd, {params(RSC)}, +q: {eq("x", "y", CDT)}, h: RES(y, {args(RSC)})) -> RES(x, {args(RSC)}):
  match h:
    case (+r, +r1):
      match r1:
        case (+a, +b):
          (r, ({tr(CDT, "x", "y", CDc("r", "os", "pos", "eb"), "q", "a")}, b))

''')
STx = lambda x, p, os, pos, V: f"STT({x}, {args(CA)}, E, {p}, {os}, {pos}, {V})"
STtr = lambda x, y, p, os, pos, V, q, h: f"ST.tr({x}, {y}, {args(CA)}, E, {p}, {os}, {pos}, {V}, {q}, {h})"
RSx = lambda x, eb, os, pos, V: f"RES({x}, {args(CA)}, E, {eb}, {os}, {pos}, {V})"
RStr = lambda x, y, eb, os, pos, V, q, h: f"RES.tr({x}, {y}, {args(CA)}, E, {eb}, {os}, {pos}, {V}, {q}, {h})"
F32 = lambda v: isF(f"Nat.is_lt(U32.to_nat(wbc({v})), 32n)")
R128 = lambda V: isF(f"Nat.is_lt({bl(V)}, 128n)")
exec(open("gen_floop2.py").read())
for i_ in (3, 4, 5, 7):
    if __import__("os").path.exists(f"gen_floop{i_}.py"): exec(open(f"gen_floop{i_}.py").read())
import mbparam
if not CYC:
    print(mbparam.generic(mbparam.prog("".join(o), "floop.bend"), "floop.bend"), end="")
else:
    exec(open("gen_floopc.py").read())
