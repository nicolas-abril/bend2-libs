# Generates sf3.bend: python3 gen_sf3.py > sf3.bend (run from this
# directory). Reuses floop's generator (gen_floop*.py) for the steps the
# fast loop takes, its names qualified with Fl. python3 gen_sf3.py c >
# sf3c.bend: the same on fviewc's cyclic list (floopc's steps, Flc.).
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
FLT_TEXT = open("floop.bend").read()
FLN = set(re.findall(r"^def ([^(\s]+)\(", FLT_TEXT, re.M)) | {"WS", "LS", "LA", "LB"}
FSY = open("fsym.bend").read()
FSN = set(re.findall(r"^def ([^(\s]+)\(", FSY, re.M))
def qual(t, names, pre):
    return re.sub(r"(?<![\w.])(" + "|".join(re.escape(n) for n in sorted(names, key=len, reverse=True)) + r")(?=[({<])", lambda m: pre + m.group(1), t)
vv = Wp("v")
w('''# The fast loop on a bad token: from floop's state STT at 1 + p whose
# view starts with no valid token (sf2's BW), the loop leaves to the
# checked decoder (GR): code_stepc on a plain reader of the same view
# (RS), or, after a good length, dist_symc(huf_rdec(..)) on a plain reader
# of the bits after it, the distance bad by DW (RD). Here the table misses
# (sv2's FMISS), 16385 and bit 13 (284), the 2^24 bound and the floor
# compare dist + mb <= pos are what the proof relies on.
import Base
import ./spec.bend as S
import ./stream.bend as St
import ./rbits.bend as RB
import ./hbits.bend as B
import ./hcnt.bend as K
import ./htab.bend as T
import ./henc.bend as En
import ./hdec.bend as Wd
import ./hft.bend as Ft
import ./hrich.bend as Hr
import ./tables.bend as Tb
import ./reader.bend as Rd
import ./hblock.bend as Hb
import ./fview.bend as Fv
import ./fout.bend as Fo
import ./fsym.bend as Fs
import ./floop.bend as Fl
@CYCIMP@import ./sv1.bend as Sv1
import ./sv2.bend as Sv2
import ./sf1.bend as F1
import ./sf2.bend as F2
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../fast.bend as F
import ../deflate.bend as D

''')
# ---------------------------------------------------------------- result
s1 = "Nat.add(257n, U32.to_nat(lc))"; k1 = "U32.to_nat(D.len_extra(lc))"
b1 = f"S.hbits(l1, {s1})"; x1 = f"S.bitsn({k1}, lx)"
LEN = "(D.len_base(lc) + lx : U32)"
HF1 = "Hb.RHF(Lt1, l1, nU1, False{})"; HF2 = "Hb.RHF(Lt2, l2, nU2, True{})"
DST = lambda r: LPx("f", f"F.Fl{{D.dist_symc(D.huf_rdec({BR(r)}, {HF2}, True{{}}), {HF1}, {TA('os')}, cap, pos, {LEN}, last), p}}")
GRC = CA + [("E", N), ("p", N), ("os", LU), ("pos", U), ("V", LB)]
GRx = lambda x, V="V2": f"GR({x}, {args(CA)}, E, p, os, pos, {V})"
GRS = lambda r, f, he, hi, hv: f"(KS{{{r}, {f}}}, ({he}, ({hi}, {hv})))"
GRD = lambda lc, lx, V3, r, f, he, hi, hv, hV, hc, hl, dw: f"(KD{{{lc}, {lx}, {V3}, {r}, {f}}}, ({he}, ({hi}, ({hv}, ({hV}, ({hc}, ({hl}, {dw})))))))"
def sig(ts):
    out = ts[-1]
    for t in reversed(ts[:-1]): out = f"Sigma<&2, &2, {t}, _ => {out}>"
    return out
DWt = lambda V3: f"F2.DW<l2, {V3}, pos, mfl>"
w(f"""# Results
# -------
# the checked step at a plain reader (KS), or the distance's after a
# length (KD)
type GK is Data:
  KS{{r: Hb.RS, f: Nat}}
  KD{{lc: U32, lx: U32, V3: {LB}, r: Hb.RS, f: Nat}}

def GRP(-x: D.Cd, {params(GRC)}, +k: GK) -> Data:
  match k:
    case KS{{+r, +f}}:
      {sig([eq("x", CSX("r", "p"), CDT), isT("Hb.rinv(r)"), eq("Hb.rview(rs, E, r)", "V", LB)])}
    case KD{{+lc, +lx, +V3, +r, +f}}:
      {sig([eq("x", DST("r"), CDT), isT("Hb.rinv(r)"), eq("Hb.rview(rs, E, r)", "V3", LB), eq("V", ap(b1, ap(x1, "V3")), LB), lt("U32.to_nat(lc)", "29n"), isT("Hb.live(l1, Nat.add(257n, U32.to_nat(lc)))"), DWt("V3")])}

def GR(-x: D.Cd, {params(GRC)}) -> Data:
  Sigma<&2, &2, GK, k => GRP(x, {args(GRC)}, k)>

def GR.tr(-x: D.Cd, -y: D.Cd, {params(GRC)}, +q: {eq("x", "y", CDT)}, h: {GRx("y", "V")}) -> {GRx("x", "V")}:
  match h:
    case (+k, +r1):
      match k:
        case KS{{+r, +f}}:
          match r1:
            case (+he, +r2):
              (KS{{r, f}}, ({tr(CDT, "x", "y", CSX("r", "p"), "q", "he")}, r2))
        case KD{{+lc, +lx, +V3, +r, +f}}:
          match r1:
            case (+he, +r2):
              (KD{{lc, lx, V3, r, f}}, ({tr(CDT, "x", "y", DST("r"), "q", "he")}, r2))

""")
# ---------------------------------------------------------------- small facts
KD = "D.tk_of(dist, nU)"; RT = f"Ft.Rt({KD})"
FTt = f"Ft.FTt({KD}, l, dl, Lt)"; FTA = f"Arr.AR.toArr({FTt})"
FAt = "Fs.FA(Lt, l, nU, dist)"
IXt = f"Hr.IX({RT}, buf)"; MS = f"D.tk_miss({KD})"
te = FSY[FSY.index("def TE("):]
prj_lines = "\n".join(l for l in te.split("\n")[1:12] if re.match(r"  \+(td|tp|tm|tdl|t9|tn0|tv|tn) ", l))
lsx = lambda k, X: f"B.lsb({k}, {X})"
m_ = "Nat.sub(15n, Ft.Rt(kd))"
w(f'''# Small facts
# -----------
# the low Rt bits agree when the low 15 do
def LSB15(+kd: D.Tk, +X: Nat, +Y: Nat, +h: {eq(lsx("15n", "X"), lsx("15n", "Y"), LB)}) -> {eq(lsx("Ft.Rt(kd)", "X"), lsx("Ft.Rt(kd)", "Y"), LB)}:
  +e15 = Fs.AS(Ft.Rt(kd), 15n, Ft.rt16w(kd))
  +hX = {chain(LB, lsx(f"Nat.add(Ft.Rt(kd), {m_})", "X"), (cong(N, LB, "z => B.lsb(z, X)", f"Nat.add(Ft.Rt(kd), {m_})", "15n", "e15"), lsx("15n", "X")), ("h", lsx("15n", "Y")), ("<" + cong(N, LB, "z => B.lsb(z, Y)", f"Nat.add(Ft.Rt(kd), {m_})", "15n", "e15"), lsx(f"Nat.add(Ft.Rt(kd), {m_})", "Y")))}
  +hs = {chain(LB, ap(lsx("Ft.Rt(kd)", "X"), lsx(m_, "Wd.hj(Ft.Rt(kd), X)")), ("<Wd.lsb.split(Ft.Rt(kd), " + m_ + ", X)", lsx(f"Nat.add(Ft.Rt(kd), {m_})", "X")), ("hX", lsx(f"Nat.add(Ft.Rt(kd), {m_})", "Y")), (f"Wd.lsb.split(Ft.Rt(kd), {m_}, Y)", ap(lsx("Ft.Rt(kd)", "Y"), lsx(m_, "Wd.hj(Ft.Rt(kd), Y)"))))}
  RB.cancel.l({lsx("Ft.Rt(kd)", "X")}, {lsx(m_, "Wd.hj(Ft.Rt(kd), X)")}, {lsx("Ft.Rt(kd)", "Y")}, {lsx(m_, "Wd.hj(Ft.Rt(kd), Y)")}, {tr(N, bl(lsx("Ft.Rt(kd)", "X")), "Ft.Rt(kd)", bl(lsx("Ft.Rt(kd)", "Y")), "Wd.blen.lsb(Ft.Rt(kd), X)", sym(N, bl(lsx("Ft.Rt(kd)", "Y")), "Ft.Rt(kd)", "Wd.blen.lsb(Ft.Rt(kd), Y)"))}, hs)

# no code is a prefix of the buffer's low 15 bits: the fast table misses
def TMISS(+dl: Nat, +Lt: {BT}, +l: {LN}, +nU: U32, +Q: Nat, +hQ: {eq("S.p2(15n)", "Q", N)}, +ht: {isT("Hb.tbv(dl, Lt, l, nU, Q)")}, +dist: Bool, +buf: U32, +X: Nat, +hg: {isT("Sv1.gp(l, X, 15n)")}, +hb: {eq(lsx("15n", "U32.to_nat(buf)"), lsx("15n", "X"), LB)}) -> {eq(f"Array.get(U32, {FAt}, buf)", f"({FAt}, Fs.EV(False{{}}, dl, Lt, l, dist, 0n))", PA)}:
{prj_lines}
  +e = Ft.FT.eq({KD}, dl, td, Lt, tp, l, tm, tdl, nU, tn)
  +pf = Hr.fl.perf({KD}, S.lenl(l), 0n, l, dl, Lt, En.NXT(l), Ft.Ct({RT}, {MS}), 0, Ft.Ct.perf({RT}, {MS}))
  +ej = {cong(U, U, "u => U32.and(buf, U32.sub(u, 1))", f"Arr.AR.A.pow({RT})", f"U32.shln(1, {RT})", sym(U, f"U32.shln(1, {RT})", f"Arr.AR.A.pow({RT})", f"Ft.pw({RT})"))}
  +g = Hr.GETW({RT}, {FTt}, pf, Ft.rt32({KD}), buf, {IXt}, ej, Hr.IX.lt({RT}, Hr.rt17({KD}), buf))
  +hx = {tr(LB, lsx(RT, f"U32.to_nat({IXt})"), lsx(RT, "U32.to_nat(buf)"), lsx(RT, "X"), f"Hr.IX.lsb({RT}, Hr.rt17({KD}), buf)", f"LSB15({KD}, U32.to_nat(buf), X, hb)")}
  +fm = Sv2.FMISS({KD}, l, Q, hQ, tv, dl, Lt, X, hg, U32.to_nat({IXt}), Hr.IX.lt({RT}, Hr.rt17({KD}), buf), hx, t9)
  {chain(PA, f"Array.get(U32, {FAt}, buf)", (cong(AU, PA, "z => Array.get(U32, z, buf)", FAt, FTA, "e"), f"Array.get(U32, {FTA}, buf)"), ("g", f"({FTA}, Arr.AR.A.at({RT}, {FTt}, U32.to_nat({IXt})))"),
     (cong(U, PA, f"u => ({FTA}, u)", f"Arr.AR.A.at({RT}, {FTt}, U32.to_nat({IXt}))", MS, "fm"), f"({FTA}, {MS})"), ("<" + cong(AU, PA, f"z => (z, {MS})", FAt, FTA, "e"), f"({FAt}, {MS})"),
     (cong(U, PA, f"u => ({FAt}, u)", MS, "Fs.EV(False{}, dl, Lt, l, dist, 0n)", "Hr.TKM(dist, nU)"), f"({FAt}, Fs.EV(False{{}}, dl, Lt, l, dist, 0n))"))}

''')
# the buffer's low 15 bits are the view's
A15 = "F1.tkb(15n, V)"; R15 = "F1.dpb(15n, V)"
w(f'''def W15({params(VC)}, +V: {LB}, +h32: {F32("v")}, +hR: {R128("V")}, h: {WF("v", "V")}) -> {eq(lsx("15n", "U32.to_nat(wlo(v))"), lsx("15n", "U32.to_nat(F1.ub(15n, V))"), LB)}:
  +h15 = F2.GEK(S.blen(V), 15n, 15n, 113n, {{==}}, hR)
  +tl = F1.TL(15n, V, h15)
  +hw = WFE(rs, E, v, V, {ap(A15, R15)}, {sym(LB, ap(A15, R15), "V", "F1.TD(15n, V)")}, h)
  +k1 = LKW(rs, E, v, {A15}, {R15}, Nt.lt.rw({bl(A15)}, 15n, 32n, tl, {{==}}), h32, hw)
  {chain(LB, lsx("15n", "U32.to_nat(wlo(v))"), ("<B.bitsn.lsb(15n, wlo(v))", "S.bitsn(15n, wlo(v))"), (cong(N, LB, "z => S.bitsn(z, wlo(v))", "15n", bl(A15), sym(N, bl(A15), "15n", "tl")), f"S.bitsn({bl(A15)}, wlo(v))"), ("k1", A15),
     ("<F1.UB(15n, V, {==}, h15)", "S.bitsn(15n, F1.ub(15n, V))"), ("B.bitsn.lsb(15n, F1.ub(15n, V))", lsx("15n", "U32.to_nat(F1.ub(15n, V))")))}

# 128 bits from 176
def GE128(+V: {LB}, +h: {isF("Nat.is_lt(S.blen(V), 176n)")}) -> {R128("V")}:
  F2.GEK(S.blen(V), 128n, 128n, 48n, {{==}}, h)

# payloads with bit 8 and bit 13 set: past 285, and 284
def R286(+v: U32, +h: {isF("Nat.is_lt(U32.to_nat(v), 286n)")}) -> {eq("D.rich(False{}, v)", "16385", U)}:
''')
R286b = '''  +h1 = Equal.trans(Bool, U32.is_lt(v, 257), Nat.is_lt(U32.to_nat(v), 257n), False{}, Arr.AR.u32.lt(v, 257), F2.GEK(U32.to_nat(v), 257n, 257n, 29n, {==}, h))
  +h2 = Equal.trans(Bool, U32.is_lt(v, 286), Nat.is_lt(U32.to_nat(v), 286n), False{}, Arr.AR.u32.lt(v, 286), h)
  Equal.trans(U32, D.rich(False{}, v), U32.and(D.pick(False{}, v, D.pick(U32.is_lt(v, 286), (4096 .|. (D.b2u(U32.is_eq(v, 284)) << 13n) .|. (D.len_extra((v - 257 : U32)) << 9n) .|. D.len_base((v - 257 : U32)) : U32), 16385)), 67108863), 16385, Equal.cong(Bool, U32, c => U32.and(D.pick(c, v, D.pick(U32.is_lt(v, 286), (4096 .|. (D.b2u(U32.is_eq(v, 284)) << 13n) .|. (D.len_extra((v - 257 : U32)) << 9n) .|. D.len_base((v - 257 : U32)) : U32), 16385)), 67108863), U32.is_lt(v, 257), False{}, h1), Equal.cong(Bool, U32, c => U32.and(D.pick(c, (4096 .|. (D.b2u(U32.is_eq(v, 284)) << 13n) .|. (D.len_extra((v - 257 : U32)) << 9n) .|. D.len_base((v - 257 : U32)) : U32), 16385), 67108863), U32.is_lt(v, 286), False{}, h2))

# a distance symbol past 29 has payload 2^20
def R30(+v: U32, +h: {Nat.is_lt(U32.to_nat(v), 30n) == False{} : Bool}) -> {D.rich(True{}, v) == 1048576 : U32}:
  +h1 = Equal.trans(Bool, U32.is_lt(v, 30), Nat.is_lt(U32.to_nat(v), 30n), False{}, Arr.AR.u32.lt(v, 30), h)
  Equal.cong(Bool, U32, c => U32.and(D.pick(c, (D.dist_base(v) .|. (D.dist_extra(v) << 16n) : U32), 1048576), 67108863), U32.is_lt(v, 30), False{}, h1)

'''
w(R286b)
NZ = lambda dist, x, k: isF(f"U32.is_eq(U32.shrn(D.rich({dist}, {x}), {k}), 0)")
w(f'''def NZR(+dist: Bool, +v: U32, +K: U32, +k: Nat, +e: {eq("D.rich(dist, v)", "K", U)}, +h: {isF("U32.is_eq(U32.shrn(K, k), 0)")}) -> {NZ("dist", "v", "k")}:
  {tr(BO, "U32.is_eq(U32.shrn(D.rich(dist, v), k), 0)", "U32.is_eq(U32.shrn(K, k), 0)", "False{}", cong(U, BO, "z => U32.is_eq(U32.shrn(z, k), 0)", "D.rich(dist, v)", "K", "e"), "h")}

def S284(+v: U32, +h: {eq("U32.to_nat(v)", "284n", N)}, +k: Nat, +hk: {NZ("False{}", "284", "k")}) -> {NZ("False{}", "v", "k")}:
  NZR(False{{}}, v, D.rich(False{{}}, 284), k, {cong(U, U, "z => D.rich(False{}, z)", "v", "284", "Nt.uinj(v, 284, h)")}, hk)

def S286(+v: U32, +h: {isF("Nat.is_lt(U32.to_nat(v), 286n)")}, +k: Nat, +hk: {isF("U32.is_eq(U32.shrn(16385, k), 0)")}) -> {NZ("False{}", "v", "k")}:
  NZR(False{{}}, v, 16385, k, R286(v, h), hk)

''')
# fz_dent on a payload of bit 20 (a symbol past 29), and on a far distance
fzd = lambda e: f"F.fz_dent(({'T2'}, {e}), a, ip, lo, hi, bc, T1, out, pos, len)"
FZ3 = "F.Fz{a, ip, lo, hi, bc, T1, T2, out, pos, 3, len}"
FZP = "-a: Array<U32>, +ip: U32, +lo: U32, +hi: U32, +bc: U32, -T1: Array<U32>, -T2: Array<U32>, -out: Array<U32>, +pos: U32, +len: U32"
dist_ = FSY[FSY.index("def DIST("):]
dist_ = qual(dist_[:dist_.index("\n\n")], FSN - {"DIST"}, "Fs.")
dh = dist_.split("\n")[0]
st_ = re.findall(r"^  \+st(\d) : \{(.*) : F\.Fz\} = (.*)$", dist_, re.M)
def splt(s):  # "A == B" at depth 0
    d = 0
    for i, ch in enumerate(s):
        if ch in "([{": d += 1
        elif ch in ")]}": d -= 1
        elif d == 0 and s.startswith(" == ", i): return s[:i], s[i + 4:]
    raise ValueError(s)
DS = [(splt(t)[0], splt(t)[1], p) for i, t, p in st_]
assert len(DS) == 10
c0 = DS[0][0]
steps = [(p, b) for a, b, p in DS[:6]]
le_ = "U32.is_le(((db + dx : U32) + mfl : U32), pos)"
lastd = DS[5][1]
assert lastd.startswith("F.fz_dist(Bool.and(True{}, " + le_ + ")")
far0 = lastd.replace("Bool.and(True{}, " + le_ + ")", "Bool.and(True{}, zz)", 1)
steps += [(cong(BO, FZT, "zz => " + far0, le_, "False{}", "hp"), far0.replace("zz", "False{}", 1)), ("{==}", FZ3)]
hdr = dh[len("def DIST("):dh.index(") -> {")]
hdr = hdr.replace("+hp: {" + le_ + " == True{} : Bool}", "+hp: {" + le_ + " == False{} : Bool}")
assert "== False{} : Bool}" in hdr
EN_ = "Fs.EN(R, lU)"
DEx = lambda l_, x_: f"(U32.and(U32.shrn({EN_}, 4n), 65535) + U32.and(U32.shrn(lo, U32.to_nat({l_})), Rd.mask(U32.to_nat({x_}))) : U32)"
L0 = f"U32.and({EN_}, 15)"; X0 = f"U32.and(U32.shrn({EN_}, 20n), 15)"
DE0 = DEx(L0, X0)
CND = lambda de: f"Bool.and(U32.is_lt({EN_}, 16777216), U32.is_le(({de} + mfl : U32), pos))"
FDS = lambda c: f"F.fz_dist({c}, a, ip, lo, hi, bc, T1, T2, out, pos, len, {EN_}, {DE0})"
DB_ = "(db + U32.and(U32.shrn(lo, U32.to_nat(lU)), Rd.mask(U32.to_nat(x))) : U32)"
w(f"""# a far distance: the loop stops (3)
def FAR({hdr}) -> {eq(c0, FZ3, FZT)}:
  +ex = Equal.trans(U32, {X0}, U32.and(U32.shrn(R, 16n), 15), x, Equal.cong(U32, U32, z => U32.and(z, 15), U32.shrn({EN_}, 20n), U32.shrn(R, 16n), Fs.E20(R, lU, hR, hl)), Equal.trans(U32, U32.and(U32.shrn(R, 16n), 15), U32.and(x, 15), x, Equal.cong(U32, U32, z => U32.and(z, 15), U32.shrn(R, 16n), x, hx), Fs.ANDS(4n, x, {{==}}, hx4)))
  +eb = Equal.trans(U32, U32.and(U32.shrn({EN_}, 4n), 65535), U32.and(R, 65535), db, Equal.cong(U32, U32, z => U32.and(z, 65535), U32.shrn({EN_}, 4n), R, Hr.ent.pay(R, lU, hR, hl)), hb)
  +ed : {eq(DE0, "(db + dx : U32)", U)} = {chain(U, DE0, (cong(U, U, "zz => " + DEx("zz", X0), L0, "lU", "Hr.ent.len(R, lU, hl)"), DEx("lU", X0)), (cong(U, U, "zz => " + DEx("lU", "zz"), X0, "x", "ex"), DEx("lU", "x")), (cong(U, U, "zz => (zz + U32.and(U32.shrn(lo, U32.to_nat(lU)), Rd.mask(U32.to_nat(x))) : U32)", f"U32.and(U32.shrn({EN_}, 4n), 65535)", "db", "eb"), DB_), (cong(U, U, "zz => (db + zz : U32)", "U32.and(U32.shrn(lo, U32.to_nat(lU)), Rd.mask(U32.to_nat(x)))", "dx", "ev"), "(db + dx : U32)"))}
  +c2 : {isF(f"U32.is_le(({DE0} + mfl : U32), pos)")} = {tr(BO, f"U32.is_le(({DE0} + mfl : U32), pos)", "U32.is_le(((db + dx : U32) + mfl : U32), pos)", "False{}", cong(U, BO, "zz => U32.is_le((zz + mfl : U32), pos)", DE0, "(db + dx : U32)", "ed"), "hp")}
  +c1 = Fs.DHIT(R, lU, hR, hl, h20)
  +cc : {isF(CND(DE0))} = {chain(BO, CND(DE0), (cong(BO, BO, f"zz => Bool.and(zz, U32.is_le(({DE0} + mfl : U32), pos))", f"U32.is_lt({EN_}, 16777216)", "True{}", "c1"), f"Bool.and(True{{}}, U32.is_le(({DE0} + mfl : U32), pos))"), (cong(BO, BO, "zz => Bool.and(True{}, zz)", f"U32.is_le(({DE0} + mfl : U32), pos)", "False{}", "c2"), "False{}"))}
  {chain(FZT, c0, ("{==}", FDS(CND(DE0))), (cong(BO, FZT, "zz => " + FDS("zz"), CND(DE0), "False{}", "cc"), FDS("False{}")), ("{==}", FZ3))}

""")

w(f'''# a symbol past 29: the loop stops (3)
def DBIG({FZP}, +R: U32, +lU: U32, +hR: {lt("U32.to_nat(R)", "S.p2(26n)")}, +hl: {lt("U32.to_nat(lU)", "S.p2(4n)")}, +h20: {isF("U32.is_eq(U32.shrn(R, 20n), 0)")}) -> {eq(fzd("Fs.EN(R, lU)"), FZ3, FZT)}:
  +c = Fs.UGE(Fs.EN(R, lU), 24n, 16777216, {{==}}, {{==}}, {tr(BO, "U32.is_eq(U32.shrn(Fs.EN(R, lU), 24n), 0)", "U32.is_eq(U32.shrn(R, 20n), 0)", "False{}", cong(U, BO, "z => U32.is_eq(z, 0)", "U32.shrn(Fs.EN(R, lU), 24n)", "U32.shrn(R, 20n)", "Fs.E24(R, lU, hR, hl)"), "h20")})
''')
# fz_dent's unfolding (its first step in DIST), with the 2^24 compare abstracted
d0 = DS[0][1]
cmpx = "U32.is_lt(Fs.EN(R, lU), 16777216)"
assert d0.startswith("F.fz_dist(Bool.and(" + cmpx + ", ")
dzz = d0.replace("Bool.and(" + cmpx + ", ", "Bool.and(zz, ", 1)
w(f'''  {chain(FZT, fzd("Fs.EN(R, lU)"), ("{==}", d0), (cong(BO, FZT, "zz => " + dzz, cmpx, "False{}", "c"), dzz.replace("zz", "False{}", 1)), ("{==}", FZ3))}

''')
o_head = len(o)
# ---------------------------------------------------------------- kinds
# a bad token's chain: floop's Kind (S, A, Ac, E, W, R, X) with the result GR
class Bad(Kind):
    def __init__(k, nm, KX):
        Kind.__init__(k, nm, KX, "[]", None, None)
        k.V = "V2"; k.hR1 = "hR2"; k.hb = "hb2"
        k.C = [("f", N), ("p", N), ("os", LU), ("pos", U), ("V2", LB)] + KX + [("hP", eq("U32.to_nat(pos)", ln("os"), N)), ("hb2", lt(f"15n+{ln('os')}", BD)), ("hR2", R128("V2"))]
        k.hf = []
    def G(k, x): return GRx(x)
    def tr(k, x, y, q, h): return f"GR.tr({x}, {y}, {args(CA)}, E, p, os, pos, V2, {q}, {h})"
    def emitD(k):
        ctx = ALL + k.C
        w(f'''def {k.nm}.D({params(ctx + RTY("r", "V2"))}) -> {k.G(CSX("r", "p"))}:
  {GRS("r", "f", "{==}", "hi", "hv")}

''')
def ext(k):  # leaving at a stop 2
    return f"{k.nm}.X({args(ALL + k.C)}, v, G, EXIT({args(ALL)}, v, G, os, pos, 2, 0, p, V2, hP, hb2, hG, hR2, h))"
x0 = LP("f", "p", FREF(RfO("v"), "G", "os", "pos"))
fz2 = Fz("v", GA("G", "os"), "pos", "2", "0")
lps2 = (cong("F.Fe", CDT, "z => " + LPx("f", OUTf("z")), f"F.fz_loop(p, {fz2})", f"F.Fe{{{fz2}, p}}", f"LPS2(p, {A_}, {', '.join(vv)}, {T1}, {T2}, {GA('G', 'os')}, pos, 0)"), LPx("f", OUTf(f"F.Fe{{{fz2}, p}}")))
GET1 = f"Array.get(U32, {T1}, wlo(v))"
# ---- no code: the table misses
BN = Bad("BN", [("hg", isT("Sv1.gp(l1, U32.to_nat(F1.ub(15n, V2)), 15n)"))])
BN.emitD()
def bnbody():
    k = BN
    st = [("{==}", LOOK(GET1, "v", "G")), (cong(PA, CDT, "z => " + LOOK("z", "v", "G"), GET1, f"({T1}, Fs.EV(False{{}}, dl1, Lt1, l1, False{{}}, 0n))", "tm"), LOOK(f"({T1}, Fs.EV(False{{}}, dl1, Lt1, l1, False{{}}, 0n))", "v", "G")), ("{==}", LP("f", "p", fz2)), lps2]
    w(f'''def BN.B({params(ALL + k.C + xcv)}, +h: {WF("v", "V2")}) -> {k.G(x0)}:
  +tm = TMISS(dl1, Lt1, l1, nU1, Q, hQ, ht1, False{{}}, wlo(v), U32.to_nat(F1.ub(15n, V2)), hg, W15(rs, E, v, V2, h32, hR2, h))
  {k.tr(x0, st[-1][1], chain(CDT, x0, *st), ext(k))}

''')
BN.body = bnbody
BN.emit(None)
# ---- a symbol the loop leaves to the checked step (past 285, 284): payload bits 8 and 13
RS1 = "D.rich(False{}, Hb.SV(l1, sb))"
SB = Bad("SB", [("sb", N), ("hs", isT("Hb.live(l1, sb)")), ("Vr", LB), ("hvr", eq("V2", ap("S.hbits(l1, sb)", "Vr"), LB)), ("h8", NZ("False{}", "Hb.SV(l1, sb)", "8n")), ("h13", NZ("False{}", "Hb.SV(l1, sb)", "13n"))])
SB.emitD()
def sbbody():
    k = SB; lu = LUt(1, "sb")
    e_ = f"({T1}, Fs.EN({RS1}, {lu}))"
    ms = lookup(k, "sb", "hs", "V2", "True{}", RS1)[:-1] + [("{==}", LOOK(e_, "v", "G")),
        (cong(FZT, CDT, "z => " + LP("f", "p", "z"), f"F.fz_look({e_}, {A_}, {', '.join(vv)}, {T2}, {GA('G', 'os')}, pos)", fz2, f"Fs.LMISS({A_}, {', '.join(vv)}, {T1}, {T2}, {GA('G', 'os')}, pos, {RS1}, {lu}, Hr.R.lt(False{{}}, Hb.SV(l1, sb)), Fs.LU4({SCa(1, 'sb', 'hs')}), h8, h13)"), LP("f", "p", fz2)), lps2]
    hit = f"      {k.tr(x0, ms[-1][1], chain(CDT, x0, *ms), ext(k))}"
    k.Bb = lambda: f"SB.Bc({HTt(1, 'sb', 'False{}')}, {args(ALL + k.C + xcv)}, h, CBUF({SCa(1, 'sb', 'hs')}, rs, E, v, Vr, h32, WFE(rs, E, v, V2, {ap('S.hbits(l1, sb)', 'Vr')}, hvr, h)), {{==}})"
    Bc(k, "sb", "hs", "V2", None, RS1, None, hit)
SB.body = sbbody
SB.emit(None)
def XRS(st, len_, V): return f"Sigma<&2, &2, Hb.RS, r => {sig([eq(OUTf(f'F.Fe{{{Fz(chr(119), GA(chr(71), chr(111)+chr(115)), chr(112)+chr(111)+chr(115), st, len_)}, p}}'), FS(st, 'r', 'os', 'pos', len_, 'p'), FLT), isT('Hb.rinv(r)'), eq('Hb.rview(rs, E, r)', V, LB)])}>"
# ---- a good length (not 284), then a bad distance
V3 = "V3"
BDX = [("lc", U), ("lx", U), ("V3", LB), ("hcl", lt("U32.to_nat(lc)", "29n")), ("hlv", isT(f"Hb.live(l1, {s1})")), ("hx", lt("U32.to_nat(lx)", f"S.p2({k1})")),
       ("h27", isF("U32.is_eq(lc, 27)")), ("hvb", eq("V2", ap(b1, ap(x1, V3)), LB)), ("hR3", R128(V3)), ("dw", DWt(V3))]
BDk = Bad("BD", BDX)
BDk.emitD()
K1 = f"Arr.BP.and.l(Nat.is_lt({k1}, 6n), Nat.is_lt(0n, U32.to_nat(D.len_base(lc))), Hb.lcok(lc, hc))"
w(f'''def K1B(+lc: U32, +hc: {lt("U32.to_nat(lc)", "29n")}) -> {lt(k1, "6n")}:
  {K1}

''')
ctxD = ALL + BDk.C
aD = lambda **kw: args(ctxD, **kw)
DREF = lambda z: LP("f", "p", f"F.fz_dref({z}, {T1}, {T2}, {GA('G', 'os')}, pos, {LEN})")
LOOKD = lambda e: LP("f", "p", f"F.fz_dent({e}, {A_}, {', '.join(vv)}, {T1}, {GA('G', 'os')}, pos, {LEN})")
GET2 = f"Array.get(U32, {T2}, wlo(v))"
fz3 = Fz("v", GA("G", "os"), "pos", "3", LEN)
lps3 = (cong("F.Fe", CDT, "z => " + LPx("f", OUTf("z")), f"F.fz_loop(p, {fz3})", f"F.Fe{{{fz3}, p}}", f"LPS3(p, {A_}, {', '.join(vv)}, {T1}, {T2}, {GA('G', 'os')}, pos, {LEN})"), LPx("f", OUTf(f"F.Fe{{{fz3}, p}}")))
XD = OUTf(f"F.Fe{{{Fz('w', GA('G', 'os'), 'pos', '3', LEN)}, p}}")
ex3 = lambda dw: f"BD.X3({aD(dw=dw)}, v, G, EXIT({args(ALL)}, v, G, os, pos, 3, {LEN}, p, V3, hP, hb2, hG, hR3, h))"
w(f'''# leaving at the distance (stop 3): dist_symc(huf_rdec(..)) on a plain reader of V3
def BD.X3({params(ctxD + [("w", "WS"), ("G", LU)])}, h: {XRS("3", LEN, V3)}) -> {BDk.G(LPx("f", XD))}:
  match h:
    case (+r, +r1):
      match r1:
        case (+q1, +r2):
          match r2:
            case (+hi, +hv3):
              {GRD("lc", "lx", "V3", "r", "f", cong(FLT, CDT, "z => " + LPx("f", "z"), XD, FS("3", "r", "os", "pos", LEN, "p"), "q1"), "hi", "hv3", "hvb", "hcl", "hlv", "dw")}

''')
TEd = lambda s, hs: f"Fs.TE({SCa(2, s, hs)}, True{{}}, wlo(v), hbuf)"
EVd = lambda c, s: EVt(c, 2, s, "True{}")
HTd = lambda s: HTt(2, s, "True{}")
x1d = DREF(RfO("v"))
def look2(s, hs, c):
    return [("{==}", LOOKD(GET2)), (cong(PA, CDT, "z => " + LOOKD("z"), GET2, f"({T2}, {EVd(HTd(s), s)})", TEd(s, hs)), LOOKD(f"({T2}, {EVd(HTd(s), s)})")),
            (cong(BO, CDT, "z => " + LOOKD(f"({T2}, {EVd('z', s)})"), HTd(s), c, "hc2"), LOOKD(f"({T2}, {EVd(c, s)})"))]
stop3 = [("{==}", LP("f", "p", fz3)), lps3]
xcv2 = xcv + [("h", WF("v", V3))]
# no distance code: the table misses
stN = [("{==}", LOOKD(GET2)), (cong(PA, CDT, "z => " + LOOKD("z"), GET2, f"({T2}, Fs.EV(False{{}}, dl2, Lt2, l2, True{{}}, 0n))", "tm"), LOOKD(f"({T2}, Fs.EV(False{{}}, dl2, Lt2, l2, True{{}}, 0n))"))] + stop3
w(f'''def BD.N({params(ctxD + xcv2)}, +hg: {isT("Sv1.gp(l2, U32.to_nat(F1.ub(15n, V3)), 15n)")}) -> {BDk.G(x1d)}:
  +tm = TMISS(dl2, Lt2, l2, nU2, Q, hQ, ht2, True{{}}, wlo(v), U32.to_nat(F1.ub(15n, V3)), hg, W15(rs, E, v, V3, h32, hR3, h))
  {BDk.tr(x1d, stN[-1][1], chain(CDT, x1d, *stN), ex3("F2.DNo{hg}"))}

''')
# a symbol past 29: payload 2^20
RB2 = "D.rich(True{}, Hb.SV(l2, s))"
eb_ = f"({T2}, Fs.EN({RB2}, {LUt(2, 's')}))"
stBt = look2("s", "hl2", "True{}") + [("{==}", LOOKD(eb_)),
    (cong(FZT, CDT, "z => " + LP("f", "p", "z"), f"F.fz_dent({eb_}, {A_}, {', '.join(vv)}, {T1}, {GA('G', 'os')}, pos, {LEN})", fz3,
          f"DBIG({A_}, {', '.join(vv)}, {T1}, {T2}, {GA('G', 'os')}, pos, {LEN}, {RB2}, {LUt(2, 's')}, Hr.R.lt(True{{}}, Hb.SV(l2, s)), Fs.LU4({SCa(2, 's', 'hl2')}), h20)"), LP("f", "p", fz3)), lps3]
stBf = look2("s", "hl2", "False{}") + stop3
dbg = "F2.DBig{s, V4, hl2, hb30, hv4}"
BGX = [("s", N), ("V4", LB), ("hl2", isT("Hb.live(l2, s)")), ("hb30", isF("Nat.is_lt(s, 30n)")), ("hv4", eq(V3, ap("S.hbits(l2, s)", "V4"), LB))]
w(f'''def BD.Gc(c: Bool, {params(ctxD + xcv2 + BGX)}, +hbuf: {eq("S.bitsn(S.nth(l2, s), wlo(v))", "S.hbits(l2, s)", LB)}, +hc2: {eq(HTd("s"), "c", BO)}) -> {BDk.G(x1d)}:
  match c:
    case True{{}}:
      +hge = {tr(BO, "Nat.is_lt(U32.to_nat(Hb.SV(l2, s)), 30n)", "Nat.is_lt(s, 30n)", "False{}", cong(N, BO, "z => Nat.is_lt(z, 30n)", "U32.to_nat(Hb.SV(l2, s))", "s", f"Fs.SVN({SCa(2, 's', 'hl2')})"), "hb30")}
      +h20 = NZR(True{{}}, Hb.SV(l2, s), 1048576, 20n, R30(Hb.SV(l2, s), hge), {{==}})
      {BDk.tr(x1d, stBt[-1][1], chain(CDT, x1d, *stBt), ex3(dbg))}
    case False{{}}:
      {BDk.tr(x1d, stBf[-1][1], chain(CDT, x1d, *stBf), ex3(dbg))}

''')
# a far distance: the floor compare fails
s2 = "U32.to_nat(dc)"; k2 = "U32.to_nat(D.dist_extra(dc))"
b2 = f"S.hbits(l2, {s2})"; x2 = f"S.bitsn({k2}, dx)"
RDC = "D.rich(True{}, dc)"
RDG = [f"U32.is_eq(U32.shrn({RDC}, 16n), D.dist_extra(dc))", f"U32.is_eq(U32.and({RDC}, 65535), D.dist_base(dc))"]
SV2 = f"Hb.SV(l2, {s2})"
ef_ = f"({T2}, Fs.EN({RDC}, {LUt(2, s2)}))"
FRX = [("dc", U), ("dx", U), ("V5", LB), ("hld", isT(f"Hb.live(l2, {s2})")), ("hdc", lt(s2, "30n")), ("hdx", lt("U32.to_nat(dx)", f"S.p2({k2})")), ("hv5", eq(V3, ap(b2, ap(x2, "V5")), LB)), ("hm", isF("U32.is_le(((D.dist_base(dc) + dx : U32) + mfl : U32), pos)"))]
hT2 = f"Nt.lt.le2(Nat.add(S.nth(l2, {s2}), {k2}), 29n, 32n, Nt.lt.add2(S.nth(l2, {s2}), 16n, {k2}, 13n, Fs.SL15({SCa(2, s2, 'hld')}), Hb.dcok(dc, hdc)), {{==}})"
exa2 = f"{SCa(2, s2, 'hld')}, rs, E, v, D.dist_extra(dc), dx, V5, Arr.BP.lt.trans({k2}, 14n, 17n, Hb.dcok(dc, hdc), {{==}}), hdx, {hT2}, h32"
stFt = look2(s2, "hld", "True{}") + [
    (cong(U, CDT, "z => " + LOOKD(f"({T2}, Fs.EN(z, {LUt(2, s2)}))"), f"D.rich(True{{}}, {SV2})", RDC, "er"), LOOKD(ef_)),
    (cong(FZT, CDT, "z => " + LP("f", "p", "z"), f"F.fz_dent({ef_}, {A_}, {', '.join(vv)}, {T1}, {GA('G', 'os')}, pos, {LEN})", fz3,
          f"FAR({A_}, {', '.join(vv)}, {T1}, {T2}, {GA('G', 'os')}, pos, {LEN}, {RDC}, {LUt(2, s2)}, Hr.R.lt(True{{}}, dc), Fs.LU4({SCa(2, s2, 'hld')}), D.dist_extra(dc), D.dist_base(dc), dx, Tb.ueq(U32.shrn({RDC}, 16n), D.dist_extra(dc), {prj(RDG, 0, 'Hb.rdst(dc, hdc)')}), Arr.BP.lt.trans({k2}, 14n, S.p2(4n), Hb.dcok(dc, hdc), {{==}}), Tb.ueq(U32.and({RDC}, 65535), D.dist_base(dc), {prj(RDG, 1, 'Hb.rdst(dc, hdc)')}), ev, Tb.ueq(U32.shrn({RDC}, 20n), 0, Hb.rd20s(dc, hdc)), hm)"), LP("f", "p", fz3)), lps3]
stFf = look2(s2, "hld", "False{}") + stop3
dfr = "F2.DFar{dc, dx, V5, hld, hdc, hdx, hv5, hm}"
w(f'''def BD.Fc(c: Bool, {params(ctxD + xcv2 + FRX)}, +hbuf: {eq(f"S.bitsn(S.nth(l2, {s2}), wlo(v))", b2, LB)}, +hc2: {eq(HTd(s2), "c", BO)}) -> {BDk.G(x1d)}:
  match c:
    case True{{}}:
      +er = {cong(U, U, "z => D.rich(True{}, z)", SV2, "dc", f"Nt.uinj({SV2}, dc, Fs.SVN({SCa(2, s2, 'hld')}))")}
      +hw2 = WFE(rs, E, v, V3, {ap(ap(b2, x2), "V5")}, {tr(LB, V3, ap(b2, ap(x2, "V5")), ap(ap(b2, x2), "V5"), "hv5", sym(LB, ap(ap(b2, x2), "V5"), ap(b2, ap(x2, "V5")), f"RB.app.assoc({b2}, {x2}, V5)"))}, h)
      +ev = EXV({exa2}, hw2)
      {BDk.tr(x1d, stFt[-1][1], chain(CDT, x1d, *stFt), ex3(dfr))}
    case False{{}}:
      {BDk.tr(x1d, stFf[-1][1], chain(CDT, x1d, *stFf), ex3(dfr))}

# the distance's table entry, by DW
def BD.Hd({params(ctxD + xcv2)}) -> {BDk.G(x1d)}:
  match dw:
    case F2.DNo{{+hg}}:
      BD.N({aD(dw="F2.DNo{hg}")}, {args(xcv2)}, hg)
    case F2.DBig{{+s, +V4, +hl2, +hb30, +hv4}}:
      BD.Gc({HTd("s")}, {aD(dw=dbg)}, {args(xcv2)}, s, V4, hl2, hb30, hv4, CBUF({SCa(2, 's', 'hl2')}, rs, E, v, V4, h32, WFE(rs, E, v, V3, {ap("S.hbits(l2, s)", "V4")}, hv4, h)), {{==}})
    case F2.DFar{{+dc, +dx, +V5, +hld, +hdc, +hdx, +hv5, +hm}}:
      BD.Fc({HTd(s2)}, {aD(dw=dfr)}, {args(xcv2)}, dc, dx, V5, hld, hdc, hdx, hv5, hm, CBUF({SCa(2, s2, 'hld')}, rs, E, v, {ap(x2, "V5")}, h32, WFE(rs, E, v, V3, {ap(b2, ap(x2, "V5"))}, hv5, h)), {{==}})

def BD.H({params(ctxD + [("w", "WS"), ("G", LU), ("hG", lt(ln("G"), "16n"))])}, h: {RFRv("w", V3)}) -> {BDk.G(DREF(RL("w", "U32.is_lt(wbc(w), 32)")))}:
  match h:
    case (+v, +r1):
      match r1:
        case (+q1, +r2):
          match r2:
            case (+h32, +hw_):
              {BDk.tr(DREF(RL("w", "U32.is_lt(wbc(w), 32)")), x1d, cong("F.Rf", CDT, "z => " + DREF("z"), RL("w", "U32.is_lt(wbc(w), 32)"), RfO("v"), "q1"), f"BD.Hd({aD()}, v, G, hG, h32, hw_)")}

''')
def bdbody():
    k = BDk; s = s1; lu = LUt(1, s); hs = "hlv"
    T_ = f"({lu} + D.len_extra(lc) : U32)"
    t2 = tkw("v", T_)
    b2_ = f"({vv[3]} - {T_} : U32)"
    to = f"F.fz_dref(F.refill({A_}, {vv[0]}, F.fun({vv[1]}, {vv[2]}, {T_}), U32.shrn({vv[2]}, U32.to_nat({T_})), {b2_}, U32.is_lt({b2_}, 32)), {T1}, {T2}, {GA('G', 'os')}, pos, {LEN})"
    hT1 = f"Nt.lt.le2(Nat.add(S.nth(l1, {s1}), {k1}), 21n, 32n, Nt.lt.add2(S.nth(l1, {s1}), 16n, {k1}, 5n, Fs.SL15({SCa(1, s1, hs)}), K1B(lc, hcl)), {{==}})"
    exa1 = f"{SCa(1, s1, hs)}, rs, E, v, D.len_extra(lc), lx, V3, Arr.BP.lt.trans({k1}, 6n, 17n, K1B(lc, hcl), {{==}}), hx, {hT1}, h32"
    st = lookup(k, s, hs, "V2", "True{}", RLC)
    st += [(cong(FZT, CDT, "z => " + LP("f", "p", "z"), f"F.fz_look(({T1}, Fs.EN({RLC}, {lu})), {A_}, {', '.join(vv)}, {T2}, {GA('G', 'os')}, pos)", to,
        f"Fs.LENT({A_}, {', '.join(vv)}, {T1}, {T2}, {GA('G', 'os')}, pos, {RLC}, {lu}, Hr.R.lt(False{{}}, (lc + 257 : U32)), hl4, NE8(U32.is_eq(U32.shrn({RLC}, 8n), 0), {RLC}, Tb.not.t(U32.is_lt({RLC}, 256), {prj(RLG, 1, 'rl')}), {{==}}), Tb.not.t(U32.is_eq({RLC}, 256), {prj(RLG, 2, 'rl')}), D.len_extra(lc), D.len_base(lc), lx, Tb.ueq(U32.and(U32.shrn({RLC}, 9n), 7), D.len_extra(lc), {prj(RLG, 3, 'rl')}), Tb.ueq(U32.and({RLC}, 511), D.len_base(lc), {prj(RLG, 4, 'rl')}), ev, Tb.ueq(U32.shrn({RLC}, 13n), 0, Hb.or.r(U32.is_eq(lc, 27), U32.is_eq(U32.shrn({RLC}, 13n), 0), Hb.rl13s(lc, hcl), h27)))"), LP("f", "p", to))]
    sv1 = f"Hb.SV(l1, {s})"
    er = cong(U, U, "z => D.rich(False{}, z)", sv1, "(lc + 257 : U32)", f"Nt.uinj({sv1}, (lc + 257 : U32), {tr(N, f'U32.to_nat({sv1})', s1, 'U32.to_nat((lc + 257 : U32))', f'Fs.SVN({SCa(1, s, hs)})', sym(N, 'U32.to_nat((lc + 257 : U32))', s1, f'Pk.eq.true(U32.to_nat((lc + 257 : U32)), {s1}, {prj(RLG, 0, chr(114)+chr(108))})'))})")
    vq = tr(LB, "V2", ap(b1, ap(x1, V3)), ap(ap(b1, x1), V3), "hvb", sym(LB, ap(ap(b1, x1), V3), ap(b1, ap(x1, V3)), f"RB.app.assoc({b1}, {x1}, V3)"))
    hit = f'''      +rl = Hb.rlen(lc, hcl)
      +er = {er}
      +hl4 = Fs.LU4({SCa(1, s, hs)})
      +hw2 = WFE(rs, E, v, V2, {ap(ap(b1, x1), V3)}, {vq}, h)
      +ev = EXV({exa1}, hw2)
      {k.tr(x0, st[-1][1], chain(CDT, x0, *st), f"BD.H({aD()}, {t2}, G, hG, RFX({args(RC)}, {t2}, V3, hR3, EXT({exa1}, hR3, hw2)))")}'''
    k.Bb = lambda: f"BD.Bc({HTt(1, s, 'False{}')}, {args(ctxD + xcv)}, h, CBUF({SCa(1, s, hs)}, rs, E, v, {ap(x1, V3)}, h32, WFE(rs, E, v, V2, {ap(b1, ap(x1, V3))}, hvb, h)), {{==}})"
    Bc(k, s, hs, "V2", None, RLC, er, hit)
BDk.body = bdbody
BDk.emit(None)
# ---------------------------------------------------------------- the statement
GC = ALL + [("p", N), ("os", LU), ("pos", U), ("V2", LB), ("hP", eq("U32.to_nat(pos)", ln("os"), N)), ("hb2", lt(f"15n+{ln('os')}", BD)), ("hR", isF("Nat.is_lt(S.blen(V2), 176n)"))]
STH = ("h", STx("x", "1n+p", "os", "pos", "V2"))
c2 = lambda k: [c for c in k.C if c[0] != "f"]
Sx = lambda k, **kw: f"{k.nm}.S(x, {args(ALL + c2(k), **kw)}, h)"
A1 = ap(b1, x1)
hA = chain(BO, f"Nat.is_lt({bl(A1)}, 49n)", (cong(N, BO, "z => Nat.is_lt(z, 49n)", bl(A1), f"Nat.add({bl(b1)}, {bl(x1)})", f"RB.app.len({b1}, {x1})"), f"Nat.is_lt(Nat.add({bl(b1)}, {bl(x1)}), 49n)"),
           (cong(N, BO, f"z => Nat.is_lt(Nat.add(z, {bl(x1)}), 49n)", bl(b1), f"S.nth(l1, {s1})", f"Fs.BHL(l1, {s1})"), f"Nat.is_lt(Nat.add(S.nth(l1, {s1}), {bl(x1)}), 49n)"),
           (cong(N, BO, f"z => Nat.is_lt(Nat.add(S.nth(l1, {s1}), z), 49n)", bl(x1), k1, f"RB.bits.len({k1}, lx)"), f"Nat.is_lt(Nat.add(S.nth(l1, {s1}), {k1}), 49n)"),
           (f"Arr.BP.lt.trans(Nat.add(S.nth(l1, {s1}), {k1}), 21n, 49n, Nt.lt.add2(S.nth(l1, {s1}), 16n, {k1}, 5n, Fs.SL15({SCa(1, s1, 'hlv')}), K1B(lc, hcl)), {{==}})", "True{}"))
vq = tr(LB, "V2", ap(b1, ap(x1, V3)), ap(A1, V3), "hv", sym(LB, ap(A1, V3), ap(b1, ap(x1, V3)), f"RB.app.assoc({b1}, {x1}, V3)"))
DBX = [("lc", U), ("lx", U), ("V3", LB), ("hcl", lt("U32.to_nat(lc)", "29n")), ("hlv", isT(f"Hb.live(l1, {s1})")), ("hx", lt("U32.to_nat(lx)", f"S.p2({k1})")), ("hv", eq("V2", ap(b1, ap(x1, V3)), LB)), ("dw", DWt(V3))]
w(f'''# a length whose code is 284 is left to the checked step; another goes on
def G2D(c: Bool, -x: D.Cd, {params(GC + DBX)}, +hR2: {R128("V2")}, h: {STx("x", "1n+p", "os", "pos", "V2")}, +h27: {eq("U32.is_eq(lc, 27)", "c", BO)}) -> {GRx("x")}:
  match c:
    case True{{}}:
      +e284 = {tr(N, f"U32.to_nat(Hb.SV(l1, {s1}))", s1, "284n", f"Fs.SVN({SCa(1, s1, 'hlv')})", cong(U, N, "z => Nat.add(257n, U32.to_nat(z))", "lc", "27", "Tb.ueq(lc, 27, h27)"))}
      {Sx(SB, sb=s1, hs="hlv", Vr=ap(x1, V3), hvr="hv", h8=f"S284(Hb.SV(l1, {s1}), e284, 8n, {{==}})", h13=f"S284(Hb.SV(l1, {s1}), e284, 13n, {{==}})")}
    case False{{}}:
      +hA = {hA}
      +hR3 = F2.LENR(V2, {A1}, V3, 48n, 128n, {vq}, hA, hR)
      {Sx(BDk, hvb="hv")}

# G2: the fast loop at a bad token leaves to the checked step (RS), or,
# after a good length, to the distance's (RD)
def G2(-x: D.Cd, {params(GC)}, +w: F2.BW<l1, l2, V2, pos, mfl>, h: {STx("x", "1n+p", "os", "pos", "V2")}) -> {GRx("x")}:
  match w:
    case F2.BNo{{+hg}}:
      {Sx(BN, hR2="GE128(V2, hR)")}
    case F2.BBig{{+s, +Vr, +hlv, +hb, +hv}}:
      +hge = {tr(BO, "Nat.is_lt(U32.to_nat(Hb.SV(l1, s)), 286n)", "Nat.is_lt(s, 286n)", "False{}", cong(N, BO, "z => Nat.is_lt(z, 286n)", "U32.to_nat(Hb.SV(l1, s))", "s", f"Fs.SVN({SCa(1, 's', 'hlv')})"), "hb")}
      {Sx(SB, sb="s", hR2="GE128(V2, hR)", hs="hlv", hvr="hv", h8="S286(Hb.SV(l1, s), hge, 8n, {==})", h13="S286(Hb.SV(l1, s), hge, 13n, {==})")}
    case F2.B284{{+Vr, +hlv, +hv}}:
      +e284 = Fs.SVN({SCa(1, '284n', 'hlv')})
      {Sx(SB, hR2="GE128(V2, hR)", sb="284n", hs="hlv", Vr=ap("S.bitsn(5n, 31)", "Vr"), hvr="hv", h8="S284(Hb.SV(l1, 284n), e284, 8n, {==})", h13="S284(Hb.SV(l1, 284n), e284, 13n, {==})")}
    case F2.BDst{{+lc, +lx, +V3, +hcl, +hlv, +hx, +hnv, +hv, +dw}}:
      G2D(U32.is_eq(lc, 27), x, {args(GC + DBX)}, GE128(V2, hR), h, {{==}})

''')
# ---------------------------------------------------------------- output
text = "".join(o)
mine = set(re.findall(r"^def ([^(\s]+)\(", text, re.M))
assert not (mine & FLN), mine & FLN
if CYC:
    FLC = set(re.findall(r"^def ([^(\s]+)\(", open("floopc.bend").read(), re.M))
    text = qual(text, FLC, "Flc.")
    FLN = FLN - FLC
text = qual(text, FLN, "Fl.")
text = re.sub(r"(?<![\w.])(WS|LA|LB)\{", r"Fl.\1{", text)
text = re.sub(r"(?<![\w.])(WS|LS)\b(?![{(])", r"Fl.\1", text)
import mbparam
if not CYC:
    print(mbparam.generic(mbparam.prog(text.replace("@CYCIMP@", ""), "sf3.bend"), "sf3.bend"), end="")
else:
    import cycgen
    text = text.replace("@CYCIMP@", "import ./fviewc.bend as Fc\nimport ./fnear.bend as Fn\nimport ./floopc.bend as Flc\nimport ../../proof-kit/amod.bend as Am\n")
    text = mbparam.generic(mbparam.prog(cycgen.views(text, LCY), "sf3c.bend"), "sf3c.bend")
    body, _ = cycgen.reuse(text, open("sf3.bend").read(), "F3", {"KS": "GK", "KD": "GK"})
    hdr = cycgen.blocks(text)[0]
    hdr = hdr[:hdr.index("import Base")].rstrip("\n") + "\n# On fviewc's cyclic list: floopc's steps (Flc.), the views on cy(d, rs,\n# E); what is the same as in sf3.bend is sf3's (F3.). python3 gen_sf3.py c\n" + hdr[hdr.index("import Base"):].replace("import ./sf2.bend as F2\n", "import ./sf2.bend as F2\nimport ./sf3.bend as F3\n")
    print((hdr + body).rstrip("\n"))
