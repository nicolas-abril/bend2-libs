# Generates lcr2.bend (the rounds' invariant, measure, ch_rounds and chain):
# python3 gen_lcr2.py
import sys

# the rounds' constants: the mode, the input, the depth, lim, Q, the output,
# the marks' l and depth (lrg's m, e0), the views' weight B, ch_res's fuel
GP = "+K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Vq, +fuel: Nat"
GV = "K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel"
GH = "+hk: {R4.isok(K) == True{} : Bool}, +hB0: {Nat.is_lt(0n, B) == True{} : Bool}"
GHV = "hk, hB0"
CRV = "K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq"
OBX = "obn(out, Wb, Q)"
VRP = f"z, e, lim, Q, ml, e0, Pv, Q6, e32, {OBX}, B"
O = "Pk.lenn(out)"
T = "True{}"
F = "False{}"


def CRI(cz):
  return f"CRI({cz}, {CRV})"


def RR(cz, h):
  return f"RR({cz}, {h}, {GV})"


def RRX(cr, mo, fo):
  return f"RRX({cr}, {mo}, {fo}, {GV})"


def MES(cz):
  return f"mes({cz}, z, e, out, B)"


def CRZ(cz, h):
  return f"crz({cz}, z, e, ml, e0, {h})"


def FIN(cz):
  return f"fin({cz})"


def HITR(cz):
  return f"hitr({cz}, z, e, lim, ml, e0)"


def VR(I, N, eof, base, stop, vds, hd="False{}"):
  """hd: the views' head is the first view (its VX's hP1 is or(hd, 0 < Sx))"""
  return f"VR<{VRP}, {hd}, {I}, {N}, {eof}, {base}, {stop}, {vds}, Tq>"


def VRI(I, N, eof, base, stop, vds, hd="False{}"):
  """inside VR's type: its own index ob"""
  return VR(I, N, eof, base, stop, vds, hd).replace(OBX, "ob")


def VS(vds):
  return f"Lrg.vsxs(z, {vds}, ml, e0)"


def MV(vds):
  return f"mesv(B, {vds})"


CZF = ["w", "j", "d", "I", "N", "n", "eof", "P", "v", "base", "stop", "G", "m", "son", "vds"]


def CZ(**kw):
  return "Cz{" + ", ".join(kw.get(f, f) for f in CZF) + "}"


CZP = "Cz{" + ", ".join("+" + f for f in CZF) + "}"
CVF = CZF[:13]
CVP = "+w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat"
CVV = ", ".join(CVF)


def CWX(w="w", d="d", I="I", N="N", n="n"):
  return f"Lcw2.chw({w}, {d}, z, {I}, {N}, {n}, e)"


CW_ = CWX()
KV1 = "K, d, z, I, N, n, eof, e, lim, Q, out, Wb"
HY = "Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop)"
CRH = f"+hy: {HY}, +hcw: Lw.CW(j, {CW_}, {CW_}, {CW_}, {KV1}, G, m), +hsk: {{Lp.stk({CW_}) == False{{}} : Bool}}, +hnf: {{Lnf.nfc({CW_}) == True{{}} : Bool}}"
CRHV = "hy, hcw, hsk, hnf"
HDN = f"+hdn: {{Lp.dn(C.place({CW_}, base), stop) == True{{}} : Bool}}"
# the next view
I2 = "Nat.add(I, Sx)"
A2 = f"Arr.AR.toArr(Pk.packr(d2, Wp.win(z, {I2}, N2)))"
VWA = f"C.Vw{{{A2}, n2, inb2, eof2, stop2}}"
HY2 = f"Lp.HY(d2, z, {I2}, N2, n2, eof2, e, lim, Q, P2, vv2, inb2, stop2)"
HYK = f"Lp.HY(d2, z, {I2}, N2, n2, eof2, e, lim, Q, P2, vv2, inb2, key)"
NVF = [("inb2", "U32"), ("Sx", "Nat"), ("hs", "{U32.to_nat((inb2 - base : U32)) == Sx : Nat}"),
       ("hib", "{Nat.is_lt(U32.to_nat(inb2), U32.to_nat(base)) == False{} : Bool}"),
       ("hst", "{stop == (inb2 << 3n : U32) : U32}"), ("hSN", "{Nat.is_lt(Sx, 1n+N) == True{} : Bool}"),
       ("hr", "{Bool.or(eof, Bool.not(Nat.is_lt(N, Nat.add(Nat.add(3n, Sx), 1024n)))) == True{} : Bool}"),
       ("N2", "Nat"), ("d2", "Nat"), ("n2", "U32"), ("eof2", "Bool"),
       ("hN", "{Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}"), ("he", "Lv.EOK(eof, eof2, N, Sx, N2)"),
       ("P2", "Nat"), ("vv2", "Nat"), ("stop2", "U32"), ("hy2", HY2),
       ("hB", "{Nat.is_lt(Nat.add(4n+N2, @OB@), B) == True{} : Bool}")]
NVP = ", ".join(f"+{a}: {t}" for a, t in NVF).replace("@OB@", OBX)
NVT = ", ".join(f"{a}: {t}" for a, t in NVF).replace("@OB@", "ob")
NVB = ", ".join(f"+{a}" for a, t in NVF)
NVV = ", ".join(a for a, t in NVF)
# lcw2's view change, positionally
LVV = "inb2, Sx, hs, hib, hst, hSN, hr, hk, N2, d2, n2, eof2, hN, he"
KV2 = f"K, d2, z, {I2}, N2, n2, eof2, e, lim, Q, out, Wb"
VSX = "Lrg.vsx(z, vd2, ml, e0)"
VT = VS("vt")
SNONE = f"C.SNone{{{VWA}}}"
L0 = "L0"


def MSO(son, m, L):
  return f"mso({son}, {m}, {O}, {L})"


def nest(names, body, ind, h="h"):
  s = ""
  for i, k in enumerate(names[:-1]):
    nxt = names[-1] if i == len(names) - 2 else f"{h}{i+1}"
    cur = h if i == 0 else f"{h}{i}"
    s += " " * ind + f"match {cur}:\n" + " " * (ind + 2) + f"case (+{k}, +{nxt}):\n"
    ind += 4
  return s + " " * ind + body + "\n"


o = []
o.append(r"""# The rounds' invariant, measure, ch_rounds and chain (PAR-PLAN.md 10,
# step 6). Written by gen_lcr2.py.
# A Cr between rounds is crz(cz) of data Cz: the chain (lcw2's Cw), its
# view, history G and measure m, whether it is under way to the view's stop
# (son: the rest starts with SOn{stop}), and the views left as lrg's Vd
# (the rest is their vsxs). CRI: HY at the view's base and stop, CW, not
# stk, nfc, done at the stop unless son, and VR: the views left, each
# related to the one before (lcw2's view change, HY at its stop and key,
# 4 + N2 + |out| < B), empty SNone views skipped. The measure mes: B a view
# left, and at SOn 1 + (m + |out|) - (cps + |G|) (lcr1's LOW, CWM, SUBP).
# ROUND: from CRI, a round gives CRI again and the measure falls, or no
# view is left (fin); the hit (ch_hit True) is the hypothesis hh. ROUNDS,
# CHAIN: n rounds (C.ch_rounds, C.chain) by induction on n, the measure
# never up, and down unless n = 0 or fin.
import Base
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../deflate/proof/wput.bend as Wp
import ../../../deflate/proof/reader.bend as Rd
import ../../../deflate/proof/wrun.bend as Wr
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../chain.bend as C
import ./lround.bend as Lr
import ./lplace.bend as Lp
import ./ladvn.bend as Ladvn
import ./lnfl.bend as Lnf
import ./lview.bend as Lv
import ./lswp2.bend as Lsw2
import ./lwin.bend as Lw
import ./lcw1.bend as Lcw1
import ./lcw2.bend as Lcw2
import ./lcr1.bend as Lcr1
import ./lgr.bend as Lg1
import ./lrg.bend as Lrg

# The rest of a round's views
# ---------------------------

# an empty SNone view
def ZE(s: C.Sx) -> Data:
  match s:
    case C.SNone{vw}:
      match vw:
        case C.Vw{a, +n2, +inb, eof2, +stop2}:
          {U32.is_eq(n2, 0) == True{} : Bool}
    case C.SOn{+st}:
      {False{} == True{} : Bool}
    case C.SGot{vw, x, +key}:
      {False{} == True{} : Bool}

# an SGot view with its fields
def SGE(s: C.Sx, -A: Array<U32>, +n2: U32, +inb2: U32, +eof2: Bool, +stop2: U32, +key: U32) -> Data:
  match s:
    case C.SNone{vw}:
      {False{} == True{} : Bool}
    case C.SOn{+st}:
      {False{} == True{} : Bool}
    case C.SGot{vw, x, +k}:
      Sigma<&2, &2, {vw == C.Vw{A, n2, inb2, eof2, stop2} : C.Vw}, _ => {k == key : U32}>

""")
o.append("""# Exported: lrg's VN facts of a view I2 = I + Sx whose spec_go runs (0 <
# Sx unless it is the first view, hd), its region's EV at the regions' lim
# pl_lim(e0), at most the chain's lim (hLL: run.bend's chain runs at
# pl_lim(1 + E0), its regions at pl_lim(E0))
type VX<-z: List<&2, U32>, -Q: Nat, -lim: U32, -e0: Nat, -m: Nat, -P: Nat, -Q6: Nat, -e32: Nat, -hd: Bool, -I2: Nat, -Sx: Nat, -N2: Nat, -n2: U32, -d2: Nat, -k2: U32, -inb2: U32> is Data:
  VX{hP1: {Bool.or(hd, Nat.is_lt(0n, Sx)) == True{} : Bool}, hX2: {Nat.is_lt(Rd.e8(U32.to_nat(inb2)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}, hK2: {Nat.is_lt(U32.to_nat(U32.shrn(k2, 3n)), N2) == True{} : Bool},
     hE2: {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(inb2), N2)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}, hS2: {Nat.is_lt(Nat.add(Rd.e8(Nat.add(Sx, N2)), 64n), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
     ev2: Lg1.EV<z, I2, N2, n2, d2, Q, C.pl_lim(e0), e0, m, P, Q6>, h6: {Nat.is_lt(6n+d2, 32n) == True{} : Bool}, hEd: {Nat.is_lt(Wr.ew(8n, False{}, N2), Lk.Bd(d2)) == True{} : Bool},
     hLL: {U32.is_lt(lim, C.pl_lim(e0)) == False{} : Bool}}

# Exported: VX if ok2 (spec_go runs), nothing otherwise
def OX(+hd: Bool, +ok2: Bool, +z: List<&2, U32>, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +e32: Nat, +I2: Nat, +Sx: Nat, +N2: Nat, +n2: U32, +d2: Nat, +k2: U32, +inb2: U32) -> Data:
  match ok2:
    case True{}:
      VX<z, Q, lim, e0, m, P, Q6, e32, hd, I2, Sx, N2, n2, d2, k2, inb2>
    case False{}:
      {False{} == False{} : Bool}

""")
o.append("""# Exported: the bound the views' weight B is over (hB): the output's
# length and what of Q the bytes taken before (Wb) leave, so that a hit's
# junk J (out' = rev(J) ++ out, Wb' = Wb ++ J, |Wb| + |J| <= Q) keeps it
def obn(+out: List<&2, U32>, +Wb: List<&2, U32>, +Q: Nat) -> Nat:
  Nat.add(Pk.lenn(out), Nat.sub(Q, Pk.lenn(Wb)))

# Exported: hB for the output alone
def OBW(+N2: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +Q: Nat, +B: Nat, +h: {Nat.is_lt(Nat.add(4n+N2, obn(out, Wb, Q)), B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(4n+N2, Pk.lenn(out)), B) == True{} : Bool}:
  Nt.le.lt(Nat.add(4n+N2, Pk.lenn(out)), Nat.add(4n+N2, obn(out, Wb, Q)), B, Nt.le.add3(4n+N2, Pk.lenn(out), Nat.sub(Q, Pk.lenn(Wb))), h)

""")
o.append(f"""# Exported: a view as the chain is at it (I, N, eof, base, stop)
type Vq is Data:
  Vq{{I: Nat, N: Nat, eof: Bool, base: U32, stop: U32}}

# Exported: the views vds left after the view [I, I + N) (eof, base, stop):
# none (RE), an empty SNone view (RZ), or a view in the input whose region is
# SNone (RN) or SGot (RG), related to the one before as lcw2's rounds take it.
# Each carries its Vd's fields (hvd: the round's stop2 is the Vd's vs, the
# view's own stop, which its region keeps; vs2 is the Vd's stop, where its
# spec_go's segment ends) and, if its spec_go runs (ok2), lrg's VN facts
# (vx: VX), so that VR gives lrg's VC (lvr's VRC); RZ's view has ok False
# (lrg's VZ). hd: the head of vds is the first view a chain meets (lfst's
# FIRST: Sx = 0 there); the views after a view are at hd False. Tq: the
# view the chain is at once every view is gone (RE: the last view's own),
# so a batch's rounds end at a view known before (its last in the input)
type VR<-z: List<&2, U32>, -e: Nat, -lim: U32, -Q: Nat, -ml: Nat, -e0: Nat, -Pv: Nat, -Q6: Nat, -e32: Nat, -ob: Nat, -B: Nat, -hd: Bool, -I: Nat, -N: Nat, -eof: Bool, -base: U32, -stop: U32, -vds: List<&2, Lrg.Vd>, -Tq: Vq> is Data:
  RE{{ev: {{vds == [] : List<&2, Lrg.Vd>}}, et: {{Vq{{I, N, eof, base, stop}} == Tq : Vq}}}}
  RZ{{vd2: Lrg.Vd, vt: List<&2, Lrg.Vd>, ev: {{vds == Con{{vd2, vt}} : List<&2, Lrg.Vd>}}, hz: ZE({VSX}), pv: {VRI("I", "N", "eof", "base", "stop", "vt", "hd")}, zI: Nat, zN: Nat, zn: U32, zd: Nat, zk: U32, zinb: U32, zeof: Bool, zvs: U32, zstop: U32, hvd: {{vd2 == Lrg.Vd{{zI, zN, zn, zd, False{{}}, zk, zinb, zeof, zvs, zstop}} : Lrg.Vd}}}}
  RN{{vd2: Lrg.Vd, vt: List<&2, Lrg.Vd>, ev: {{vds == Con{{vd2, vt}} : List<&2, Lrg.Vd>}}, {NVT}, hsx: {{{VSX} == {SNONE} : C.Sx}}, hne: {{U32.is_eq(n2, 0) == False{{}} : Bool}}, pv: {VRI(I2, "N2", "eof2", "inb2", "stop2", "vt")}, ok2: Bool, k2: U32, vs2: U32, hvd: {{vd2 == Lrg.Vd{{{I2}, N2, n2, d2, ok2, k2, inb2, eof2, stop2, vs2}} : Lrg.Vd}}, vx: OX(hd, ok2, z, Q, lim, e0, ml, Pv, Q6, e32, {I2}, Sx, N2, n2, d2, k2, inb2)}}
  RG{{vd2: Lrg.Vd, vt: List<&2, Lrg.Vd>, ev: {{vds == Con{{vd2, vt}} : List<&2, Lrg.Vd>}}, {NVT}, key: U32, hyk: {HYK}, hsg: SGE({VSX}, {A2}, n2, inb2, eof2, stop2, key), pv: {VRI(I2, "N2", "eof2", "inb2", "stop2", "vt")}, ok2: Bool, k2: U32, vs2: U32, hvd: {{vd2 == Lrg.Vd{{{I2}, N2, n2, d2, ok2, k2, inb2, eof2, stop2, vs2}} : Lrg.Vd}}, vx: OX(hd, ok2, z, Q, lim, e0, ml, Pv, Q6, e32, {I2}, Sx, N2, n2, d2, k2, inb2)}}

# The state
# ---------

# Exported: a Cr between rounds as data
type Cz is Data:
  Cz{{w: Lcw2.Cw, j: Bool, d: Nat, I: Nat, N: Nat, n: U32, eof: Bool, P: Nat, v: Nat, base: U32, stop: U32, G: List<&2, U32>, m: Nat, son: Bool, vds: List<&2, Lrg.Vd>}}

def rst(+son: Bool, +stop: U32, t: List<&1, C.Sx>) -> List<&1, C.Sx>:
  match son:
    case True{{}}:
      Con{{C.SOn{{stop}}, t}}
    case False{{}}:
      t

# Exported: its Cr
def crz(+cz: Cz, +z: List<&2, U32>, +e: Nat, +ml: Nat, +e0: Nat, +h: Bool) -> C.Cr:
  match cz:
    case {CZP}:
      C.Cr{{{CW_}, base, rst(son, stop, {VS("vds")}), h}}

# the views' part of the measure
def mesv(+B: Nat, +vs: List<&2, Lrg.Vd>) -> Nat:
  match vs:
    case Nil{{}}:
      0n
    case Con{{+x, +t}}:
      Nat.add(B, mesv(B, t))

# SOn's part
def mso(+son: Bool, +m: Nat, +o: Nat, +L: Nat) -> Nat:
  match son:
    case True{{}}:
      1n+Nat.sub(Nat.add(m, o), L)
    case False{{}}:
      0n

# Exported: the measure
def mes(+cz: Cz, +z: List<&2, U32>, +e: Nat, +out: List<&2, U32>, +B: Nat) -> Nat:
  match cz:
    case {CZP}:
      Nat.add({MSO("son", "m", f"Nat.add(Lr.cps({CW_}), Pk.lenn(G))")}, {MV("vds")})

# Exported: no view left
def fin(+cz: Cz) -> Bool:
  match cz:
    case {CZP}:
      match son:
        case True{{}}:
          False{{}}
        case False{{}}:
          match vds:
            case Nil{{}}:
              True{{}}
            case Con{{+x, +t}}:
              False{{}}

# the round at s is a hit (ch_hit True)
def hitv(s: C.Sx, c: C.Ch, +base: U32, +lim: U32, +e: Nat) -> Bool:
  match s:
    case C.SNone{{vw}}:
      False{{}}
    case C.SOn{{+st}}:
      False{{}}
    case C.SGot{{vw, x, +key}}:
      match vw:
        case C.Vw{{a, +n2, +inb, eof2, +stop2}}:
          Lsw2.hitf(C.adv(1n, C.adv_go(C.place(C.swap(c, a, n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb), key)

# Exported: the next round is a hit
def hitr(+cz: Cz, +z: List<&2, U32>, +e: Nat, +lim: U32, +ml: Nat, +e0: Nat) -> Bool:
  match cz:
    case {CZP}:
      match son:
        case True{{}}:
          False{{}}
        case False{{}}:
          match vds:
            case Nil{{}}:
              False{{}}
            case Con{{+vd2, +vt}}:
              hitv({VSX}, {CW_}, base, lim, e)

# Exported: the invariant
def CRI(+cz: Cz, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Vq) -> Data:
  match cz:
    case {CZP}:
      Sigma<&2, &2, {HY}, _ => Sigma<&2, &2, Lw.CW(j, {CW_}, {CW_}, {CW_}, {KV1}, G, m), _ => Sigma<&2, &2, {{Lp.stk({CW_}) == False{{}} : Bool}}, _ => Sigma<&2, &2, {{Lnf.nfc({CW_}) == True{{}} : Bool}}, _ =>
      Sigma<&2, &2, {{Bool.or(son, Lp.dn(C.place({CW_}, base), stop)) == True{{}} : Bool}}, _ => {VR("I", "N", "eof", "base", "stop", "vds")}>>>>>

# Exported: a round from cr (measure mo, fin fo) gives some cz2 with CRI,
# the measure not up, and down unless fo
def RRX(-cr: C.Cr, +mo: Nat, +fo: Bool, {GP}) -> Data:
  Sigma<&2, &2, Cz, cz2 => Sigma<&2, &2, Bool, h2 => Sigma<&2, &2, {{C.ch_round(cr, fuel, lim, e) == {CRZ("cz2", "h2")} : C.Cr}}, _ => Sigma<&2, &2, {CRI("cz2")}, _ =>
  Sigma<&2, &2, {{Nat.is_lt(mo, {MES("cz2")}) == False{{}} : Bool}}, _ => {{Bool.or(fo, Nat.is_lt({MES("cz2")}, mo)) == True{{}} : Bool}}>>>>>

# Exported: the round from cz
def RR(+cz: Cz, +h: Bool, {GP}) -> Data:
  RRX({CRZ("cz", "h")}, {MES("cz")}, {FIN("cz")}, {GV})

""")
# DNG
o.append(f"""# The step's outcome
# ------------------

# a chain not done is going on
def DNG(+w: Lcw2.Cw, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +base: U32, +stop: U32, +h: {{Lp.dn(C.place({CW_}, base), stop) == False{{}} : Bool}}) -> {{Ladvn.pgo({CW_}) == True{{}} : Bool}}:
  Lcr1.DNX(Ladvn.pgo({CW_}), Bool.and(Ladvn.pat({CW_}), U32.is_le(stop, Ladvn.pq({CW_}, base))), (%Ladvn.PLG({CW_}, base) : {{Lp.dn(_, stop) == False{{}} : Bool}}; h))

""")
VWP = "+d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32"
VWV = "d, I, N, n, eof, P, v, base, stop"


def CZ2(son):
  return f"Cz{{w2, j2, d, I, N, n, eof, P, v, base, stop, G2, m2, {son}, vt}}"


def MSO2(son):
  return MSO(son, "m2", f"Nat.add(Lr.cps({CWX('w2')}), Pk.lenn(G2))")


def SRT(p, c0):
  return (f"Sigma<&2, &2, Lcw2.Cw, w2 => Sigma<&2, &2, Bool, j2 => Sigma<&2, &2, List<&2, U32>, G2 => Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, Bool, son2 => Sigma<&2, &2, Bool, h2 => "
          f"Sigma<&2, &2, {{C.ch_if(Lp.dn({p}, stop), Lp.pc({p}), base, stop, {VT}) == {CRZ(CZ2('son2'), 'h2')} : C.Cr}}, _ => Sigma<&2, &2, {CRI(CZ2('son2'))}, _ => "
          f"Sigma<&2, &2, {{Nat.is_lt({MSO2('son2')}, 1n+Nat.add(4n+N, {O})) == True{{}} : Bool}}, _ => {{Nat.is_lt({MSO2('son2')}, 1n+Nat.sub(Nat.add(m0, {O}), {c0})) == True{{}} : Bool}}>>>>>>>>>")


HOR = f"{{Bool.or(Lp.dn(p, stop), Nat.is_lt(Nat.add(m2, {L0}), Nat.add(m0, Nat.add(Lr.cps(Lp.pc(p)), Pk.lenn(G2))))) == True{{}} : Bool}}"
W2 = CWX("w2")
L2 = f"Nat.add(Lr.cps({W2}), Pk.lenn(G2))"
SVP = f"+hy: {HY}, +G0: List<&2, U32>, +m0: Nat, +vt: List<&2, Lrg.Vd>, +vr: {VR('I', 'N', 'eof', 'base', 'stop', 'vt')}"
SVV = "hy, G0, m0, vt, vr"


def EQB(b, son):
  return (f"(%Equal.sym(Bool, Lp.dn(p, stop), {b}, eb) : {{C.ch_if(_, Lp.pc(p), base, stop, {VT}) == {CRZ(CZ2(son), son)} : C.Cr}}; "
          f"(%Equal.sym(C.Ch, Lp.pc(p), {W2}, ec) : {{C.ch_if({b}, _, base, stop, {VT}) == {CRZ(CZ2(son), son)} : C.Cr}}; {{==}}))")


CW3 = f"(%ec : Lw.CW(j2, _, _, _, {KV1}, G2, m2); hcw2)"
SK3 = "(%ec : {Lp.stk(_) == False{} : Bool}; hsk2)"
NF3 = "(%ec : {Lnf.nfc(_) == True{} : Bool}; hnf)"
o.append(f"""def STEPB(+b: Bool, -p: C.Pp, +L0: Nat, {GP}, {GH}, {VWP}, {SVP}, +eb: {{Lp.dn(p, stop) == b : Bool}}, +G2: List<&2, U32>, +m2: Nat, +j2: Bool, +hcw2: Lw.CW(j2, Lp.pc(p), Lp.pc(p), Lp.pc(p), {KV1}, G2, m2), +hsk2: {{Lp.stk(Lp.pc(p)) == False{{}} : Bool}}, +hpe: {{p == C.place(Lp.pc(p), base) : C.Pp}}, +hor: {HOR}, +hnf: {{Lnf.nfc(Lp.pc(p)) == True{{}} : Bool}}, +r: Sigma<&2, &2, Lcw2.Cw, w2 => {{Lp.pc(p) == {W2} : C.Ch}}>) -> {SRT("p", "L0")}:
  match b:
    case True{{}}:
      match r:
        case (+w2, +ec):
          (w2, (j2, (G2, (m2, (False{{}}, (False{{}}, ({EQB(T, F)}, ((hy, ({CW3}, ({SK3}, ({NF3}, ((%ec : {{Lp.dn(C.place(_, base), stop) == True{{}} : Bool}}; (%hpe : {{Lp.dn(_, stop) == True{{}} : Bool}}; eb)), vr))))), ({{==}}, {{==}})))))))))
    case False{{}}:
      match r:
        case (+w2, +ec):
          +hg = DNG(w2, d, z, I, N, n, e, base, stop, (%ec : {{Lp.dn(C.place(_, base), stop) == False{{}} : Bool}}; (%hpe : {{Lp.dn(_, stop) == False{{}} : Bool}}; eb)))
          +hL = Lcr1.LOW(j2, {W2}, {KV1}, G2, m2, {CW3}, hg)
          +hmb = Lcr1.CWM(j2, {W2}, {KV1}, G2, m2, hk, {CW3})
          +i1 = Nt.le.lt(Nat.sub(Nat.add(m2, {O}), {L2}), Nat.add(m2, {O}), Nat.add(4n+N, {O}), Lcr1.SUBLE(Nat.add(m2, {O}), {L2}), Nt.lt.add2(m2, 4n+N, {O}, {O}, hmb, Nt.le.refl({O})))
          +i2 = Lcr1.SUBP(m2, m0, {O}, {L0}, {L2}, hL, (%ec : {{Nat.is_lt(Nat.add(m2, {L0}), Nat.add(m0, Nat.add(Lr.cps(_), Pk.lenn(G2)))) == True{{}} : Bool}}; (%eb : {{Bool.or(_, Nat.is_lt(Nat.add(m2, {L0}), Nat.add(m0, Nat.add(Lr.cps(Lp.pc(p)), Pk.lenn(G2))))) == True{{}} : Bool}}; hor)))
          (w2, (j2, (G2, (m2, (True{{}}, (True{{}}, ({EQB(F, T)}, ((hy, ({CW3}, ({SK3}, ({NF3}, ({{==}}, vr))))), (i1, i2)))))))))

# Exported: after a step p from c0 to the view's stop: the next state, with
# CRI; its SOn part at most 4 + N + |out|, and below c0's
def STEPR(p: C.Pp, p2: C.Pp, +ep: {{p == p2 : C.Pp}}, -c0: C.Ch, {GP}, {GH}, {VWP}, {SVP}, +L0: Nat, +hL0: {{Nat.add(Lr.cps(c0), Pk.lenn(G0)) == L0 : Nat}}, +aqw: Lcw1.AQW(p, c0, {KV1}, base, stop, G0, m0), +hnf: {{Lnf.nfc(Lp.pc(p)) == True{{}} : Bool}}) -> {SRT("p", "L0")}:
{nest(["G2", "m2", "j2", "hcw2", "hsk2", "hpe", "hor"], f"STEPB(Lp.dn(p2, stop), p, L0, {GV}, {GHV}, {VWV}, {SVV}, Equal.cong(C.Pp, Bool, q => Lp.dn(q, stop), p, p2, ep), G2, m2, j2, hcw2, hsk2, hpe, (%hL0 : {{Bool.or(Lp.dn(p, stop), Nat.is_lt(Nat.add(m2, _), Nat.add(m0, Nat.add(Lr.cps(Lp.pc(p)), Pk.lenn(G2))))) == True{{}} : Bool}}; hor), hnf, Lcw2.CWD(j2, Lp.pc(p), {KV1}, G2, m2, hk, hcw2))", 2, "aqw")}
""")
# SOn
VTS = VS("vds")
PS = f"C.adv(1n, C.adv_go(C.place({CW_}, base), stop), lim, e, stop, base)"
CRSON = f"C.Cr{{{CW_}, base, Con{{C.SOn{{stop}}, {VTS}}}, h}}"
EQS = f"{{C.ch_round({CRSON}, fuel, lim, e) == C.ch_if(Lp.dn({PS}, stop), Lp.pc({PS}), base, stop, {VTS}) : C.Cr}}"
RSONT = f"Sigma<&2, &2, {EQS}, _ => Sigma<&2, &2, Lcw1.AQW({PS}, {CW_}, {KV1}, base, stop, G, m), _ => {{Lnf.nfc(Lp.pc({PS})) == True{{}} : Bool}}>>"
VRC = VR("I", "N", "eof", "base", "stop", "vds")


def SRTI(p, c0, view, G0, m0, vt):
  """SRT at given arguments: the view's names substituted"""
  s = SRT(p, c0)
  return s


CZS = CZ(son=T)
CZ2S = "Cz{w2, j2, d, I, N, n, eof, P, v, base, stop, G2, m2, son2, vds}"
MSOT = MSO(T, "m", f"Nat.add(Lr.cps({CW_}), Pk.lenn(G))")
MSOS2 = MSO("son2", "m2", f"Nat.add(Lr.cps({W2}), Pk.lenn(G2))")
# STEPR's result at the SOn round: vt = vds, G0 = G, m0 = m, c0 = the chain
SRS = (f"Sigma<&2, &2, Lcw2.Cw, w2 => Sigma<&2, &2, Bool, j2 => Sigma<&2, &2, List<&2, U32>, G2 => Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, Bool, son2 => Sigma<&2, &2, Bool, h2 => "
       f"Sigma<&2, &2, {{C.ch_if(Lp.dn({PS}, stop), Lp.pc({PS}), base, stop, {VTS}) == {CRZ(CZ2S, 'h2')} : C.Cr}}, _ => Sigma<&2, &2, {CRI(CZ2S)}, _ => "
       f"Sigma<&2, &2, {{Nat.is_lt({MSOS2}, 1n+Nat.add(4n+N, {O})) == True{{}} : Bool}}, _ => {{Nat.is_lt({MSOS2}, 1n+Nat.sub(Nat.add(m, {O}), Nat.add(Lr.cps({CW_}), Pk.lenn(G)))) == True{{}} : Bool}}>>>>>>>>>")
LTS = f"Nt.lt.add2({MSOS2}, {MSOT}, {MV('vds')}, {MV('vds')}, hii, Nt.le.refl({MV('vds')}))"
o.append(f"""# The rounds
# ----------

def RSO2({GP}, {GH}, {CVP}, +vds: List<&2, Lrg.Vd>, +h: Bool, +eq: {EQS}, +sr: {SRS}) -> {RR(CZS, "h")}:
{nest(["w2", "j2", "G2", "m2", "son2", "h2", "eq2", "cri2", "hi", "hii"], f"({CZ2S}, (h2, (Equal.trans(C.Cr, C.ch_round({CRSON}, fuel, lim, e), C.ch_if(Lp.dn({PS}, stop), Lp.pc({PS}), base, stop, {VTS}), {CRZ(CZ2S, 'h2')}, eq, eq2), (cri2, (Lcr1.LTLE({MES(CZ2S)}, {MES(CZS)}, {LTS}), {LTS})))))", 2, "sr")}
def RSO1({GP}, {GH}, {CVP}, +vds: List<&2, Lrg.Vd>, {CRH}, +vr: {VRC}, +h: Bool, +r: {RSONT}) -> {RR(CZS, "h")}:
  match r:
    case (+eq, +r1):
      match r1:
        case (+aqw, +nf2):
          RSO2({GV}, {GHV}, {CVV}, vds, h, eq, STEPR({PS}, {PS}, {{==}}, {CW_}, {GV}, {GHV}, d, I, N, n, eof, P, v, base, stop, hy, G, m, vds, vr, Nat.add(Lr.cps({CW_}), Pk.lenn(G)), {{==}}, aqw, nf2))

# Exported: the round at SOn
def RSO({GP}, {GH}, {CVP}, +vds: List<&2, Lrg.Vd>, {CRH}, +vr: {VRC}, +h: Bool) -> {RR(CZS, "h")}:
  RSO1({GV}, {GHV}, {CVV}, vds, {CRHV}, vr, h, Lcw2.RSONW(j, {CW_}, {KV1}, P, v, base, stop, hy, G, m, hk, hcw, hsk, hnf, {VTS}, h, fuel))

""")
# SNone, not empty
SWN = f"C.swap({CW_}, {A2}, n2, (inb2 - base : U32), eof2)"
PN = f"C.adv(1n, C.adv_go(C.place({SWN}, inb2), stop2), lim, e, stop2, inb2)"
CRN = f"C.Cr{{{CW_}, base, Con{{{SNONE}, {VT}}}, h}}"
EQN = f"{{C.ch_round({CRN}, fuel, lim, e) == C.ch_if(Lp.dn({PN}, stop2), Lp.pc({PN}), inb2, stop2, {VT}) : C.Cr}}"
RNONET = (f"Sigma<&2, &2, {EQN}, _ => Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {{Nat.is_lt(m2, 4n+N2) == True{{}} : Bool}}, _ => "
          f"Sigma<&2, &2, Lcw1.AQW({PN}, {SWN}, {KV2}, inb2, stop2, G, m2), _ => {{Lnf.nfc(Lp.pc({PN})) == True{{}} : Bool}}>>>>")
CZ2N = f"Cz{{w2, j2, d2, {I2}, N2, n2, eof2, P2, vv2, inb2, stop2, G2, m2, son2, vt}}"


def SRV(p, c0, G0, m0):
  """STEPR's result in the next view"""
  return (f"Sigma<&2, &2, Lcw2.Cw, w2 => Sigma<&2, &2, Bool, j2 => Sigma<&2, &2, List<&2, U32>, G2 => Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, Bool, son2 => Sigma<&2, &2, Bool, h2 => "
          f"Sigma<&2, &2, {{C.ch_if(Lp.dn({p}, stop2), Lp.pc({p}), inb2, stop2, {VT}) == {CRZ(CZ2N, 'h2')} : C.Cr}}, _ => Sigma<&2, &2, {CRI(CZ2N)}, _ => "
          f"Sigma<&2, &2, {{Nat.is_lt({MSO2N}, 1n+Nat.add(4n+N2, {O})) == True{{}} : Bool}}, _ => {{Nat.is_lt({MSO2N}, 1n+Nat.sub(Nat.add({m0}, {O}), Nat.add(Lr.cps({c0}), Pk.lenn({G0})))) == True{{}} : Bool}}>>>>>>>>>")


MSO2N = MSO("son2", "m2", f"Nat.add(Lr.cps({CWX('w2', 'd2', I2, 'N2', 'n2')}), Pk.lenn(G2))")
MOV = f"Nat.add(B, {MV('vt')})"
LTN = f"Nt.lt.add2({MSO2N}, B, {MV('vt')}, {MV('vt')}, Nt.le.lt({MSO2N}, Nat.add(4n+N2, {O}), B, hi, OBW(N2, out, Wb, Q, B, hB)), Nt.le.refl({MV('vt')}))"
PKN = f"({CZ2N}, (h2, (Equal.trans(C.Cr, C.ch_round(CR0, fuel, lim, e), MID, {CRZ(CZ2N, 'h2')}, EQ0, eq2), (cri2, (Lcr1.LTLE({MES(CZ2N)}, {MOV}, {LTN}), {LTN})))))"
o.append(f"""def RN3({GP}, {GH}, {CVP}, +vt: List<&2, Lrg.Vd>, {NVP}, +h: Bool, +m2s: Nat, +eq: {EQN}, +sr: {SRV(PN, SWN, "G", "m2s")}) -> {RRX(CRN, MOV, F)}:
{nest(["w2", "j2", "G2", "m2", "son2", "h2", "eq2", "cri2", "hi", "hii"], PKN.replace("CR0", CRN).replace("MID", f"C.ch_if(Lp.dn({PN}, stop2), Lp.pc({PN}), inb2, stop2, {VT})").replace("EQ0", "eq"), 2, "sr")}
def RN2({GP}, {GH}, {CVP}, +vt: List<&2, Lrg.Vd>, {NVP}, +pv: {VR(I2, "N2", "eof2", "inb2", "stop2", "vt")}, +h: Bool, +r: {RNONET}) -> {RRX(CRN, MOV, F)}:
{nest(["eq", "m2s", "hm", "aqw", "nf2"], f"RN3({GV}, {GHV}, {CVV}, vt, {NVV}, h, m2s, eq, STEPR({PN}, {PN}, {{==}}, {SWN}, {GV}, {GHV}, d2, {I2}, N2, n2, eof2, P2, vv2, inb2, stop2, hy2, G, m2s, vt, pv, Nat.add(Lr.cps({SWN}), Pk.lenn(G)), {{==}}, aqw, nf2))", 2, "r")}
# Exported: the round at a view whose region is SNone, not empty
def RN1({GP}, {GH}, {CVP}, {CRH}, {HDN}, +vd2: Lrg.Vd, +vt: List<&2, Lrg.Vd>, {NVP}, +hsx: {{{VSX} == {SNONE} : C.Sx}}, +hne: {{U32.is_eq(n2, 0) == False{{}} : Bool}}, +pv: {VR(I2, "N2", "eof2", "inb2", "stop2", "vt")}, +h: Bool) -> {RRX(f"C.Cr{{{CW_}, base, Con{{{VSX}, {VT}}}, h}}", MOV, F)}:
  %Equal.sym(C.Sx, {VSX}, {SNONE}, hsx) : {RRX(f"C.Cr{{{CW_}, base, Con{{_, {VT}}}, h}}", MOV, F)}
  RN2({GV}, {GHV}, {CVV}, vt, {NVV}, pv, h, Lcw2.RNONEW(j, {CW_}, {KV1}, G, m, P, v, base, stop, hy, {LVV}, P2, vv2, stop2, hy2, hne, hcw, hdn, hnf, hsk, {VT}, h, fuel))

# the round at an empty SNone view
def ROUNDZ(s: C.Sx, +w: Lcw2.Cw, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +base: U32, +vt: List<&2, Lrg.Vd>, +ml: Nat, +e0: Nat, +h: Bool, +fuel: Nat, +lim: U32, +hz: ZE(s)) -> {{C.ch_round(C.Cr{{{CW_}, base, Con{{s, {VT}}}, h}}, fuel, lim, e) == C.Cr{{{CW_}, base, {VT}, False{{}}}} : C.Cr}}:
  match s:
    case C.SNone{{vw}}:
      match vw:
        case C.Vw{{a, +n2, +inb2, eof2, +stop2}}:
          Lcw2.EZERO({CW_}, a, n2, inb2, eof2, stop2, base, {VT}, h, fuel, lim, e, hz)
    case C.SOn{{+st}}:
      Nt.clash.ft({{C.ch_round(C.Cr{{{CW_}, base, Con{{C.SOn{{st}}, {VT}}}, h}}, fuel, lim, e) == C.Cr{{{CW_}, base, {VT}, False{{}}}} : C.Cr}}, hz)
    case C.SGot{{vw, x, +key}}:
      Nt.clash.ft({{C.ch_round(C.Cr{{{CW_}, base, Con{{C.SGot{{vw, x, key}}, {VT}}}, h}}, fuel, lim, e) == C.Cr{{{CW_}, base, {VT}, False{{}}}} : C.Cr}}, hz)

""")
# SGot, missed
SWG = SWN
P1 = f"C.adv(1n, C.adv_go(C.place({SWG}, inb2), key), lim, e, key, inb2)"
P2X = f"C.adv(1n, C.adv_go(C.place(Lp.pc({P1}), inb2), stop2), lim, e, stop2, inb2)"
SGOT = f"C.SGot{{{VWA}, x, key}}"
CRG = f"C.Cr{{{CW_}, base, Con{{{SGOT}, {VT}}}, h}}"
HIT = f"C.ch_hit(Lsw2.hitf({P1}, key), Lp.pc({P1}), x, n2, inb2, eof2, stop2, key, {VT}, fuel, lim, e)"
HIT0 = f"C.ch_hit(False{{}}, Lp.pc({P1}), x, n2, inb2, eof2, stop2, key, {VT}, fuel, lim, e)"
IFG = f"C.ch_if(Lp.dn({P2X}, stop2), Lp.pc({P2X}), inb2, stop2, {VT})"
EGT = f"{{C.ch_round({CRG}, fuel, lim, e) == {HIT} : C.Cr}}"
EMT = f"{{{HIT0} == {IFG} : C.Cr}}"
RGOTT = (f"Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {{Nat.is_lt(m2, 4n+N2) == True{{}} : Bool}}, _ => Sigma<&2, &2, Lcw1.AQW({P1}, {SWG}, {KV2}, inb2, key, G, m2), _ => {{Lnf.nfc(Lp.pc({P1})) == True{{}} : Bool}}>>>")
EQG = (f"Equal.trans(C.Cr, C.ch_round({CRG}, fuel, lim, e), {HIT}, {CRZ(CZ2N, 'h2')}, eg, Equal.trans(C.Cr, {HIT}, {HIT0}, {CRZ(CZ2N, 'h2')}, "
       f"Equal.cong(Bool, C.Cr, bb => C.ch_hit(bb, Lp.pc({P1}), x, n2, inb2, eof2, stop2, key, {VT}, fuel, lim, e), Lsw2.hitf({P1}, key), False{{}}, hnh2), "
       f"Equal.trans(C.Cr, {HIT0}, {IFG}, {CRZ(CZ2N, 'h2')}, em, eq2)))")
PKG = f"({CZ2N}, (h2, ({EQG}, (cri2, (Lcr1.LTLE({MES(CZ2N)}, {MOV}, {LTN}), {LTN})))))"
GVP = f"{GP}, {GH}, {CVP}, {CRH}, {HDN}, +vt: List<&2, Lrg.Vd>, {NVP}, +key: U32, +hyk: {HYK}, +pv: {VR(I2, 'N2', 'eof2', 'inb2', 'stop2', 'vt')}, +h: Bool"
GVV = f"{GV}, {GHV}, {CVV}, {CRHV}, hdn, vt, {NVV}, key, hyk, pv, h"
o.append(f"""def RG3(-x: C.Xs, {GVP}, +G1: List<&2, U32>, +m1: Nat, +hnh2: {{Lsw2.hitf({P1}, key) == False{{}} : Bool}}, +eg: {EGT}, +em: {EMT}, +sr: {SRV(P2X, f"Lp.pc({P1})", "G1", "m1")}) -> {RRX(CRG, MOV, F)}:
{nest(["w2", "j2", "G2", "m2", "son2", "h2", "eq2", "cri2", "hi", "hii"], PKG, 2, "sr")}
def RG2(-x: C.Xs, {GVP}, +hnh2: {{Lsw2.hitf({P1}, key) == False{{}} : Bool}}, +eg: {EGT}, +r: {RGOTT}) -> {RRX(CRG, MOV, F)}:
{nest(["m1s", "hm", "aqw1", "nf1"], nest(["G1", "m1", "j1", "hcw1", "hsk1", "hpe1", "hor1"], f"RG3(x, {GVV}, G1, m1, hnh2, eg, Lcw2.EMISS(Lp.pc({P1}), x, n2, inb2, eof2, stop2, key, {VT}, fuel, lim, e), STEPR({P2X}, {P2X}, {{==}}, Lp.pc({P1}), {GV}, {GHV}, d2, {I2}, N2, n2, eof2, P2, vv2, inb2, stop2, hy2, G1, m1, vt, pv, Nat.add(Lr.cps(Lp.pc({P1})), Pk.lenn(G1)), {{==}}, Lcw1.ONEW(j1, Lp.pc({P1}), {KV2}, P2, vv2, inb2, stop2, hy2, G1, m1, hcw1, hsk1), Lnf.NFA(Lp.pc({P1}), lim, e, stop2, inb2, nf1)))", 0, "aqw1").replace("\n", "\n" + " " * 14).rstrip() , 2, "r")}
def RG1(-x: C.Xs, {GVP}, +hnh2: {{Lsw2.hitf({P1}, key) == False{{}} : Bool}}) -> {RRX(CRG, MOV, F)}:
  RG2(x, {GVV}, hnh2, Lcw2.EGOT({CW_}, {A2}, n2, inb2, eof2, stop2, x, key, base, {VT}, h, fuel, lim, e), Lcw2.RGOTW(j, {CW_}, {KV1}, G, m, P, v, base, stop, hy, {LVV}, P2, vv2, key, hyk, hcw, hdn, hnf, hsk))

# Exported: the round at a view whose region is SGot, when it is not a hit
def ROUNDG(s: C.Sx, {GVP}, +hsg: SGE(s, {A2}, n2, inb2, eof2, stop2, key), +hnh: {{hitv(s, {CW_}, base, lim, e) == False{{}} : Bool}}) -> {RRX(f"C.Cr{{{CW_}, base, Con{{s, {VT}}}, h}}", MOV, F)}:
  match s:
    case C.SNone{{vw}}:
      Nt.clash.ft({RRX(f"C.Cr{{{CW_}, base, Con{{C.SNone{{vw}}, {VT}}}, h}}", MOV, F)}, hsg)
    case C.SOn{{+st}}:
      Nt.clash.ft({RRX(f"C.Cr{{{CW_}, base, Con{{C.SOn{{st}}, {VT}}}, h}}", MOV, F)}, hsg)
    case C.SGot{{vw, x, +k}}:
      match hsg:
        case (+evw, +ek):
          %Equal.sym(C.Vw, vw, {VWA}, evw) : {RRX(f"C.Cr{{{CW_}, base, Con{{C.SGot{{_, x, k}}, {VT}}}, h}}", MOV, F)}
          %Equal.sym(U32, k, key, ek) : {RRX(f"C.Cr{{{CW_}, base, Con{{C.SGot{{{VWA}, x, _}}, {VT}}}, h}}", MOV, F)}
          RG1(x, {GVV}, (%ek : {{hitv(C.SGot{{{VWA}, x, _}}, {CW_}, base, lim, e) == False{{}} : Bool}}; (%evw : {{hitv(C.SGot{{_, x, k}}, {CW_}, base, lim, e) == False{{}} : Bool}}; hnh)))

""")
# ROUNDN
CZF_ = CZ(son=F)


def REW(vds_to):
  return f"%Equal.sym(List<&2, Lrg.Vd>, vds, {vds_to}, ev) : {RR(CZ(son=F, vds='_'), 'h')}"


CRI0 = "(hy, (hcw, (hsk, (hnf, (hdn, VRX)))))"
LTZ = f"Nt.lt.add2(0n, B, {MV('vt')}, {MV('vt')}, hB0, Nt.le.refl({MV('vt')}))"
o.append(f"""# Exported: a round that is not a hit, from CRI
def ROUNDN(+cz: Cz, +h: Bool, {GP}, {GH}, +hnh: {{{HITR("cz")} == False{{}} : Bool}}, +cri: {CRI("cz")}) -> {RR("cz", "h")}:
  match cz:
    case {CZP}:
      match son:
        case True{{}}:
{nest(["hy", "hcw", "hsk", "hnf", "hdn", "vr"], f"RSO({GV}, {GHV}, {CVV}, vds, {CRHV}, vr, h)", 10, "cri").rstrip()}
        case False{{}}:
{nest(["hy", "hcw", "hsk", "hnf", "hdn", "vr"], "BODY", 10, "cri").rstrip()}
""")
BODY = f"""match vr:
      case RE{{+ev, +et}}:
        {REW("[]")}
        ({CZ(son=F, vds="[]")}, (False{{}}, ({{==}}, ({CRI0.replace("VRX", "RE{{==}, et}")}, (Lcr1.LTIRR({MES(CZ(son=F, vds="[]"))}), {{==}})))))
      case RZ{{+vd2, +vt, +ev, +hz, +pv, +zI, +zN, +zn, +zd, +zk, +zinb, +zeof, +zvs, +zstop, +hvd}}:
        {REW("Con{vd2, vt}")}
        ({CZ(son=F, vds="vt")}, (False{{}}, (ROUNDZ({VSX}, w, d, z, I, N, n, e, base, vt, ml, e0, h, fuel, lim, hz), ({CRI0.replace("VRX", "pv")}, (Lcr1.LTLE({MES(CZ(son=F, vds="vt"))}, {MES(CZ(son=F, vds="Con{vd2, vt}"))}, {LTZ}), {LTZ})))))
      case RN{{+vd2, +vt, +ev, {NVB}, +hsx, +hne, +pv, +ok2, +k2, +vs2, +hvd, +vx}}:
        {REW("Con{vd2, vt}")}
        RN1({GV}, {GHV}, {CVV}, {CRHV}, hdn, vd2, vt, {NVV}, hsx, hne, pv, h)
      case RG{{+vd2, +vt, +ev, {NVB}, +key, +hyk, +hsg, +pv, +ok2, +k2, +vs2, +hvd, +vx}}:
        {REW("Con{vd2, vt}")}
        ROUNDG({VSX}, {GV}, {GHV}, {CVV}, {CRHV}, hdn, vt, {NVV}, key, hyk, pv, h, hsg, (%ev : {{{HITR(CZ(son=F, vds="_"))} == False{{}} : Bool}}; hnh))"""
ind = " " * (6 + 4 * 5)
o[-1] = o[-1].replace("BODY", BODY.replace("\n", "\n" + ind)) + "\n"
GPE = GP.replace("+", "-")
CZ0 = CZ(son="son")
CZPF = "+w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +son: Bool, +vds: List<&2, Lrg.Vd>"
CZV = ", ".join(CZF)


def RO(n, cz, h):
  return f"RO<{n}, {cz}, {h}, {GV}>"


def EQR(tgt):
  return (f"Equal.trans(C.Cr, C.ch_rounds(1n+p, {CRZ(CZ0, F)}, fuel, lim, e), C.ch_rounds(p, {CRZ('cz1', 'h1')}, fuel, lim, e), {tgt}, "
          f"Equal.cong(C.Cr, C.Cr, r => C.ch_rounds(p, r, fuel, lim, e), C.ch_round({CRZ(CZ0, F)}, fuel, lim, e), {CRZ('cz1', 'h1')}, eq1), eq2)")


FT = f"@cz1: Cz -> @h1: Bool -> {CRI('cz1')} -> {RO('p', 'cz1', 'h1')}"
LE2 = f"Lcr1.LET({MES('cz2')}, {MES('cz1')}, {MES(CZ0)}, le2, le1)"
o.append(f"""# n rounds
# --------

# no round is sure to be made: n = 0 or the chain halted
def nr(+n: Nat, +h: Bool) -> Bool:
  match n:
    case 0n:
      True{{}}
    case 1n+(+p):
      h

# Exported: n rounds (C.ch_rounds) from cz: done (RD), a state cz2 with
# CRI, the measure not up, and down unless no round was sure to be made
# (nr) or no view was left (fin); or stopped at a hit (RH): the n rounds
# are 1 + p2 rounds from a state cz2 with CRI whose next round is a hit
# (ch_hit True), the measure not up
type RO<-n: Nat, -cz: Cz, -h: Bool, {GPE}> is Data:
  RD{{cz2: Cz, h2: Bool, eq: {{C.ch_rounds(n, {CRZ("cz", "h")}, fuel, lim, e) == {CRZ("cz2", "h2")} : C.Cr}}, cri: {CRI("cz2")}, le: {{Nat.is_lt({MES("cz")}, {MES("cz2")}) == False{{}} : Bool}}, st: {{Bool.or(nr(n, h), Bool.or({FIN("cz")}, Nat.is_lt({MES("cz2")}, {MES("cz")}))) == True{{}} : Bool}}}}
  RH{{p2: Nat, cz2: Cz, eq: {{C.ch_rounds(n, {CRZ("cz", "h")}, fuel, lim, e) == C.ch_rounds(1n+p2, {CRZ("cz2", F)}, fuel, lim, e) : C.Cr}}, cri: {CRI("cz2")}, hit: {{{HITR("cz2")} == True{{}} : Bool}}, le: {{Nat.is_lt({MES("cz")}, {MES("cz2")}) == False{{}} : Bool}}}}

def ROUNDSY(+p: Nat, {CZPF}, {GP}, {GH}, +cz1: Cz, +h1: Bool, +eq1: {{C.ch_round({CRZ(CZ0, F)}, fuel, lim, e) == {CRZ("cz1", "h1")} : C.Cr}}, +le1: {{Nat.is_lt({MES(CZ0)}, {MES("cz1")}) == False{{}} : Bool}}, +st1: {{Bool.or({FIN(CZ0)}, Nat.is_lt({MES("cz1")}, {MES(CZ0)})) == True{{}} : Bool}}, +r2: {RO("p", "cz1", "h1")}) -> {RO("1n+p", CZ0, F)}:
  match r2:
    case RD{{+cz2, +h2, +eq2, +cri2, +le2, +st2}}:
      RD{{cz2, h2, {EQR(CRZ("cz2", "h2"))}, cri2, {LE2}, Lcr1.STR({FIN(CZ0)}, {MES("cz2")}, {MES("cz1")}, {MES(CZ0)}, st1, le2)}}
    case RH{{+p2, +cz2, +eq2, +cri2, +hit2, +le2}}:
      RH{{p2, cz2, {EQR(f"C.ch_rounds(1n+p2, {CRZ('cz2', F)}, fuel, lim, e)")}, cri2, hit2, {LE2}}}

def ROUNDSX(+p: Nat, {CZPF}, {GP}, {GH}, +r1: {RR(CZ0, F)}, f: {FT}) -> {RO("1n+p", CZ0, F)}:
{nest(["cz1", "h1", "eq1", "cri1", "le1", "st1"], f"ROUNDSY(p, {CZV}, {GV}, {GHV}, cz1, h1, eq1, le1, st1, f(cz1, h1, cri1))", 2, "r1")}
def ROUNDSB(+b: Bool, +p: Nat, {CZPF}, {GP}, {GH}, +eb: {{{HITR(CZ0)} == b : Bool}}, +cri: {CRI(CZ0)}, f: {FT}) -> {RO("1n+p", CZ0, F)}:
  match b:
    case True{{}}:
      RH{{p, {CZ0}, {{==}}, cri, eb, Lcr1.LTIRR({MES(CZ0)})}}
    case False{{}}:
      ROUNDSX(p, {CZV}, {GV}, {GHV}, ROUNDN({CZ0}, False{{}}, {GV}, {GHV}, eb, cri), f)

# Exported: k rounds (C.ch_rounds) from CRI, by induction on k
def ROUNDS(+k: Nat, +cz: Cz, +h: Bool, {GP}, {GH}, +cri: {CRI("cz")}) -> {RO("k", "cz", "h")}:
  match k:
    case 0n:
      RD{{cz, h, {{==}}, cri, Lcr1.LTIRR({MES("cz")}), {{==}}}}
    case 1n+(+p):
      match cz:
        case {CZP}:
          match h:
            case True{{}}:
              RD{{{CZ0}, False{{}}, {{==}}, cri, Lcr1.LTIRR({MES(CZ0)}), {{==}}}}
            case False{{}}:
              ROUNDSB({HITR(CZ0)}, p, {CZV}, {GV}, {GHV}, {{==}}, cri, cz1 => h1 => c1 => ROUNDS(p, cz1, h1, {GV}, {GHV}, c1))

# Exported: the chain (C.chain) through k rounds from the state cz with CRI
# is ch_rounds from crz(cz), so ROUNDS's outcome
def CHAIN(+k: Nat, {CZPF}, {GP}, {GH}, +cri: {CRI(CZ0)}) -> Sigma<&2, &2, {{C.chain(k, fuel, rst(son, stop, {VTS}), C.Cb{{{CW_}, base}}, lim, e) == C.ch_rounds(k, {CRZ(CZ0, F)}, fuel, lim, e) : C.Cr}}, _ => {RO("k", CZ0, F)}>:
  ({{==}}, ROUNDS(k, {CZ0}, False{{}}, {GV}, {GHV}, cri))
""")
import re
open(sys.argv[1] if len(sys.argv) > 1 else "lcr2.bend", "w").write(re.sub(r"=>\n\s+Sigma", "=> Sigma", "".join(o)))
