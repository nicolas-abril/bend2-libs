# Generates lhv.bend (the flag-True hit round from CRI: CRI again, with
# son True, the measure down) and lrd.bend (every round kind, ch_rounds
# and C.chain with the junk relation, the final strip). PAR-PLAN.md 10,
# step 6. python3 gen_lhv.py   (from pgzip/par/proof)

LU = "List<&2, U32>"
VDS = "List<&2, Lrg.Vd>"
HRF = "Ljr.Hr{x, I, N, n, d, ks, ms, n, inb, eof, vs, kk}"
VDF = "Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}"
VRI = "z, e, lim, Q, ml, e0, Pv, Q6, e32"


def VR(ob, I, N, eof, base, stop, vds, hd="False{}"):
    return f"Lcr2.VR<{VRI}, {ob}, B, {hd}, {I}, {N}, {eof}, {base}, {stop}, {vds}, Tq>"


def LV(h, vt, ob="ob"):
    return f"LV({h}, {vt}, {VRI}, {ob}, B, Tq)"


def OJ(J, out="out"):
    return f"List.append(&2, U32, Lk.rev_onto({J}, []), {out})"


def WJ(J, Wb="Wb"):
    return f"Lk.lapp({Wb}, {J})"


IDXN = "-z: List<&2, U32>, -e: Nat, -lim: U32, -Q: Nat, -ml: Nat, -e0: Nat, -Pv: Nat, -Q6: Nat, -e32: Nat, -ob: Nat, -B: Nat, -Tq: Lcr2.Vq"
IDXP = "+z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +ob: Nat, +B: Nat, +Tq: Lcr2.Vq"
IDXZ = "-z: List<&2, U32>, -e: Nat, -lim: U32, -Q: Nat, -ml: Nat, -e0: Nat, -Pv: Nat, -Q6: Nat, -e32: Nat, -ob: Nat, -B: Nat, -Tq: Lcr2.Vq"
IDXA = f"{VRI}, ob, B, Tq"
HRP = "+x: Lg1.Xd, +I: Nat, +N: Nat, +n: U32, +d: Nat"
HRP2 = "+ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, +kk: U32"
VDP = "+ok: Bool, +k: U32, +inb: U32, +eof: Bool, +vs: U32, +stop: U32"
GSXA = "ks, ms, n, inb, eof, vs, kk"
XW = "Lg1.xw(x, z, I, N, n, d)"
# the view before the run's views; hd0: VR over them is at the first view
V0 = "I0, N0, eof0, base0, stop0, hd0"
V0P = "-I0: Nat, -N0: Nat, -eof0: Bool, -base0: U32, -stop0: U32, -hd0: Bool"
EHV = f"Equal.sym(Lrg.Vd, {VDF}, vd2, Equal.cong({VDS}, Lrg.Vd, l => vhd(l, {VDF}), Con{{{VDF}, vt}}, Con{{vd2, vt2}}, ev))"
A2 = "Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I0, Sx), N2)))"
VD2 = "Lrg.Vd{Nat.add(I0, Sx), N2, n2, d2, ok2, k2, inb2, eof2, stop2, vs2}"
SNV = f"C.SNone{{C.Vw{{{A2}, n2, inb2, eof2, stop2}}}}"
VSXF = f"Lrg.vsx(z, {VDF}, ml, e0)"
VHA = f"x, I, N, n, d, ok, k, inb, eof, vs, stop, ks, ms, kk, vt, {IDXA}, {V0}, hs"
HSXF = f"Ljr.hsx(z, {HRF})"

IMP = """import Base
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/wput.bend as Wp
import ../../../deflate/proof/wout.bend as Wo
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../gzip-frame/proof/gch2.bend as H2
import ../../../gzip-frame/proof/gsj.bend as Gj
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/lists.bend as Lk
import ../chain.bend as C
import ./lplace.bend as Lp
import ./lnfl.bend as Lnf
import ./lround.bend as Lr
import ./lwin.bend as Lw
import ./lcw2.bend as Lcw2
import ./lcr1.bend as Lcr1
import ./lcr2.bend as Lcr2
import ./lgr.bend as Lg1
import ./lft.bend as Lft
import ./lacc.bend as Lacc
import ./lrg.bend as Lrg
import ./lhf.bend as Lhf
import ./lhr.bend as Lhr
import ./lhu.bend as Lhu
import ./lrun1.bend as Lrn1
import ./lja.bend as Lj
import ./lfin.bend as Lfin
import ./ljr1.bend as Ljr
import ./lstk.bend as Lsk
import ./lxk.bend as Lxk
"""

o = [f"""# The round at a hit whose `ready` flag is True, from CRI to CRI (PAR-PLAN.md
# 10, step 6 (d); written by gen_lhv.py). lhu's ROUNDT gives lhr's FTO: the
# junk J, the run r over the state's views and the chain it leaves (lwin's
# RCR, at r's last region rlh(r)). VW walks lcr2's VR along r: each view of
# the run is an SGot view (RG; RE, RZ and RN clash with lrg's RS/RX hs), and
# the last one gives HY at its stop (vs: SGE against lft's gsx), hB, its
# reader not mid-byte (from the run's records: lxk's XAK) and VR over the views after the run
# rvt(r). HTR: the chain left is CRI with son = True at out' = rev(J) ++
# out, Wb' = Wb ++ J (lstk's xstk, obn kept), the measure below
# B + mesv(rvt(r)) <= mesv(vds) (lhu's RVM). ROUNDHT: lcr2's round, with
# the junk (RRJ).
{IMP}
# Lists and views
# ---------------

def vnil(l: {VDS}) -> Bool:
  match l:
    case Nil{{}}:
      True{{}}
    case Con{{+h, +t}}:
      False{{}}

def vhd(l: {VDS}, +dv: Lrg.Vd) -> Lrg.Vd:
  match l:
    case Nil{{}}:
      dv
    case Con{{+h, +t}}:
      h

def vtl(l: {VDS}) -> {VDS}:
  match l:
    case Nil{{}}:
      []
    case Con{{+h, +t}}:
      t

def issg(s: C.Sx) -> Bool:
  match s:
    case C.SNone{{vw}}:
      False{{}}
    case C.SOn{{+st}}:
      False{{}}
    case C.SGot{{vw, x, +key}}:
      True{{}}

def vwst(v: C.Vw) -> U32:
  match v:
    case C.Vw{{a, +n, +inb, eof, +stop}}:
      stop

# a view's fields
def vdd(v: Lrg.Vd) -> Nat:
  match v:
    case Lrg.Vd{{+I, +N, +n, +d, +ok, +k, +inb, +eof, +vs, +stop}}:
      d

def vdI(v: Lrg.Vd) -> Nat:
  match v:
    case Lrg.Vd{{+I, +N, +n, +d, +ok, +k, +inb, +eof, +vs, +stop}}:
      I

def vdN(v: Lrg.Vd) -> Nat:
  match v:
    case Lrg.Vd{{+I, +N, +n, +d, +ok, +k, +inb, +eof, +vs, +stop}}:
      N

def vdn(v: Lrg.Vd) -> U32:
  match v:
    case Lrg.Vd{{+I, +N, +n, +d, +ok, +k, +inb, +eof, +vs, +stop}}:
      n

def vde(v: Lrg.Vd) -> Bool:
  match v:
    case Lrg.Vd{{+I, +N, +n, +d, +ok, +k, +inb, +eof, +vs, +stop}}:
      eof

def vdb(v: Lrg.Vd) -> U32:
  match v:
    case Lrg.Vd{{+I, +N, +n, +d, +ok, +k, +inb, +eof, +vs, +stop}}:
      inb

def VE.vdd(-I1: Nat, -N1: Nat, -n1: U32, -d1: Nat, -ok1: Bool, -k1: U32, -i1: U32, -e1: Bool, -v1: U32, -s1: U32, -I2: Nat, -N2: Nat, -n2: U32, -d2: Nat, -ok2: Bool, -k2: U32, -i2: U32, -e2: Bool, -v2: U32, -s2: U32, +h: {{Lrg.Vd{{I1, N1, n1, d1, ok1, k1, i1, e1, v1, s1}} == Lrg.Vd{{I2, N2, n2, d2, ok2, k2, i2, e2, v2, s2}} : Lrg.Vd}}) -> {{d1 == d2 : Nat}}:
  Equal.cong(Lrg.Vd, Nat, v => vdd(v), Lrg.Vd{{I1, N1, n1, d1, ok1, k1, i1, e1, v1, s1}}, Lrg.Vd{{I2, N2, n2, d2, ok2, k2, i2, e2, v2, s2}}, h)

def VE.vdI(-I1: Nat, -N1: Nat, -n1: U32, -d1: Nat, -ok1: Bool, -k1: U32, -i1: U32, -e1: Bool, -v1: U32, -s1: U32, -I2: Nat, -N2: Nat, -n2: U32, -d2: Nat, -ok2: Bool, -k2: U32, -i2: U32, -e2: Bool, -v2: U32, -s2: U32, +h: {{Lrg.Vd{{I1, N1, n1, d1, ok1, k1, i1, e1, v1, s1}} == Lrg.Vd{{I2, N2, n2, d2, ok2, k2, i2, e2, v2, s2}} : Lrg.Vd}}) -> {{I1 == I2 : Nat}}:
  Equal.cong(Lrg.Vd, Nat, v => vdI(v), Lrg.Vd{{I1, N1, n1, d1, ok1, k1, i1, e1, v1, s1}}, Lrg.Vd{{I2, N2, n2, d2, ok2, k2, i2, e2, v2, s2}}, h)

def VE.vdN(-I1: Nat, -N1: Nat, -n1: U32, -d1: Nat, -ok1: Bool, -k1: U32, -i1: U32, -e1: Bool, -v1: U32, -s1: U32, -I2: Nat, -N2: Nat, -n2: U32, -d2: Nat, -ok2: Bool, -k2: U32, -i2: U32, -e2: Bool, -v2: U32, -s2: U32, +h: {{Lrg.Vd{{I1, N1, n1, d1, ok1, k1, i1, e1, v1, s1}} == Lrg.Vd{{I2, N2, n2, d2, ok2, k2, i2, e2, v2, s2}} : Lrg.Vd}}) -> {{N1 == N2 : Nat}}:
  Equal.cong(Lrg.Vd, Nat, v => vdN(v), Lrg.Vd{{I1, N1, n1, d1, ok1, k1, i1, e1, v1, s1}}, Lrg.Vd{{I2, N2, n2, d2, ok2, k2, i2, e2, v2, s2}}, h)

def VE.vdn(-I1: Nat, -N1: Nat, -n1: U32, -d1: Nat, -ok1: Bool, -k1: U32, -i1: U32, -e1: Bool, -v1: U32, -s1: U32, -I2: Nat, -N2: Nat, -n2: U32, -d2: Nat, -ok2: Bool, -k2: U32, -i2: U32, -e2: Bool, -v2: U32, -s2: U32, +h: {{Lrg.Vd{{I1, N1, n1, d1, ok1, k1, i1, e1, v1, s1}} == Lrg.Vd{{I2, N2, n2, d2, ok2, k2, i2, e2, v2, s2}} : Lrg.Vd}}) -> {{n1 == n2 : U32}}:
  Equal.cong(Lrg.Vd, U32, v => vdn(v), Lrg.Vd{{I1, N1, n1, d1, ok1, k1, i1, e1, v1, s1}}, Lrg.Vd{{I2, N2, n2, d2, ok2, k2, i2, e2, v2, s2}}, h)

def VE.vde(-I1: Nat, -N1: Nat, -n1: U32, -d1: Nat, -ok1: Bool, -k1: U32, -i1: U32, -e1: Bool, -v1: U32, -s1: U32, -I2: Nat, -N2: Nat, -n2: U32, -d2: Nat, -ok2: Bool, -k2: U32, -i2: U32, -e2: Bool, -v2: U32, -s2: U32, +h: {{Lrg.Vd{{I1, N1, n1, d1, ok1, k1, i1, e1, v1, s1}} == Lrg.Vd{{I2, N2, n2, d2, ok2, k2, i2, e2, v2, s2}} : Lrg.Vd}}) -> {{e1 == e2 : Bool}}:
  Equal.cong(Lrg.Vd, Bool, v => vde(v), Lrg.Vd{{I1, N1, n1, d1, ok1, k1, i1, e1, v1, s1}}, Lrg.Vd{{I2, N2, n2, d2, ok2, k2, i2, e2, v2, s2}}, h)

def VE.vdb(-I1: Nat, -N1: Nat, -n1: U32, -d1: Nat, -ok1: Bool, -k1: U32, -i1: U32, -e1: Bool, -v1: U32, -s1: U32, -I2: Nat, -N2: Nat, -n2: U32, -d2: Nat, -ok2: Bool, -k2: U32, -i2: U32, -e2: Bool, -v2: U32, -s2: U32, +h: {{Lrg.Vd{{I1, N1, n1, d1, ok1, k1, i1, e1, v1, s1}} == Lrg.Vd{{I2, N2, n2, d2, ok2, k2, i2, e2, v2, s2}} : Lrg.Vd}}) -> {{i1 == i2 : U32}}:
  Equal.cong(Lrg.Vd, U32, v => vdb(v), Lrg.Vd{{I1, N1, n1, d1, ok1, k1, i1, e1, v1, s1}}, Lrg.Vd{{I2, N2, n2, d2, ok2, k2, i2, e2, v2, s2}}, h)

# a view's hB, VR after it at stop s
def NBV(v: Lrg.Vd, +ob: Nat, +B: Nat) -> Data:
  match v:
    case Lrg.Vd{{+I, +N, +n, +d, +ok, +k, +inb, +eof, +vs, +stop}}:
      {{Nat.is_lt(Nat.add(4n+N, ob), B) == True{{}} : Bool}}

def VRV(v: Lrg.Vd, +s: U32, +vt: {VDS}, {IDXP}) -> Data:
  match v:
    case Lrg.Vd{{+I, +N, +n, +d, +ok, +k, +inb, +eof, +vs, +stop}}:
      {VR("ob", "I", "N", "eof", "inb", "s", "vt")}

# Exported: what VR gives at a run's region h (lrun1's rlh), the views vt
# after it: HY at its view's stop, hB, its reader not mid-byte, VR over vt
def LV(h: Ljr.Hr, +vt: {VDS}, {IDXP}) -> Data:
  match h:
    case Ljr.Hr{{+x, +I, +N, +n, +d, +ks, +ms, +vn, +inb, +eof, +vs, +kk}}:
      Sigma<&2, &2, Nat, P2 => Sigma<&2, &2, Nat, vv2 => Sigma<&2, &2, Lp.HY(d, z, I, N, n, eof, e, lim, Q, P2, vv2, inb, vs), _ =>
      Sigma<&2, &2, {{Nat.is_lt(Nat.add(4n+N, ob), B) == True{{}} : Bool}}, _ => Sigma<&2, &2, {{Lsk.bstkw({XW}) == False{{}} : Bool}}, _ =>
      {VR("ob", "I", "N", "eof", "inb", "vs", "vt")}>>>>>

# gsx at a region end x is an SGot view
def GSZ(-A: Type, +x: Lg1.Xd, -z: List<&2, U32>, -I: Nat, -N: Nat, -n: U32, -d: Nat, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, +vn: U32, +inb: U32, +eof: Bool, +vs: U32, +key: U32, +hz: Lcr2.ZE(Lft.gsx(Lg1.xw(x, z, I, N, n, d), ks, ms, vn, inb, eof, vs, key))) -> A:
  match x:
    case Lg1.XL{{+t, +pos, +s, +k}}:
      Nt.clash.ft(A, hz)
    case Lg1.XE{{+t, +pos, +p}}:
      Nt.clash.ft(A, hz)

def GSN(-A: Type, +x: Lg1.Xd, -z: List<&2, U32>, -I: Nat, -N: Nat, -n: U32, -d: Nat, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, +vn: U32, +inb: U32, +eof: Bool, +vs: U32, +key: U32, -vw: C.Vw, +h: {{Lft.gsx(Lg1.xw(x, z, I, N, n, d), ks, ms, vn, inb, eof, vs, key) == C.SNone{{vw}} : C.Sx}}) -> A:
  match x:
    case Lg1.XL{{+t, +pos, +s, +k}}:
      Nt.clash.ft(A, Equal.sym(Bool, True{{}}, False{{}}, Equal.cong(C.Sx, Bool, q => issg(q), Lft.gsx(Lg1.xw(Lg1.XL{{t, pos, s, k}}, z, I, N, n, d), ks, ms, vn, inb, eof, vs, key), C.SNone{{vw}}, h)))
    case Lg1.XE{{+t, +pos, +p}}:
      Nt.clash.ft(A, Equal.sym(Bool, True{{}}, False{{}}, Equal.cong(C.Sx, Bool, q => issg(q), Lft.gsx(Lg1.xw(Lg1.XE{{t, pos, p}}, z, I, N, n, d), ks, ms, vn, inb, eof, vs, key), C.SNone{{vw}}, h)))

# Exported: SGE at gsx: the view's stop is gsx's vs
def GSE(+x: Lg1.Xd, -z: List<&2, U32>, -I: Nat, -N: Nat, -n: U32, -d: Nat, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, +vn: U32, +inb: U32, +eof: Bool, +vs: U32, +key: U32, -A2: Array<U32>, +n2: U32, +inb2: U32, +eof2: Bool, +stop2: U32, +key2: U32,
    +h: Lcr2.SGE(Lft.gsx(Lg1.xw(x, z, I, N, n, d), ks, ms, vn, inb, eof, vs, key), A2, n2, inb2, eof2, stop2, key2)) -> {{vs == stop2 : U32}}:
  match x:
    case Lg1.XL{{+t, +pos, +s, +k}}:
      match h:
        case (+e1, +e2):
          Equal.cong(C.Vw, U32, v => vwst(v), C.Vw{{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), vn, inb, eof, vs}}, C.Vw{{A2, n2, inb2, eof2, stop2}}, e1)
    case Lg1.XE{{+t, +pos, +p}}:
      match h:
        case (+e1, +e2):
          Equal.cong(C.Vw, U32, v => vwst(v), C.Vw{{H2.AZ(d, Gj.ZW(z, I, N)), vn, inb, eof, vs}}, C.Vw{{A2, n2, inb2, eof2, stop2}}, e1)

# gsx keeps the reader
def GXK(+x: Lg1.Xd, -z: List<&2, U32>, -I: Nat, -N: Nat, -n: U32, -d: Nat, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, +vn: U32, +inb: U32, +eof: Bool, +vs: U32, +key: U32) -> {{Lsk.sxk(Lft.gsx(Lg1.xw(x, z, I, N, n, d), ks, ms, vn, inb, eof, vs, key)) == Lsk.bstkw(Lg1.xw(x, z, I, N, n, d)) : Bool}}:
  match x:
    case Lg1.XL{{+t, +pos, +s, +k}}:
      {{==}}
    case Lg1.XE{{+t, +pos, +p}}:
      {{==}}

# The walk
# --------

# Exported: VR at a run view (lrg's hs: its region is gsx at x) gives LV
def VHZ({HRP}, {VDP}, {HRP2}, +vt: {VDS}, {IDXZ}, {V0P}, +hs: {{{VSXF} == {HSXF} : C.Sx}}, +vd2: Lrg.Vd, +vt2: {VDS}, +ev: {{Con{{{VDF}, vt}} == Con{{vd2, vt2}} : {VDS}}}, +hz: Lcr2.ZE(Lrg.vsx(z, vd2, ml, e0))) -> {LV(HRF, "vt")}:
  GSZ({LV(HRF, "vt")}, x, z, I, N, n, d, {GSXA}, (%hs : Lcr2.ZE(_); (%{EHV} : Lcr2.ZE(Lrg.vsx(z, _, ml, e0)); hz)))

def VHN({HRP}, {VDP}, {HRP2}, +vt: {VDS}, {IDXZ}, {V0P}, +hs: {{{VSXF} == {HSXF} : C.Sx}}, +vd2: Lrg.Vd, +vt2: {VDS}, +ev: {{Con{{{VDF}, vt}} == Con{{vd2, vt2}} : {VDS}}},
    +Sx: Nat, +N2: Nat, +d2: Nat, +n2: U32, +inb2: U32, +eof2: Bool, +stop2: U32, +hsx: {{Lrg.vsx(z, vd2, ml, e0) == {SNV} : C.Sx}}) -> {LV(HRF, "vt")}:
  GSN({LV(HRF, "vt")}, x, z, I, N, n, d, {GSXA}, C.Vw{{{A2}, n2, inb2, eof2, stop2}},
    Equal.trans(C.Sx, {HSXF}, {VSXF}, {SNV}, Equal.sym(C.Sx, {VSXF}, {HSXF}, hs), (%{EHV} : {{Lrg.vsx(z, _, ml, e0) == {SNV} : C.Sx}}; hsx)))

def VHG({HRP}, {VDP}, {HRP2}, +vt: {VDS}, {IDXZ}, {V0P}, +hs: {{{VSXF} == {HSXF} : C.Sx}}, +vd2: Lrg.Vd, +vt2: {VDS}, +ev: {{Con{{{VDF}, vt}} == Con{{vd2, vt2}} : {VDS}}},
    +Sx: Nat, +N2: Nat, +d2: Nat, +n2: U32, +inb2: U32, +eof2: Bool, +P2: Nat, +vv2: Nat, +stop2: U32, +hy2: Lp.HY(d2, z, Nat.add(I0, Sx), N2, n2, eof2, e, lim, Q, P2, vv2, inb2, stop2),
    +hB: {{Nat.is_lt(Nat.add(4n+N2, ob), B) == True{{}} : Bool}}, +key: U32, +hsg: Lcr2.SGE(Lrg.vsx(z, vd2, ml, e0), {A2}, n2, inb2, eof2, stop2, key), +hx: {{Lsk.bstkw({XW}) == False{{}} : Bool}},
    +pv: {VR("ob", "Nat.add(I0, Sx)", "N2", "eof2", "inb2", "stop2", "vt2")}, +ok2: Bool, +k2: U32, +vs2: U32, +hvd: {{vd2 == {VD2} : Lrg.Vd}}) -> {LV(HRF, "vt")}:
  +ev2 = Equal.trans(Lrg.Vd, {VD2}, vd2, {VDF}, Equal.sym(Lrg.Vd, vd2, {VD2}, hvd), {EHV})
  +ets = Equal.sym(U32, vs, stop2, GSE(x, z, I, N, n, d, {GSXA}, {A2}, n2, inb2, eof2, stop2, key, (%hs : Lcr2.SGE(_, {A2}, n2, inb2, eof2, stop2, key); (%{EHV} : Lcr2.SGE(Lrg.vsx(z, _, ml, e0), {A2}, n2, inb2, eof2, stop2, key); hsg))))
  +etv = Equal.cong({VDS}, {VDS}, l => vtl(l), Con{{vd2, vt2}}, Con{{{VDF}, vt}}, Equal.sym({VDS}, Con{{{VDF}, vt}}, Con{{vd2, vt2}}, ev))
  (P2, (vv2, ((%ets : Lp.HY(d, z, I, N, n, eof, e, lim, Q, P2, vv2, inb, _); (%VE.vdb(Nat.add(I0, Sx), N2, n2, d2, ok2, k2, inb2, eof2, stop2, vs2, I, N, n, d, ok, k, inb, eof, vs, stop, ev2) : Lp.HY(d, z, I, N, n, eof, e, lim, Q, P2, vv2, _, stop2); (%VE.vde(Nat.add(I0, Sx), N2, n2, d2, ok2, k2, inb2, eof2, stop2, vs2, I, N, n, d, ok, k, inb, eof, vs, stop, ev2) : Lp.HY(d, z, I, N, n, _, e, lim, Q, P2, vv2, inb2, stop2); (%VE.vdn(Nat.add(I0, Sx), N2, n2, d2, ok2, k2, inb2, eof2, stop2, vs2, I, N, n, d, ok, k, inb, eof, vs, stop, ev2) : Lp.HY(d, z, I, N, _, eof2, e, lim, Q, P2, vv2, inb2, stop2); (%VE.vdN(Nat.add(I0, Sx), N2, n2, d2, ok2, k2, inb2, eof2, stop2, vs2, I, N, n, d, ok, k, inb, eof, vs, stop, ev2) : Lp.HY(d, z, I, _, n2, eof2, e, lim, Q, P2, vv2, inb2, stop2); (%VE.vdI(Nat.add(I0, Sx), N2, n2, d2, ok2, k2, inb2, eof2, stop2, vs2, I, N, n, d, ok, k, inb, eof, vs, stop, ev2) : Lp.HY(d, z, _, N2, n2, eof2, e, lim, Q, P2, vv2, inb2, stop2); (%VE.vdd(Nat.add(I0, Sx), N2, n2, d2, ok2, k2, inb2, eof2, stop2, vs2, I, N, n, d, ok, k, inb, eof, vs, stop, ev2) : Lp.HY(_, z, Nat.add(I0, Sx), N2, n2, eof2, e, lim, Q, P2, vv2, inb2, stop2); hy2))))))), ((%ev2 : NBV(_, ob, B); hB), (hx,
    (%etv : {VR("ob", "I", "N", "eof", "inb", "vs", "_")}; (%ets : {VR("ob", "I", "N", "eof", "inb", "_", "vt2")}; (%ev2 : VRV(_, stop2, vt2, {IDXA}); pv))))))))

# Exported: VR at a run view (lrg's hs: its region is gsx at x) gives LV
def VH({HRP}, {VDP}, {HRP2}, +vt: {VDS}, {IDXZ}, {V0P},
    +hs: {{{VSXF} == {HSXF} : C.Sx}}, +hx: {{Lsk.bstkw({XW}) == False{{}} : Bool}}, -vds: {VDS}, +evd: {{vds == Con{{{VDF}, vt}} : {VDS}}}, vr: {VR("ob", "I0", "N0", "eof0", "base0", "stop0", "vds", "hd0")}) -> {LV(HRF, "vt")}:
  match vr:
    case Lcr2.RE{{+ev, +et}}:
      Nt.clash.ft({LV(HRF, "vt")}, Equal.cong({VDS}, Bool, l => vnil(l), Con{{{VDF}, vt}}, [], Equal.trans({VDS}, Con{{{VDF}, vt}}, vds, [], Equal.sym({VDS}, vds, Con{{{VDF}, vt}}, evd), ev)))
    case Lcr2.RZ{{+vd2, +vt2, +ev, +hz, +pv, +zI, +zN, +zn, +zd, +zk, +zinb, +zeof, +zvs, +zstop, +hvd}}:
      VHZ({VHA}, vd2, vt2, Equal.trans({VDS}, Con{{{VDF}, vt}}, vds, Con{{vd2, vt2}}, Equal.sym({VDS}, vds, Con{{{VDF}, vt}}, evd), ev), hz)
    case Lcr2.RN{{+vd2, +vt2, +ev, +inb2, +Sx, +hs2, +hib, +hst, +hSN, +hr, +N2, +d2, +n2, +eof2, +hN, +he, +P2, +vv2, +stop2, +hy2, +hB, +hsx, +hne, +pv, +ok2, +k2, +vs2, +hvd, +vx}}:
      VHN({VHA}, vd2, vt2, Equal.trans({VDS}, Con{{{VDF}, vt}}, vds, Con{{vd2, vt2}}, Equal.sym({VDS}, vds, Con{{{VDF}, vt}}, evd), ev), Sx, N2, d2, n2, inb2, eof2, stop2, hsx)
    case Lcr2.RG{{+vd2, +vt2, +ev, +inb2, +Sx, +hs2, +hib, +hst, +hSN, +hr, +N2, +d2, +n2, +eof2, +hN, +he, +P2, +vv2, +stop2, +hy2, +hB, +key, +hyk, +hsg, +pv, +ok2, +k2, +vs2, +hvd, +vx}}:
      VHG({VHA}, vd2, vt2, Equal.trans({VDS}, Con{{{VDF}, vt}}, vds, Con{{vd2, vt2}}, Equal.sym({VDS}, vds, Con{{{VDF}, vt}}, evd), ev), Sx, N2, d2, n2, inb2, eof2, P2, vv2, stop2, hy2, hB, key, hsg, hx, pv, ok2, k2, vs2, hvd)

# LV's VR
def LVR({HRP}, {HRP2}, +inb: U32, +eof: Bool, +vs: U32, +vt: {VDS}, {IDXN}, +lv: {LV(HRF, "vt")}) -> {VR("ob", "I", "N", "eof", "inb", "vs", "vt")}:
  match lv:
    case (+P2, +l1):
      match l1:
        case (+vv2, +l2):
          match l2:
            case (+hy, +l3):
              match l3:
                case (+hB, +l4):
                  match l4:
                    case (+hx, +vr):
                      vr
"""]
# the run's regions are at their lim pl_lim(e0), the views' VR at the chain's
RNI = "K, out, z, Q, C.pl_lim(e0), e0, ml, Pv, Q6, T0, W0, G0, done0, D0, kc, rs0, vds"
RNP = "-K: R4.Km, -out: List<&2, U32>, -T0: Arr.D.BT, -W0: List<&2, U32>, -G0: List<&2, U32>, -done0: List<&2, U32>, -D0: List<&2, U32>, -kc: U32, -rs0: List<&2, Ljr.Rg>, -vds: List<&2, Lrg.Vd>"
RNA = "K, out, T0, W0, G0, done0, D0, kc, rs0, vds"
REG = "+x, +ks, +ms, +kk, +hs, +hk, +hW0, +ev, +T, +W, +G, +os, +done1, +D1, +done, +Dz, +cs, +hT, +hr, +hO, +hB, +hat, +ps, +jl, +key, +T2, +hT2, +jr, +es, +xm, +xa"
VN = "+I, +N, +n, +d, +ok, +k, +inb, +eof, +vs, +stop, +vt, +evd"
RSPAT = f"Lrg.RS{{{VN}, {REG}, +en}}"
RXPAT = f"Lrg.RX{{{VN}, {REG}, +hb, +pv}}"
PVI = "K, out, T2, Lk.lapp(Wo.tk(Q, os), []), Lk.lapp(Wo.dp(Q, os), G), done, Dz, Lfin.xq(x, inb), Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}, vt"
XAK = "Lxk.XAK(K, out, z, I, N, Q, x, G, os, done, Dz, n, d, xa)"
VHC = f"VH(x, I, N, n, d, ok, k, inb, eof, vs, stop, ks, ms, kk, vt, {IDXA}, {V0}, hs, {XAK}, vds, evd, vr)"
o.append(f"""
# VR after a run view
def VWT({HRP}, {VDP}, {HRP2}, +vt: {VDS}, {IDXZ}, {V0P}, +hs: {{{VSXF} == {HSXF} : C.Sx}}, +hx: {{Lsk.bstkw({XW}) == False{{}} : Bool}}, -vds: {VDS}, +evd: {{vds == Con{{{VDF}, vt}} : {VDS}}}, vr: {VR("ob", "I0", "N0", "eof0", "base0", "stop0", "vds", "hd0")}) -> {VR("ob", "I", "N", "eof", "inb", "vs", "vt")}:
  LVR(x, I, N, n, d, ks, ms, kk, inb, eof, vs, vt, {IDXA}, VH({VHA}, hx, vds, evd, vr))

# Exported: VR over a run's views gives LV at the run's last region
# LV behind an indexed type: the checker compares the indices (the region,
# the views) instead of unfolding LV's HY
type LVB<-h: Ljr.Hr, -vt: {VDS}, {IDXZ}> is Data:
  LB{{lv: {LV("h", "vt")}}}

def MKB({HRP}, {HRP2}, +inb: U32, +eof: Bool, +vs: U32, +vt: {VDS}, {IDXZ}, +lv: {LV(HRF, "vt")}) -> LVB<{HRF}, vt, {IDXA}>:
  LB{{lv}}

def UNB(-h: Ljr.Hr, -vt: {VDS}, {IDXZ}, b: LVB<h, vt, {IDXA}>) -> {LV("h", "vt")}:
  match b:
    case LB{{+lv}}:
      lv

def VWB({IDXZ}, {V0P}, {RNP}, r: Lrg.RN<{RNI}>, vr: {VR("ob", "I0", "N0", "eof0", "base0", "stop0", "vds", "hd0")}) -> LVB<Lrn1.rlh({RNI}, r), Lrn1.rvt({RNI}, r), {IDXA}>:
  match r:
    case {RSPAT}:
      MKB(x, I, N, n, d, ks, ms, kk, inb, eof, vs, vt, {IDXA}, {VHC})
    case {RXPAT}:
      VWB({IDXA}, I, N, eof, inb, vs, False{{}}, {PVI}, pv, VWT(x, I, N, n, d, ok, k, inb, eof, vs, stop, ks, ms, kk, vt, {IDXA}, {V0}, hs, {XAK}, vds, evd, vr))

def VW({IDXZ}, {V0P}, {RNP}, r: Lrg.RN<{RNI}>, vr: {VR("ob", "I0", "N0", "eof0", "base0", "stop0", "vds", "hd0")}) -> {LV(f"Lrn1.rlh({RNI}, r)", f"Lrn1.rvt({RNI}, r)")}:
  UNB(Lrn1.rlh({RNI}, r), Lrn1.rvt({RNI}, r), {IDXA}, VWB({IDXA}, {V0}, {RNA}, r, vr))
""")

# --------------------------------------------------------------- the round
RCP = "+K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Lcr2.Vq"
RCA = "K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq"
RCA2 = "K, z, e, lim, Q, out2, Wb2, ml, e0, Pv, Q6, e32, B, Tq"
CH2 = "Lcw2.chw(w2, d, z, I, N, n, e)"
CZ2 = "Lcr2.Cz{w2, j, d, I, N, n, eof, P2, vv2, inb, vs, G, m, True{}, vt}"
RST = "Con{C.SOn{vs}, Lrg.vsxs(z, vt, ml, e0)}"
MES2 = f"Lcr2.mes({CZ2}, z, e, out2, B)"
SS = f"Nat.sub(Nat.add(m, Pk.lenn(out2)), Nat.add(Lr.cps({CH2}), Pk.lenn(G)))"
MV = "Lcr2.mesv(B, vt)"
CW2 = f"(%ec : Lw.CW(j, _, _, _, K, d, z, I, N, n, eof, e, lim, Q, out2, Wb2, G, m); hcw)"
HT2P = ("-c: C.Ch, +base: U32, -rs: List<&1, C.Sx>, -halt: Bool, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out2: List<&2, U32>, +Wb2: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Lcr2.Vq, +ob: Nat, "
        "+hk: {R4.isok(K) == True{} : Bool}, +vt: List<&2, Lrg.Vd>, +M: Nat, +fo: Bool, +hob: {Lcr2.obn(out2, Wb2, Q) == ob : Nat}, +hM: {Nat.is_lt(Nat.add(B, Lcr2.mesv(B, vt)), 1n+M) == True{} : Bool}, "
        "+x: Lg1.Xd, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +inb: U32, +vs: U32, +G: List<&2, U32>, +m: Nat, +j: Bool, "
        f"+eb: {{base == inb : U32}}, +er: {{rs == {RST} : List<&1, C.Sx>}}, +eh: {{halt == False{{}} : Bool}}, +hst: {{Lp.stk(c) == Lsk.xstk(Lacc.nx(x)) : Bool}}, +hnf: {{Lnf.nfc(c) == True{{}} : Bool}}, "
        "+hcw: Lw.CW(j, c, c, c, K, d, z, I, N, n, eof, e, lim, Q, out2, Wb2, G, m)")
HT2A = "c, base, rs, halt, K, z, e, lim, Q, out2, Wb2, ml, e0, Pv, Q6, e32, B, Tq, ob, hk, vt, M, fo, hob, hM, x, d, I, N, n, eof, inb, vs, G, m, j, eb, er, eh, hst, hnf, hcw"
LVP = "+P2: Nat, +vv2: Nat, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P2, vv2, inb, vs), +hB: {Nat.is_lt(Nat.add(4n+N, ob), B) == True{} : Bool}, +hx: {Lsk.bstkw(Lg1.xw(x, z, I, N, n, d)) == False{} : Bool}, +vr: Lcr2.VR<z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, False{}, I, N, eof, inb, vs, vt, Tq>"
WRT = "Sigma<&2, &2, Lcw2.Cw, w => {c == Lcw2.chw(w, d, z, I, N, n, e) : C.Ch}>"
o.append(f"""
# The chain the run leaves
# ------------------------

# Exported: a round's outcome lhs from a state with measure mo and fin fo:
# some cz2 with CRI at (out, Wb), the measure not up, and down unless fo
def HRT(-lhs: C.Cr, +mo: Nat, +fo: Bool, {RCP}) -> Data:
  Sigma<&2, &2, Lcr2.Cz, cz2 => Sigma<&2, &2, Bool, h2 => Sigma<&2, &2, {{lhs == Lcr2.crz(cz2, z, e, ml, e0, h2) : C.Cr}}, _ => Sigma<&2, &2, Lcr2.CRI(cz2, {RCA}), _ =>
  Sigma<&2, &2, {{Nat.is_lt(mo, Lcr2.mes(cz2, z, e, out, B)) == False{{}} : Bool}}, _ => {{Bool.or(fo, Nat.is_lt(Lcr2.mes(cz2, z, e, out, B), mo)) == True{{}} : Bool}}>>>>>

# Exported: HRT with the junk J: at out' = rev(J) ++ out, Wb' = Wb ++ J
def RRJ(-lhs: C.Cr, +mo: Nat, +fo: Bool, {RCP}) -> Data:
  Sigma<&2, &2, List<&2, U32>, J => HRT(lhs, mo, fo, K, z, e, lim, Q, {OJ("J")}, {WJ("J")}, ml, e0, Pv, Q6, e32, B, Tq)>

def ORR(+f: Bool, +b: Bool, +h: {{b == True{{}} : Bool}}) -> {{Bool.or(f, b) == True{{}} : Bool}}:
  match f:
    case True{{}}:
      {{==}}
    case False{{}}:
      h

def CREQ(-c: C.Ch, -c2: C.Ch, +base: U32, +b2: U32, -rs: List<&1, C.Sx>, -rs2: List<&1, C.Sx>, -halt: Bool, -h2: Bool, +ec: {{c == c2 : C.Ch}}, +eb: {{base == b2 : U32}}, +er: {{rs == rs2 : List<&1, C.Sx>}}, +eh: {{halt == h2 : Bool}}) -> {{C.Cr{{c, base, rs, halt}} == C.Cr{{c2, b2, rs2, h2}} : C.Cr}}:
  Equal.trans(C.Cr, C.Cr{{c, base, rs, halt}}, C.Cr{{c2, base, rs, halt}}, C.Cr{{c2, b2, rs2, h2}}, Equal.cong(C.Ch, C.Cr, q => C.Cr{{q, base, rs, halt}}, c, c2, ec),
    Equal.trans(C.Cr, C.Cr{{c2, base, rs, halt}}, C.Cr{{c2, b2, rs, halt}}, C.Cr{{c2, b2, rs2, h2}}, Equal.cong(U32, C.Cr, q => C.Cr{{c2, q, rs, halt}}, base, b2, eb),
      Equal.trans(C.Cr, C.Cr{{c2, b2, rs, halt}}, C.Cr{{c2, b2, rs2, halt}}, C.Cr{{c2, b2, rs2, h2}}, Equal.cong(List<&1, C.Sx>, C.Cr, q => C.Cr{{c2, b2, q, halt}}, rs, rs2, er),
        Equal.cong(Bool, C.Cr, q => C.Cr{{c2, b2, rs2, q}}, halt, h2, eh))))

# the state after the run: CRI (son True, the run's last view), the measure
# below M
def HT2({HT2P}, {LVP}, wr: {WRT}) -> HRT(C.Cr{{c, base, rs, halt}}, M, fo, {RCA2}):
  match wr:
    case (+w2, +ec):
      +hm = Lcr1.CWM(j, {CH2}, K, d, z, I, N, n, eof, e, lim, Q, out2, Wb2, G, m, hk, {CW2})
      +h3 = Nt.le.trans(1n+{SS}, Nat.add(1n+m, Pk.lenn(out2)), Nat.add(4n+N, Pk.lenn(out2)), Lcr1.SUBLE(Nat.add(m, Pk.lenn(out2)), Nat.add(Lr.cps({CH2}), Pk.lenn(G))), Nt.add.le.l(1n+m, 4n+N, Pk.lenn(out2), hm))
      +h5 = Nt.le.lt(1n+{SS}, Nat.add(4n+N, Pk.lenn(out2)), B, h3, Lcr2.OBW(N, out2, Wb2, Q, B, (%Equal.sym(Nat, Lcr2.obn(out2, Wb2, Q), ob, hob) : {{Nat.is_lt(Nat.add(4n+N, _), B) == True{{}} : Bool}}; hB)))
      +h7 = Nt.lt.le(Nat.add(B, {MV}), Nat.add(1n+{SS}, {MV}), M, Nt.lt.add2(1n+{SS}, B, {MV}, {MV}, h5, Nt.le.refl({MV})), hM)
      ({CZ2}, (False{{}}, (CREQ(c, {CH2}, base, inb, rs, {RST}, halt, False{{}}, ec, eb, er, eh),
        ((hy, ({CW2}, ((%ec : {{Lp.stk(_) == False{{}} : Bool}}; Equal.trans(Bool, Lp.stk(c), Lsk.xstk(Lacc.nx(x)), False{{}}, hst, Lsk.NXK(x, z, I, N, n, d, hx))),
          ((%ec : {{Lnf.nfc(_) == True{{}} : Bool}}; hnf), ({{==}}, (%Equal.sym(Nat, Lcr2.obn(out2, Wb2, Q), ob, hob) : Lcr2.VR<z, e, lim, Q, ml, e0, Pv, Q6, e32, _, B, False{{}}, I, N, eof, inb, vs, vt, Tq>; vr)))))),
        (Lcr1.LTLE({MES2}, M, h7), ORR(fo, Nat.is_lt({MES2}, M), h7))))))

def HT3({HT2P}, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, +kk: U32, +lv: {LV(HRF, "vt")}, wr: {WRT}) -> HRT(C.Cr{{c, base, rs, halt}}, M, fo, {RCA2}):
  match lv:
    case (+P2, +l1):
      match l1:
        case (+vv2, +l2):
          match l2:
            case (+hy, +l3):
              match l3:
                case (+hB, +l4):
                  match l4:
                    case (+hx, +vr):
                      HT2({HT2A}, P2, vv2, hy, hB, hx, vr, wr)
""")
RCRF = ["d", "I", "N", "n", "eof", "inb", "vs", "eb", "er", "eh", "x", "ks", "ms", "kk", "hlh", "hst", "hnf", "G", "m"]


def nest(fields, last, body, ind):
    s = ""
    cur = "rcr"
    for i, f in enumerate(fields):
        nxt = f"q{i}"
        s += " " * ind + f"match {cur}:\n" + " " * (ind + 2) + f"case (+{f}, +{nxt}):\n"
        ind += 4
        cur = nxt
    s += " " * ind + f"match {cur}:\n" + " " * (ind + 2) + f"case (+{last[0]}, +{last[1]}):\n"
    ind += 4
    s += " " * ind + body + "\n"
    return s


HTRB = (f"HT3({HT2A}, ks, ms, kk, (%hlh : {LV('_', 'vt')}; lv), Lcw2.CWD(j, c, K, d, z, I, N, n, eof, e, lim, Q, out2, Wb2, G, m, hk, hcw))")
o.append(f"""
# Exported: lwin's RCR with LV at its last region: HRT (CRI with son True)
def HTR(lhs: C.Cr, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out2: List<&2, U32>, +Wb2: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Lcr2.Vq, +ob: Nat,
    +hk: {{R4.isok(K) == True{{}} : Bool}}, +vt: List<&2, Lrg.Vd>, +lh: Ljr.Hr, +M: Nat, +fo: Bool, +hob: {{Lcr2.obn(out2, Wb2, Q) == ob : Nat}}, +hM: {{Nat.is_lt(Nat.add(B, Lcr2.mesv(B, vt)), 1n+M) == True{{}} : Bool}},
    +rcr: Lw.RCR(lhs, K, z, e, lim, Q, out2, Wb2, Lrg.vsxs(z, vt, ml, e0), lh), +lv: {LV("lh", "vt")}) -> HRT(lhs, M, fo, {RCA2}):
  match lhs:
    case C.Cr{{c, +base, rs, halt}}:
{nest(RCRF, ("j", "hcw"), HTRB, 6)}""")

FTOP = f"{RCP}, +hk: {{R4.isok(K) == True{{}} : Bool}}, {V0P}, +vds: List<&2, Lrg.Vd>, +fo: Bool"
RNJ = f"K, {OJ('J')}, z, Q, C.pl_lim(e0), e0, ml, Pv, Q6, T0, W0, G0, done0, D0, kc, [], vds"
VRO = VR("Lcr2.obn(out, Wb, Q)", "I0", "N0", "eof0", "base0", "stop0", "vds", "hd0")
CZF = "Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, False{}, vds}"
CZT = "Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, True{}, vds}"
HYP = ("+hk: {R4.isok(K) == True{} : Bool}, +hB0: {Nat.is_lt(0n, B) == True{} : Bool}, +h1: {Nat.is_lt(e0, 2n) == False{} : Bool}, +e15: Nat, +h15: {e15 == 15n : Nat}, +hQ: {S.p2(e15) == Q : Nat}, "
       "+pq: U32, +hp: {U32.to_nat(pq) == Q : Nat}, +hp32: {pq == 32768 : U32}, +h32e: {e32 == 32n : Nat}")
HYA = "hk, hB0, h1, e15, h15, hQ, pq, hp, hp32, h32e"


def RRJC(cz, h="h"):
    return f"RRJ(C.ch_round(Lcr2.crz({cz}, z, e, ml, e0, {h}), fuel, lim, e), Lcr2.mes({cz}, z, e, out, B), Lcr2.fin({cz}), {RCA})"


o.append(f"""
# The round
# ---------

# FTO and VR over its views: RRJ, the measure below mesv(B, vds)
def HTF(lhs: C.Cr, {FTOP}, +fto: Lhr.FTO(lhs, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, vds), +vr: {VRO}) -> RRJ(lhs, Lcr2.mesv(B, vds), fo, {RCA}):
  match fto:
    case (+J, +f1):
      match f1:
        case (+hob, +f2):
          match f2:
            case (+T0, +f3):
              match f3:
                case (+W0, +f4):
                  match f4:
                    case (+G0, +f5):
                      match f5:
                        case (+done0, +f6):
                          match f6:
                            case (+D0, +f7):
                              match f7:
                                case (+kc, +f8):
                                  match f8:
                                    case (+r, +rcr):
                                      (J, HTR(lhs, K, z, e, lim, Q, {OJ("J")}, {WJ("J")}, ml, e0, Pv, Q6, e32, B, Tq, Lcr2.obn(out, Wb, Q), hk, Lrn1.rvt({RNJ}, r), Lrn1.rlh({RNJ}, r), Lcr2.mesv(B, vds), fo, hob, Lhu.RVM(B, {RNJ}, r), rcr,
                                        VW(z, e, lim, Q, ml, e0, Pv, Q6, e32, Lcr2.obn(out, Wb, Q), B, Tq, I0, N0, eof0, base0, stop0, hd0, K, {OJ("J")}, T0, W0, G0, done0, D0, kc, [], vds, r, vr)))

# Exported: the round from CRI at a hit whose flag is True: CRI again (son
# True, the run's last view) with the run's junk, the measure down
def ROUNDHT(+cz: Lcr2.Cz, +h: Bool, {RCP}, +fuel: Nat, {HYP}, +hh: {{Lcr2.hitr(cz, z, e, lim, ml, e0) == True{{}} : Bool}}, +hf: {{Lhf.hflr(cz, z, e, lim, ml, e0) == True{{}} : Bool}}, +cri: Lcr2.CRI(cz, {RCA})) -> {RRJC("cz")}:
  match cz:
    case Lcr2.Cz{{+w, +j, +d, +I, +N, +n, +eof, +P, +v, +base, +stop, +G, +m, +son, +vds}}:
      match son:
        case True{{}}:
          Nt.clash.ft({RRJC(CZT)}, hh)
        case False{{}}:
          match cri:
            case (+hy, +c1):
              match c1:
                case (+hcw, +c2):
                  match c2:
                    case (+hsk, +c3):
                      match c3:
                        case (+hnf, +c4):
                          match c4:
                            case (+hdn, +vr):
                              HTF(C.ch_round(Lcr2.crz({CZF}, z, e, ml, e0, h), fuel, lim, e), {RCA}, hk, I, N, eof, base, stop, False{{}}, vds, Lcr2.fin({CZF}),
                                Lhu.ROUNDT({CZF}, h, {RCA}, fuel, hk, hB0, h1, e15, h15, hQ, pq, hp, hp32, h32e, hh, hf, (hy, (hcw, (hsk, (hnf, (hdn, vr)))))), vr)
""")
open("lhv.bend", "w").write("".join(o))
print("lhv written")

# ------------------------------------------------------------------ lrd.bend
RDP = ("+w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +son: Bool, +vds: List<&2, Lrg.Vd>")
RDA = "w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds"
CZ = "Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}"
ROI = f"{RCA}, fuel"


def RO(nn, cz, h, out="out", Wb="Wb"):
    return f"RO3<{nn}, {cz}, {h}, K, z, e, lim, Q, {out}, {Wb}, ml, e0, Pv, Q6, e32, B, Tq, fuel>"


FT = f"@cz1: Lcr2.Cz -> @h1: Bool -> @o1: List<&2, U32> -> @w1: List<&2, U32> -> Lcr2.CRI(cz1, K, z, e, lim, Q, o1, w1, ml, e0, Pv, Q6, e32, B, Tq) -> {RO('p', 'cz1', 'h1', 'o1', 'w1')}"
CRZ0 = f"Lcr2.crz({CZ}, z, e, ml, e0, False{{}})"
O1 = OJ("J1")
W1 = WJ("J1")
O12 = OJ("Lk.lapp(J1, J2)")
W12 = WJ("Lk.lapp(J1, J2)")
M0 = f"Lcr2.mes({CZ}, z, e, out, B)"
M1 = f"Lcr2.mes(cz1, z, e, {O1}, B)"
M2 = f"Lcr2.mes(cz2, z, e, {O12}, B)"
RCP0 = RCP + ", +fuel: Nat"
r = [f"""# Every round from CRI, ch_rounds and C.chain with the junk relation, and
# the final strip (PAR-PLAN.md 10, step 6 (d); written by gen_lhv.py). A
# round from CRI is one of four kinds (lcr2's ROUNDN: no hit, son or not;
# lhf's ROUNDH: a hit with the flag False; lhv's ROUNDHT: a hit with the
# flag True, with junk J): each gives RRJ (J = [] but for ROUNDHT).
# ROUNDS3: k rounds always end in RD, CRI at out' = rev(Jall) ++ out and
# Wb' = Wb ++ Jall (the junk of the flag-True hits, in order), the measure
# never up and down at each round that is not the last (st: nr, fin);
# CHAIN3 is C.chain. STRIP: pieces put out over Wb ++ J with a suffix of
# out' are pieces over Wb with a suffix of out (ljk's UNJ, SFXU).
import Base
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/wstep.bend as Ws
import ../../../deflate/proof/stream.bend as St
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/lists.bend as Lk
import ../chain.bend as C
import ./lplace.bend as Lp
import ./lround.bend as Lr
import ./lcw2.bend as Lcw2
import ./lcr1.bend as Lcr1
import ./lcr2.bend as Lcr2
import ./lrg.bend as Lrg
import ./lhf.bend as Lhf
import ./ljk.bend as Ljk
import ./lhv.bend as Lhv

# The junk relation
# -----------------

def RV1(+a: {LU}, +b: {LU}, +acc: {LU}) -> {{Lk.rev_onto(Lk.lapp(a, b), acc) == Lk.rev_onto(b, Lk.rev_onto(a, acc)) : {LU}}}:
  match a:
    case Nil{{}}:
      {{==}}
    case Con{{+h, +t}}:
      RV1(t, b, Con{{h, acc}})

def RV2(+xs: {LU}, +acc: {LU}, +ys: {LU}) -> {{List.append(&2, U32, Lk.rev_onto(xs, acc), ys) == Lk.rev_onto(xs, List.append(&2, U32, acc, ys)) : {LU}}}:
  match xs:
    case Nil{{}}:
      {{==}}
    case Con{{+h, +t}}:
      RV2(t, Con{{h, acc}}, ys)

# Exported: two junks in turn are their concatenation
def OJJ(+J1: {LU}, +J2: {LU}, +out: {LU}) -> {{{OJ("J2", O1)} == {O12} : {LU}}}:
  Equal.trans({LU}, {OJ("J2", O1)}, Lk.rev_onto(J2, Lk.rev_onto(J1, out)), {O12},
    Equal.trans({LU}, {OJ("J2", O1)}, Lk.rev_onto(J2, {O1}), Lk.rev_onto(J2, Lk.rev_onto(J1, out)), RV2(J2, [], {O1}),
      Equal.cong({LU}, {LU}, l => Lk.rev_onto(J2, l), {O1}, Lk.rev_onto(J1, out), RV2(J1, [], out))),
    Equal.sym({LU}, {O12}, Lk.rev_onto(J2, Lk.rev_onto(J1, out)),
      Equal.trans({LU}, {O12}, Lk.rev_onto(Lk.lapp(J1, J2), out), Lk.rev_onto(J2, Lk.rev_onto(J1, out)), RV2(Lk.lapp(J1, J2), [], out), RV1(J1, J2, out))))

# Exported: CRI at no junk
def CRIW(+cz: Lcr2.Cz, {RCP}, +cri: Lcr2.CRI(cz, {RCA})) -> Lcr2.CRI(cz, K, z, e, lim, Q, {OJ("[]")}, {WJ("[]")}, ml, e0, Pv, Q6, e32, B, Tq):
  (%Equal.sym({LU}, Lk.lapp(Wb, []), Wb, Lk.lapp.nil(Wb)) : Lcr2.CRI(cz, K, z, e, lim, Q, out, _, ml, e0, Pv, Q6, e32, B, Tq); cri)

# Exported: lcr2's RRX as RRJ (no junk)
def RXJ(-cr: C.Cr, +mo: Nat, +fo: Bool, {RCP0}, +rx: Lcr2.RRX(cr, mo, fo, {ROI})) -> Lhv.RRJ(C.ch_round(cr, fuel, lim, e), mo, fo, {RCA}):
  match rx:
    case (+cz2, +x1):
      match x1:
        case (+h2, +x2):
          match x2:
            case (+eq, +x3):
              match x3:
                case (+cri, +x4):
                  match x4:
                    case (+le, +st):
                      ([], (cz2, (h2, (eq, (CRIW(cz2, {RCA}, cri), (le, st))))))

# The rounds
# ----------

# Exported: k rounds (C.ch_rounds) from cz: CRI at the junk J, the measure
# not up, and down unless k is 0, h stops them or no view is left
type RO3<-n: Nat, -cz: Lcr2.Cz, -h: Bool, -K: R4.Km, -z: {LU}, -e: Nat, -lim: U32, -Q: Nat, -out: {LU}, -Wb: {LU}, -ml: Nat, -e0: Nat, -Pv: Nat, -Q6: Nat, -e32: Nat, -B: Nat, -Tq: Lcr2.Vq, -fuel: Nat> is Data:
  RD{{J: {LU}, cz2: Lcr2.Cz, h2: Bool, eq: {{C.ch_rounds(n, Lcr2.crz(cz, z, e, ml, e0, h), fuel, lim, e) == Lcr2.crz(cz2, z, e, ml, e0, h2) : C.Cr}}, cri: Lcr2.CRI(cz2, K, z, e, lim, Q, {OJ("J")}, {WJ("J")}, ml, e0, Pv, Q6, e32, B, Tq),
     le: {{Nat.is_lt(Lcr2.mes(cz, z, e, out, B), Lcr2.mes(cz2, z, e, {OJ("J")}, B)) == False{{}} : Bool}}, st: {{Bool.or(Lcr2.nr(n, h), Bool.or(Lcr2.fin(cz), Nat.is_lt(Lcr2.mes(cz2, z, e, {OJ("J")}, B), Lcr2.mes(cz, z, e, out, B)))) == True{{}} : Bool}}}}

def RSZ3(+p: Nat, {RDP}, {RCP0}, +J1: {LU}, +cz1: Lcr2.Cz, +h1: Bool, +eq1: {{C.ch_round({CRZ0}, fuel, lim, e) == Lcr2.crz(cz1, z, e, ml, e0, h1) : C.Cr}},
    +le1: {{Nat.is_lt({M0}, {M1}) == False{{}} : Bool}}, +st1: {{Bool.or(Lcr2.fin({CZ}), Nat.is_lt({M1}, {M0})) == True{{}} : Bool}}, r2: {RO("p", "cz1", "h1", O1, W1)}) -> {RO("1n+p", CZ, "False{}")}:
  match r2:
    case RD{{+J2, +cz2, +h2, +eq2, +cri2, +le2, +st2}}:
      RD{{Lk.lapp(J1, J2), cz2, h2,
        Equal.trans(C.Cr, C.ch_rounds(1n+p, {CRZ0}, fuel, lim, e), C.ch_rounds(p, Lcr2.crz(cz1, z, e, ml, e0, h1), fuel, lim, e), Lcr2.crz(cz2, z, e, ml, e0, h2), Equal.cong(C.Cr, C.Cr, q => C.ch_rounds(p, q, fuel, lim, e), C.ch_round({CRZ0}, fuel, lim, e), Lcr2.crz(cz1, z, e, ml, e0, h1), eq1), eq2),
        (%Lk.lapp.assoc(Wb, J1, J2) : Lcr2.CRI(cz2, K, z, e, lim, Q, {O12}, _, ml, e0, Pv, Q6, e32, B, Tq); (%OJJ(J1, J2, out) : Lcr2.CRI(cz2, K, z, e, lim, Q, _, Lk.lapp({W1}, J2), ml, e0, Pv, Q6, e32, B, Tq); cri2)),
        Lcr1.LET({M2}, {M1}, {M0}, (%OJJ(J1, J2, out) : {{Nat.is_lt({M1}, Lcr2.mes(cz2, z, e, _, B)) == False{{}} : Bool}}; le2), le1),
        Lcr1.STR(Lcr2.fin({CZ}), {M2}, {M1}, {M0}, st1, (%OJJ(J1, J2, out) : {{Nat.is_lt({M1}, Lcr2.mes(cz2, z, e, _, B)) == False{{}} : Bool}}; le2))}}

def RSY3(+p: Nat, {RDP}, {RCP0}, +r1: Lhv.{RRJC(CZ, "False{}")}, f: {FT}) -> {RO("1n+p", CZ, "False{}")}:
  match r1:
    case (+J1, +y1):
      match y1:
        case (+cz1, +y2):
          match y2:
            case (+h1, +y3):
              match y3:
                case (+eq1, +y4):
                  match y4:
                    case (+cri1, +y5):
                      match y5:
                        case (+le1, +st1):
                          RSZ3(p, {RDA}, {RCA}, fuel, J1, cz1, h1, eq1, le1, st1, f(cz1, h1, {O1}, {W1}, cri1))

def ROUNDSF3(+g: Bool, +p: Nat, {RDP}, {RCP0}, {HYP}, +eg: {{Lhf.hflr({CZ}, z, e, lim, ml, e0) == g : Bool}}, +eb: {{Lcr2.hitr({CZ}, z, e, lim, ml, e0) == True{{}} : Bool}}, +cri: Lcr2.CRI({CZ}, {RCA}), f: {FT}) -> {RO("1n+p", CZ, "False{}")}:
  match g:
    case True{{}}:
      RSY3(p, {RDA}, {RCA}, fuel, Lhv.ROUNDHT({CZ}, False{{}}, {RCA}, fuel, {HYA}, eb, eg, cri), f)
    case False{{}}:
      RSY3(p, {RDA}, {RCA}, fuel, RXJ({CRZ0}, {M0}, Lcr2.fin({CZ}), {RCA}, fuel, Lhf.ROUNDH({CZ}, False{{}}, {RCA}, fuel, hk, hB0, eb, eg, cri)), f)

def ROUNDSB3(+b: Bool, +p: Nat, {RDP}, {RCP0}, {HYP}, +eb: {{Lcr2.hitr({CZ}, z, e, lim, ml, e0) == b : Bool}}, +cri: Lcr2.CRI({CZ}, {RCA}), f: {FT}) -> {RO("1n+p", CZ, "False{}")}:
  match b:
    case True{{}}:
      ROUNDSF3(Lhf.hflr({CZ}, z, e, lim, ml, e0), p, {RDA}, {RCA}, fuel, {HYA}, {{==}}, eb, cri, f)
    case False{{}}:
      RSY3(p, {RDA}, {RCA}, fuel, RXJ({CRZ0}, {M0}, Lcr2.fin({CZ}), {RCA}, fuel, Lcr2.ROUNDN({CZ}, False{{}}, {RCA}, fuel, hk, hB0, eb, cri)), f)

# Exported: k rounds (C.ch_rounds) from CRI, by induction on k: always RD
def ROUNDS3(+k: Nat, +cz: Lcr2.Cz, +h: Bool, {RCP0}, {HYP}, +cri: Lcr2.CRI(cz, {RCA})) -> {RO("k", "cz", "h")}:
  match k:
    case 0n:
      RD{{[], cz, h, {{==}}, CRIW(cz, {RCA}, cri), Lcr1.LTIRR(Lcr2.mes(cz, z, e, out, B)), {{==}}}}
    case 1n+(+p):
      match cz:
        case Lcr2.Cz{{+w, +j, +d, +I, +N, +n, +eof, +P, +v, +base, +stop, +G, +m, +son, +vds}}:
          match h:
            case True{{}}:
              RD{{[], {CZ}, False{{}}, {{==}}, CRIW({CZ}, {RCA}, cri), Lcr1.LTIRR({M0}), {{==}}}}
            case False{{}}:
              ROUNDSB3(Lcr2.hitr({CZ}, z, e, lim, ml, e0), p, {RDA}, {RCA}, fuel, {HYA}, {{==}}, cri,
                cz1 => g1 => o1 => w1 => c1 => ROUNDS3(p, cz1, g1, K, z, e, lim, Q, o1, w1, ml, e0, Pv, Q6, e32, B, Tq, fuel, {HYA}, c1))

# Exported: the chain (C.chain) through k rounds from the state with CRI
def CHAIN3(+k: Nat, {RDP}, {RCP0}, {HYP}, +cri: Lcr2.CRI({CZ}, {RCA})) -> Sigma<&2, &2, {{C.chain(k, fuel, Lcr2.rst(son, stop, Lrg.vsxs(z, vds, ml, e0)), C.Cb{{Lcw2.chw(w, d, z, I, N, n, e), base}}, lim, e) == C.ch_rounds(k, {CRZ0}, fuel, lim, e) : C.Cr}}, _ => {RO("k", CZ, "False{}")}>:
  ({{==}}, ROUNDS3(k, {CZ}, False{{}}, {RCA}, fuel, {HYA}, cri))

# The final strip
# ---------------

def STR2(+l: List<&2, Lp.Od>, +out: {LU}, +Wb: {LU}, +J: {LU}, +W2: {LU}, +sv: Ws.SFX(St.onto({OJ("J")}, []), W2), u: Ljk.UJ<Lp.ocd(l), W2, Wb, J>) -> Sigma<&2, &2, {LU}, W => Sigma<&2, &2, Lr.OU(Lp.ocd(l), W, Wb), _ => Ws.SFX(St.onto(out, []), W)>>:
  match u:
    case Ljk.UJ{{+W, +eW, +ou}}:
      (W, (ou, Ljk.SFXU(out, W, J, (%eW : Ws.SFX(St.onto({OJ("J")}, []), _); sv))))

# Exported: the output relation at the junk (lround's OUP at out', Wb') is
# pieces over Wb with a suffix of out
def STRIP(+em: Nat, +l: List<&2, Lp.Od>, +out: {LU}, +G: {LU}, +Wb: {LU}, +J: {LU}, +h: Lr.OUP(em, Lp.ocd(l), {OJ("J")}, G, {WJ("J")})) -> Sigma<&2, &2, {LU}, W => Sigma<&2, &2, Lr.OU(Lp.ocd(l), W, Wb), _ => Ws.SFX(St.onto(out, []), W)>>:
  match h:
    case (+W2, +h1):
      match h1:
        case (+ou, +h2):
          match h2:
            case (+hl, +sv):
              STR2(l, out, Wb, J, W2, sv, Ljk.UNJ(l, W2, Wb, J, ou))
"""]
open("lrd.bend", "w").write("".join(r))
print("lrd written")
