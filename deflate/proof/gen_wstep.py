# Generates wstep.bend: W.run against the model, slice by slice (the phase
# invariant INV and the step lemma STEP), then by fuel (RUN).
#   python3 gen_wstep.py > wstep.bend
# The view's extra bytes xb (and hxb: xb <= 16) are added as parameters
# by xparam.py's generic pass.
import re
import sys
import xparam

WIN = "Wp.win(z, I, N)"
EW = "Wr.ew(eof, N)"
ZR = "Lk.rev_onto(z, [])"
EZ = "Nat.add(Pk.lenn(z), xb)"
H = "Lk.lapp(os, G)"


def OUT(os):
    return f"Arr.AR.toArr(Pk.packr(e, {os}))"


# the context every lemma takes
CPL = [
    ("z", "List<&2, U32>"), ("I", "Nat"), ("N", "Nat"), ("n", "U32"), ("d", "Nat"), ("eof", "Bool"), ("e", "Nat"),
    ("lim", "U32"), ("Q", "Nat"), ("T", "List<&2, Bool>"), ("F", "List<&2, U32>"), ("G", "List<&2, U32>"),
    ("hd", "{Nat.is_lt(d, 32n) == True{} : Bool}"), ("h2", "{Nat.is_lt(2n+d, 32n) == True{} : Bool}"),
    ("hn", "{U32.to_nat(n) == N : Nat}"), ("hzI", "{Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}"),
    ("hE", "{Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}"), ("hEd", "{Nat.is_lt(Wr.ew(eof, N), Lk.Bd(d)) == True{} : Bool}"),
    ("he", "{Nat.is_lt(e, 32n) == True{} : Bool}"), ("h2e", "{Nat.is_lt(2n+e, 32n) == True{} : Bool}"),
    ("hlim", "{Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}"), ("hQ", "{S.p2(15n) == Q : Nat}"),
    ("hT", "{Nat.is_lt(S.blen(T), 128n) == False{} : Bool}"),
    ("dF1", "Nat"), ("FL", "Arr.D.BT"), ("lf", "List<&2, Nat>"), ("ef", "{St.fixlit() == lf : List<&2, Nat>}"),
    ("dF2", "Nat"), ("FD", "Arr.D.BT"), ("ld", "List<&2, Nat>"), ("ed", "{St.fixdst() == ld : List<&2, Nat>}"),
    ("hh", "{D.fixed_rich() == D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})} : D.Hs}"),
    ("hF1", "{Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}"), ("hF2", "{Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool}"),
    ("hN64", "{Nat.is_lt(Nat.add(N, 64n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}"),
]
CP = ", ".join(f"+{a}: {t}" for a, t in CPL)
CA = ", ".join(a for a, t in CPL)
# the arguments of the result types
TY = "z, I, N, n, d, eof, e, Q, T, F, G, lim"

SUF = "r, l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2"
SUP = ("+r: Hb.RS, +l1: List<&2, Nat>, +l2: List<&2, Nat>, +ts: List<&2, St.Tk>, +fin: Bool, +o: Nat, +fs: List<&2, St.Fb>, "
       "+ps: List<&2, List<&2, Bool>>, +dl1: Nat, +Lt1: Arr.D.BT, +nU1: U32, +dl2: Nat, +Lt2: Arr.D.BT, +nU2: U32")
SHF = "r, o, fs, ps, last"
SHP = "+r: Hb.RS, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +last: Bool"
SSF = "p, P, bs, fin, o, fs, ps, left"
SSP = ("+p: U32, +P: Nat, +bs: List<&2, U32>, +fin: Bool, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, "
       "+left: U32")


def SLHS(os, pos, s):
    return f"W.slice(sph({s}), W.avail(Hb.BR(d, {WIN}, n, srd({s})), eof), {OUT(os)}, {pos}, slast({s}), lim, eof)"


def STY(os, pos, s):
    return f"Sigma<&2, &2, Rr, x => SR({SLHS(os, pos, s)}, {TY}, {os}, {s}, x)>"


def INVT(os, pos, s):
    return f"INV(z, I, N, eof, T, Q, F, G, {os}, {pos}, {s})"


def GIT(m, r, os="os", pos="pos"):
    return f"Wh.GI(z, I, N, eof, T, Q, F, {m}, {r}, {os}, G, {pos})"


# the facts of GI, INV
def GIP(m, r):
    return ", ".join([
        "+hi: {Hb.rinv(%s) == True{} : Bool}" % r,
        "+hP: {Bool.and(Bool.not(eof), Nat.is_lt(N, Hb.rP(%s))) == False{} : Bool}" % r,
        "+hV: {Rd.VW(%s, %s, Nat.add(I, Hb.rP(%s)), Hb.rC(%s), Hb.rbuf(%s)) == S.app(Wm.menc(%s), T) : List<&2, Bool>}" % (ZR, EZ, r, r, r, m),
        "+hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}",
        "+hg: {Wh.gok(os, G, Q) == False{} : Bool}",
        "+hw: {Bool.and(Wm.mwf(%s, %s, Q), Mw.mwm(%s, os, mfl, Q)) == True{} : Bool}" % (m, H, m),
        "+hs: {Wm.msem(%s, %s) == F : List<&2, U32>}" % (m, H),
        "+pk: {mpk(%s) == True{} : Bool}" % m,
        "+al: {Dc.r8(Nat.add(mend(%s), S.blen(T))) == 0n : Nat}" % m,
        "+hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}",
    ])


GIA = "hi, hP, hV, hat, hg, hw, hs, pk, al, hO"


# GI's hw: the model well formed after the history (HWL), and after the
# member's part of it (HWR, Mw.mwm)
def HWL(m):
    return f"Arr.BP.and.l(Wm.mwf({m}, {H}, Q), Mw.mwm({m}, os, mfl, Q), hw)"


def HWR(m):
    return f"Arr.BP.and.r(Wm.mwf({m}, {H}, Q), Mw.mwm({m}, os, mfl, Q), hw)"


def HWC(m, a, b):
    return f"Eh.and.tt(Wm.mwf({m}, {H}, Q), Mw.mwm({m}, os, mfl, Q), {a}, {b})"
GIV = "(hi, (hP, (hV, (hat, (hg, (hw, hs))))))"


def unpack(var, ind, body):
    """match an INV's tail (pk, al, px): body(indent) gets g, pk, al, px"""
    s = f"{ind}match {var}:\n{ind}  case (+g, +q1):\n"
    i2 = ind + "    "
    s += f"{i2}match q1:\n{i2}  case (+pk, +q2):\n"
    i3 = i2 + "    "
    s += f"{i3}match q2:\n{i3}  case (+al, +px):\n"
    return s + body(i3 + "    ")


def ungi(ind, body):
    """match a GI g into hi .. hs"""
    s = ""
    i = ind
    cur = "g"
    names = ["hi", "hP", "hV", "hat", "hg", "hw"]
    for k, nm in enumerate(names):
        nxt = "g%d" % (k + 1) if k < 5 else "hs"
        s += f"{i}match {cur}:\n{i}  case (+{nm}, +{nxt}):\n"
        i += "    "
        cur = nxt
    return s + body(i)


def whuf_ret(name):
    """the result type of whuf.bend's lemma name, its own defs qualified"""
    import os, re
    src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "whuf.bend")).read()
    i = src.index("\ndef %s(" % name)
    j = src.index("\n    -> ", i)
    k = src.index(":\n  ", j)
    t = " ".join(x.strip() for x in src[j + 8:k].split("\n"))
    # xparam and mbparam put xb and mfl back
    t = re.sub(r"(?<![\w.])(GI)\(mfl, xb, ", r"\1(", t)
    return re.sub(r"(?<![\w.])(GI|kk|kr|bud|sm|sa|gok)\(", r"Wh.\1(", t)


def PKAL(m):
    return ("+pk: {mpk(%s) == True{} : Bool}, +al: {Dc.r8(Nat.add(mend(%s), S.blen(T))) == 0n : Nat}" % (m, m))


out = []
w = out.append

w("""# Step 5 of PROOF-PLAN.md's "Streaming": W.run against the model. A
# snapshot Sp says where the decoder stands between slices (before a
# header: SH; in a Huffman block with its tables: SU; in a stored block,
# the reader empty: SS; past the final block: SE); wz is the decoder's
# state it stands for. INV is the phase invariant: whuf's GI for the
# snapshot's model and reader, the paddings well formed (mpk), the stream
# a whole number of bytes from the model's end on (al: so a stored
# header is aligned), and the phase's own facts (PX). STEP: from INV, a
# slice goes on to a snapshot with INV, having read some bits (prog), or
# stops (window full: KF, input short: KI, end: SE). RUN: W.run with fuel
# past the window view's bits stops with INV.
# Generated by gen_wstep.py.
import Base
import ./spec.bend as S
import ./stream.bend as St
import ./reader.bend as Rd
import ./rbits.bend as RB
import ./hblock.bend as Hb
import ./wcodes.bend as Wc
import ./wbud.bend as Wb
import ./wslice.bend as Ws
import ./wmodel.bend as Wm
import ./wchk.bend as Wk
import ./wput.bend as Wp
import ./wrun.bend as Wr
import ./whuf.bend as Wh
import ./decoder.bend as Dc
import ./stored.bend as So
import ./hdyn.bend as Hd
import ./header.bend as Hh
import ./hdec.bend as Hdc
import ./enhist.bend as Eh
import ./wmem.bend as Mw
import ./wout.bend as Wo
import ./wvb.bend as Wv
import ./weof.bend as We
import ./hufflens.bend as Hl
import ../wdrive.bend as Wd
import ../deflate.bend as D
import ../window.bend as W
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/divmod.bend as DM

# Snapshots
# ---------

type Sp is Data:
  SH{%s}
  SU{%s}
  SS{%s}
  SE{r: Hb.RS, o: Nat, ps: List<&2, List<&2, Bool>>}

# how a slice left the decoder: live, window full, input short
type Sk is Data:
  KL{}
  KF{}
  KI{}

type Rr is Data:
  Rr{os: List<&2, U32>, pos: U32, s: Sp, k: Sk}
""" % (SHP.replace("+", ""), SUP.replace("+", ""), SSP.replace("+", "")))

PATS = {
    "SH": "SH{+r, +o, +fs, +ps, +last}",
    "SU": "SU{+r, +l1, +l2, +ts, +fin, +o, +fs, +ps, +dl1, +Lt1, +nU1, +dl2, +Lt2, +nU2}",
    "SS": "SS{+p, +P, +bs, +fin, +o, +fs, +ps, +left}",
    "SE": "SE{+r, +o, +ps}",
}


def sfun(name, ret, cases, extra=""):
    s = f"def {name}(+s: Sp{extra}) -> {ret}:\n  match s:\n"
    for k in ["SH", "SU", "SS", "SE"]:
        s += f"    case {PATS[k]}:\n      {cases[k]}\n"
    return s


w(sfun("srd", "Hb.RS", {"SH": "r", "SU": "r", "SS": "Hb.RS{p, 0, 0, P, 0n}", "SE": "r"}))
w(sfun("smod", "Wm.Mp", {"SH": "Wm.MH{o, fs, ps}", "SU": "Wm.MU{l1, l2, ts, fin, o, fs, ps}", "SS": "Wm.MS{bs, fin, o, fs, ps}", "SE": "Wm.MH{o, [], ps}"}))
w(sfun("slast", "Bool", {"SH": "last", "SU": "fin", "SS": "fin", "SE": "True{}"}))
w(sfun("sph", "W.Ph", {"SH": "W.PHead{}", "SU": "W.PHuf{D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}}", "SS": "W.PSto{left}", "SE": "W.PEnd{}"}))
w(sfun("sdone", "Bool", {"SH": "False{}", "SU": "False{}", "SS": "False{}", "SE": "True{}"}))
w("""def wrap(+k: Sk, ph: W.Ph) -> W.Ph:
  match k:
    case KL{}:
      ph
    case KF{}:
      W.PFull{ph}
    case KI{}:
      W.PIn{ph}

# the decoder's state a snapshot stands for (rs the input window)
def wz(+d: Nat, +rs: List<&2, U32>, +n: U32, +e: Nat, +os: List<&2, U32>, +pos: U32, +s: Sp, +k: Sk) -> W.Wz:
  W.Wz{Hb.BR(d, rs, n, srd(s)), Arr.AR.toArr(Pk.packr(e, os)), pos, wrap(k, sph(s)), slast(s)}

# the stream's end (bit offset) and its paddings well formed, from a model
# place on
def mend(+m: Wm.Mp) -> Nat:
  match m:
    case Wm.MH{+o, +fs, +ps}:
      Nat.add(o, S.blen(St.encp(fs, ps, o)))
    case Wm.MU{+l1, +l2, +ts, +fin, +o, +fs, +ps}:
      Nat.add(o, S.blen(St.encp(fs, ps, o)))
    case Wm.MS{+bs, +fin, +o, +fs, +ps}:
      Nat.add(o, S.blen(St.encp(fs, ps, o)))

def mpk(+m: Wm.Mp) -> Bool:
  match m:
    case Wm.MH{+o, +fs, +ps}:
      St.padsok(fs, ps, o)
    case Wm.MU{+l1, +l2, +ts, +fin, +o, +fs, +ps}:
      St.padsok(fs, ps, o)
    case Wm.MS{+bs, +fin, +o, +fs, +ps}:
      St.padsok(fs, ps, o)
""")
w(sfun("PX", "Data", {
    "SH": "{Dc.beq(last, Dc.isnilF(fs)) == True{} : Bool}",
    "SU": "Sigma<&2, &2, {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, _ => Sigma<&2, &2, {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, _ => {St.tsx(ts) == True{} : Bool}>>",
    "SS": "Sigma<&2, &2, {U32.to_nat(left) == St.lenb(bs) : Nat}, _ => {U32.is_eq(left, 0) == False{} : Bool}>",
    "SE": "{True{} == True{} : Bool}"}, ", +Q: Nat"))
w("""# Exported: the phase invariant
def INV(+z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +T: List<&2, Bool>, +Q: Nat, +F: List<&2, U32>, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +s: Sp) -> Data:
  Sigma<&2, &2, Wh.GI(z, I, N, eof, T, Q, F, smod(s), srd(s), os, G, pos), _ =>
  Sigma<&2, &2, {mpk(smod(s)) == True{} : Bool}, _ =>
  Sigma<&2, &2, {Dc.r8(Nat.add(mend(smod(s)), S.blen(T))) == 0n : Nat}, _ =>
  PX(s, Q)>>>

# a step read bits: the model's bits left fall (unless it stopped)
def prog(+k: Sk, +s2: Sp, +a: Nat, +b: Nat) -> Bool:
  match k:
    case KL{}:
      match s2:
        case SE{+r, +o, +ps}:
          True{}
        case SH{+r, +o, +fs, +ps, +last}:
          Nat.is_lt(a, b)
        case SU{+r, +l1, +l2, +ts, +fin, +o, +fs, +ps, +dl1, +Lt1, +nU1, +dl2, +Lt2, +nU2}:
          Nat.is_lt(a, b)
        case SS{+p, +P, +bs, +fin, +o, +fs, +ps, +left}:
          Nat.is_lt(a, b)
    case KF{}:
      True{}
    case KI{}:
      True{}

# a run stopped
def done(+k: Sk, +s: Sp) -> Bool:
  match k:
    case KL{}:
      sdone(s)
    case KF{}:
      True{}
    case KI{}:
      True{}

# a full window has less than a symbol's room left (258 bytes) below lim;
# the input runs short only before its end, with less than 1024 bytes
# past the reader (We.kin)
def kfull(+k: Sk, +eof: Bool, +pos: U32, +lim: U32, +N: Nat, +P: Nat) -> Bool:
  match k:
    case KL{}:
      True{}
    case KF{}:
      Nat.is_lt(U32.to_nat(lim), Nat.add(U32.to_nat(pos), 258n))
    case KI{}:
      We.kin(eof, N, P)

# Exported: the output window's facts after a slice or a run: at most lim
# bytes, and almost lim when full; and a stop short of input is not at the
# input's end
def OW(+os: List<&2, U32>, +pos: U32, +k: Sk, +eof: Bool, +lim: U32, +N: Nat, +P: Nat) -> Data:
  Sigma<&2, &2, {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, _ =>
  {kfull(k, eof, pos, lim, N, P) == True{} : Bool}>

# Exported: a slice's outcome from s: the state it gives (lhs), INV, prog,
# the output window's facts, the new window os2 extends the old one os
def SR(lhs: W.Wz, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +Q: Nat, +T: List<&2, Bool>, +F: List<&2, U32>, +G: List<&2, U32>, +lim: U32, +os: List<&2, U32>, +s: Sp, +x: Rr) -> Data:
  match x:
    case Rr{+os2, +pos2, +s2, +k}:
      Sigma<&2, &2, {lhs == wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, k) : W.Wz}, _ =>
      Sigma<&2, &2, INV(z, I, N, eof, T, Q, F, G, os2, pos2, s2), _ =>
      Sigma<&2, &2, {prog(k, s2, S.blen(Wm.menc(smod(s2))), S.blen(Wm.menc(smod(s)))) == True{} : Bool}, _ =>
      Sigma<&2, &2, OW(os2, pos2, k, eof, lim, N, Hb.rP(srd(s2))), _ => SFX(os2, os)>>>>

# Exported: a run's outcome: the state it gives (lhs), INV, stopped, the
# output window's facts, the new window os2 extends the old one os
def RQ(lhs: W.Wz, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +Q: Nat, +T: List<&2, Bool>, +F: List<&2, U32>, +G: List<&2, U32>, +lim: U32, +os: List<&2, U32>, +x: Rr) -> Data:
  match x:
    case Rr{+os2, +pos2, +s2, +k}:
      Sigma<&2, &2, {lhs == wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, k) : W.Wz}, _ =>
      Sigma<&2, &2, INV(z, I, N, eof, T, Q, F, G, os2, pos2, s2), _ =>
      Sigma<&2, &2, {done(k, s2) == True{} : Bool}, _ =>
      Sigma<&2, &2, OW(os2, pos2, k, eof, lim, N, Hb.rP(srd(s2))), _ => SFX(os2, os)>>>>

# The window only grows: SFX(L, H), L is H with bytes put in front (the
# model's output; wdi.bend uses them too)
def SFX(+L: List<&2, U32>, +H: List<&2, U32>) -> Data:
  Sigma<&2, &2, List<&2, U32>, Y => {L == Lk.lapp(Y, H) : List<&2, U32>}>

def sfx.cons(+b: U32, +L: List<&2, U32>, +H: List<&2, U32>, +s: SFX(L, H)) -> SFX(Con{b, L}, H):
  match s:
    case (+Y, +e):
      (Con{b, Y}, Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{b, l}, L, Lk.lapp(Y, H), e))

def sfx.rw(+L: List<&2, U32>, +L2: List<&2, U32>, +H: List<&2, U32>, +e: {L == L2 : List<&2, U32>}, +s: SFX(L, H)) -> SFX(L2, H):
  match s:
    case (+Y, +eY):
      (Y, Equal.trans(List<&2, U32>, L2, L, Lk.lapp(Y, H), Equal.sym(List<&2, U32>, L, L2, e), eY))

def sfx.trans(+L: List<&2, U32>, +M: List<&2, U32>, +H: List<&2, U32>, +s1: SFX(L, M), +s2: SFX(M, H)) -> SFX(L, H):
  match s1:
    case (+Y1, +e1):
      match s2:
        case (+Y2, +e2):
          (Lk.lapp(Y1, Y2), Equal.trans(List<&2, U32>, L, Lk.lapp(Y1, M), Lk.lapp(Lk.lapp(Y1, Y2), H), e1,
            Equal.trans(List<&2, U32>, Lk.lapp(Y1, M), Lk.lapp(Y1, Lk.lapp(Y2, H)), Lk.lapp(Lk.lapp(Y1, Y2), H), Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.lapp(Y1, l), M, Lk.lapp(Y2, H), e2),
              Equal.sym(List<&2, U32>, Lk.lapp(Lk.lapp(Y1, Y2), H), Lk.lapp(Y1, Lk.lapp(Y2, H)), Lk.lapp.assoc(Y1, Y2, H)))))

def rep.sfx(n: Nat, +d: Nat, +h: List<&2, U32>, +H: List<&2, U32>, +s: SFX(h, H)) -> SFX(St.rep(n, d, h), H):
  match n:
    case 0n:
      s
    case 1n+(+p):
      rep.sfx(p, d, Con{St.back(h, d), h}, H, sfx.cons(St.back(h, d), h, H, s))

def tsem.sfx(ts: List<&2, St.Tk>, +h: List<&2, U32>, +H: List<&2, U32>, +s: SFX(h, H)) -> SFX(St.tsem(ts, h), H):
  match ts:
    case Nil{}:
      s
    case Con{+t, +r}:
      match t:
        case St.TL{+b}:
          tsem.sfx(r, Con{b, h}, H, sfx.cons(b, h, H, s))
        case St.TC{+lc, +lx, +dc, +dx}:
          tsem.sfx(r, St.rep(St.tlen(lc, lx), St.tdist(dc, dx), h), H, rep.sfx(St.tlen(lc, lx), St.tdist(dc, dx), h, H, s))

def onto.sfx(bs: List<&2, U32>, +h: List<&2, U32>, +H: List<&2, U32>, +s: SFX(h, H)) -> SFX(St.onto(bs, h), H):
  match bs:
    case Nil{}:
      s
    case Con{+b, +t}:
      onto.sfx(t, Con{b, h}, H, sfx.cons(b, h, H, s))

# Small facts
# -----------

# L - P below 258 puts L below P + 258 (P <= L)
def SUBL(+P: Nat, +L: Nat, +hLP: {Nat.is_lt(L, P) == False{} : Bool}, +h: {Nat.is_lt(Nat.sub(L, P), 258n) == True{} : Bool}) -> {Nat.is_lt(L, Nat.add(P, 258n)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(L, Nat.add(P, 258n)), Nat.is_lt(Nat.add(P, Nat.sub(L, P)), Nat.add(P, 258n)), True{},
    Equal.cong(Nat, Bool, x => Nat.is_lt(x, Nat.add(P, 258n)), L, Nat.add(P, Nat.sub(L, P)), Equal.sym(Nat, Nat.add(P, Nat.sub(L, P)), L, Hl.add_sub(P, L, hLP))),
    Nt.lt.addl(P, Nat.sub(L, P), 258n, h))

def KR0.go(c: Bool, +pos: U32, +lim: U32, +e: {U32.is_lt(pos, lim) == c : Bool}, +h: {U32.is_eq(U32.div(D.pick(c, (lim - pos : U32), 0), 258), 0) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(lim), Nat.add(U32.to_nat(pos), 258n)) == True{} : Bool}:
  match c:
    case False{}:
      +P = U32.to_nat(pos)
      +L = U32.to_nat(lim)
      +h1 = Nt.nlt.le(L, P, Nt.u.nlt(pos, lim, e))
      +h2 = Equal.trans(Bool, Nat.is_lt(P, Nat.add(P, 258n)), Nat.is_lt(P, 1n+Nat.add(P, 257n)), True{},
        Equal.cong(Nat, Bool, x => Nat.is_lt(P, x), Nat.add(P, 258n), 1n+Nat.add(P, 257n), Arr.C4.Nat.add_succ(P, 257n)), Nt.le.addr(P, 257n))
      Nt.le.lt(L, P, Nat.add(P, 258n), h1, h2)
    case True{}:
      +P = U32.to_nat(pos)
      +L = U32.to_nat(lim)
      +A = (lim - pos : U32)
      +hLP = Arr.V.Lt.asym(P, L, Nt.u.lt(pos, lim, e))
      +eR = Arr.BP.U.sub(lim, pos, hLP)
      +ed = Nt.ueq(U32.div(A, 258), 0, h)
      +Mn = U32.to_nat(U32.mod(A, 258))
      +e2 = Equal.trans(Nat, Mn, Nat.add(Nat.mul(U32.to_nat(U32.div(A, 258)), U32.to_nat(258)), Mn), Nat.sub(L, P),
        Equal.cong(U32, Nat, x => Nat.add(Nat.mul(U32.to_nat(x), U32.to_nat(258)), Mn), 0, U32.div(A, 258), Equal.sym(U32, U32.div(A, 258), 0, ed)),
        Equal.trans(Nat, Nat.add(Nat.mul(U32.to_nat(U32.div(A, 258)), U32.to_nat(258)), Mn), U32.to_nat(A), Nat.sub(L, P), Nt.ud.eq(A, 258, DM.div.ok(A, 258, {==}, {==})), eR))
      +h1 = Equal.trans(Bool, Nat.is_lt(Nat.sub(L, P), 258n), Nat.is_lt(Mn, U32.to_nat(258)), True{},
        Equal.cong(Nat, Bool, x => Nat.is_lt(x, 258n), Nat.sub(L, P), Mn, Equal.sym(Nat, Mn, Nat.sub(L, P), e2)), Nt.ud.lt(A, 258, DM.div.ok(A, 258, {==}, {==})))
      SUBL(P, L, hLP, h1)

# Exported: no symbol's room (kr = 0) leaves less than 258 bytes below lim
def KR0(+pos: U32, +lim: U32, +h: {U32.is_eq(Wh.kr(pos, lim), 0) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(lim), Nat.add(U32.to_nat(pos), 258n)) == True{} : Bool}:
  KR0.go(U32.is_lt(pos, lim), pos, lim, {==}, h)

# Exported: no room at all, likewise
def RO0(+pos: U32, +lim: U32, +h: {U32.is_eq(W.room(pos, lim), 0) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(lim), Nat.add(U32.to_nat(pos), 258n)) == True{} : Bool}:
  KR0(pos, lim, Equal.trans(Bool, U32.is_eq(Wh.kr(pos, lim), 0), U32.is_eq(U32.div(0, 258), 0), True{},
    Equal.cong(U32, Bool, x => U32.is_eq(U32.div(x, 258), 0), W.room(pos, lim), 0, Nt.ueq(W.room(pos, lim), 0, h)), {==}))

# wc_run's tests moved along equations (over a variable hs: tables built
# inside a lambda overflow the checker)
def WC1(+x: Bool, +c: Bool, +e: {x == c : Bool}, +y: Bool, +k: U32, -br: D.Br, -out: Array<U32>, +pos: U32, -hs: D.Hs, +last: Bool) -> {W.wc_run(x, y, k, br, out, pos, hs, last) == W.wc_run(c, y, k, br, out, pos, hs, last) : W.Wz}:
  Equal.cong(Bool, W.Wz, b => W.wc_run(b, y, k, br, out, pos, hs, last), x, c, e)

def WC2(+x0: Bool, +x: Bool, +c: Bool, +e: {x == c : Bool}, +k: U32, -br: D.Br, -out: Array<U32>, +pos: U32, -hs: D.Hs, +last: Bool) -> {W.wc_run(x0, x, k, br, out, pos, hs, last) == W.wc_run(x0, c, k, br, out, pos, hs, last) : W.Wz}:
  Equal.cong(Bool, W.Wz, b => W.wc_run(x0, b, k, br, out, pos, hs, last), x, c, e)

def NZ(x: Nat, +h: {Bool.not(Nat.is_eq(x, 0n)) == True{} : Bool}) -> {Nat.is_lt(0n, x) == True{} : Bool}:
  match x:
    case 0n:
      Nt.clash.ft({Nat.is_lt(0n, 0n) == True{} : Bool}, h)
    case 1n+(+q):
      {==}

# a list with a first element is longer than its tail's
def POS(A: List<&2, Bool>, +B: List<&2, Bool>, +h: {Nat.is_lt(0n, S.blen(A)) == True{} : Bool}) -> {Nat.is_lt(0n, S.blen(S.app(A, B))) == True{} : Bool}:
  match A:
    case Nil{}:
      Nt.clash.ft({Nat.is_lt(0n, S.blen(S.app([], B))) == True{} : Bool}, h)
    case Con{+a, +t}:
      {==}

def LEA(A: List<&2, Bool>, +B: List<&2, Bool>) -> {Nat.is_lt(S.blen(B), 1n+S.blen(S.app(A, B))) == True{} : Bool}:
  match A:
    case Nil{}:
      Nt.le.refl(S.blen(B))
    case Con{+a, +t}:
      Nt.le.trans(S.blen(B), S.blen(S.app(t, B)), 1n+S.blen(S.app(t, B)), LEA(t, B), Nt.lt.le1(S.blen(S.app(t, B)), 1n+S.blen(S.app(t, B)), Nt.lt.self(S.blen(S.app(t, B)))))

def LTA(A: List<&2, Bool>, +B: List<&2, Bool>, +h: {Nat.is_lt(0n, S.blen(A)) == True{} : Bool}) -> {Nat.is_lt(S.blen(B), S.blen(S.app(A, B))) == True{} : Bool}:
  match A:
    case Nil{}:
      Nt.clash.ft({Nat.is_lt(S.blen(B), S.blen(S.app([], B))) == True{} : Bool}, h)
    case Con{+a, +t}:
      LEA(t, B)

# X == A ++ B with A nonempty: B is shorter
def LTX(+A: List<&2, Bool>, +B: List<&2, Bool>, +X: List<&2, Bool>, +e: {X == S.app(A, B) : List<&2, Bool>}, +h: {Nat.is_lt(0n, S.blen(A)) == True{} : Bool}) -> {Nat.is_lt(S.blen(B), S.blen(X)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(S.blen(B), S.blen(X)), Nat.is_lt(S.blen(B), S.blen(S.app(A, B))), True{},
    Equal.cong(List<&2, Bool>, Bool, y => Nat.is_lt(S.blen(B), S.blen(y)), X, S.app(A, B), e), LTA(A, B, h))

# X == A ++ B: B is not longer
def LEX(+A: List<&2, Bool>, +B: List<&2, Bool>, +X: List<&2, Bool>, +e: {X == S.app(A, B) : List<&2, Bool>}) -> {Nat.is_lt(S.blen(B), 1n+S.blen(X)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(S.blen(B), 1n+S.blen(X)), Nat.is_lt(S.blen(B), 1n+S.blen(S.app(A, B))), True{},
    Equal.cong(List<&2, Bool>, Bool, y => Nat.is_lt(S.blen(B), 1n+S.blen(y)), X, S.app(A, B), e), LEA(A, B))

def LTL(t: Nat, +x: Nat, +y: Nat, +h: {Nat.is_lt(x, y) == True{} : Bool}) -> {Nat.is_lt(Nat.add(t, x), Nat.add(t, y)) == True{} : Bool}:
  match t:
    case 0n:
      h
    case 1n+(+q):
      LTL(q, x, y, h)

def LTC(t: Nat, +x: Nat, +y: Nat, +h: {Nat.is_lt(Nat.add(t, x), Nat.add(t, y)) == True{} : Bool}) -> {Nat.is_lt(x, y) == True{} : Bool}:
  match t:
    case 0n:
      h
    case 1n+(+q):
      LTC(q, x, y, h)

def LTRW(+x: Nat, +x2: Nat, +y: Nat, +y2: Nat, +ex: {x == x2 : Nat}, +ey: {y == y2 : Nat}, +h: {Nat.is_lt(x, y) == True{} : Bool}) -> {Nat.is_lt(x2, y2) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(x2, y2), Nat.is_lt(x, y2), True{}, Equal.cong(Nat, Bool, a => Nat.is_lt(a, y2), x2, x, Equal.sym(Nat, x, x2, ex)),
    Equal.trans(Bool, Nat.is_lt(x, y2), Nat.is_lt(x, y), True{}, Equal.cong(Nat, Bool, b => Nat.is_lt(x, b), y2, y, Equal.sym(Nat, y, y2, ey)), h))

# A + Y == B + T, A2 + Y == B2 + T, B2 < B: A2 < A
def CMP(+A: Nat, +Yn: Nat, +B: Nat, +Tn: Nat, +A2: Nat, +B2: Nat, +e1: {Nat.add(A, Yn) == Nat.add(B, Tn) : Nat}, +e2: {Nat.add(A2, Yn) == Nat.add(B2, Tn) : Nat}, +h: {Nat.is_lt(B2, B) == True{} : Bool}) -> {Nat.is_lt(A2, A) == True{} : Bool}:
  +s1 = LTL(Tn, B2, B, h)
  +x1 = Equal.trans(Nat, Nat.add(Tn, B2), Nat.add(B2, Tn), Nat.add(Yn, A2), Arr.C4.Nat.add_comm(Tn, B2),
    Equal.trans(Nat, Nat.add(B2, Tn), Nat.add(A2, Yn), Nat.add(Yn, A2), Equal.sym(Nat, Nat.add(A2, Yn), Nat.add(B2, Tn), e2), Arr.C4.Nat.add_comm(A2, Yn)))
  +y1 = Equal.trans(Nat, Nat.add(Tn, B), Nat.add(B, Tn), Nat.add(Yn, A), Arr.C4.Nat.add_comm(Tn, B),
    Equal.trans(Nat, Nat.add(B, Tn), Nat.add(A, Yn), Nat.add(Yn, A), Equal.sym(Nat, Nat.add(A, Yn), Nat.add(B, Tn), e1), Arr.C4.Nat.add_comm(A, Yn)))
  LTC(Yn, A2, A, LTRW(Nat.add(Tn, B2), Nat.add(Yn, A2), Nat.add(Tn, B), Nat.add(Yn, A), x1, y1, s1))

# a token's bits are not empty
def TK1(+t: St.Tk, +q: List<&2, St.Tk>, +l1: List<&2, Nat>, +l2: List<&2, Nat>, +h: List<&2, U32>, +hw: {Hb.tsw(Con{t, q}, l1, l2, h) == True{} : Bool}) -> {Nat.is_lt(0n, S.blen(St.enct(l1, l2, t))) == True{} : Bool}:
  match t:
    case St.TL{+b}:
      +B = U32.to_nat(b)
      +w1 = Arr.BP.and.l(Hb.tkL(l1, b), Hb.tsw(q, l1, l2, Con{b, h}), hw)
      +w2 = Arr.BP.and.r(U32.is_eq(U32.shrn(b, 8n), 0), Bool.and(Nat.is_lt(B, 256n), Hb.live(l1, B)), w1)
      +w3 = Arr.BP.and.r(Nat.is_lt(B, 256n), Hb.live(l1, B), w2)
      +w4 = Arr.BP.and.r(Nat.is_lt(B, S.lenl(l1)), Bool.not(Nat.is_eq(S.nth(l1, B), 0n)), w3)
      Equal.trans(Bool, Nat.is_lt(0n, S.blen(S.hbits(l1, B))), Nat.is_lt(0n, S.nth(l1, B)), True{},
        Equal.cong(Nat, Bool, x => Nat.is_lt(0n, x), S.blen(S.hbits(l1, B)), S.nth(l1, B), Hdc.blen.msb(S.nth(l1, B), S.hcode(l1, B))), NZ(S.nth(l1, B), w4))
    case St.TC{+lc, +lx, +dc, +dx}:
      +L = Nat.add(257n, U32.to_nat(lc))
      +A1 = Nat.is_lt(U32.to_nat(lc), 29n)
      +A2 = Nat.is_lt(U32.to_nat(dc), 30n)
      +A3 = Nat.is_lt(U32.to_nat(lx), S.p2(U32.to_nat(D.len_extra(lc))))
      +A4 = Nat.is_lt(U32.to_nat(dx), S.p2(U32.to_nat(D.dist_extra(dc))))
      +A6 = Bool.and(Hb.live(l2, U32.to_nat(dc)), Bool.not(Nat.is_lt(Pk.lenn(h), St.tdist(dc, dx))))
      +w1 = Arr.BP.and.l(Hb.tkC(l1, l2, lc, lx, dc, dx, h), Hb.tsw(q, l1, l2, St.rep(St.tlen(lc, lx), St.tdist(dc, dx), h)), hw)
      +w2 = Arr.BP.and.r(A1, Bool.and(A2, Bool.and(A3, Bool.and(A4, Bool.and(Hb.live(l1, L), A6)))), w1)
      +w3 = Arr.BP.and.r(A2, Bool.and(A3, Bool.and(A4, Bool.and(Hb.live(l1, L), A6))), w2)
      +w4 = Arr.BP.and.r(A3, Bool.and(A4, Bool.and(Hb.live(l1, L), A6)), w3)
      +w5 = Arr.BP.and.r(A4, Bool.and(Hb.live(l1, L), A6), w4)
      +w6 = Arr.BP.and.l(Hb.live(l1, L), A6, w5)
      +w7 = Arr.BP.and.r(Nat.is_lt(L, S.lenl(l1)), Bool.not(Nat.is_eq(S.nth(l1, L), 0n)), w6)
      +h0 = Equal.trans(Bool, Nat.is_lt(0n, S.blen(S.hbits(l1, L))), Nat.is_lt(0n, S.nth(l1, L)), True{},
        Equal.cong(Nat, Bool, x => Nat.is_lt(0n, x), S.blen(S.hbits(l1, L)), S.nth(l1, L), Hdc.blen.msb(S.nth(l1, L), S.hcode(l1, L))), NZ(S.nth(l1, L), w7))
      POS(S.hbits(l1, L), S.app(S.bitsn(U32.to_nat(D.len_extra(lc)), lx), S.app(S.hbits(l2, U32.to_nat(dc)), S.bitsn(U32.to_nat(D.dist_extra(dc)), dx))), h0)

# a block's tokens and end of block: not empty
def ENCS(+ts: List<&2, St.Tk>, +l1: List<&2, Nat>, +l2: List<&2, Nat>, +h: List<&2, U32>, +hw: {Hb.tsw(ts, l1, l2, h) == True{} : Bool}) -> {Nat.is_lt(0n, S.blen(St.encts(l1, l2, ts))) == True{} : Bool}:
  match ts:
    case Nil{}:
      +w = Arr.BP.and.r(Nat.is_lt(256n, S.lenl(l1)), Bool.not(Nat.is_eq(S.nth(l1, 256n), 0n)), hw)
      Equal.trans(Bool, Nat.is_lt(0n, S.blen(S.hbits(l1, 256n))), Nat.is_lt(0n, S.nth(l1, 256n)), True{},
        Equal.cong(Nat, Bool, x => Nat.is_lt(0n, x), S.blen(S.hbits(l1, 256n)), S.nth(l1, 256n), Hdc.blen.msb(S.nth(l1, 256n), S.hcode(l1, 256n))), NZ(S.nth(l1, 256n), w))
    case Con{+t, +q}:
      POS(St.enct(l1, l2, t), St.encts(l1, l2, q), TK1(t, q, l1, l2, h, hw))

# the first K > 0 tokens (K at most the block's): not empty
def ENC1(K: Nat, +ts: List<&2, St.Tk>, +l1: List<&2, Nat>, +l2: List<&2, Nat>, +h: List<&2, U32>, +h0: {Nat.is_lt(0n, K) == True{} : Bool}, +hK: {Nat.is_lt(Hb.lent(ts), K) == False{} : Bool}, +hw: {Hb.tsw(ts, l1, l2, h) == True{} : Bool}) -> {Nat.is_lt(0n, S.blen(Wc.enctl(l1, l2, Wb.ttk(K, ts)))) == True{} : Bool}:
  match K ts:
    case 0n ts:
      Nt.clash.ft({Nat.is_lt(0n, S.blen(Wc.enctl(l1, l2, Wb.ttk(0n, ts)))) == True{} : Bool}, h0)
    case 1n+(+p) Nil{}:
      Nt.clash.ft({Nat.is_lt(0n, S.blen(Wc.enctl(l1, l2, Wb.ttk(1n+p, [])))) == True{} : Bool}, Equal.sym(Bool, True{}, False{}, hK))
    case 1n+(+p) Con{+t, +q}:
      POS(St.enct(l1, l2, t), Wc.enctl(l1, l2, Wb.ttk(p, q)), TK1(t, q, l1, l2, h, hw))

# the first M > 0 bytes (M at most the block's): not empty
def ENCB(M: Nat, +bs: List<&2, U32>, +h0: {Nat.is_lt(0n, M) == True{} : Bool}, +hM: {Nat.is_lt(M, 1n+St.lenb(bs)) == True{} : Bool}) -> {Nat.is_lt(0n, S.blen(S.bbits(Wo.tk(M, bs)))) == True{} : Bool}:
  match M bs:
    case 0n bs:
      Nt.clash.ft({Nat.is_lt(0n, S.blen(S.bbits(Wo.tk(0n, bs)))) == True{} : Bool}, h0)
    case 1n+(+p) Nil{}:
      Nt.lt0.no({Nat.is_lt(0n, S.blen(S.bbits(Wo.tk(1n+p, [])))) == True{} : Bool}, p, hM)
    case 1n+(+p) Con{+x, +t}:
      {==}

# a block's bits with its padding are as long as with pad's (pok)
def EBP(+fin: Bool, +o: Nat, +b: St.Blk, +p: List<&2, Bool>, +hp: {St.pok(b, o, p) == True{} : Bool}) -> {S.blen(St.encbp(fin, o, b, p)) == S.blen(St.encb(fin, o, b)) : Nat}:
  match b:
    case St.BS{+bs}:
      +R = S.app(S.bitsn(16n, U32.from_nat(St.lenb(bs))), S.app(S.bitsn(16n, U32.xor(U32.from_nat(St.lenb(bs)), 65535)), S.bbits(bs)))
      +Z = S.zeros(St.pad(Nat.add(o, 3n)))
      +ep = Equal.trans(Nat, S.blen(p), St.pad(Nat.add(o, 3n)), S.blen(Z), Pk.eq.true(S.blen(p), St.pad(Nat.add(o, 3n)), hp), Equal.sym(Nat, S.blen(Z), St.pad(Nat.add(o, 3n)), RB.zeros.len(St.pad(Nat.add(o, 3n)))))
      +ei = Equal.trans(Nat, S.blen(S.app(p, R)), Nat.add(S.blen(p), S.blen(R)), S.blen(S.app(Z, R)), RB.app.len(p, R),
        Equal.trans(Nat, Nat.add(S.blen(p), S.blen(R)), Nat.add(S.blen(Z), S.blen(R)), S.blen(S.app(Z, R)), Equal.cong(Nat, Nat, x => Nat.add(x, S.blen(R)), S.blen(p), S.blen(Z), ep), Equal.sym(Nat, S.blen(S.app(Z, R)), Nat.add(S.blen(Z), S.blen(R)), RB.app.len(Z, R))))
      Equal.trans(Nat, S.blen(S.app([fin, False{}, False{}], S.app(p, R))), Nat.add(3n, S.blen(S.app(p, R))), S.blen(S.app([fin, False{}, False{}], S.app(Z, R))), RB.app.len([fin, False{}, False{}], S.app(p, R)),
        Equal.trans(Nat, Nat.add(3n, S.blen(S.app(p, R))), Nat.add(3n, S.blen(S.app(Z, R))), S.blen(S.app([fin, False{}, False{}], S.app(Z, R))), Equal.cong(Nat, Nat, x => Nat.add(3n, x), S.blen(S.app(p, R)), S.blen(S.app(Z, R)), ei),
          Equal.sym(Nat, S.blen(S.app([fin, False{}, False{}], S.app(Z, R))), Nat.add(3n, S.blen(S.app(Z, R))), RB.app.len([fin, False{}, False{}], S.app(Z, R)))))
    case St.BF{+ts}:
      {==}
    case St.BD{+nl, +nd, +nc, +cl, +rle, +lit, +dst, +ts}:
      {==}

# the stream's end past a header: unchanged
def MEND(+fin: Bool, +b: St.Blk, +o: Nat, +rr: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +hp: {St.pok(b, o, St.hdP(ps)) == True{} : Bool}) -> {Nat.add(o, S.blen(St.encp(Con{St.Fb{fin, b}, rr}, ps, o))) == Nat.add(Nat.add(o, S.blen(St.encb(fin, o, b))), S.blen(St.encp(rr, St.tlP(ps), Nat.add(o, S.blen(St.encb(fin, o, b)))))) : Nat}:
  +A = St.encbp(fin, o, b, St.hdP(ps))
  +o2 = Nat.add(o, S.blen(St.encb(fin, o, b)))
  +B = St.encp(rr, St.tlP(ps), o2)
  +e1 = Equal.trans(Nat, S.blen(S.app(A, B)), Nat.add(S.blen(A), S.blen(B)), Nat.add(S.blen(St.encb(fin, o, b)), S.blen(B)), RB.app.len(A, B),
    Equal.cong(Nat, Nat, x => Nat.add(x, S.blen(B)), S.blen(A), S.blen(St.encb(fin, o, b)), EBP(fin, o, b, St.hdP(ps), hp)))
  Equal.trans(Nat, Nat.add(o, S.blen(S.app(A, B))), Nat.add(o, Nat.add(S.blen(St.encb(fin, o, b)), S.blen(B))), Nat.add(o2, S.blen(B)),
    Equal.cong(Nat, Nat, x => Nat.add(o, x), S.blen(S.app(A, B)), Nat.add(S.blen(St.encb(fin, o, b)), S.blen(B)), e1),
    Equal.sym(Nat, Nat.add(o2, S.blen(B)), Nat.add(o, Nat.add(S.blen(St.encb(fin, o, b)), S.blen(B))), Arr.C4.Nat.add_assoc(o, S.blen(St.encb(fin, o, b)), S.blen(B))))

def AL2(+fin: Bool, +b: St.Blk, +o: Nat, +rr: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +T: List<&2, Bool>, +hp: {St.pok(b, o, St.hdP(ps)) == True{} : Bool}, +al: {Dc.r8(Nat.add(Nat.add(o, S.blen(St.encp(Con{St.Fb{fin, b}, rr}, ps, o))), S.blen(T))) == 0n : Nat}) -> {Dc.r8(Nat.add(Nat.add(Nat.add(o, S.blen(St.encb(fin, o, b))), S.blen(St.encp(rr, St.tlP(ps), Nat.add(o, S.blen(St.encb(fin, o, b)))))), S.blen(T))) == 0n : Nat}:
  Equal.trans(Nat, Dc.r8(Nat.add(Nat.add(Nat.add(o, S.blen(St.encb(fin, o, b))), S.blen(St.encp(rr, St.tlP(ps), Nat.add(o, S.blen(St.encb(fin, o, b)))))), S.blen(T))), Dc.r8(Nat.add(Nat.add(o, S.blen(St.encp(Con{St.Fb{fin, b}, rr}, ps, o))), S.blen(T))), 0n,
    Equal.cong(Nat, Nat, x => Dc.r8(Nat.add(x, S.blen(T))), Nat.add(Nat.add(o, S.blen(St.encb(fin, o, b))), S.blen(St.encp(rr, St.tlP(ps), Nat.add(o, S.blen(St.encb(fin, o, b)))))), Nat.add(o, S.blen(St.encp(Con{St.Fb{fin, b}, rr}, ps, o))),
      Equal.sym(Nat, Nat.add(o, S.blen(St.encp(Con{St.Fb{fin, b}, rr}, ps, o))), Nat.add(Nat.add(o, S.blen(St.encb(fin, o, b))), S.blen(St.encp(rr, St.tlP(ps), Nat.add(o, S.blen(St.encb(fin, o, b)))))), MEND(fin, b, o, rr, ps, hp))), al)

# o + C a whole number of bytes, from the view's length and al
def ALN(+o: Nat, +C: Nat, +X: Nat, +Mn: Nat, +Tn: Nat, +e: {Nat.add(C, Nat.mul(X, 8n)) == Nat.add(Mn, Tn) : Nat}, +al: {Dc.r8(Nat.add(Nat.add(o, Mn), Tn)) == 0n : Nat}) -> {Dc.r8(Nat.add(o, C)) == 0n : Nat}:
  +a1 = Equal.cong(Nat, Nat, y => Dc.r8(Nat.add(o, y)), Nat.add(Nat.mul(X, 8n), C), Nat.add(C, Nat.mul(X, 8n)), Arr.C4.Nat.add_comm(Nat.mul(X, 8n), C))
  +a2 = Equal.cong(Nat, Nat, y => Dc.r8(Nat.add(o, y)), Nat.add(C, Nat.mul(X, 8n)), Nat.add(Mn, Tn), e)
  +a3 = Equal.cong(Nat, Nat, y => Dc.r8(y), Nat.add(o, Nat.add(Mn, Tn)), Nat.add(Nat.add(o, Mn), Tn), Equal.sym(Nat, Nat.add(Nat.add(o, Mn), Tn), Nat.add(o, Nat.add(Mn, Tn)), Arr.C4.Nat.add_assoc(o, Mn, Tn)))
  Equal.trans(Nat, Dc.r8(Nat.add(o, C)), Dc.r8(Nat.add(o, Nat.add(Nat.mul(X, 8n), C))), 0n, Equal.sym(Nat, Dc.r8(Nat.add(o, Nat.add(Nat.mul(X, 8n), C))), Dc.r8(Nat.add(o, C)), Dc.r8.strip(o, X, C)),
    Equal.trans(Nat, Dc.r8(Nat.add(o, Nat.add(Nat.mul(X, 8n), C))), Dc.r8(Nat.add(o, Nat.add(C, Nat.mul(X, 8n)))), 0n, a1,
      Equal.trans(Nat, Dc.r8(Nat.add(o, Nat.add(C, Nat.mul(X, 8n)))), Dc.r8(Nat.add(o, Nat.add(Mn, Tn))), 0n, a2,
        Equal.trans(Nat, Dc.r8(Nat.add(o, Nat.add(Mn, Tn))), Dc.r8(Nat.add(Nat.add(o, Mn), Tn)), 0n, a3, al))))
""")

# GIE: a stored block with no bytes left is before the next header
GITY = "+z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +T: List<&2, Bool>, +Q: Nat, +F: List<&2, U32>, +rd: Hb.RS, +os: List<&2, U32>, +G: List<&2, U32>, +pos: U32"
GIA0 = "z, I, N, eof, T, Q, F"
MS0 = "Wm.MS{[], fin, o, fs, ps}"
MH0 = "Wm.MH{o, fs, ps}"
w(f"""# a stored block with no bytes left: the model is before the next header
def GIE0({GITY}, +fin: Bool, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, gi: Wh.GI({GIA0}, Wm.MS{{[], fin, o, fs, ps}}, rd, os, G, pos)) -> Sigma<&2, &2, Wh.GI({GIA0}, Wm.MH{{o, fs, ps}}, rd, os, G, pos), _ => {{Dc.beq(fin, Dc.isnilF(fs)) == True{{}} : Bool}}>:
  match gi:
    case (+hi, +g1):
      match g1:
        case (+hP, +g2):
          match g2:
            case (+hV, +g3):
              match g3:
                case (+hat, +g4):
                  match g4:
                    case (+hg, +g5):
                      match g5:
                        case (+hw, +hs):
                          (({GIV.replace("hw", HWC(MH0, "Wm.MS.end.wf(fin, o, fs, ps, " + H + ", Q, " + HWL(MS0) + ")", "Mw.MWM.id(" + MS0 + ", " + MH0 + ", os, mfl, Q, " + HWR(MS0) + ", Wm.MS.end.wf(fin, o, fs, ps, Mw.MO(os, mfl), Q, Mw.MO.w(" + MS0 + ", os, mfl, Q, " + HWR(MS0) + ")))"))}), Wm.MS.fin([], fin, o, fs, ps, {H}, Q, {HWL(MS0)}))

# Exported: as GIE0, for bytes bs with lenb(bs) == 0
def GIE({GITY}, +bs: List<&2, U32>, +fin: Bool, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +hz: {{St.lenb(bs) == 0n : Nat}}, gi: Wh.GI({GIA0}, Wm.MS{{bs, fin, o, fs, ps}}, rd, os, G, pos)) -> Sigma<&2, &2, Wh.GI({GIA0}, Wm.MH{{o, fs, ps}}, rd, os, G, pos), _ => {{Dc.beq(fin, Dc.isnilF(fs)) == True{{}} : Bool}}>:
  match bs:
    case Nil{{}}:
      GIE0({GIA0}, rd, os, G, pos, fin, o, fs, ps, gi)
    case Con{{+b, +t}}:
      Nt.clash0(Sigma<&2, &2, Wh.GI({GIA0}, Wm.MH{{o, fs, ps}}, rd, os, G, pos), _ => {{Dc.beq(fin, Dc.isnilF(fs)) == True{{}} : Bool}}>, St.lenb(t), Equal.sym(Nat, 1n+St.lenb(t), 0n, hz))

# a U32 that is 0 and a length equal to it: the length is 0
def Z0(+x: U32, +L: Nat, +hL: {{U32.to_nat(x) == L : Nat}}, +h: {{U32.is_eq(x, 0) == True{{}} : Bool}}) -> {{L == 0n : Nat}}:
  Equal.trans(Nat, L, U32.to_nat(x), 0n, Equal.sym(Nat, U32.to_nat(x), L, hL), Equal.cong(U32, Nat, y => U32.to_nat(y), x, 0, Hh.ueq(x, 0, h)))

# the invariant's facts
def INV.R({GITY.replace("+rd: Hb.RS, ", "")}, +s: Sp, hI: {INVT("os", "pos", "s")}) -> {{Hb.rinv(srd(s)) == True{{}} : Bool}}:
  match hI:
    case (+g, +q):
      match g:
        case (+hi, +g1):
          hi

def INV.P({GITY.replace("+rd: Hb.RS, ", "")}, +s: Sp, hI: {INVT("os", "pos", "s")}) -> {{Bool.and(Bool.not(eof), Nat.is_lt(N, Hb.rP(srd(s)))) == False{{}} : Bool}}:
  match hI:
    case (+g, +q):
      match g:
        case (+hi, +g1):
          match g1:
            case (+hP, +g2):
              hP

def INV.V({GITY.replace("+rd: Hb.RS, ", "")}, +s: Sp, hI: {INVT("os", "pos", "s")}) -> {{Rd.VW({ZR}, {EZ}, Nat.add(I, Hb.rP(srd(s))), Hb.rC(srd(s)), Hb.rbuf(srd(s))) == S.app(Wm.menc(smod(s)), T) : List<&2, Bool>}}:
  match hI:
    case (+g, +q):
      match g:
        case (+hi, +g1):
          match g1:
            case (+hP, +g2):
              match g2:
                case (+hV, +g3):
                  hV

# the window view's length is the model's bits' plus a constant
def VLEN(+z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +hE: {{Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{{}} : Bool}}, +hzI: {{Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{{}} : Bool}}, +T: List<&2, Bool>, +r: Hb.RS, +m: Wm.Mp,
    +hP: {{Bool.and(Bool.not(eof), Nat.is_lt(N, Hb.rP(r))) == False{{}} : Bool}}, +hV: {{Rd.VW({ZR}, {EZ}, Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r)) == S.app(Wm.menc(m), T) : List<&2, Bool>}})
    -> {{Nat.add(S.blen(Hb.rview({WIN}, {EW}, r)), S.blen(Wr.wy(eof, z, I, N))) == Nat.add(S.blen(Wm.menc(m)), S.blen(T)) : Nat}}:
  +V = Hb.rview({WIN}, {EW}, r)
  +Y = Wr.wy(eof, z, I, N)
  +Wv = Rd.VW({ZR}, {EZ}, Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r))
  Equal.trans(Nat, Nat.add(S.blen(V), S.blen(Y)), S.blen(S.app(V, Y)), Nat.add(S.blen(Wm.menc(m)), S.blen(T)), Equal.sym(Nat, S.blen(S.app(V, Y)), Nat.add(S.blen(V), S.blen(Y)), RB.app.len(V, Y)),
    Equal.trans(Nat, S.blen(S.app(V, Y)), S.blen(Wv), Nat.add(S.blen(Wm.menc(m)), S.blen(T)), Equal.cong(List<&2, Bool>, Nat, x => S.blen(x), S.app(V, Y), Wv, Equal.sym(List<&2, Bool>, Wv, S.app(V, Y), Wr.WX(eof, z, I, N, hE, hzI, Hb.rP(r), Hb.rC(r), Hb.rbuf(r), hP))),
      Equal.trans(Nat, S.blen(Wv), S.blen(S.app(Wm.menc(m), T)), Nat.add(S.blen(Wm.menc(m)), S.blen(T)), Equal.cong(List<&2, Bool>, Nat, x => S.blen(x), Wv, S.app(Wm.menc(m), T), hV), RB.app.len(Wm.menc(m), T))))

# Exported: fewer model bits left, fewer window bits left
def MEAS(+z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +hE: {{Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{{}} : Bool}}, +hzI: {{Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{{}} : Bool}}, +T: List<&2, Bool>,
    +r: Hb.RS, +m: Wm.Mp, +hP: {{Bool.and(Bool.not(eof), Nat.is_lt(N, Hb.rP(r))) == False{{}} : Bool}}, +hV: {{Rd.VW({ZR}, {EZ}, Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r)) == S.app(Wm.menc(m), T) : List<&2, Bool>}},
    +r2: Hb.RS, +m2: Wm.Mp, +hP2: {{Bool.and(Bool.not(eof), Nat.is_lt(N, Hb.rP(r2))) == False{{}} : Bool}}, +hV2: {{Rd.VW({ZR}, {EZ}, Nat.add(I, Hb.rP(r2)), Hb.rC(r2), Hb.rbuf(r2)) == S.app(Wm.menc(m2), T) : List<&2, Bool>}},
    +h: {{Nat.is_lt(S.blen(Wm.menc(m2)), S.blen(Wm.menc(m))) == True{{}} : Bool}}) -> {{Nat.is_lt(S.blen(Hb.rview({WIN}, {EW}, r2)), S.blen(Hb.rview({WIN}, {EW}, r))) == True{{}} : Bool}}:
  CMP(S.blen(Hb.rview({WIN}, {EW}, r)), S.blen(Wr.wy(eof, z, I, N)), S.blen(Wm.menc(m)), S.blen(T), S.blen(Hb.rview({WIN}, {EW}, r2)), S.blen(Wm.menc(m2)),
    VLEN(z, I, N, eof, hE, hzI, T, r, m, hP, hV), VLEN(z, I, N, eof, hE, hzI, T, r2, m2, hP2, hV2), h)
""")

# ---------------------------------------------------------------- STEP.U
SUv = f"SU{{{SUF}}}"
HS = "D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}"
KK = "Wh.kk(eof, r, n, pos, lim)"
KR = "Wh.kr(pos, lim)"
K = f"U32.to_nat({KK})"
BRr = f"Hb.BR(d, {WIN}, n, r)"


def INVV(px):
    return f"({GIV}, (pk, (al, {px})))"


def wc(c1, c2):
    return f"W.wc_run({c1}, {c2}, {KK}, {BRr}, {OUT('os')}, pos, {HS}, fin)"


HSKA = ("z, I, N, n, d, eof, e, lim, Q, T, F, hd, h2, hn, hzI, hE, hEd, he, h2e, hlim, hQ, hT, l1, l2, ts, fin, o, fs, ps, "
        "dl1, Lt1, nU1, dl2, Lt2, nU2, ht1, ht2, r, os, G, pos, hi, hP, hV, hat, hg, HW, hs, HM, e1, e2, e3")
MUv = "Wm.MU{l1, l2, ts, fin, o, fs, ps}"
HSKO = HSKA.replace("HW", HWL(MUv)).replace("HM, ", "")
HSKA = HSKA.replace("HW", HWL(MUv)).replace("HM", HWR(MUv))
w(f"""# The Huffman phase
# -----------------

def STEP.UK({CP}, +os: List<&2, U32>, +pos: U32, {SUP}, {PKAL(MUv)}, +ht1: {{Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{{}} : Bool}}, +ht2: {{Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{{}} : Bool}}, +hx: {{St.tsx(ts) == True{{}} : Bool}},
    +pr: {{Nat.is_lt(S.blen(Wm.menc(Wm.MU{{l1, l2, Wb.tdp({K}, ts), fin, o, fs, ps}})), S.blen(Wm.menc({MUv}))) == True{{}} : Bool}}, +ob: {{Nat.is_lt(Pk.lenn(St.tsem(Wb.ttk({K}, ts), os)), 1n+U32.to_nat(lim)) == True{{}} : Bool}}, hres: {whuf_ret("HSK")}) -> {STY("os", "pos", SUv)}:
  match hres:
   case (+r2, +u1):
    match u1:
     case (+eq, +gi):
      (Rr{{St.tsem(Wb.ttk({K}, ts), os), Hb.tsa(Wb.ttk({K}, ts), pos), SU{{r2, l1, l2, Wb.tdp({K}, ts), fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}}, KL{{}}}},
       (eq, ((gi, (pk, (al, (ht1, (ht2, Wk.tsx.tdp({K}, ts, hx)))))), (pr, ((ob, {{==}}), tsem.sfx(Wb.ttk({K}, ts), os, os, ([], {{==}})))))))

def STEP.UE({CP}, +os: List<&2, U32>, +pos: U32, {SUP}, {PKAL(MUv)},
    +pr: {{Nat.is_lt(S.blen(Wm.menc(Wm.MH{{o, fs, ps}})), S.blen(Wm.menc({MUv}))) == True{{}} : Bool}}, +ob: {{Nat.is_lt(Pk.lenn(St.tsem(ts, os)), 1n+U32.to_nat(lim)) == True{{}} : Bool}}, hres: {whuf_ret("HSE")}) -> {STY("os", "pos", SUv)}:
  match hres:
   case (+r2, +u1):
    match u1:
     case (+eq, +q):
      match q:
        case (+hfin, +gi):
          (Rr{{St.tsem(ts, os), Hb.tsa(ts, pos), SH{{r2, o, fs, ps, fin}}, KL{{}}}},
           (eq, ((gi, (pk, (al, hfin))), (pr, ((ob, {{==}}), tsem.sfx(ts, os, os, ([], {{==}})))))))

def STEP.U1(c1: Bool, c2: Bool, c3: Bool, {CP}, +os: List<&2, U32>, +pos: U32, {SUP},
    +e1: {{U32.is_eq({KR}, 0) == c1 : Bool}}, +e2: {{U32.is_eq({KK}, 0) == c2 : Bool}}, +e3: {{Nat.is_lt(Hb.lent(ts), {K}) == c3 : Bool}},
    {GIP("Wm.MU{l1, l2, ts, fin, o, fs, ps}", "r")}, +ht1: {{Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{{}} : Bool}}, +ht2: {{Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{{}} : Bool}}, +hx: {{St.tsx(ts) == True{{}} : Bool}})
    -> {STY("os", "pos", SUv)}:
  match c1:
    case True{{}}:
      (Rr{{os, pos, {SUv}, KF{{}}}}, (WC1(U32.is_eq({KR}, 0), True{{}}, e1, U32.is_eq({KK}, 0), {KK}, {BRr}, {OUT('os')}, pos, {HS}, fin), ({INVV("(ht1, (ht2, hx))")}, ({{==}}, ((hO, KR0(pos, lim, e1)), ([], {{==}}))))))
    case False{{}}:
      match c2:
        case True{{}}:
          +q1 = WC1(U32.is_eq({KR}, 0), False{{}}, e1, U32.is_eq({KK}, 0), {KK}, {BRr}, {OUT('os')}, pos, {HS}, fin)
          +q2 = WC2(False{{}}, U32.is_eq({KK}, 0), True{{}}, e2, {KK}, {BRr}, {OUT('os')}, pos, {HS}, fin)
          (Rr{{os, pos, {SUv}, KI{{}}}}, (Equal.trans(W.Wz, {wc(f"U32.is_eq({KR}, 0)", f"U32.is_eq({KK}, 0)")}, {wc("False{}", f"U32.is_eq({KK}, 0)")}, {wc("False{}", "True{}")}, q1, q2), ({INVV("(ht1, (ht2, hx))")}, ({{==}}, ((hO, We.NEU(eof, z, I, N, n, hn, hzI, hE, hN64, T, hT, r, Wm.menc({MUv}), hi, hV, pos, lim, e1, e2)), ([], {{==}}))))))
        case False{{}}:
          match c3:
            case False{{}}:
              +hwt = Wm.MU.wt(l1, l2, ts, fin, o, fs, ps, {H}, Q, {HWL(MUv)})
              +pr = LTX(Wc.enctl(l1, l2, Wb.ttk({K}, ts)), Wm.menc(Wm.MU{{l1, l2, Wb.tdp({K}, ts), fin, o, fs, ps}}), Wm.menc(Wm.MU{{l1, l2, ts, fin, o, fs, ps}}), Wm.MU.enc({K}, l1, l2, ts, fin, o, fs, ps),
                ENC1({K}, ts, l1, l2, {H}, Ws.nz({KK}, e2), e3, hwt))
              STEP.UK({CA}, os, pos, {SUF}, pk, al, ht1, ht2, hx, pr, Wh.HSK.ob({HSKO}), Wh.HSK({HSKA}, hx))
            case True{{}}:
              +hwt = Wm.MU.wt(l1, l2, ts, fin, o, fs, ps, {H}, Q, {HWL(MUv)})
              +pr = LTX(St.encts(l1, l2, ts), Wm.menc(Wm.MH{{o, fs, ps}}), Wm.menc(Wm.MU{{l1, l2, ts, fin, o, fs, ps}}), {{==}}, ENCS(ts, l1, l2, {H}, hwt))
              STEP.UE({CA}, os, pos, {SUF}, pk, al, pr, Wh.HSE.ob({HSKO}), Wh.HSE({HSKA}, hx))

def STEP.U({CP}, +os: List<&2, U32>, +pos: U32, {SUP}, hI: {INVT("os", "pos", SUv)}, +hO: {{Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{{}} : Bool}}) -> {STY("os", "pos", SUv)}:
""")
w(unpack("hI", "  ", lambda i: f"{i}match px:\n{i}  case (+ht1, +px2):\n{i}    match px2:\n{i}      case (+ht2, +hx):\n{i}        STEP.UG({CA}, os, pos, {SUF}, g, pk, al, ht1, ht2, hx, hO)\n"))
w(f"""
def STEP.UG({CP}, +os: List<&2, U32>, +pos: U32, {SUP}, +g: {GIT(MUv, "r")}, {PKAL(MUv)}, +ht1: {{Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{{}} : Bool}}, +ht2: {{Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{{}} : Bool}}, +hx: {{St.tsx(ts) == True{{}} : Bool}}, +hO: {{Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{{}} : Bool}}) -> {STY("os", "pos", SUv)}:
""")
w(ungi("  ", lambda i: f"{i}STEP.U1(U32.is_eq({KR}, 0), U32.is_eq({KK}, 0), Nat.is_lt(Hb.lent(ts), {K}), {CA}, os, pos, {SUF}, {{==}}, {{==}}, {{==}}, {GIA}, ht1, ht2, hx)\n"))

# ---------------------------------------------------------------- STEP.S
SSv = f"SS{{{SSF}}}"
RSp = "Hb.RS{p, 0, 0, P, 0n}"
SM = "Wh.sm(eof, p, n, left, pos, lim)"
M = f"U32.to_nat({SM})"
ROOM = "W.room(pos, lim)"
BRs = f"Hb.BR(d, {WIN}, n, {RSp})"


def ws(c1, c2):
    return f"W.ws_run({c1}, {c2}, {SM}, left, {BRs}, {OUT('os')}, pos, fin)"


RS2 = f"Hb.RS{{So.posc(U32.to_nat(U32.and({SM}, 3)), So.posw(U32.to_nat(U32.shrn({SM}, 2n)), p)), 0, 0, Nat.add(P, {M}), 0n}}"
OS2 = f"St.onto(Wo.tk({M}, bs), os)"
POS2 = f"So.posc(U32.to_nat(U32.and({SM}, 3)), So.posw(U32.to_nat(U32.shrn({SM}, 2n)), pos))"
L2 = f"(left - {SM} : U32)"
HSDA = ("z, I, N, n, d, eof, e, lim, Q, T, F, hd, h2, hn, hzI, hE, hEd, he, h2e, hlim, hQ, hT, fin, bs, o, fs, ps, p, P, os, G, pos, left, hleft, "
        "hi, hP, hV, hat, hg, HW, hs, HM, e1, e2")
MSb0 = "Wm.MS{bs, fin, o, fs, ps}"
HSDO = HSDA.replace("HW", HWL(MSb0)).replace("HM, ", "")
HSDA = HSDA.replace("HW", HWL(MSb0)).replace("HM", HWR(MSb0))
w(f"""# The stored phase
# ----------------

def STEP.S3({CP}, +os: List<&2, U32>, +pos: U32, {SSP}, +ec: {{U32.is_eq({L2}, 0) == True{{}} : Bool}},
    +eq: {{{SLHS("os", "pos", SSv)} == W.wh_go(U32.is_eq({L2}, 0), {f"Hb.BR(d, {WIN}, n, {RS2})"}, {OUT(OS2)}, {POS2}, {L2}, fin) : W.Wz}},
    +pk: {{St.padsok(fs, ps, o) == True{{}} : Bool}}, +al: {{Dc.r8(Nat.add(Nat.add(o, S.blen(St.encp(fs, ps, o))), S.blen(T))) == 0n : Nat}},
    +pr2: {{Nat.is_lt(S.blen(Wm.menc(Wm.MH{{o, fs, ps}})), S.blen(Wm.menc(Wm.MS{{bs, fin, o, fs, ps}}))) == True{{}} : Bool}},
    +ob: {{Nat.is_lt(Pk.lenn({OS2}), 1n+U32.to_nat(lim)) == True{{}} : Bool}}, hres: Sigma<&2, &2, {GIT("Wm.MH{o, fs, ps}", RS2, OS2, POS2)}, _ => {{Dc.beq(fin, Dc.isnilF(fs)) == True{{}} : Bool}}>) -> {STY("os", "pos", SSv)}:
  match hres:
    case (+gi2, +hb):
      (Rr{{{OS2}, {POS2}, SH{{{RS2}, o, fs, ps, fin}}, KL{{}}}},
       (Equal.trans(W.Wz, {SLHS("os", "pos", SSv)}, W.wh_go(U32.is_eq({L2}, 0), {f"Hb.BR(d, {WIN}, n, {RS2})"}, {OUT(OS2)}, {POS2}, {L2}, fin), W.wh_go(True{{}}, {f"Hb.BR(d, {WIN}, n, {RS2})"}, {OUT(OS2)}, {POS2}, {L2}, fin), eq,
         Equal.cong(Bool, W.Wz, x => W.wh_go(x, {f"Hb.BR(d, {WIN}, n, {RS2})"}, {OUT(OS2)}, {POS2}, {L2}, fin), U32.is_eq({L2}, 0), True{{}}, ec)),
        ((gi2, (pk, (al, hb))), (pr2, ((ob, {{==}}), onto.sfx(Wo.tk({M}, bs), os, os, ([], {{==}})))))))

def STEP.S2(c: Bool, {CP}, +os: List<&2, U32>, +pos: U32, {SSP}, +ec: {{U32.is_eq({L2}, 0) == c : Bool}},
    +eq: {{{SLHS("os", "pos", SSv)} == W.wh_go(U32.is_eq({L2}, 0), {f"Hb.BR(d, {WIN}, n, {RS2})"}, {OUT(OS2)}, {POS2}, {L2}, fin) : W.Wz}},
    +hL: {{U32.to_nat({L2}) == St.lenb(Wo.dp({M}, bs)) : Nat}}, +gi: {GIT(f"Wm.MS{{Wo.dp({M}, bs), fin, o, fs, ps}}", RS2, OS2, POS2)},
    +pk: {{St.padsok(fs, ps, o) == True{{}} : Bool}}, +al: {{Dc.r8(Nat.add(Nat.add(o, S.blen(St.encp(fs, ps, o))), S.blen(T))) == 0n : Nat}},
    +pr: {{Nat.is_lt(S.blen(Wm.menc(Wm.MS{{Wo.dp({M}, bs), fin, o, fs, ps}})), S.blen(Wm.menc(Wm.MS{{bs, fin, o, fs, ps}}))) == True{{}} : Bool}}, +ob: {{Nat.is_lt(Pk.lenn({OS2}), 1n+U32.to_nat(lim)) == True{{}} : Bool}})
    -> {STY("os", "pos", SSv)}:
  match c:
    case False{{}}:
      (Rr{{{OS2}, {POS2}, SS{{So.posc(U32.to_nat(U32.and({SM}, 3)), So.posw(U32.to_nat(U32.shrn({SM}, 2n)), p)), Nat.add(P, {M}), Wo.dp({M}, bs), fin, o, fs, ps, {L2}}}, KL{{}}}},
       (Equal.trans(W.Wz, {SLHS("os", "pos", SSv)}, W.wh_go(U32.is_eq({L2}, 0), {f"Hb.BR(d, {WIN}, n, {RS2})"}, {OUT(OS2)}, {POS2}, {L2}, fin), W.wh_go(False{{}}, {f"Hb.BR(d, {WIN}, n, {RS2})"}, {OUT(OS2)}, {POS2}, {L2}, fin), eq,
         Equal.cong(Bool, W.Wz, x => W.wh_go(x, {f"Hb.BR(d, {WIN}, n, {RS2})"}, {OUT(OS2)}, {POS2}, {L2}, fin), U32.is_eq({L2}, 0), False{{}}, ec)),
        ((gi, (pk, (al, (hL, ec)))), (pr, ((ob, {{==}}), onto.sfx(Wo.tk({M}, bs), os, os, ([], {{==}})))))))
    case True{{}}:
      +pr2 = Nt.le.lt(S.blen(Wm.menc(Wm.MH{{o, fs, ps}})), S.blen(Wm.menc(Wm.MS{{Wo.dp({M}, bs), fin, o, fs, ps}})), S.blen(Wm.menc(Wm.MS{{bs, fin, o, fs, ps}})), LEA(S.bbits(Wo.dp({M}, bs)), St.encp(fs, ps, o)), pr)
      STEP.S3({CA}, os, pos, {SSF}, ec, eq, pk, al, pr2, ob, GIE(z, I, N, eof, T, Q, F, {RS2}, {OS2}, G, {POS2}, Wo.dp({M}, bs), fin, o, fs, ps, Z0({L2}, St.lenb(Wo.dp({M}, bs)), hL, ec), gi))

def STEP.SD({CP}, +os: List<&2, U32>, +pos: U32, {SSP}, {PKAL("Wm.MS{bs, fin, o, fs, ps}")},
    +pr: {{Nat.is_lt(S.blen(Wm.menc(Wm.MS{{Wo.dp({M}, bs), fin, o, fs, ps}})), S.blen(Wm.menc(Wm.MS{{bs, fin, o, fs, ps}}))) == True{{}} : Bool}}, +ob: {{Nat.is_lt(Pk.lenn({OS2}), 1n+U32.to_nat(lim)) == True{{}} : Bool}}, hres: {whuf_ret("HSD")}) -> {STY("os", "pos", SSv)}:
  match hres:
    case (+eq, +q):
      match q:
        case (+hL, +gi):
          STEP.S2(U32.is_eq({L2}, 0), {CA}, os, pos, {SSF}, {{==}}, eq, hL, gi, pk, al, pr, ob)

def STEP.S1(c1: Bool, c2: Bool, {CP}, +os: List<&2, U32>, +pos: U32, {SSP},
    +e1: {{U32.is_eq({ROOM}, 0) == c1 : Bool}}, +e2: {{U32.is_eq({SM}, 0) == c2 : Bool}},
    {GIP("Wm.MS{bs, fin, o, fs, ps}", RSp)}, +hleft: {{U32.to_nat(left) == St.lenb(bs) : Nat}}, +hl0: {{U32.is_eq(left, 0) == False{{}} : Bool}})
    -> {STY("os", "pos", SSv)}:
  match c1:
    case True{{}}:
      (Rr{{os, pos, {SSv}, KF{{}}}}, (Equal.cong(Bool, W.Wz, c => {ws("c", f"U32.is_eq({SM}, 0)")}, U32.is_eq({ROOM}, 0), True{{}}, e1), ({INVV("(hleft, hl0)")}, ({{==}}, ((hO, RO0(pos, lim, e1)), ([], {{==}}))))))
    case False{{}}:
      match c2:
        case True{{}}:
          +q1 = Equal.cong(Bool, W.Wz, c => {ws("c", f"U32.is_eq({SM}, 0)")}, U32.is_eq({ROOM}, 0), False{{}}, e1)
          +q2 = Equal.cong(Bool, W.Wz, c => {ws("False{}", "c")}, U32.is_eq({SM}, 0), True{{}}, e2)
          (Rr{{os, pos, {SSv}, KI{{}}}}, (Equal.trans(W.Wz, {ws(f"U32.is_eq({ROOM}, 0)", f"U32.is_eq({SM}, 0)")}, {ws("False{}", f"U32.is_eq({SM}, 0)")}, {ws("False{}", "True{}")}, q1, q2), ({INVV("(hleft, hl0)")}, ({{==}}, ((hO, We.NES(eof, z, I, N, n, hn, hzI, hE, hN64, T, hT, p, P, bs, fin, o, fs, ps, left, hi, hV, hleft, hl0, pos, lim, e1, e2)), ([], {{==}}))))))
        case False{{}}:
          +hM = Nt.le.rwb({M}, U32.to_nat(left), St.lenb(bs), hleft,
            Nt.le.trans({M}, U32.to_nat(W.min(left, {ROOM})), U32.to_nat(left), Ws.min.l(W.min(left, {ROOM}), Wh.sa(eof, p, n)), Ws.min.l(left, {ROOM})))
          +pr = LTX(S.bbits(Wo.tk({M}, bs)), Wm.menc(Wm.MS{{Wo.dp({M}, bs), fin, o, fs, ps}}), Wm.menc(Wm.MS{{bs, fin, o, fs, ps}}), Wm.MS.D.enc({M}, bs, fin, o, fs, ps),
            ENCB({M}, bs, Ws.nz({SM}, e2), hM))
          STEP.SD({CA}, os, pos, {SSF}, pk, al, pr, Wh.HSD.ob({HSDO}), Wh.HSD({HSDA}))

def STEP.S({CP}, +os: List<&2, U32>, +pos: U32, {SSP}, hI: {INVT("os", "pos", SSv)}, +hO: {{Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{{}} : Bool}}) -> {STY("os", "pos", SSv)}:
""")
w(unpack("hI", "  ", lambda i: f"{i}match px:\n{i}  case (+hleft, +hl0):\n{i}    STEP.SG({CA}, os, pos, {SSF}, g, pk, al, hleft, hl0, hO)\n"))
w(f"""
def STEP.SG({CP}, +os: List<&2, U32>, +pos: U32, {SSP}, +g: {GIT("Wm.MS{bs, fin, o, fs, ps}", RSp)}, {PKAL("Wm.MS{bs, fin, o, fs, ps}")}, +px: {{U32.to_nat(left) == St.lenb(bs) : Nat}}, +hl0: {{U32.is_eq(left, 0) == False{{}} : Bool}}, +hO: {{Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{{}} : Bool}}) -> {STY("os", "pos", SSv)}:
""")
w(ungi("  ", lambda i: f"{i}STEP.S1(U32.is_eq({ROOM}, 0), U32.is_eq({SM}, 0), {CA}, os, pos, {SSF}, {{==}}, {{==}}, {GIA}, px, hl0)\n"))

# ---------------------------------------------------------------- STEP.H
OK = "U32.is_le(D.pick(eof, 1, 1024), Wh.bud(eof, Hb.rpos(r), n))"


def SHv(fs, last):
    return f"SH{{r, o, {fs}, ps, {last}}}"


def MHC(b):
    return f"Wm.MH{{o, Con{{St.Fb{{fin, {b}}}, rr}}, ps}}"


FSC = "Con{St.Fb{fin, b}, rr}"


def o2(b):
    return f"Nat.add(o, S.blen(St.encb(fin, o, {b})))"


HDA = "z, I, N, n, d, eof, e, lim, Q, T, F, hd, h2, hn, hzI, hE, hEd, hQ, hT"


def pk2(b):
    return f"Arr.BP.and.r(St.pok({b}, o, St.hdP(ps)), St.padsok(rr, St.tlP(ps), {o2(b)}), pk)"


def pok(b):
    return f"Arr.BP.and.l(St.pok({b}, o, St.hdP(ps)), St.padsok(rr, St.tlP(ps), {o2(b)}), pk)"


def al2(b):
    return f"AL2(fin, {b}, o, rr, ps, T, {pok(b)}, al)"


def hdr(b, extra=""):
    # the header lemmas' parameters for the state SH{r, o, Con{Fb{fin, b}, rr}, ps, False}
    return f"{CP}, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +o: Nat, +fin: Bool, {extra}+rr: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +hok: {{{OK} == True{{}} : Bool}}, {GIP(MHC(b), 'r')}"


# fixed
BFt = "St.BF{ts}"
SUF2 = f"SU{{Hb.rk({WIN}, 3n, 3n, r), lf, ld, ts, fin, {o2(BFt)}, rr, St.tlP(ps), dF1, FL, 288, dF2, FD, 30}}"
MUfix = f"Wm.MU{{St.fixlit(), St.fixdst(), ts, fin, {o2(BFt)}, rr, St.tlP(ps)}}"
MUlf = f"Wm.MU{{lf, ld, ts, fin, {o2(BFt)}, rr, St.tlP(ps)}}"
w(f"""# The header phase
# ----------------

def STEP.HFK({hdr(BFt, "+ts: List<&2, St.Tk>, ")}, +pr: {{Nat.is_lt(S.blen(Wm.menc({MUlf})), S.blen(Wm.menc({MHC(BFt)}))) == True{{}} : Bool}}, hres: {whuf_ret("HFX")}) -> {STY("os", "pos", SHv(f"Con{{St.Fb{{fin, {BFt}}}, rr}}", "False{}"))}:
  match hres:
    case (+eq, +gi):
      (Rr{{os, pos, {SUF2}, KL{{}}}}, (eq, ((gi, ({pk2(BFt)}, ({al2(BFt)}, (hF1, (hF2, Wm.MF.tsx(fin, ts, o, rr, ps, {H}, Q, {HWL(MHC(BFt))})))))), (pr, ((hO, {{==}}), ([], {{==}}))))))

def STEP.HF({hdr(BFt, "+ts: List<&2, St.Tk>, ")}) -> {STY("os", "pos", SHv(f"Con{{St.Fb{{fin, {BFt}}}, rr}}", "False{}"))}:
  +eX1 = Wm.MF.enc(fin, ts, o, rr, ps)
  +eX2 = Equal.cong(Wm.Mp, List<&2, Bool>, m => S.app([fin, True{{}}, False{{}}], Wm.menc(m)), {MUfix}, {MUlf}, Wh.MUL(St.fixlit(), lf, ef, St.fixdst(), ld, ed, ts, fin, {o2(BFt)}, rr, St.tlP(ps)))
  +eX = Equal.trans(List<&2, Bool>, Wm.menc({MHC(BFt)}), S.app([fin, True{{}}, False{{}}], Wm.menc({MUfix})), S.app([fin, True{{}}, False{{}}], Wm.menc({MUlf})), eX1, eX2)
  +pr = LTX([fin, True{{}}, False{{}}], Wm.menc({MUlf}), Wm.menc({MHC(BFt)}), eX, {{==}})
  STEP.HFK({CA}, os, pos, r, o, fin, ts, rr, ps, hok, {GIA}, pr, Wh.HFX({HDA}, fin, ts, o, rr, ps, r, os, G, pos, hi, hP, hV, hat, hg, {HWL(MHC(BFt))}, hs, {HWR(MHC(BFt))}, hok, lf, ef, ld, ed, FL, FD, hh))
""")

# dynamic
BDt = "St.BD{nl, nd, nc, cl, rle, lit, dst, ts}"
T9 = "Hh.Tr(9n, Hd.rlS(Hd.ann(rle), [], 0))"
U9 = "(U32.from_nat(Nat.sub(nl, 257n)) + 257 : U32)"
U5 = "(U32.from_nat(Nat.sub(nd, 1n)) + 1 : U32)"
T5 = f"Hh.Tr(5n, Hh.spf(U32.to_nat({U5}), 9n, {T9}, [], U32.to_nat({U9})))"
R6 = f"Hd.rlR(Hd.ann(rle), {WIN}, cl, Hd.clr(nc, {WIN}, Hb.rk({WIN}, 4n, 4n, Hb.rk({WIN}, 5n, 5n, Hb.rk({WIN}, 5n, 5n, Hb.rk({WIN}, 3n, 3n, r))))))"
SUD = f"SU{{{R6}, lit, dst, ts, fin, {o2(BDt)}, rr, St.tlP(ps), 9n, {T9}, {U9}, 5n, {T5}, {U5}}}"
MUE = f"Wm.menc(Wm.MU{{lit, dst, ts, fin, {o2(BDt)}, rr, St.tlP(ps)}})"
a2 = "S.bitsn(5n, U32.from_nat(Nat.sub(nl, 257n)))"
a3 = "S.bitsn(5n, U32.from_nat(Nat.sub(nd, 1n)))"
a4 = "S.bitsn(4n, U32.from_nat(Nat.sub(nc, 4n)))"
a5 = "St.enccl(nc, 0n, cl)"
a6 = "St.encr(cl, rle)"
X6 = f"S.app({a6}, {MUE})"
X5 = f"S.app({a5}, {X6})"
X4 = f"S.app({a4}, {X5})"
X3 = f"S.app({a3}, {X4})"
X2 = f"S.app({a2}, {X3})"
w(f"""def STEP.HDK({hdr(BDt, "+nl: Nat, +nd: Nat, +nc: Nat, +cl: List<&2, Nat>, +rle: List<&2, St.Rt>, +lit: List<&2, Nat>, +dst: List<&2, Nat>, +ts: List<&2, St.Tk>, ")}, +pr: {{Nat.is_lt(S.blen({MUE}), S.blen(Wm.menc({MHC(BDt)}))) == True{{}} : Bool}}, hres: {whuf_ret("HDY")}) -> {STY("os", "pos", SHv(f"Con{{St.Fb{{fin, {BDt}}}, rr}}", "False{}"))}:
  match hres:
    case (+eq, +q1):
      match q1:
        case (+ht9, +q2):
          match q2:
            case (+ht5, +gi):
              (Rr{{os, pos, {SUD}, KL{{}}}}, (eq, ((gi, ({pk2(BDt)}, ({al2(BDt)}, (ht9, (ht5, Wm.MD.tsx(fin, nl, nd, nc, cl, rle, lit, dst, ts, o, rr, ps, {H}, Q, {HWL(MHC(BDt))})))))), (pr, ((hO, {{==}}), ([], {{==}}))))))

def STEP.HD({hdr(BDt, "+nl: Nat, +nd: Nat, +nc: Nat, +cl: List<&2, Nat>, +rle: List<&2, St.Rt>, +lit: List<&2, Nat>, +dst: List<&2, Nat>, +ts: List<&2, St.Tk>, ")}) -> {STY("os", "pos", SHv(f"Con{{St.Fb{{fin, {BDt}}}, rr}}", "False{}"))}:
  +l6 = LEA({a6}, {MUE})
  +l5 = Nt.le.trans(S.blen({MUE}), S.blen({X6}), S.blen({X5}), l6, LEA({a5}, {X6}))
  +l4 = Nt.le.trans(S.blen({MUE}), S.blen({X5}), S.blen({X4}), l5, LEA({a4}, {X5}))
  +l3 = Nt.le.trans(S.blen({MUE}), S.blen({X4}), S.blen({X3}), l4, LEA({a3}, {X4}))
  +l2 = Nt.le.trans(S.blen({MUE}), S.blen({X3}), S.blen({X2}), l3, LEA({a2}, {X3}))
  +t1 = LTX([fin, False{{}}, True{{}}], {X2}, Wm.menc({MHC(BDt)}), Wm.MD.enc(fin, nl, nd, nc, cl, rle, lit, dst, ts, o, rr, ps), {{==}})
  +pr = Nt.le.lt(S.blen({MUE}), S.blen({X2}), S.blen(Wm.menc({MHC(BDt)})), l2, t1)
  STEP.HDK({CA}, os, pos, r, o, fin, nl, nd, nc, cl, rle, lit, dst, ts, rr, ps, hok, {GIA}, pr, Wh.HDY({HDA}, fin, nl, nd, nc, cl, rle, lit, dst, ts, o, rr, ps, r, os, G, pos, hi, hP, hV, hat, hg, {HWL(MHC(BDt))}, hs, {HWR(MHC(BDt))}, hok))
""")

# stored
BSt = "St.BS{bs}"
r3 = f"Hb.rk({WIN}, 3n, 3n, r)"
R3F = f"{WIN}, Hb.rpos({r3}), Hb.rbuf({r3}), Hb.rcnt({r3}), Hb.rP({r3}), Hb.rC({r3})"
SL = f"So.slen({R3F})"
O2 = f"So.o2({R3F})"
RSo = f"Hb.RS{{Rd.mpos({O2}), 0, 0, Rd.mP({O2}), 0n}}"
BRo = f"D.Br{{Arr.AR.toArr(Pk.packr(d, {WIN})), Rd.mpos({O2}), n, 0, 0}}"
MSb = f"Wm.MS{{bs, fin, {o2(BSt)}, rr, St.tlP(ps)}}"
MHn = f"Wm.MH{{{o2(BSt)}, rr, St.tlP(ps)}}"
SHL = SHv(f"Con{{St.Fb{{fin, {BSt}}}, rr}}", "False{}")


def whg(c):
    return f"W.wh_go({c}, {BRo}, {OUT('os')}, pos, {SL}, fin)"


w(f"""def STEP.HS3({hdr(BSt, "+bs: List<&2, U32>, ").replace(", +hi:", ", +ec: {U32.is_eq(" + SL + ", 0) == True{} : Bool}, +hi:")},
    +eq: {{{SLHS("os", "pos", SHL)} == {whg(f"U32.is_eq({SL}, 0)")} : W.Wz}},
    +pr2: {{Nat.is_lt(S.blen(Wm.menc({MHn})), S.blen(Wm.menc({MHC(BSt)}))) == True{{}} : Bool}},
    hres: Sigma<&2, &2, {GIT(MHn, RSo)}, _ => {{Dc.beq(fin, Dc.isnilF(rr)) == True{{}} : Bool}}>) -> {STY("os", "pos", SHL)}:
  match hres:
    case (+gi2, +hb):
      (Rr{{os, pos, SH{{{RSo}, {o2(BSt)}, rr, St.tlP(ps), fin}}, KL{{}}}},
       (Equal.trans(W.Wz, {SLHS("os", "pos", SHL)}, {whg(f"U32.is_eq({SL}, 0)")}, {whg("True{}")}, eq, Equal.cong(Bool, W.Wz, x => {whg("x")}, U32.is_eq({SL}, 0), True{{}}, ec)),
        ((gi2, ({pk2(BSt)}, ({al2(BSt)}, hb))), (pr2, ((hO, {{==}}), ([], {{==}}))))))

def STEP.HS2(c: Bool, {hdr(BSt, "+bs: List<&2, U32>, ").replace(", +hi:", ", +ec: {U32.is_eq(" + SL + ", 0) == c : Bool}, +hi:")},
    +eq: {{{SLHS("os", "pos", SHL)} == {whg(f"U32.is_eq({SL}, 0)")} : W.Wz}}, +hSL: {{U32.to_nat({SL}) == St.lenb(bs) : Nat}}, +gi: {GIT(MSb, RSo)},
    +pr: {{Nat.is_lt(S.blen(Wm.menc({MSb})), S.blen(Wm.menc({MHC(BSt)}))) == True{{}} : Bool}}) -> {STY("os", "pos", SHL)}:
  match c:
    case False{{}}:
      (Rr{{os, pos, SS{{Rd.mpos({O2}), Rd.mP({O2}), bs, fin, {o2(BSt)}, rr, St.tlP(ps), {SL}}}, KL{{}}}},
       (Equal.trans(W.Wz, {SLHS("os", "pos", SHL)}, {whg(f"U32.is_eq({SL}, 0)")}, {whg("False{}")}, eq, Equal.cong(Bool, W.Wz, x => {whg("x")}, U32.is_eq({SL}, 0), False{{}}, ec)),
        ((gi, ({pk2(BSt)}, ({al2(BSt)}, (hSL, ec)))), (pr, ((hO, {{==}}), ([], {{==}}))))))
    case True{{}}:
      +pr2 = Nt.le.lt(S.blen(Wm.menc({MHn})), S.blen(Wm.menc({MSb})), S.blen(Wm.menc({MHC(BSt)})), LEA(S.bbits(bs), St.encp(rr, St.tlP(ps), {o2(BSt)})), pr)
      STEP.HS3({CA}, os, pos, r, o, fin, bs, rr, ps, hok, ec, {GIA}, eq, pr2, GIE(z, I, N, eof, T, Q, F, {RSo}, os, G, pos, bs, fin, {o2(BSt)}, rr, St.tlP(ps), Z0({SL}, St.lenb(bs), hSL, ec), gi))
""")
hb16 = "S.bitsn(16n, U32.from_nat(St.lenb(bs)))"
hb16x = "S.bitsn(16n, U32.xor(U32.from_nat(St.lenb(bs)), 65535))"
Y3 = f"S.app({hb16x}, Wm.menc({MSb}))"
Y2 = f"S.app({hb16}, {Y3})"
Y1 = f"S.app(St.hdP(ps), {Y2})"
w(f"""def STEP.HSK({hdr(BSt, "+bs: List<&2, U32>, ")}, +pr: {{Nat.is_lt(S.blen(Wm.menc({MSb})), S.blen(Wm.menc({MHC(BSt)}))) == True{{}} : Bool}}, hres: {whuf_ret("HST")}) -> {STY("os", "pos", SHL)}:
  match hres:
    case (+eq, +q):
      match q:
        case (+hSL, +gi):
          STEP.HS2(U32.is_eq({SL}, 0), {CA}, os, pos, r, o, fin, bs, rr, ps, hok, {{==}}, {GIA}, eq, hSL, gi, pr)

def STEP.HS({hdr(BSt, "+bs: List<&2, U32>, ")}) -> {STY("os", "pos", SHL)}:
  +hpb = Pk.eq.true(S.blen(St.hdP(ps)), St.pad(Nat.add(o, 3n)), {pok(BSt)})
  +lV = Dc.vw.len({ZR}, {EZ}, Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r))
  +eV = Equal.trans(Nat, Nat.add(Hb.rC(r), Nat.mul(Nat.sub({EZ}, Nat.add(I, Hb.rP(r))), 8n)), S.blen(Rd.VW({ZR}, {EZ}, Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r))), Nat.add(S.blen(Wm.menc({MHC(BSt)})), S.blen(T)),
    Equal.sym(Nat, S.blen(Rd.VW({ZR}, {EZ}, Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r))), Nat.add(Hb.rC(r), Nat.mul(Nat.sub({EZ}, Nat.add(I, Hb.rP(r))), 8n)), lV),
    Equal.trans(Nat, S.blen(Rd.VW({ZR}, {EZ}, Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r))), S.blen(S.app(Wm.menc({MHC(BSt)}), T)), Nat.add(S.blen(Wm.menc({MHC(BSt)})), S.blen(T)),
      Equal.cong(List<&2, Bool>, Nat, x => S.blen(x), Rd.VW({ZR}, {EZ}, Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r)), S.app(Wm.menc({MHC(BSt)}), T), hV), RB.app.len(Wm.menc({MHC(BSt)}), T)))
  +ho = ALN(o, Hb.rC(r), Nat.sub({EZ}, Nat.add(I, Hb.rP(r))), S.blen(Wm.menc({MHC(BSt)})), S.blen(T), eV, al)
  +m3 = LEA({hb16x}, Wm.menc({MSb}))
  +m2 = Nt.le.trans(S.blen(Wm.menc({MSb})), S.blen({Y3}), S.blen({Y2}), m3, LEA({hb16}, {Y3}))
  +m1 = Nt.le.trans(S.blen(Wm.menc({MSb})), S.blen({Y2}), S.blen({Y1}), m2, LEA(St.hdP(ps), {Y2}))
  +t1 = LTX([fin, False{{}}, False{{}}], {Y1}, Wm.menc({MHC(BSt)}), Wm.MS.enc(fin, bs, o, rr, ps), {{==}})
  +pr = Nt.le.lt(S.blen(Wm.menc({MSb})), S.blen({Y1}), S.blen(Wm.menc({MHC(BSt)})), m1, t1)
  STEP.HSK({CA}, os, pos, r, o, fin, bs, rr, ps, hok, {GIA}, pr, Wh.HST({HDA}, fin, bs, o, rr, ps, r, os, G, pos, hi, hP, hV, hat, hg, {HWL(MHC(BSt))}, hs, {HWR(MHC(BSt))}, hok, hpb, ho))
""")

# the header phase's case split
SHC = SHv("Con{St.Fb{fin, b}, rr}", "False{}")
w(f"""def STEP.H2(c: Bool, {CP}, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +o: Nat, +fin: Bool, +b: St.Blk, +rr: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +ec: {{{OK} == c : Bool}}, {GIP(f"Wm.MH{{o, {FSC}, ps}}", "r")}) -> {STY("os", "pos", SHC)}:
  match c:
    case False{{}}:
      (Rr{{os, pos, {SHC}, KI{{}}}}, (Equal.cong(Bool, W.Wz, x => W.sl_head(x, {BRr}, {OUT('os')}, pos), {OK}, False{{}}, ec), ({INVV("{==}")}, ({{==}}, ((hO, We.NEH(eof, z, I, N, n, hn, hzI, hE, hN64, T, hT, r, Wm.menc(Wm.MH{{o, {FSC}, ps}}), hi, hV, ec)), ([], {{==}}))))))
    case True{{}}:
      match b:
        case St.BS{{+bs}}:
          STEP.HS({CA}, os, pos, r, o, fin, bs, rr, ps, ec, {GIA})
        case St.BF{{+ts}}:
          STEP.HF({CA}, os, pos, r, o, fin, ts, rr, ps, ec, {GIA})
        case St.BD{{+nl, +nd, +nc, +cl, +rle, +lit, +dst, +ts}}:
          STEP.HD({CA}, os, pos, r, o, fin, nl, nd, nc, cl, rle, lit, dst, ts, rr, ps, ec, {GIA})

def STEP.H1({CP}, +os: List<&2, U32>, +pos: U32, {SHP}, {GIP("Wm.MH{o, fs, ps}", "r")}, +px: {{Dc.beq(last, Dc.isnilF(fs)) == True{{}} : Bool}}) -> {STY("os", "pos", f"SH{{{SHF}}}")}:
  match fs:
    case Nil{{}}:
      match last:
        case True{{}}:
          (Rr{{os, pos, SE{{r, o, ps}}, KL{{}}}}, (Wh.HPE(d, {WIN}, n, r, eof, {OUT('os')}, pos, lim), ({INVV("{==}")}, ({{==}}, ((hO, {{==}}), ([], {{==}}))))))
        case False{{}}:
          Nt.clash.ft({STY("os", "pos", SHv("[]", "False{}"))}, px)
    case Con{{+f, +rr}}:
      match f:
        case St.Fb{{+fin, +b}}:
          match last:
            case True{{}}:
              Nt.clash.ft({STY("os", "pos", SHv(FSC, "True{}"))}, px)
            case False{{}}:
              STEP.H2({OK}, {CA}, os, pos, r, o, fin, b, rr, ps, {{==}}, {GIA})

def STEP.H({CP}, +os: List<&2, U32>, +pos: U32, {SHP}, hI: {INVT("os", "pos", f"SH{{{SHF}}}")}, +hO: {{Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{{}} : Bool}}) -> {STY("os", "pos", f"SH{{{SHF}}}")}:
""")
w(unpack("hI", "  ", lambda i: f"{i}STEP.HG({CA}, os, pos, {SHF}, g, pk, al, px, hO)\n"))
w(f"""
def STEP.HG({CP}, +os: List<&2, U32>, +pos: U32, {SHP}, +g: {GIT("Wm.MH{o, fs, ps}", "r")}, {PKAL("Wm.MH{o, fs, ps}")}, +px: {{Dc.beq(last, Dc.isnilF(fs)) == True{{}} : Bool}}, +hO: {{Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{{}} : Bool}}) -> {STY("os", "pos", f"SH{{{SHF}}}")}:
""")
w(ungi("  ", lambda i: f"{i}STEP.H1({CA}, os, pos, {SHF}, {GIA}, px)\n"))

# ---------------------------------------------------------------- STEP, RUN
w(f"""# Exported: one slice from any snapshot
def STEP({CP}, +os: List<&2, U32>, +pos: U32, +s: Sp, hI: {INVT("os", "pos", "s")}, +hO: {{Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{{}} : Bool}}) -> {STY("os", "pos", "s")}:
  match s:
    case {PATS["SH"]}:
      STEP.H({CA}, os, pos, {SHF}, hI, hO)
    case {PATS["SU"]}:
      STEP.U({CA}, os, pos, {SUF}, hI, hO)
    case {PATS["SS"]}:
      STEP.S({CA}, os, pos, {SSF}, hI, hO)
    case {PATS["SE"]}:
      (Rr{{os, pos, SE{{r, o, ps}}, KL{{}}}}, ({{==}}, (hI, ({{==}}, ((hO, {{==}}), ([], {{==}}))))))

# The run
# -------

# a stopped state stays
def RSF(p: Nat, +d: Nat, +rs: List<&2, U32>, +n: U32, +e: Nat, +os: List<&2, U32>, +pos: U32, +s: Sp, +lim: U32, +eof: Bool) -> {{W.run(p, wz(d, rs, n, e, os, pos, s, KF{{}}), lim, eof) == wz(d, rs, n, e, os, pos, s, KF{{}}) : W.Wz}}:
  match p:
    case 0n:
      {{==}}
    case 1n+(+q):
      {{==}}

def RSI(p: Nat, +d: Nat, +rs: List<&2, U32>, +n: U32, +e: Nat, +os: List<&2, U32>, +pos: U32, +s: Sp, +lim: U32, +eof: Bool) -> {{W.run(p, wz(d, rs, n, e, os, pos, s, KI{{}}), lim, eof) == wz(d, rs, n, e, os, pos, s, KI{{}}) : W.Wz}}:
  match p:
    case 0n:
      {{==}}
    case 1n+(+q):
      {{==}}

def RSE(p: Nat, +d: Nat, +rs: List<&2, U32>, +n: U32, +e: Nat, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +o: Nat, +ps: List<&2, List<&2, Bool>>, +lim: U32, +eof: Bool) -> {{W.run(p, wz(d, rs, n, e, os, pos, SE{{r, o, ps}}, KL{{}}), lim, eof) == wz(d, rs, n, e, os, pos, SE{{r, o, ps}}, KL{{}}) : W.Wz}}:
  match p:
    case 0n:
      {{==}}
    case 1n+(+q):
      {{==}}

# a run's outcome moved along an equation of its starting states, from a
# window os1 extending os
def RQT1(A: W.Wz, B: W.Wz, +eAB: {{A == B : W.Wz}}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +Q: Nat, +T: List<&2, Bool>, +F: List<&2, U32>, +G: List<&2, U32>, +lim: U32, +os: List<&2, U32>, +os1: List<&2, U32>, +ex: SFX(os1, os), +y: Rr, ry: RQ(B, {TY}, os1, y)) -> Sigma<&2, &2, Rr, x => RQ(A, {TY}, os, x)>:
  match y:
    case Rr{{+os2, +pos2, +s2, +k}}:
      match ry:
        case (+eB, +r1):
          match r1:
            case (+inv, +r2):
              match r2:
                case (+dn, +r3):
                  match r3:
                    case (+ow, +ex2):
                      (Rr{{os2, pos2, s2, k}}, (Equal.trans(W.Wz, A, B, wz(d, {WIN}, n, e, os2, pos2, s2, k), eAB, eB), (inv, (dn, (ow, sfx.trans(os2, os1, os, ex2, ex))))))

def RQT(A: W.Wz, B: W.Wz, +eAB: {{A == B : W.Wz}}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +Q: Nat, +T: List<&2, Bool>, +F: List<&2, U32>, +G: List<&2, U32>, +lim: U32, +os: List<&2, U32>, +os1: List<&2, U32>, +ex: SFX(os1, os), st: Sigma<&2, &2, Rr, x => RQ(B, {TY}, os1, x)>) -> Sigma<&2, &2, Rr, x => RQ(A, {TY}, os, x)>:
  match st:
    case (+y, +ry):
      RQT1(A, B, eAB, {TY}, os, os1, ex, y, ry)
""")


def RUNT(fuel, os, pos, s):
    return f"Sigma<&2, &2, Rr, y => RQ(W.run({fuel}, wz(d, {WIN}, n, e, {os}, {pos}, {s}, KL{{}}), lim, eof), {TY}, {os}, y)>"


def RUNXT(p, os, pos, s):
    return f"Sigma<&2, &2, Rr, y => RQ(W.run({p}, {SLHS(os, pos, s)}, lim, eof), {TY}, {os}, y)>"


RV = lambda s: f"S.blen(Hb.rview({WIN}, {EW}, srd({s})))"
GIA1 = "os, pos"


def eqrun(p, s, os1, pos1, s1, k1):
    return (f"Equal.cong(W.Wz, W.Wz, w => W.run({p}, w, lim, eof), {SLHS('os', 'pos', s)}, wz(d, {WIN}, n, e, {os1}, {pos1}, {s1}, {k1}), eq1)")



SPAT = {"SH": PATS["SH"], "SU": PATS["SU"], "SS": PATS["SS"], "SE": PATS["SE"]}
SVAL = {"SH": f"SH{{{SHF}}}", "SU": SUv, "SS": SSv, "SE": "SE{r, o, ps}"}


def rleaf(fuel, kname, k, ind):
    """R's result for a step to snapshot kname with outcome k"""
    S1 = SVAL[kname]
    LHS = f"W.run({fuel}, {SLHS('os', 'pos', 's')}, lim, eof)"
    W1 = f"wz(d, {WIN}, n, e, os1, pos1, {S1}, {k}{{}})"
    MID = f"W.run({fuel}, {W1}, lim, eof)"
    cong = f"Equal.cong(W.Wz, W.Wz, w => W.run({fuel}, w, lim, eof), {SLHS('os', 'pos', 's')}, {W1}, eq1)"
    if k in ("KF", "KI") or kname == "SE":
        stop = {"KF": f"RSF({fuel}, d, {WIN}, n, e, os1, pos1, {S1}, lim, eof)", "KI": f"RSI({fuel}, d, {WIN}, n, e, os1, pos1, {S1}, lim, eof)",
                "KL": f"RSE({fuel}, d, {WIN}, n, e, os1, pos1, r, o, ps, lim, eof)"}[k]
        return f"{ind}(Rr{{os1, pos1, {S1}, {k}{{}}}}, (Equal.trans(W.Wz, {LHS}, {MID}, {W1}, {cong}, {stop}), (inv1, ({{==}}, (ow1, ex1)))))\n"
    meas = (f"MEAS(z, I, N, eof, hE, hzI, T, srd(s), smod(s), INV.P(z, I, N, eof, T, Q, F, os, G, pos, s, hI), INV.V(z, I, N, eof, T, Q, F, os, G, pos, s, hI), "
            f"srd({S1}), smod({S1}), INV.P(z, I, N, eof, T, Q, F, os1, G, pos1, {S1}, inv1), INV.V(z, I, N, eof, T, Q, F, os1, G, pos1, {S1}, inv1), pr1)")
    if fuel == "0n":
        return f"{ind}Nt.lt0.no({RUNXT('0n', 'os', 'pos', 's')}, {RV(S1)}, Nt.lt.le({RV('s')}, {RV(S1)}, 0n, {meas}, hf))\n"
    return (f"{ind}match ow1:\n{ind}  case (+ob1, +kb1):\n"
            f"{ind}    RQT({LHS}, {MID}, {cong}, {TY}, os, os1, ex1,\n"
            f"{ind}      R(fp, {CA}, os1, pos1, {S1}, inv1, ob1, Nt.lt.le({RV('s')}, {RV(S1)}, 1n+fp, {meas}, hf), STEP({CA}, os1, pos1, {S1}, inv1, ob1)))\n")


def rbody(fuel, ind):
    t = f"{ind}match st:\n{ind}  case (+x, +hx):\n"
    i1 = ind + "    "
    t += f"{i1}match x:\n{i1}  case Rr{{+os1, +pos1, +s1, +k1}}:\n"
    i2 = i1 + "    "
    t += f"{i2}match s1:\n"
    for kname in ["SH", "SU", "SS", "SE"]:
        t += f"{i2}  case {SPAT[kname]}:\n"
        i3 = i2 + "    "
        t += f"{i3}match k1:\n"
        for k in ["KL", "KF", "KI"]:
            t += f"{i3}  case {k}{{}}:\n"
            i4 = i3 + "    "
            t += f"{i4}match hx:\n{i4}  case (+eq1, +q):\n{i4}    match q:\n{i4}      case (+inv1, +q2):\n"
            t += f"{i4}        match q2:\n{i4}          case (+pr1, +q3):\n{i4}            match q3:\n{i4}              case (+ow1, +ex1):\n"
            t += rleaf(fuel, kname, k, i4 + "                ")
    return t


w(f"""# the run after a slice st from s, on by itself (with the next slice)
# until it stops
def R(fuel: Nat, {CP}, +os: List<&2, U32>, +pos: U32, +s: Sp, +hI: {INVT("os", "pos", "s")}, +hO: {{Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{{}} : Bool}}, +hf: {{Nat.is_lt({RV("s")}, 1n+fuel) == True{{}} : Bool}}, st: {STY("os", "pos", "s")}) -> {RUNXT("fuel", "os", "pos", "s")}:
  match fuel:
    case 0n:
{rbody("0n", "      ")}    case 1n+(+fp):
{rbody("1n+fp", "      ")}
# Exported: W.run with more fuel than the window view's bits stops (at
# the end, the window full, or the input short) with the invariant
def RUN(fuel: Nat, {CP}, +os: List<&2, U32>, +pos: U32, +s: Sp, +hI: {INVT("os", "pos", "s")}, +hO: {{Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{{}} : Bool}}, +hf: {{Nat.is_lt({RV("s")}, fuel) == True{{}} : Bool}}) -> {RUNT("fuel", "os", "pos", "s")}:
  match fuel:
    case 0n:
      Nt.lt0.no({RUNT("0n", "os", "pos", "s")}, {RV("s")}, hf)
    case 1n+(+fp):
      match s:
        case {PATS["SE"]}:
          (Rr{{os, pos, SE{{r, o, ps}}, KL{{}}}}, ({{==}}, (hI, ({{==}}, ((hO, {{==}}), ([], {{==}}))))))
        case {PATS["SH"]}:
          R(fp, {CA}, os, pos, SH{{{SHF}}}, hI, hO, hf, STEP({CA}, os, pos, SH{{{SHF}}}, hI, hO))
        case {PATS["SU"]}:
          R(fp, {CA}, os, pos, {SUv}, hI, hO, hf, STEP({CA}, os, pos, {SUv}, hI, hO))
        case {PATS["SS"]}:
          R(fp, {CA}, os, pos, {SSv}, hI, hO, hf, STEP({CA}, os, pos, {SSv}, hI, hO))
""")


w(f"""
# Exported: a drive's run (wdrive's wfuel) stops with the invariant
def RUNW({CP}, +os: List<&2, U32>, +pos: U32, +s: Sp, +hI: {INVT("os", "pos", "s")}, +hO: {{Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{{}} : Bool}}) -> {RUNT("Wd.wfuel(n, lim)", "os", "pos", "s")}:
  RUN(Wd.wfuel(n, lim), {CA}, os, pos, s, hI, hO, Wv.VB(z, I, N, eof, n, hn, lim, srd(s), INV.R(z, I, N, eof, T, Q, F, os, G, pos, s, hI)))
""")


def callee_first(text):
    """the defs reordered so that each comes after the defs it calls (defs
    are checked in file order, and a def may not use one further down)"""
    import re
    lines = text.split("\n")
    starts = [i for i, l in enumerate(lines) if l.startswith("def ")]
    head_end = starts[0]
    while head_end > 0 and lines[head_end - 1].startswith("#"):
        head_end -= 1
    blocks = []
    for k, a in enumerate(starts):
        b = starts[k + 1] if k + 1 < len(starts) else len(lines)
        while b > a and k + 1 < len(starts) and lines[b - 1].startswith("#"):
            b -= 1
        c = a
        while c > 0 and lines[c - 1].startswith("#"):
            c -= 1
        if k == 0:
            c = head_end
        name = re.match(r"def ([^(]+)\(", lines[a]).group(1)
        blocks.append((name, "\n".join(lines[c:b])))
    names = [n for n, _ in blocks]
    deps = {}
    for n, t in blocks:
        deps[n] = [m for m in names if m != n and re.search(r"(?<![\w.])" + re.escape(m) + r"\(", t)]
    done, order = set(), []

    def visit(n, stack):
        if n in done or n in stack:
            return
        stack.add(n)
        for m in deps[n]:
            visit(m, stack)
        stack.discard(n)
        done.add(n)
        order.append(n)

    for n in names:
        visit(n, set())
    body = dict(blocks)
    return "\n".join(lines[:head_end]) + "\n" + "\n".join(body[n].rstrip("\n") + "\n" for n in order)


# the loop the slices run (window.bend's fast): the step lemmas hold for
# both, W.run uses the fast one
WHF = ['SLR', 'HSK.r', 'HSK', 'HSE.r', 'HSE', 'HPE', 'HFX', 'HST', 'HSD', 'HDY']


def flag(text):
    res = []
    for b in re.split(r"(?m)^(?=def )", text):
        m = re.match(r"def ([\w.]+)\(", b)
        st = bool(m) and (m[1].split(".")[0] == "STEP" or m[1] in ("WC1", "WC2"))
        v = "fast" if st else "True{}"
        b = re.sub(r"W\.slice\((?!fast, )", "W.slice(%s, " % v, b)
        b = re.sub(r"W\.wc_run\(([^(),]*(?:\([^()]*(?:\([^()]*(?:\([^()]*\)[^()]*)*\)[^()]*)*\))?), ([^(),]*(?:\([^()]*(?:\([^()]*(?:\([^()]*\)[^()]*)*\)[^()]*)*\))?), ", r"W.wc_run(\1, \2, fast, ", b)
        b = re.sub(r"(?<![\w.])(?<!def )(STEP(?:\.\w+)?|WC1|WC2)\(", r"\1(%s, " % v, b)
        for n in WHF:
            b = re.sub(r"Wh\.%s\((xb, )?" % re.escape(n), lambda m, n=n: "Wh.%s(%s%s, " % (n, m[1] or "", v), b)
        if st:
            b = b.replace("def %s(" % m[1], "def %s(+fast: Bool, " % m[1], 1)
        res.append(b)
    return "".join(res)


import os as _os
import mbparam
_P = _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), "wstep.bend")
sys.stdout.write(mbparam.generic(mbparam.prog(flag(xparam.generic(callee_first("".join(out)))), _P), _P))
