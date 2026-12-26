# Writes lrg.bend (PAR-PLAN.md 10, item 2, the run's part A): the regions
# of a run as data, built by recursion over the views. Run from this
# directory: python3 gen_lrg.py
import re

HEAD = """# The regions of a run as data (PAR-PLAN.md 10, item 2, the run's part
# A; written by gen_lrg.py). The views after the first region's are data
# (Vd, their facts VC); the regions spec_go finds in them are vsxs. From a
# region's records (lrs's RJ, flattened: RN's fields) and the views after
# it, BLD builds the run (RN): each region from the one before, while the
# one before may be followed (lfin's xk) and the next view's region is
# taken at the key it left (the hit: lvf2's NRJV, from lrs's XH). The run
# ends at a region with xk false (EL), at a next view whose region is not
# taken (EM: lft's region from another key, or none; HSGF), or with no
# view left (EE). The facts NRJV takes about the end reader come from the
# hit and four view facts (step 11, lvf/lvf2): this view ends below 2^32
# bits (hV0), and of the next: spec_at's ok (hK2), its end below 2^32 bits
# (hE2), its start and length well below (hS2). The build never stops
# short.
import Base
import ../../../byte-words/lists.bend as BL
import ../../../deflate/SPEC.bend as Sp
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../deflate/proof/cs2.bend as C2
import ../../../deflate/proof/hblock.bend as Hb
import ../../../deflate/proof/reader.bend as Rd
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/stream.bend as St
import ../../../deflate/proof/wout.bend as Wo
import ../../../deflate/proof/wput.bend as Wp
import ../../../deflate/proof/wrun.bend as Wr
import ../../../deflate/proof/wstep.bend as Ws
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/packed.bend as Pk
import ../../chk.bend as CK
import ../../seg.bend as SG
import ../seg.bend as Ps
import ../mark.bend as Ml
import ../chain.bend as C
import ./lgr.bend as Lg1
import ./ltab.bend as Tb
import ./lrep.bend as Rep
import ./lacc.bend as Lacc
import ./lja.bend as Lj
import ./lfin.bend as Lfin
import ./lmt1.bend as Lm1
import ./ljr1.bend as Ljr
import ./lar.bend as Lar
import ./lrs.bend as Lrs
import ./lrs2.bend as Lrs2
import ./lvf2.bend as Lvf2
"""

# constants
CP = ("+K: R4.Km, +hok: {R4.isok(K) == True{} : Bool}, +out: List<&2, U32>, +z: List<&2, U32>, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, "
      "+h1: {Nat.is_lt(e0, 2n) == False{} : Bool}, +e15: Nat, +h15: {e15 == 15n : Nat}, +hQ: {S.p2(e15) == Q : Nat}, +p: U32, +hp: {U32.to_nat(p) == Q : Nat}, +hp32: {p == 32768 : U32}, +e32: Nat, +h32e: {e32 == 32n : Nat}")
CA = "K, hok, out, z, Q, lim, e0, m, P, Q6, h1, e15, h15, hQ, p, hp, hp32, e32, h32e"
CI = "K, out, z, Q, lim, e0, m, P, Q6, e32"
RNI = "K, out, z, Q, lim, e0, m, P, Q6"

VNAMES = ["I", "N", "n", "d", "ok", "k", "inb", "eof", "vs", "stop"]
VTYPES = ["Nat", "Nat", "U32", "Nat", "Bool", "U32", "U32", "Bool", "U32", "U32"]

def vd(v):
    return "Vd{" + ", ".join(v[x] for x in VNAMES) + "}"

XNAMES = ["T0", "W0", "G0", "done0", "D0", "kc", "rs0"]
XTYPES = ["Arr.D.BT", "List<&2, U32>", "List<&2, U32>", "List<&2, U32>", "List<&2, U32>", "U32", "List<&2, Ljr.Rg>"]

# a region's fields: (name, type template); {..} are the view's, the
# context's and the region's own names
RF = [
    ("x", "Lg1.Xd"), ("ks", "List<&2, Lg1.Cr>"), ("ms", "List<&2, C.Mk>"), ("kk", "U32"),
    ("hs", "{{vsx(z, {VD}, m, e0) == Ljr.hsx(z, Ljr.Hr{{{x}, {I}, {N}, {n}, {d}, {ks}, {ms}, {n}, {inb}, {eof}, {vs}, {kk}}}) : C.Sx}}"),
    ("hk", "{{{kk} == {kc} : U32}}"),
    ("hW0", "{{Pk.lenn({W0}) == Q : Nat}}"),
    ("ev", "Lg1.EV<z, {I}, {N}, {n}, {d}, Q, lim, e0, m, P, Q6>"),
    ("T", "Arr.D.BT"), ("W", "List<&2, U32>"), ("G", "List<&2, U32>"), ("os", "List<&2, U32>"), ("done1", "List<&2, U32>"), ("D1", "List<&2, U32>"), ("done", "List<&2, U32>"), ("Dz", "List<&2, U32>"),
    ("cs", "Lg1.CS<e0, lim, Q, {T0}, {W0}, {G0}, {done0}, {D0}, {ks}, {T}, {W}, {G}, {done1}, {D1}>"),
    ("hT", "{{Tb.TW({T}, {W}) == True{{}} : Bool}}"),
    ("hr", "{{Bool.and(Arr.AR.perf(1n+e0, Lfin.xt({x})), Rep.rep({T}, 1n+e0, Lfin.xt({x}), {os})) == True{{}} : Bool}}"),
    ("hO", "{{Nat.is_lt(Pk.lenn({os}), 1n+U32.to_nat(lim)) == True{{}} : Bool}}"),
    ("hB", "{{Nat.is_lt(Pk.lenn({os}), Q) == False{{}} : Bool}}"),
    ("hat", "{{U32.to_nat(Lacc.xpos({x})) == Pk.lenn({os}) : Nat}}"),
    ("ps", "Lg1.PS<{W}, {done1}, {D1}, {ms}, {os}, {done}, {Dz}>"),
    ("jl", "List<&2, Lj.Jm>"), ("key", "U32"), ("T2", "Arr.D.BT"),
    ("hT2", "{{Tb.TW({T2}, Wo.tk(Q, {os})) == True{{}} : Bool}}"),
    ("jr", "Lj.JL<e0, lim, Q, {T0}, {W0}, {G0}, {done0}, {D0}, {kk}, {inb}, {eof}, {vs}, {jl}, {T}, {W}, {G}, {done1}, {D1}, {key}>"),
    ("es", "{{C.ja_step(Ljr.hsx(z, Ljr.Hr{{{x}, {I}, {N}, {n}, {d}, {ks}, {ms}, {n}, {inb}, {eof}, {vs}, {kk}}}), C.Ja{{Lj.jts(z, Lj.ones(Ljr.acc({rs0}))), Arr.AR.toArr({T0}), {kc}, True{{}}, []}}) == C.Ja{{Lj.jts(z, Lj.ones(Ljr.acc(Con{{Ljr.Rg{{{jl}, Lj.JX{{{x}, {T}, {ms}, {key}, {I}, {N}, {n}, {d}, {inb}, {eof}, {vs}}}}}, {rs0}}}))), Arr.AR.toArr({T2}), Lfin.xq({x}, {inb}), Lfin.xk({x}, z, {I}, {N}, {d}), []}} : C.Ja}}"),
    ("xm", "Lrs.XM<K, out, z, {I}, {N}, Q, {x}, {G}, {os}, {done}, {Dz}>"),
    ("xa", "Lrs.XA<K, out, z, {I}, {N}, Q, {x}, {G}, {os}, {done}, {Dz}>"),
]
RN_ = [f for f, _ in RF]

def ident():
    m = {x: x for x in VNAMES + XNAMES + RN_}
    m["VD"] = vd(m)
    return m

def fields(m, plus=True, sep=", "):
    pre = "+" if plus else ""
    return sep.join(f"{pre}{m[f]}: {t.format(**m)}" for f, t in RF)

def fargs(m):
    return ", ".join(m[f] for f in RN_)

def jx(m):
    return "Lj.JX{{{x}, {T}, {ms}, {key}, {I}, {N}, {n}, {d}, {inb}, {eof}, {vs}}}".format(**m)

def nxctx(m):
    rg = "Ljr.Rg{" + m["jl"] + ", " + jx(m) + "}"
    return [m["T2"], "Lk.lapp(Wo.tk(Q, {os}), [])".format(**m), "Lk.lapp(Wo.dp(Q, {os}), {G})".format(**m), m["done"], m["Dz"], "Lfin.xq({x}, {inb})".format(**m), "Con{" + rg + ", " + m["rs0"] + "}"]

CUR = ident()
VP = ", ".join(f"+{x}: {t}" for x, t in zip(VNAMES, VTYPES)) + ", +vt: List<&2, Vd>"
VA = ", ".join(VNAMES) + ", vt"
XP = ", ".join(f"+{x}: {t}" for x, t in zip(XNAMES, XTYPES))
XA = ", ".join(XNAMES)
VDC = vd(CUR)

# the next view and region
NXV = {"I": "Nat.add(I, Sx)", "N": "N2", "n": "n2", "d": "d2", "ok": "ok2", "k": "k2", "inb": "inb2", "eof": "eof2", "vs": "vs2", "stop": "stop2"}
def nxt():
    m = {x: x + "_" for x in RN_}
    m.update(NXV)
    for a, b in zip(XNAMES, nxctx(CUR)):
        m[a] = b
    m["VD"] = vd(m)
    return m
NXT = nxt()
VD2 = vd(NXT)
VD2T = VD2.replace("ok2", "True{}")
VCI = "z, Q, lim, e0, m, P, Q6, e32"
VC_CUR = f"VC<{VCI}, I, N, n, d, inb, vt>"
VC_NXT = f"VC<{VCI}, Nat.add(I, Sx), N2, n2, d2, inb2, vt2>"
VC_VF = f"VC<{VCI}, I2, N2, n2, d2, inb2, vt2>"
VC_VZ = f"VC<{VCI}, I, N, n, d, inb, vt2>"

# the region indices of SR
SRI_N = ["x", "ks", "ms", "kk", "T", "os", "G", "done", "Dz", "jl", "key", "T2"]
SRI_T = ["Lg1.Xd", "List<&2, Lg1.Cr>", "List<&2, C.Mk>", "U32", "Arr.D.BT", "List<&2, U32>", "List<&2, U32>", "List<&2, U32>", "List<&2, U32>", "List<&2, Lj.Jm>", "U32", "Arr.D.BT"]
SRI = ", ".join(SRI_N)
def SRT(vc):
    return f"SR<{CI}, {VA}, {XA}, {SRI}, {vc}>"
BUT = f"RN<{RNI}, {XA}, Con{{{VDC}, vt}}>"

out = [HEAD]
W_ = out.append

W_("""
# Views
# -----

# Exported: a view: its bytes [I, I + N) of the input (n = N words, depth
# d), whether spec_go runs (ok) and from which key k, its first byte inb,
# eof, its stop vs and the region's stop
type Vd is Data:
  Vd{I: Nat, N: Nat, n: U32, d: Nat, ok: Bool, k: U32, inb: U32, eof: Bool, vs: U32, stop: U32}

# Exported: the region spec_go finds in a view
def vsx(+z: List<&2, U32>, +v: Vd, +m: Nat, +e0: Nat) -> C.Sx:
  match v:
    case Vd{+I, +N, +n, +d, +ok, +k, +inb, +eof, +vs, +stop}:
      C.spec_go(ok, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), k, n, inb, eof, vs, stop, m, e0)

# Exported: the regions of the views vs
def vsxs(+z: List<&2, U32>, +vs: List<&2, Vd>, +m: Nat, +e0: Nat) -> List<&1, C.Sx>:
  match vs:
    case Nil{}:
      []
    case Con{+v, +t}:
      Con{vsx(z, v, m, e0), vsxs(z, t, m, e0)}
""")

W_(f"""
# Exported: the views vt after the view (I, N, n, d, inb), each with its
# facts (lgr's EV and NRJ's) and how it sits after the one before: it
# starts Sx = sw bytes later (inb2 = inb + sw, no wrap in 8 inb2) and ends
# no earlier (Sx + N2 >= N); or a view whose spec_go did not run (VF: its
# region is SNone, never taken, so a run ends there; an empty view past
# the input, or no key found). VF has no facts of its own but carries the
# views after it with their facts (pv, relative to it), since the chain
# goes on past an SNone view and a later run needs them. VZ: such a view
# skipped (an empty view past the input: the chain does not move into it),
# the views after it relative to the view before it, as lcr2's RZ.
type VC<-z: List<&2, U32>, -Q: Nat, -lim: U32, -e0: Nat, -m: Nat, -P: Nat, -Q6: Nat, -e32: Nat, -I: Nat, -N: Nat, -n: U32, -d: Nat, -inb: U32, -vt: List<&2, Vd>> is Data:
  VE{{e: {{vt == [] : List<&2, Vd>}}}}
  VF{{I2: Nat, N2: Nat, n2: U32, d2: Nat, k2: U32, inb2: U32, eof2: Bool, vs2: U32, stop2: U32, vt2: List<&2, Vd>, e: {{vt == Con{{Vd{{I2, N2, n2, d2, False{{}}, k2, inb2, eof2, vs2, stop2}}, vt2}} : List<&2, Vd>}},
     pv: {VC_VF}}}
  VZ{{I2: Nat, N2: Nat, n2: U32, d2: Nat, k2: U32, inb2: U32, eof2: Bool, vs2: U32, stop2: U32, vt2: List<&2, Vd>, e: {{vt == Con{{Vd{{I2, N2, n2, d2, False{{}}, k2, inb2, eof2, vs2, stop2}}, vt2}} : List<&2, Vd>}},
     pv: {VC_VZ}}}
  VN{{Sx: Nat, N2: Nat, n2: U32, d2: Nat, ok2: Bool, k2: U32, inb2: U32, eof2: Bool, vs2: U32, stop2: U32, vt2: List<&2, Vd>, e: {{vt == Con{{{VD2}, vt2}} : List<&2, Vd>}},
     sw: U32, hsw: {{U32.to_nat(sw) == Sx : Nat}}, hP1: {{Nat.is_lt(0n, Sx) == True{{}} : Bool}}, hN: {{Nat.is_lt(Nat.add(Sx, N2), N) == False{{}} : Bool}}, hI2: {{U32.to_nat(inb2) == Nat.add(U32.to_nat(inb), U32.to_nat(sw)) : Nat}}, hX2: {{Nat.is_lt(Rd.e8(U32.to_nat(inb2)), Arr.C4.Nat.up(e32, 1n)) == True{{}} : Bool}},
     hK2: {{Nat.is_lt(U32.to_nat(U32.shrn(k2, 3n)), N2) == True{{}} : Bool}}, hE2: {{Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(inb2), N2)), Arr.C4.Nat.up(e32, 1n)) == True{{}} : Bool}}, hS2: {{Nat.is_lt(Nat.add(Rd.e8(Nat.add(Sx, N2)), 64n), Arr.C4.Nat.up(e32, 1n)) == True{{}} : Bool}},
     ev2: Lg1.EV<z, Nat.add(I, Sx), N2, n2, d2, Q, lim, e0, m, P, Q6>, h6: {{Nat.is_lt(6n+d2, 32n) == True{{}} : Bool}}, hEd: {{Nat.is_lt(Wr.ew(8n, False{{}}, N2), Lk.Bd(d2)) == True{{}} : Bool}},
     pv: {VC_NXT}}}

def VCZ(-z: List<&2, U32>, -Q: Nat, -lim: U32, -e0: Nat, -m: Nat, -P: Nat, -Q6: Nat, -e32: Nat, -I: Nat, -N: Nat, -n: U32, -d: Nat, -inb: U32, -vt: List<&2, Vd>, c: {VC_CUR}) -> Nat:
  match c:
    case VE{{+e}}:
      0n
    case VF{{+I2, +N2, +n2, +d2, +k2, +inb2, +eof2, +vs2, +stop2, +vt2, +e, +pv}}:
      0n
    case VZ{{+I2, +N2, +n2, +d2, +k2, +inb2, +eof2, +vs2, +stop2, +vt2, +e, +pv}}:
      0n
    case VN{{+Sx, +N2, +n2, +d2, +ok2, +k2, +inb2, +eof2, +vs2, +stop2, +vt2, +e, +sw, +hsw, +hP1, +hN, +hI2, +hX2, +hK2, +hE2, +hS2, +ev2, +h6, +hEd, +pv}}:
      1n+VCZ({VCI}, Nat.add(I, Sx), N2, n2, d2, inb2, vt2, pv)
""")

EVF = ["hd", "h2", "hn", "hzI", "hN15", "hNd", "hN64", "hNU", "hK", "hlim", "h3", "hQ", "hQl", "em", "hm", "hh32", "hQ6", "hP", "hme", "hq", "hqp", "hPb", "hlE", "dF1", "FL", "lf", "ef", "dF2", "FD", "ld", "ed", "hh", "hF1", "hF2"]
EVP = "+z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +ev: Lg1.EV<z, I, N, n, d, Q, lim, e0, m, P, Q6>"
EVPAT = "Lg1.EV{" + ", ".join("+v_" + f for f in EVF) + "}"
EVT = {
    "hd": "{Nat.is_lt(d, 32n) == True{} : Bool}", "h2": "{Nat.is_lt(2n+d, 32n) == True{} : Bool}", "hn": "{U32.to_nat(n) == N : Nat}",
    "hzI": "{Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}", "hNd": "{Nat.is_lt(N, Lk.Bd(d)) == True{} : Bool}",
    "h3": "{Nat.is_lt(3n+e0, 32n) == True{} : Bool}", "hlim": "{Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Nat.double(Arr.AR.P2(1n+e0))) == True{} : Bool}",
}
W_("""
# EV's parts
# ----------
""")
for f, t in EVT.items():
    W_(f"""
# Exported
def EV.{f}({EVP}) -> {t}:
  match ev:
    case {EVPAT}:
      v_{f}
""")

SGT = "C.unview(C.seg_gr(U32.to_nat(n), n, C.gr_of(Ps.seg(Rr.fuel(n, C.pl_lim(e)), SG.start_at(a, (k >> 3n : U32), (k .&. 7 : U32), n, Ml.mk_arr(l, e), C.hist()), C.pl_lim(e), False{}, stop), stop, [], [], l, e), stop, C.CMAX(), False{}, l, e))"
W_(f"""
# A region not taken
# ------------------

def HSI(b: Bool, v: C.Vw, x: C.Xs, +key: U32, +q: U32, +h: {{U32.is_eq(key, q) == False{{}} : Bool}}) -> {{Ljr.hitk(C.sx_if(b, v, x, key), q) == False{{}} : Bool}}:
  match b:
    case True{{}}:
      h
    case False{{}}:
      {{==}}

def HSF(r: List<&1, C.Ck> & Bool, br: D.Br, o: Array<U32>, +pos: U32, ph: W.Ph, +last: Bool, t: Array<U32>, +ms: List<&2, C.Mk>, v: C.Vw, +key: U32, +lim: U32, +q: U32, +h: {{U32.is_eq(key, q) == False{{}} : Bool}})
    -> {{Ljr.hitk(C.sx_fit(r, br, o, pos, ph, last, t, ms, v, key, lim), q) == False{{}} : Bool}}:
  match r:
    case (cs, +ok):
      HSI(Bool.and(U32.is_le(pos, lim), ok), v, C.Xs{{W.Wz{{br, o, pos, ph, last}}, t, cs, ms}}, key, q, h)

def HSO(r: Array<U32> & C.Xs, +n: U32, +inb: U32, +eof: Bool, +vs: U32, +key: U32, +lim: U32, +q: U32, +h: {{U32.is_eq(key, q) == False{{}} : Bool}})
    -> {{Ljr.hitk(C.sx_of(r, n, inb, eof, vs, key, lim), q) == False{{}} : Bool}}:
  match r:
    case (a, C.Xs{{W.Wz{{br, o, +pos, ph, +last}}, t, cs, +ms}}):
      HSF(C.fit_cs(cs, lim), br, o, pos, ph, last, t, ms, C.Vw{{a, n, inb, eof, vs}}, key, lim, q, h)

# Exported: spec_go's region is not taken at q unless it ran (ok) from
# the key 8 inb + k == q
def HSGF(ok: Bool, a: Array<U32>, +k: U32, +n: U32, +inb: U32, +eof: Bool, +vs: U32, +stop: U32, +l: Nat, +e: Nat, +q: U32, +h: {{Bool.and(ok, U32.is_eq(((inb << 3n) + k : U32), q)) == False{{}} : Bool}})
    -> {{Ljr.hitk(C.spec_go(ok, a, k, n, inb, eof, vs, stop, l, e), q) == False{{}} : Bool}}:
  match ok:
    case True{{}}:
      HSO({SGT}, n, inb, eof, vs, ((inb << 3n) + k : U32), C.pl_lim(e), q, h)
    case False{{}}:
      {{==}}
""")

# the run
RNFIELDS = fields(CUR, plus=False)
VFIELDS = ", ".join(f"{x}: {t}" for x, t in zip(VNAMES, VTYPES)) + ", vt: List<&2, Vd>, e: {vds == Con{" + VDC + ", vt} : List<&2, Vd>}"
NXC = ", ".join(nxctx(CUR))
W_(f"""
# The run
# -------

# Exported: how a run ends after its last region (flag b = its xk, q =
# the key it left, vt the views after it): the flag is down (EL), the
# next view's region is not taken (EM), or no view is left (EE)
type RE<-z: List<&2, U32>, -m: Nat, -e0: Nat, -b: Bool, -vt: List<&2, Vd>, -q: U32> is Data:
  EL{{hb: {{b == False{{}} : Bool}}}}
  EM{{hb: {{b == True{{}} : Bool}}, v2: Vd, vt2: List<&2, Vd>, e: {{vt == Con{{v2, vt2}} : List<&2, Vd>}}, h: {{Bool.and(True{{}}, Ljr.hitk(vsx(z, v2, m, e0), q)) == False{{}} : Bool}}}}
  EE{{hb: {{b == True{{}} : Bool}}, e: {{vt == [] : List<&2, Vd>}}}}

# Exported: the run of regions in the views vds, the first taken from the
# context (the jobs of rs0, the table T0 for the window W0, the older
# bytes G0, the member done0/D0, the chain's key kc): each region its view,
# its records (lrs's RJ and JST) and either the run's end (RS) or the
# next region, taken at the key it leaves (RX)
type RN<-K: R4.Km, -out: List<&2, U32>, -z: List<&2, U32>, -Q: Nat, -lim: U32, -e0: Nat, -m: Nat, -P: Nat, -Q6: Nat, -T0: Arr.D.BT, -W0: List<&2, U32>, -G0: List<&2, U32>, -done0: List<&2, U32>, -D0: List<&2, U32>, -kc: U32, -rs0: List<&2, Ljr.Rg>, -vds: List<&2, Vd>> is Data:
  RS{{{VFIELDS},
     {RNFIELDS},
     en: RE<z, m, e0, Lfin.xk(x, z, I, N, d), vt, Lfin.xq(x, inb)>}}
  RX{{{VFIELDS},
     {RNFIELDS},
     hb: {{Lfin.xk(x, z, I, N, d) == True{{}} : Bool}}, pv: RN<{RNI}, {NXC}, vt>}}
""")

# SR: one step's decision
SRPARAMS = ("-K: R4.Km, -out: List<&2, U32>, -z: List<&2, U32>, -Q: Nat, -lim: U32, -e0: Nat, -m: Nat, -P: Nat, -Q6: Nat, -e32: Nat, "
            + ", ".join(f"-{x}: {t}" for x, t in zip(VNAMES, VTYPES)) + ", -vt: List<&2, Vd>, "
            + ", ".join(f"-{x}: {t}" for x, t in zip(XNAMES, XTYPES)) + ", "
            + ", ".join(f"-{x}: {t}" for x, t in zip(SRI_N, SRI_T)) + f", -vc: {VC_CUR}")
NXFIELDS = fields(NXT, plus=False)
SGOV = ("Sx: Nat, N2: Nat, n2: U32, d2: Nat, ok2: Bool, k2: U32, inb2: U32, eof2: Bool, vs2: U32, stop2: U32, vt2: List<&2, Vd>, "
        f"e: {{vt == Con{{{VD2}, vt2}} : List<&2, Vd>}}, vc2: {VC_NXT}, hz: {{VCZ({VCI}, I, N, n, d, inb, vt, vc) == 1n+VCZ({VCI}, Nat.add(I, Sx), N2, n2, d2, inb2, vt2, vc2) : Nat}}, "
        "h6: {Nat.is_lt(6n+d2, 32n) == True{} : Bool}, hEd: {Nat.is_lt(Wr.ew(8n, False{}, N2), Lk.Bd(d2)) == True{} : Bool}, hV0: {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(inb2), N2)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}")
W_(f"""
# A build's step
# --------------

# one region's step: the run ends there (SStop), or the next region with
# its records and the views after it (SGo)
type SR<{SRPARAMS}> is Data:
  SStop{{r: RN<{RNI}, {XA}, Con{{{VDC}, vt}}>}}
  SGo{{hb: {{Lfin.xk(x, z, I, N, d) == True{{}} : Bool}}, {SGOV},
      {NXFIELDS}}}
""")

CURP = fields(CUR)
CURA = fargs(CUR)
STOPA = f"{VA}, {{==}}, {CURA}"
VNP = ("+Sx: Nat, +N2: Nat, +n2: U32, +d2: Nat, +ok2: Bool, +k2: U32, +inb2: U32, +eof2: Bool, +vs2: U32, +stop2: U32, +vt2: List<&2, Vd>, "
       f"+e: {{vt == Con{{{VD2}, vt2}} : List<&2, Vd>}}, +sw: U32, +hsw: {{U32.to_nat(sw) == Sx : Nat}}, +hP1: {{Nat.is_lt(0n, Sx) == True{{}} : Bool}}, +hN: {{Nat.is_lt(Nat.add(Sx, N2), N) == False{{}} : Bool}}, "
       "+hI2: {U32.to_nat(inb2) == Nat.add(U32.to_nat(inb), U32.to_nat(sw)) : Nat}, +hX2: {Nat.is_lt(Rd.e8(U32.to_nat(inb2)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}, "
       "+hK2: {Nat.is_lt(U32.to_nat(U32.shrn(k2, 3n)), N2) == True{} : Bool}, +hE2: {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(inb2), N2)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}, +hS2: {Nat.is_lt(Nat.add(Rd.e8(Nat.add(Sx, N2)), 64n), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}, "
       "+ev2: Lg1.EV<z, Nat.add(I, Sx), N2, n2, d2, Q, lim, e0, m, P, Q6>, +h6_2: {Nat.is_lt(6n+d2, 32n) == True{} : Bool}, +hEd2: {Nat.is_lt(Wr.ew(8n, False{}, N2), Lk.Bd(d2)) == True{} : Bool}, "
       f"+pv: {VC_NXT}")
VNA = "Sx, N2, n2, d2, ok2, k2, inb2, eof2, vs2, stop2, vt2, e, sw, hsw, hP1, hN, hI2, hX2, hK2, hE2, hS2, ev2, h6_2, hEd2, pv"
VNV = f"VN{{{VNA}}}"
SRVN = SRT(VNV)
HB = "+hb: {Lfin.xk(x, z, I, N, d) == True{} : Bool}"
H6P = "+h6: {Nat.is_lt(6n+d, 32n) == True{} : Bool}, +hEd: {Nat.is_lt(Wr.ew(8n, False{}, N), Lk.Bd(d)) == True{} : Bool}, +hV0: {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(inb), N)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}"
COMMONP = f"{CP}, {VP}, {XP}, {CURP}, {H6P}"
COMMONA = f"{CA}, {VA}, {XA}, {CURA}, h6, hEd, hV0"
HITP = "+hok2: {ok2 == True{} : Bool}, +hit: {U32.is_eq(((inb2 << 3n) + k2 : U32), Lfin.xq(x, inb)) == True{} : Bool}, +hxok: {Lfin.xok(x, z, I, N, d) == True{} : Bool}"
HITA = "hok2, hit, hxok"
XHP = "+xt_: Arr.D.BT, +xpos_: U32, +xr_: Hb.RS, +xoN_: Nat, +xfs_: List<&2, St.Fb>, +xps_: List<&2, List<&2, Bool>>, +xkk_: Ws.Sk, +xhx_: {x == Lg1.XL{xt_, xpos_, Ws.SH{xr_, xoN_, xfs_, xps_, False{}}, xkk_} : Lg1.Xd}"
XHA = "xt_, xpos_, xr_, xoN_, xfs_, xps_, xkk_, xhx_"
XL_ = "Lg1.XL{xt_, xpos_, Ws.SH{xr_, xoN_, xfs_, xps_, False{}}, xkk_}"
KK2 = "(U32.shln(inb2, 3n) + k2 : U32)"
NRT = (f"Lrs2.NR<K, out, z, Nat.add(I, Sx), N2, n2, d2, Q, lim, e0, m, P, Q6, {nxctx(CUR)[0]}, {nxctx(CUR)[1]}, {nxctx(CUR)[2]}, done, Dz, n2, inb2, eof2, vs2, {KK2}, Lfin.xq({XL_}, inb), {nxctx(CUR)[6]}, "
       "C.spec_go(True{}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), k2, n2, inb2, eof2, vs2, stop2, m, e0)>")
EVA = "z, I, N, n, d, Q, lim, e0, m, P, Q6, ev"

# ST6: the next region's records into SGo
RJPAT = "Lrs.RJ{+T_, +W_, +G_, +os_, +done1_, +D1_, +done_, +Dz_, +cs_, +hT_, +hr_, +hO_, +hB_, +hat_, +ps_, +js_, +xm_, +xa_}"
JSPAT = "Lar.JS{+jl_, +key_, +T2_, +hT2_, +jr_, +es_}"
HS2 = f"Ljr.hsx(z, Ljr.Hr{{x_, Nat.add(I, Sx), N2, n2, d2, ks_, ms_, n2, inb2, eof2, vs2, {KK2}}})"
J1 = f"Lj.jts(z, Lj.ones(Ljr.acc({nxctx(CUR)[6]})))"
R2T = f"C.Ja{{Lj.jts(z, Lj.ones(Ljr.acc(Con{{Ljr.Rg{{jl_, Lj.JX{{x_, T_, ms_, key_, Nat.add(I, Sx), N2, n2, d2, inb2, eof2, vs2}}}}, {nxctx(CUR)[6]}}}))), Arr.AR.toArr(T2_), Lfin.xq(x_, inb2), Lfin.xk(x_, z, Nat.add(I, Sx), N2, d2), []}}"
XQ = "Lfin.xq(x, inb)"
XQL = f"Lfin.xq({XL_}, inb)"
EQX = f"Equal.cong(Lg1.Xd, U32, y => Lfin.xq(y, inb), x, {XL_}, xhx_)"
ES2 = (f"Equal.trans(C.Ja, C.ja_step({HS2}, C.Ja{{{J1}, Arr.AR.toArr(T2), {XQ}, True{{}}, []}}), C.ja_step({HS2}, C.Ja{{{J1}, Arr.AR.toArr(T2), {XQL}, True{{}}, []}}), {R2T}, "
       f"Equal.cong(U32, C.Ja, q => C.ja_step({HS2}, C.Ja{{{J1}, Arr.AR.toArr(T2), q, True{{}}, []}}), {XQ}, {XQL}, {EQX}), es_)")
VDB = VD2.replace("ok2", "b")
HSS = (f"Equal.trans(C.Sx, vsx(z, {VD2}, m, e0), vsx(z, {VD2T}, m, e0), {HS2}, "
       f"Equal.cong(Bool, C.Sx, b => vsx(z, {VDB}, m, e0), ok2, True{{}}, hok2), hs_)")
HW2 = (f"Equal.trans(Nat, Pk.lenn(Lk.lapp(Wo.tk(Q, os), [])), Pk.lenn(Wo.tk(Q, os)), Q, "
       "Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), Lk.lapp(Wo.tk(Q, os), []), Wo.tk(Q, os), Lk.lapp.nil(Wo.tk(Q, os))), Wo.tk.len(Q, os, hB))")
SGOA = (f"hb, Sx, N2, n2, d2, ok2, k2, inb2, eof2, vs2, stop2, vt2, e, pv, {{==}}, h6_2, hEd2, hE2, "
        f"x_, ks_, ms_, {KK2}, {HSS}, Nt.ueq({KK2}, {XQ}, hit), {HW2}, ev2, "
        f"T_, W_, G_, os_, done1_, D1_, done_, Dz_, cs_, hT_, hr_, hO_, hB_, hat_, ps_, jl_, key_, T2_, hT2_, jr_, {ES2}, xm_, xa_")
W_(f"""
def ST6({COMMONP}, {HB}, {VNP}, {HITP}, {XHP}, +nr: {NRT}) -> {SRVN}:
  match nr:
    case Lrs2.NR{{+x_, +ks_, +ms_, +hs_, +rj_}}:
      match rj_:
        case {RJPAT}:
          match js_:
            case {JSPAT}:
              Lrs.SGo{{{SGOA}}}
""".replace("Lrs.SGo", "SGo"))

# ST5: the next region from lvf2's NRJV
HITX = (f"Equal.trans(Bool, U32.is_eq(((inb2 << 3n) + k2 : U32), {XQL}), U32.is_eq(((inb2 << 3n) + k2 : U32), {XQ}), True{{}}, "
        f"Equal.cong(Lg1.Xd, Bool, y => U32.is_eq(((inb2 << 3n) + k2 : U32), Lfin.xq(y, inb)), {XL_}, x, Equal.sym(Lg1.Xd, x, {XL_}, xhx_)), hit)")
NRJA = (f"K, hok, out, z, I, N, n, d, Q, G, os, xpos_, xr_, xoN_, xfs_, xps_, done, Dz, EV.hd({EVA}), EV.h2({EVA}), h6, EV.hn({EVA}), EV.hzI({EVA}), hEd, e15, h15, hQ, "
        f"Lrs2.XOK(x, z, I, N, d, {XHA}, hxok), hB, p, hp, hp32, Sx, N2, sw, hsw, hN, e32, h32e, "
        f"n2, d2, lim, e0, m, P, Q6, T2, ev2, h6_2, hEd2, h1, stop2, inb, inb2, eof2, vs2, k2, Lrs2.NTW(T2, Q, os, hT2), {HITX}, hI2, hX2, hV0, hK2, hE2, hS2, xt_, xkk_, {nxctx(CUR)[6]}, mt_")
W_(f"""
def ST5({COMMONP}, {HB}, {VNP}, {HITP}, {XHP}, +mt_: Lg1.MT<K, out, z, I, N, Q, G, os, xpos_, Ws.SH{{xr_, xoN_, xfs_, xps_, False{{}}}}, done, Dz>) -> {SRVN}:
  ST6({COMMONA}, hb, {VNA}, {HITA}, {XHA}, Lvf2.NRJV({NRJA}))

def ST4({COMMONP}, {HB}, {VNP}, {HITP}, +xh: Lrs.XH<K, out, z, I, N, Q, x, G, os, done, Dz>) -> {SRVN}:
  match xh:
    case Lrs.XH{{+xt_, +xpos_, +xr_, +xoN_, +xfs_, +xps_, +xkk_, +xhx_, +mt_}}:
      ST5({COMMONA}, hb, {VNA}, {HITA}, {XHA}, mt_)
""")

B2E = f"Bool.and(ok2, U32.is_eq(((inb2 << 3n) + k2 : U32), {XQ}))"
W_(f"""
def ST3({COMMONP}, {HB}, {VNP}, +b2: Bool, +hb2: {{{B2E} == b2 : Bool}}) -> {SRVN}:
  match b2:
    case False{{}}:
      SStop{{RS{{{STOPA}, EM{{hb, {VD2}, vt2, e, HSGF(ok2, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), k2, n2, inb2, eof2, vs2, stop2, m, e0, {XQ}, hb2)}}}}}}
    case True{{}}:
      ST4({COMMONA}, hb, {VNA}, Arr.BP.and.l(ok2, U32.is_eq(((inb2 << 3n) + k2 : U32), {XQ}), hb2), Arr.BP.and.r(ok2, U32.is_eq(((inb2 << 3n) + k2 : U32), {XQ}), hb2), Arr.BP.and.r(Lfin.xh(x), Lfin.xok(x, z, I, N, d), hb),
        Lrs.XHT(K, out, z, I, N, Q, x, G, os, done, Dz, xm, Arr.BP.and.l(Lfin.xh(x), Lfin.xok(x, z, I, N, d), hb)))

def ST2({COMMONP}, {HB}, +vc: {VC_CUR}) -> {SRT("vc")}:
  match vc:
    case VE{{+e}}:
      SStop{{RS{{{STOPA}, EE{{hb, e}}}}}}
    case VF{{+I2, +N2, +n2, +d2, +k2, +inb2, +eof2, +vs2, +stop2, +vt2, +e, +pv}}:
      SStop{{RS{{{STOPA}, EM{{hb, Vd{{I2, N2, n2, d2, False{{}}, k2, inb2, eof2, vs2, stop2}}, vt2, e, {{==}}}}}}}}
    case VZ{{+I2, +N2, +n2, +d2, +k2, +inb2, +eof2, +vs2, +stop2, +vt2, +e, +pv}}:
      SStop{{RS{{{STOPA}, EM{{hb, Vd{{I2, N2, n2, d2, False{{}}, k2, inb2, eof2, vs2, stop2}}, vt2, e, {{==}}}}}}}}
    case VN{{+Sx, +N2, +n2, +d2, +ok2, +k2, +inb2, +eof2, +vs2, +stop2, +vt2, +e, +sw, +hsw, +hP1, +hN, +hI2, +hX2, +hK2, +hE2, +hS2, +ev2, +h6_2, +hEd2, +pv}}:
      ST3({COMMONA}, hb, {VNA}, {B2E}, {{==}})

def ST1({COMMONP}, +vc: {VC_CUR}, +bk: Bool, +hbk: {{Lfin.xk(x, z, I, N, d) == bk : Bool}}) -> {SRT("vc")}:
  match bk:
    case False{{}}:
      SStop{{RS{{{STOPA}, EL{{hbk}}}}}}
    case True{{}}:
      ST2({COMMONA}, hbk, vc)

# Exported: one region's step from its records and the views after it
def STEP({COMMONP}, +vc: {VC_CUR}) -> {SRT("vc")}:
  ST1({COMMONA}, vc, Lfin.xk(x, z, I, N, d), {{==}})
""")

# BWR and BLD
NXVA = "Nat.add(I, Sx), N2, n2, d2, ok2, k2, inb2, eof2, vs2, stop2, vt2"
NXXA = ", ".join(nxctx(CUR))
NXRA = fargs(NXT)
NXRP = fields(NXT)
RXA = f"{VA.replace(', vt', '')}, Con{{{VD2}, vt2}}, {{==}}, {CURA}, hb, r"
W_(f"""
# the next region's build as the next part of the run
def BWX({CP}, {VP}, {XP}, {CURP}, {HB}, +Sx: Nat, +N2: Nat, +n2: U32, +d2: Nat, +ok2: Bool, +k2: U32, +inb2: U32, +eof2: Bool, +vs2: U32, +stop2: U32, +vt2: List<&2, Vd>,
    +r: RN<{RNI}, {NXXA}, Con{{{VD2}, vt2}}>) -> RN<{RNI}, {XA}, Con{{{VDC}, Con{{{VD2}, vt2}}}}>:
  RX{{{RXA}}}

# Exported: the same at the views vt
def BWR({CP}, {VP}, {XP}, {CURP}, {HB}, +Sx: Nat, +N2: Nat, +n2: U32, +d2: Nat, +ok2: Bool, +k2: U32, +inb2: U32, +eof2: Bool, +vs2: U32, +stop2: U32, +vt2: List<&2, Vd>, +e: {{vt == Con{{{VD2}, vt2}} : List<&2, Vd>}},
    +r: RN<{RNI}, {NXXA}, Con{{{VD2}, vt2}}>) -> {BUT}:
  %Equal.sym(List<&2, Vd>, vt, Con{{{VD2}, vt2}}, e) : RN<{RNI}, {XA}, Con{{{VDC}, _}}>
  BWX({CA}, {VA}, {XA}, {CURA}, hb, Sx, N2, n2, d2, ok2, k2, inb2, eof2, vs2, stop2, vt2, r)

""")

W_(f"""
# Exported: the run built from a region's records, the views after it
# (vc), and its step (sr = STEP(..))
def BLD(fu: Nat, {CP}, {VP}, {XP}, {CURP}, +vc: {VC_CUR}, +hf: {{Nat.is_lt(VCZ({VCI}, I, N, n, d, inb, vt, vc), fu) == True{{}} : Bool}}, +sr: {SRT("vc")}) -> {BUT}:
  match fu:
    case 0n:
      Nt.lt0.no({BUT}, VCZ({VCI}, I, N, n, d, inb, vt, vc), hf)
    case 1n+(+u):
      match sr:
        case SStop{{+r}}:
          r
        case SGo{{+hb, +Sx, +N2, +n2, +d2, +ok2, +k2, +inb2, +eof2, +vs2, +stop2, +vt2, +e, +vc2, +hz, +h6_2, +hEd2, +hV0_2, {", ".join("+" + NXT[f] for f in RN_)}}}:
          BWR({CA}, {VA}, {XA}, {CURA}, hb, Sx, N2, n2, d2, ok2, k2, inb2, eof2, vs2, stop2, vt2, e,
            BLD(u, {CA}, {NXVA}, {NXXA}, {NXRA}, vc2,
              Equal.trans(Bool, Nat.is_lt(VCZ({VCI}, Nat.add(I, Sx), N2, n2, d2, inb2, vt2, vc2), u), Nat.is_lt(VCZ({VCI}, I, N, n, d, inb, vt, vc), 1n+u), True{{}},
                Equal.cong(Nat, Bool, w => Nat.is_lt(w, 1n+u), 1n+VCZ({VCI}, Nat.add(I, Sx), N2, n2, d2, inb2, vt2, vc2), VCZ({VCI}, I, N, n, d, inb, vt, vc), Equal.sym(Nat, VCZ({VCI}, I, N, n, d, inb, vt, vc), 1n+VCZ({VCI}, Nat.add(I, Sx), N2, n2, d2, inb2, vt2, vc2), hz)), hf),
              STEP({CA}, {NXVA}, {NXXA}, {NXRA}, h6_2, hEd2, hV0_2, vc2)))

# Exported: the run from a region's records and the views after it
def RUN({COMMONP}, +vc: {VC_CUR}) -> {BUT}:
  BLD(1n+VCZ({VCI}, I, N, n, d, inb, vt, vc), {CA}, {VA}, {XA}, {CURA}, vc, Nt.lt.self(VCZ({VCI}, I, N, n, d, inb, vt, vc)), STEP({COMMONA}, vc))
""")


NRP = (f"-s: C.Sx, +kk: U32, +hvs: {{vsx(z, {VDC}, m, e0) == s : C.Sx}}, +hk: {{kk == kc : U32}}, +hW0: {{Pk.lenn(W0) == Q : Nat}}, +ev: Lg1.EV<z, I, N, n, d, Q, lim, e0, m, P, Q6>, {H6P}, +vc: {VC_CUR}, "
       f"+nr: Lrs2.NR<K, out, z, I, N, n, d, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, n, inb, eof, vs, kk, kc, rs0, s>")
W_(f"""
# Exported: the run from a region's records as lrs2's NR (its region s is
# the view's: hvs)
def RNR({CP}, {VP}, {XP}, {NRP}) -> {BUT}:
  match nr:
    case Lrs2.NR{{+x, +ks, +ms, +hs0, +rj}}:
      match rj:
        case Lrs.RJ{{+T, +W, +G, +os, +done1, +D1, +done, +Dz, +cs, +hT, +hr, +hO, +hB, +hat, +ps, +js, +xm, +xa}}:
          match js:
            case Lar.JS{{+jl, +key, +T2, +hT2, +jr, +es}}:
              RUN({CA}, {VA}, {XA}, x, ks, ms, kk, Equal.trans(C.Sx, vsx(z, {VDC}, m, e0), s, Ljr.hsx(z, Ljr.Hr{{x, I, N, n, d, ks, ms, n, inb, eof, vs, kk}}), hvs, hs0), hk, hW0, ev, T, W, G, os, done1, D1, done, Dz, cs, hT, hr, hO, hB, hat, ps, jl, key, T2, hT2, jr, es, xm, xa, h6, hEd, hV0, vc)
""")

src = "".join(out)
open("lrg.bend", "w").write(src)
print("lrg.bend", src.count("\n"), "lines")

# ---------------------------------------------------------------------
# lrun1.bend (part B) and lrun2.bend (part C)
# ---------------------------------------------------------------------
IMP = """import Base
import ../../../deflate/proof/hblock.bend as Hb
import ../../../deflate/proof/stream.bend as St
import ../../../deflate/proof/wout.bend as Wo
import ../../../deflate/proof/wstep.bend as Ws
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/packed.bend as Pk
import ../chain.bend as C
import ./lgr.bend as Lg1
import ./ltab.bend as Tb
import ./lrep.bend as Rep
import ./lres.bend as Rs
import ./lacc.bend as Lacc
import ./lja.bend as Lj
import ./lfin.bend as Lfin
import ./lac.bend as La
import ./lhit1.bend as Lh1
import ./lhit2.bend as Lh2
import ./ljr1.bend as Ljr
import ./ljr3.bend as Ljr3
import ./lar.bend as Lar
import ./lrs.bend as Lrs
import ./lrs2.bend as Lrs2
import ./lrg.bend as Lrg
"""
IDXN_ = ["K", "out", "z", "Q", "lim", "e0", "m", "P", "Q6", "T0", "W0", "G0", "done0", "D0", "kc", "rs0", "vds"]
IDXT_ = ["R4.Km", "List<&2, U32>", "List<&2, U32>", "Nat", "U32", "Nat", "Nat", "Nat", "Nat"] + XTYPES + ["List<&2, Lrg.Vd>"]
def idxp(mode, live=()):
    return ", ".join(f"{'+' if (mode == '+' or n in live) else '-'}{n}: {t}" for n, t in zip(IDXN_, IDXT_))
IDXA = ", ".join(IDXN_)
RNT = f"Lrg.RN<{IDXA}>"
IDXNX = f"{RNI}, {NXC}, vt"
VDL = VDC.replace("Vd{", "Lrg.Vd{")
REGPAT = ", ".join("+" + f for f in RN_)
RSPAT = "Lrg.RS{" + ", ".join("+" + v for v in VNAMES) + ", +vt, +evd, " + REGPAT + ", +en}"
RXPAT = "Lrg.RX{" + ", ".join("+" + v for v in VNAMES) + ", +vt, +evd, " + REGPAT + ", +hb, +pv}"
def L(s):  # names of lrg in the lrun files
    for a in ["vsxs(", "vsx("]:
        s = s.replace(a, "Lrg." + a)
    return s
JXC = jx(CUR)
SNXS = "Ljr3.snx(x, y, Dz, s, eof, z, I, N, n, d, inb)"
RGC = "Ljr.Rg{jl, " + JXC + "}"
XQ0 = "Lfin.xq(x, inb)"
HL = "Ljr.Hr{x, I, N, n, d, ks, ms, n, inb, eof, vs, kk}"

def rfun_head(name, ret, live=(), extra_before="", extra_after=""):
    return f"def {name}({idxp('-', live)}, {extra_before}r: {RNT}{extra_after}) -> {ret}:"

o1 = [f"""# ja_loop and ch_res over a run of regions (PAR-PLAN.md 10, item 2, the
# run's part B; written by gen_lrg.py): from lrg's run RN, the regions of
# its views taken in turn by ja_loop (each step lrs's JST, the flag up by
# lrs2's NHT), ending as ljr1's RUNL, RUNM or RUNE: ch_res takes over the
# jobs of all the run's regions (rjobs), at the key the last one left
# (rkey), and the views after it (rvt) are the rest.
{IMP}
# The run's parts
# ---------------

# Exported: the run's size
{rfun_head("RNZ", "Nat")}
  match r:
    case {RSPAT}:
      0n
    case {RXPAT}:
      1n+RNZ({IDXNX}, pv)

# Exported: the jobs of the run's regions (latest first) on top of acc
{rfun_head("rjobs", "List<&2, Ljr.Rg>", extra_after=", +acc: List<&2, Ljr.Rg>")}
  match r:
    case {RSPAT}:
      Con{{{RGC}, acc}}
    case {RXPAT}:
      rjobs({IDXNX}, pv, Con{{{RGC}, acc}})

# Exported: the key the run's last region leaves
{rfun_head("rkey", "U32")}
  match r:
    case {RSPAT}:
      {XQ0}
    case {RXPAT}:
      rkey({IDXNX}, pv)

# Exported: the views after the run's last region
{rfun_head("rvt", "List<&2, Lrg.Vd>")}
  match r:
    case {RSPAT}:
      vt
    case {RXPAT}:
      rvt({IDXNX}, pv)

# Exported: the run's last region (its end x, view, chunks, members, key)
{rfun_head("rlh", "Ljr.Hr")}
  match r:
    case {RSPAT}:
      {HL}
    case {RXPAT}:
      rlh({IDXNX}, pv)
"""]

JA0 = "C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(rs0))), Arr.AR.toArr(T0), kc, True{}, []}"
J1C = f"Lj.jts(z, Lj.ones(Ljr.acc(Con{{{RGC}, rs0}})))"
JA1 = f"C.Ja{{{J1C}, Arr.AR.toArr(T2), {XQ0}, True{{}}, []}}"
def CH(lst):
    return f"C.ch_res(C.ja_loop(Lrg.vsxs(z, {lst}, m, e0), {JA0}), c, base, fuel, lc, e)"
def CHS(sx, tail):
    return f"C.ch_res(C.ja_loop(Con{{{sx}, {tail}}}, {JA0}), c, base, fuel, lc, e)"
def CRO(jobs, key, suf):
    return f"C.cr_of(C.ac_list(Ljr.jalln(z, {jobs}, []), C.Cb{{c, base}}, e, True{{}}, fuel, lc, {key}), {suf})"
GOALB = "{" + CH("vds") + " == " + CRO(f"rjobs({IDXA}, r, rs0)", f"rkey({IDXA}, r)", f"Lrg.vsxs(z, rvt({IDXA}, r), m, e0)") + " : C.Cr}"
HNB = f"+hn: {{Nat.is_lt(Lj.lnm(Lj.ones(Lh1.rvo(Ljr.acc(rjobs({IDXA}, r, rs0)), []))), 1n+Arr.AR.P2(e32)) == True{{}} : Bool}}"
BP = f"-c: C.Ch, +base: U32, +fuel: Nat, +lc: U32, +e: Nat, +e32: Nat, +h32: {{e32 == 32n : Nat}}, {HNB}"
BA = "c, base, fuel, lc, e, e32, h32, hn"
SYME = f"Equal.sym(List<&2, Lrg.Vd>, vds, Con{{{VDL}, vt}}, evd)"
VSX = f"Lrg.vsx(z, {VDL}, m, e0)"
HSX = f"Ljr.hsx(z, {HL})"
def CONGHS(tail):
    return f"Equal.cong(C.Sx, C.Cr, s => {CHS('s', tail)}, {VSX}, {HSX}, hs)"
NHTC = f"Lrs2.NHT(z, x, I, N, n, d, ks, ms, n, inb, eof, vs, kk, kc, rs0, T0, jl, T, key, T2, hb, es)"
HT1 = f"Ljr.H1{{{HL}, [], jl, {JXC}, T2, {XQ0}, {{==}}, {NHTC}, Ljr.H0{{{{==}}, {{==}}, {{==}}, {{==}}}}}}"
ESF = (f"Equal.trans(C.Ja, C.ja_step({HSX}, {JA0}), C.Ja{{{J1C}, Arr.AR.toArr(T2), {XQ0}, Lfin.xk(x, z, I, N, d), []}}, C.Ja{{{J1C}, Arr.AR.toArr(T2), {XQ0}, False{{}}, []}}, es, "
       f"Equal.cong(Bool, C.Ja, b => C.Ja{{{J1C}, Arr.AR.toArr(T2), {XQ0}, b, []}}, Lfin.xk(x, z, I, N, d), False{{}}, hb))")
RGS = f"Con{{{RGC}, rs0}}"
RHSS = CRO(RGS, XQ0, "Lrg.vsxs(z, vt, m, e0)")
V2S = "Lrg.vsx(z, v2, m, e0)"
T2S = "Lrg.vsxs(z, vt2, m, e0)"
RHSM = CRO(RGS, XQ0, f"Con{{{V2S}, {T2S}}}")
RHSE = CRO(RGS, XQ0, "[]")
RHSX = CRO(f"rjobs({IDXNX}, pv, {RGS})", f"rkey({IDXNX}, pv)", f"Lrg.vsxs(z, rvt({IDXNX}, pv), m, e0)")
STEPEQ = (f"Equal.trans(C.Ja, C.ja_step({VSX}, {JA0}), C.ja_step({HSX}, {JA0}), {JA1}, "
          f"Equal.cong(C.Sx, C.Ja, s => C.ja_step(s, {JA0}), {VSX}, {HSX}, hs), {NHTC})")

CHV_ = CH("_")
CHVT = CH("Con{" + VDL + ", vt}")
CHV2 = CH("Con{" + VDL + ", _}")
CHVC = CH("Con{" + VDL + ", Con{v2, vt2}}")
CHVE = CH("Con{" + VDL + ", []}")
CHS1 = CHS(HSX, "Lrg.vsxs(z, vt, m, e0)")
CHS2 = CHS(HSX, "Con{" + V2S + ", " + T2S + "}")
CHS3 = CHS(HSX, "[]")
CG1 = CONGHS("Lrg.vsxs(z, vt, m, e0)")
CG2 = CONGHS("Con{" + V2S + ", " + T2S + "}")
CG3 = CONGHS("[]")
RHSV = CRO(RGS, XQ0, "Lrg.vsxs(z, _, m, e0)")
H0E = "Ljr.H0{{==}, {==}, {==}, {==}}"
o1.append(f"""
# The run in ja_loop and ch_res
# -----------------------------

def RUNB.f(fu: Nat, {idxp('+')}, +r: {RNT}, +hf: {{Nat.is_lt(RNZ({IDXA}, r), fu) == True{{}} : Bool}}, {BP}) -> {GOALB}:
  match fu:
    case 0n:
      Nt.lt0.no({GOALB}, RNZ({IDXA}, r), hf)
    case 1n+(+u):
      match r:
        case {RSPAT}:
          match en:
            case Lrg.EL{{+hb}}:
              %{SYME} : {{{CHV_} == {RHSS} : C.Cr}}
              Equal.trans(C.Cr, {CHVT}, {CHS1}, {RHSS}, {CG1},
                Ljr.RUNL(z, [], rs0, T0, kc, rs0, T0, kc, {HL}, Lrg.vsxs(z, vt, m, e0), {H0E}, jl, {JXC}, T2, {XQ0}, {ESF}, {BA}))
            case Lrg.EM{{+hb, +v2, +vt2, +e2, +h}}:
              %{SYME} : {{{CHV_} == {RHSS} : C.Cr}}
              %Equal.sym(List<&2, Lrg.Vd>, vt, Con{{v2, vt2}}, e2) : {{{CHV2} == {RHSV} : C.Cr}}
              Equal.trans(C.Cr, {CHVC}, {CHS2}, {RHSM}, {CG2},
                Ljr.RUNM(z, [{HL}], rs0, T0, kc, {RGS}, T2, {XQ0}, {V2S}, {T2S}, {HT1}, h, {BA}))
            case Lrg.EE{{+hb, +e2}}:
              %{SYME} : {{{CHV_} == {RHSS} : C.Cr}}
              %Equal.sym(List<&2, Lrg.Vd>, vt, [], e2) : {{{CHV2} == {RHSV} : C.Cr}}
              Equal.trans(C.Cr, {CHVE}, {CHS3}, {RHSE}, {CG3},
                Ljr.RUNE(z, [{HL}], rs0, T0, kc, {RGS}, T2, {XQ0}, {HT1}, {BA}))
        case {RXPAT}:
          %{SYME} : {{{CHV_} == {RHSX} : C.Cr}}
          Equal.trans(C.Cr, {CHVT}, C.ch_res(C.ja_loop(Lrg.vsxs(z, vt, m, e0), {JA1}), c, base, fuel, lc, e), {RHSX},
            Equal.cong(C.Ja, C.Cr, a => C.ch_res(C.ja_loop(Lrg.vsxs(z, vt, m, e0), a), c, base, fuel, lc, e), C.ja_step({VSX}, {JA0}), {JA1}, {STEPEQ}),
            RUNB.f(u, {IDXNX}, pv, hf, {BA}))

# Exported: ch_res after ja_loop over the run's views is ac_list over the
# jobs of its regions, at the key the last one left, the views after it
# the rest (the job count below 2^32: hn)
def RUNB({idxp('+')}, +r: {RNT}, {BP}) -> {GOALB}:
  RUNB.f(1n+RNZ({IDXA}, r), {IDXA}, r, Nt.lt.self(RNZ({IDXA}, r)), {BA})
""")
open("lrun1.bend", "w").write("".join(o1))

# lrun2: part C
o2 = [f"""# ac_list over a run of regions (PAR-PLAN.md 10, item 2, the run's part
# C; written by gen_lrg.py): from lrg's run RN and any chain s0 standing
# at the first region's key with its member's bytes (lac's Sm, sq, sD),
# the jobs of the regions in order (rjf), taken over in turn: each by
# lhit2's ACR, and, when another region follows, ljr3's ARN, so that the
# next one is taken from the chain snx it leaves (ljr3's SQX, SDX). The
# outcome CE: the last region's end (lhit2's fin), its resolved array y,
# BI at the chain it leaves (lput2's BIR from bi0 at s0, each next
# region's by BIX) and its reader's invariant there (lput2's XAX).
{IMP}import ../../../deflate/proof/spec.bend as S
import ./lput0.bend as Lp0
import ./lput.bend as Lput
import ./lput2.bend as Lput2
import ./lrun1.bend as Lrn1

# The jobs in order
# -----------------

# Exported: the jobs of the run's regions in order, then tail
def rjf({idxp('-', live=("z",))}, r: {RNT}, tail: List<&1, C.Jr>) -> List<&1, C.Jr>:
  match r:
    case {RSPAT}:
      Lh1.jrv(z, Con{{{JXC}, jl}}, tail)
    case {RXPAT}:
      Lh1.jrv(z, Con{{{JXC}, jl}}, rjf({IDXNX}, pv, tail))

# Exported: ljr1's jalln over the run's jobs (lrun1's rjobs) is the jobs
# before (acc), then rjf
def JLL({idxp('-')}, +r: {RNT}, +acc: List<&2, Ljr.Rg>, -tail: List<&1, C.Jr>) -> {{Ljr.jalln(z, Lrn1.rjobs({IDXA}, r, acc), tail) == Ljr.jalln(z, acc, rjf({IDXA}, r, tail)) : List<&1, C.Jr>}}:
  match r:
    case {RSPAT}:
      {{==}}
    case {RXPAT}:
      JLL({IDXNX}, pv, Con{{{RGC}, acc}}, tail)

# The run in ac_list
# ------------------

# Exported: after the run: its last region's end and resolved array, BI
# at the chain it leaves (lput2's BIR) and its reader's invariant there
# (lacc's AX, the window its bytes packr(e, os), e the chain's)
type CE<-K: R4.Km, -out: List<&2, U32>, -Q: Nat, -lim: U32, -Wb: List<&2, U32>, -z: List<&2, U32>, -e: Nat, -fuel: Nat, -lc: U32, -oc: List<&1, C.Oc>, -s0: La.Sm, -fst: Bool, -end: U32, -tail: List<&1, C.Jr>, -js: List<&1, C.Jr>, -lh: Ljr.Hr> is Data:
  CE{{x: Lg1.Xd, y: Arr.D.BT, Dz: List<&2, U32>, s: La.Sm, eof: Bool, I: Nat, N: Nat, n: U32, d: Nat, inb: U32, vs: U32, os: List<&2, U32>, e1: Nat, G: List<&2, U32>, done: List<&2, U32>,
     hy: {{Bool.and(Arr.AR.perf(e1, y), Rs.BA(e1, y, os)) == True{{}} : Bool}},
     hOx: {{Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{{}} : Bool}}, h2x: {{Nat.is_lt(2n+e1, 32n) == True{{}} : Bool}}, hBx: {{Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(e1)) == True{{}} : Bool}}, svx: Ws.SFX(St.onto(out, []), Lk.lapp(os, G)),
     eq: {{C.ac_list(js, La.sta(s0, oc), e, fst, fuel, lc, end) == C.ac_list(tail, Lh2.fin(s, oc, Lh2.crx(x, y, Dz, s, eof, z, I, N, n, d), inb), e, False{{}}, fuel, lc, vs) : C.Ce}},
     bi: Lput.BI(Ljr3.snx(x, y, Dz, s, eof, z, I, N, n, d, inb), oc, out, Wb, Lk.lapp(os, G)),
     ax: Lacc.AX<K, out, z, I, N, n, d, Q, lim, e, eof, Lh2.stot({SNXS}), x, os, G, done, Dz>,
     ks: List<&2, Lg1.Cr>, ms: List<&2, C.Mk>, kk: U32, hlh: {{lh == Ljr.Hr{{x, I, N, n, d, ks, ms, n, inb, eof, vs, kk}} : Ljr.Hr}}}}
"""]
ARGP = ("+z: List<&2, U32>, +s0: La.Sm, -oc: List<&1, C.Oc>, -tail: List<&1, C.Jr>, +e: Nat, +fst: Bool, +fuel: Nat, +lc: U32, +end: U32, +jl: List<&2, Lj.Jm>, +x: Lg1.Xd, +T: Arr.D.BT, +ms: List<&2, C.Mk>, +key: U32, "
        "+I: Nat, +N: Nat, +n: U32, +d: Nat, +inb: U32, +eof: Bool, +vs: U32, +e1: Nat, +os: List<&2, U32>, +Dz: List<&2, U32>")
JXS = "Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}"
# the region's bytes: BI at its start (bi0, over X0), its window W ++ G,
# its end (xa) and facts
BRP = ("+K: R4.Km, +out: List<&2, U32>, +Q: Nat, +lim: U32, +Wb: List<&2, U32>, +hw: U32, +ehw: {C.hist() == hw : U32}, +hQw: {U32.to_nat(hw) == Q : Nat}, +e15: Nat, +h15: {e15 == 15n : Nat}, +hQ: {S.p2(e15) == Q : Nat}, +X0: List<&2, U32>, +bi0: Lput.BI(s0, oc, out, Wb, X0), "
       "+W: List<&2, U32>, +G: List<&2, U32>, +done1: List<&2, U32>, +D1: List<&2, U32>, +done: List<&2, U32>, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +hB: {Nat.is_lt(Pk.lenn(os), Q) == False{} : Bool}, "
       "+hat: {U32.to_nat(Lacc.xpos(x)) == Pk.lenn(os) : Nat}, +h2x: {Nat.is_lt(2n+e1, 32n) == True{} : Bool}, +hBx: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(e1)) == True{} : Bool}, +ps: Lg1.PS<W, done1, D1, ms, os, done, Dz>, +xa: Lrs.XA<K, out, z, I, N, Q, x, G, os, done, Dz>")
BRA = "K, out, Q, lim, Wb, hw, ehw, hQw, e15, h15, hQ, X0, bi0, W, G, done1, D1, done, hO, hB, hat, h2x, hBx, ps, xa"
BIRC = ("Lput2.BIR(s0, rs, s, rc, oc, out, Wb, Q, hw, ehw, hQw, e1, X0, W, G, bi0, hW, by, x, y, Dz, eof, z, I, N, n, d, inb, os, Rs.OB.mk(e1, h2x, y, Arr.BP.and.l(Arr.AR.perf(e1, y), Rs.BA(e1, y, os), hy), os, hBx, Arr.BP.and.r(Arr.AR.perf(e1, y), Rs.BA(e1, y, os), hy)), hat, hB, "
        "Lp0.PSX(W, done1, D1, ms, os, done, Dz, ps), Lput2.XSV(K, out, z, I, N, Q, x, G, os, done, Dz, xa))")
CEI = "K, out, Q, lim, Wb, z"
FIN = "Lh2.fin(s, oc, Lh2.crx(x, y, Dz, s, eof, z, I, N, n, d), inb)"
SNX = "Ljr3.snx(x, y, Dz, s, eof, z, I, N, n, d, inb)"
o2.append(f"""
def CRS({ARGP}, {BRP}, +ks: List<&2, Lg1.Cr>, +kk: U32, ar: Lh2.AR(z, s0, oc, tail, e, fst, fuel, lc, end, jl, x, T, ms, key, I, N, n, d, inb, eof, vs, e1, os, Dz, Q, X0, W, G)) -> CE<{CEI}, e, fuel, lc, oc, s0, fst, end, tail, Lh1.jrv(z, Con{{{JXS}, jl}}, tail), {HL}>:
  match ar:
    case (+rs, +a1):
      match a1:
        case (+s, +a2):
          match a2:
            case (+rc, +a3):
              match a3:
                case (+y, +a4):
                  match a4:
                    case (+hy, +a5):
                      match a5:
                        case (+eq, +a6):
                          match a6:
                            case (+hW, +by):
                              CE{{x, y, Dz, s, eof, I, N, n, d, inb, vs, os, e1, G, done, hy, hO, h2x, hBx, Lput2.XSV(K, out, z, I, N, Q, x, G, os, done, Dz, xa), eq, {BIRC},
                                Lput2.XAX(K, out, z, I, N, n, d, Q, e, lim, x, G, os, done, Dz, eof, Lh2.stot({SNXS}), hO, e15, h15, hQ, xa), ks, ms, kk, {{==}}}}

def CRY(+K: R4.Km, +out: List<&2, U32>, +Q: Nat, +lim: U32, +Wb: List<&2, U32>, +z: List<&2, U32>, +s0: La.Sm, -oc: List<&1, C.Oc>, -tail: List<&1, C.Jr>, +e: Nat, +fst: Bool, +fuel: Nat, +lc: U32, +end: U32, -js: List<&1, C.Jr>, -rest: List<&1, C.Jr>, +s1: La.Sm, +vs: U32, -lh: Ljr.Hr,
    +eq: {{C.ac_list(js, La.sta(s0, oc), e, fst, fuel, lc, end) == C.ac_list(rest, La.sta(s1, oc), e, False{{}}, fuel, lc, vs) : C.Ce}}, ce: CE<{CEI}, e, fuel, lc, oc, s1, False{{}}, vs, tail, rest, lh>) -> CE<{CEI}, e, fuel, lc, oc, s0, fst, end, tail, js, lh>:
  match ce:
    case CE{{+x2, +y2, +Dz2, +s2, +eof2, +I2, +N2, +n2, +d2, +inb2, +vs2, +os2, +e2, +G2, +done2, +hy2, +hOx2, +h2x2, +hBx2, +svx2, +eq2, +bi2, +ax2, +ks2, +ms2, +kk2, +hlh2}}:
      CE{{x2, y2, Dz2, s2, eof2, I2, N2, n2, d2, inb2, vs2, os2, e2, G2, done2, hy2, hOx2, h2x2, hBx2, svx2,
        Equal.trans(C.Ce, C.ac_list(js, La.sta(s0, oc), e, fst, fuel, lc, end), C.ac_list(rest, La.sta(s1, oc), e, False{{}}, fuel, lc, vs), C.ac_list(tail, Lh2.fin(s2, oc, Lh2.crx(x2, y2, Dz2, s2, eof2, z, I2, N2, n2, d2), inb2), e, False{{}}, fuel, lc, vs2), eq, eq2), bi2, ax2, ks2, ms2, kk2, hlh2}}

def CRX({ARGP}, {BRP}, -rest: List<&1, C.Jr>, -lh: Ljr.Hr, ars: Ljr3.ARS(z, s0, oc, rest, e, fst, fuel, lc, end, jl, x, T, ms, key, I, N, n, d, inb, eof, vs, e1, os, Dz, Q, X0, W, G),
    k: @+s: La.Sm -> @+y: Arr.D.BT -> @+bi: Lput.BI({SNX}, oc, out, Wb, Lk.lapp(os, G)) -> CE<{CEI}, e, fuel, lc, oc, {SNX}, False{{}}, vs, tail, rest, lh>) -> CE<{CEI}, e, fuel, lc, oc, s0, fst, end, tail, Lh1.jrv(z, Con{{{JXS}, jl}}, rest), lh>:
  match ars:
    case (+rs, +a1):
      match a1:
        case (+s, +a2):
          match a2:
            case (+rc, +a3):
              match a3:
                case (+y, +a4):
                  match a4:
                    case (+hy, +a5):
                      match a5:
                        case (+eq, +a6):
                          match a6:
                            case (+hW, +by):
                              CRY(K, out, Q, lim, Wb, z, s0, oc, tail, e, fst, fuel, lc, end, Lh1.jrv(z, Con{{{JXS}, jl}}, rest), rest, {SNX}, vs, lh, eq, k(s, y, {BIRC}))
""")
EVA2 = "z, I, N, n, d, Q, lim, e0, m, P, Q6, ev"
HQH = "(%Equal.sym(U32, C.hist(), hw, ehw) : {U32.to_nat(_) == Q : Nat}; hQw)"
def ACRC(rest):
    return (f"Lh2.ACR(z, s0, oc, {rest}, e, fst, fuel, lc, end, e0, lim, Q, T0, W0, G0, done0, D0, kk, inb, eof, vs, jl, T, W, G, done1, D1, key, Lrg.EV.h3({EVA2}), Lrg.EV.hlim({EVA2}), {HQH}, hW0, "
            f"Equal.trans(U32, kk, kc, La.sq(s0), hk, hq0), hD0, jr, x, ms, I, N, n, d, os, done, Dz, hT, hr, hat, hO, ps)")
CEG = f"CE<{CEI}, e, fuel, lc, oc, s0, fst, end, tail, rjf({IDXA}, r, tail), Lrn1.rlh({IDXA}, r)>"
CP2 = f"+s0: La.Sm, +hq0: {{kc == La.sq(s0) : U32}}, +hD0: {{D0 == La.sD(s0) : List<&2, U32>}}, -oc: List<&1, C.Oc>, -tail: List<&1, C.Jr>, +e: Nat, +fst: Bool, +fuel: Nat, +lc: U32, +end: U32, +hw: U32, +ehw: {{C.hist() == hw : U32}}, +hQw: {{U32.to_nat(hw) == Q : Nat}}, +e15: Nat, +h15: {{e15 == 15n : Nat}}, +hQ: {{S.p2(e15) == Q : Nat}}, +Wb: List<&2, U32>, +bi0: Lput.BI(s0, oc, out, Wb, Lk.lapp(W0, G0))"
BRAX = f"K, out, Q, lim, Wb, hw, ehw, hQw, e15, h15, hQ, Lk.lapp(W0, G0), bi0, W, G, done1, D1, done, hO, hB, hat, Lrg.EV.h3({EVA2}), HOY(e0, lim, os, hO, Lrg.EV.hlim({EVA2})), ps, xa"
ARGA = "z, s0, oc, tail, e, fst, fuel, lc, end, jl, x, T, ms, key, I, N, n, d, inb, eof, vs, 1n+e0, os, Dz"
RESTX = f"rjf({IDXNX}, pv, tail)"
o2.append("""
def LT3(x: Nat) -> {Nat.is_lt(x, 3n+x) == True{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      LT3(p)

# a region's window fits its array: |os| <= Bd(1 + e0)
def HOY(+e0: Nat, +lim: U32, +os: List<&2, U32>, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Nat.double(Arr.AR.P2(1n+e0))) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(1n+e0)) == True{} : Bool}:
  +D = Nat.double(Arr.AR.P2(1n+e0))
  +h1 = Nt.lt.le(3n+Pk.lenn(os), Pk.lenn(os), D, LT3(Pk.lenn(os)), Nt.lt.le1(3n+Pk.lenn(os), D, Lh1.HL(e0, lim, os, hO, hlim)))
  Nt.le.trans(Pk.lenn(os), D, Nat.double(D), Nt.lt.le1(Pk.lenn(os), D, h1), Nt.LE2(D))
""")
o2.append(f"""
def ACX.f(fu: Nat, {idxp('+')}, +r: {RNT}, +hf: {{Nat.is_lt(Lrn1.RNZ({IDXA}, r), fu) == True{{}} : Bool}}, {CP2}) -> {CEG}:
  match fu:
    case 0n:
      Nt.lt0.no({CEG}, Lrn1.RNZ({IDXA}, r), hf)
    case 1n+(+u):
      match r:
        case {RSPAT}:
          CRS({ARGA}, {BRAX}, ks, kk, {ACRC("tail")})
        case {RXPAT}:
          CRX({ARGA}, {BRAX}, {RESTX}, Lrn1.rlh({IDXNX}, pv), Ljr3.ARN(z, s0, oc, {RESTX}, e, fst, fuel, lc, end, jl, x, T, ms, key, I, N, n, d, inb, eof, vs, 1n+e0, os, Dz, Q, Lk.lapp(W0, G0), W, G, Arr.BP.and.l(Lfin.xh(x), Lfin.xok(x, z, I, N, d), hb), {ACRC(RESTX)}),
            +s => +y => +bi => ACX.f(u, {IDXNX}, pv, hf, {SNX}, Equal.sym(U32, La.sq({SNX}), {XQ0}, Ljr3.SQX(x, y, Dz, s, eof, z, I, N, n, d, inb)), Equal.sym(List<&2, U32>, La.sD({SNX}), Dz, Ljr3.SDX(x, y, Dz, s, eof, z, I, N, n, d, inb)), oc, tail, e, False{{}}, fuel, lc, vs, hw, ehw, hQw, e15, h15, hQ, Wb,
              Lput2.BIX({SNX}, oc, out, Wb, Q, os, G, bi)))

# Exported: the run's regions taken over in turn from a chain s0 at the
# first one's key (hq0) with its member's bytes (hD0)
def ACX({idxp('+')}, +r: {RNT}, {CP2}) -> {CEG}:
  ACX.f(1n+Lrn1.RNZ({IDXA}, r), {IDXA}, r, Nt.lt.self(Lrn1.RNZ({IDXA}, r)), s0, hq0, hD0, oc, tail, e, fst, fuel, lc, end, hw, ehw, hQw, e15, h15, hQ, Wb, bi0)
""")
open("lrun2.bend", "w").write("".join(o2))
print("lrun1/lrun2 written")

# ---------------------------------------------------------------------
# lrun3.bend: B and C joined, from no jobs before (the first region)
# ---------------------------------------------------------------------
I0 = [n if n != "rs0" else "[]" for n in IDXN_]
IDX0A = ", ".join(I0)
IDX0N = ", ".join(n for n in IDXN_ if n != "rs0")
IDX0P = ", ".join(f"+{n}: {t}" for n, t in zip(IDXN_, IDXT_) if n != "rs0")
RN0 = f"Lrg.RN<{IDX0A}>"
LHS = f"C.ch_res(C.ja_loop(Lrg.vsxs(z, vds, m, e0), C.Ja{{Lj.jts(z, Lj.ones(Ljr.acc([]))), Arr.AR.toArr(T0), kc, True{{}}, []}}), c, base, fuel, lc, ee)"
REST = f"Lrg.vsxs(z, Lrn1.rvt({IDX0A}, r), m, e0)"
RK = f"Lrn1.rkey({IDX0A}, r)"
RJF = f"Lrn2.rjf({IDX0A}, r, [])"
RLH = f"Lrn1.rlh({IDX0A}, r)"
o3 = [f"""# ja_loop and ch_res over a run of regions from the first (PAR-PLAN.md
# 10, item 2; written by gen_lrg.py): lrun1's RUNB (no jobs before: rs0 =
# []) and lrun2's ACX joined by JLL: from a chain s0 at the first
# region's key with its member's bytes, when ch_res's chain is lac's
# sta(s0, oc) (hcb), ch_res takes over every region of the run in turn
# and ends at the last one's end (lhit2's fin), the views after it the
# rest.
{IMP}import ../../../deflate/proof/spec.bend as S
import ./lput.bend as Lput
import ./lrun1.bend as Lrn1
import ./lrun2.bend as Lrn2

# Exported: the run's outcome: the last region's end and resolved array,
# BI at the chain it leaves and its reader's invariant (lrun2's CE)
type CF<-K: R4.Km, -out: List<&2, U32>, -Q: Nat, -lim: U32, -Wb: List<&2, U32>, -z: List<&2, U32>, -ee: Nat, -fuel: Nat, -lc: U32, -oc: List<&1, C.Oc>, -lhs: C.Cr, -rest: List<&1, C.Sx>, -lh: Ljr.Hr> is Data:
  CF{{x: Lg1.Xd, y: Arr.D.BT, Dz: List<&2, U32>, s: La.Sm, eof: Bool, I: Nat, N: Nat, n: U32, d: Nat, inb: U32, vs: U32, os: List<&2, U32>, e1: Nat, G: List<&2, U32>, done: List<&2, U32>,
     hy: {{Bool.and(Arr.AR.perf(e1, y), Rs.BA(e1, y, os)) == True{{}} : Bool}},
     hOx: {{Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{{}} : Bool}}, h2x: {{Nat.is_lt(2n+e1, 32n) == True{{}} : Bool}}, hBx: {{Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(e1)) == True{{}} : Bool}}, svx: Ws.SFX(St.onto(out, []), Lk.lapp(os, G)),
     eq: {{lhs == C.cr_of(C.ac_list([], Lh2.fin(s, oc, Lh2.crx(x, y, Dz, s, eof, z, I, N, n, d), inb), ee, False{{}}, fuel, lc, vs), rest) : C.Cr}},
     bi: Lput.BI(Ljr3.snx(x, y, Dz, s, eof, z, I, N, n, d, inb), oc, out, Wb, Lk.lapp(os, G)),
     ax: Lacc.AX<K, out, z, I, N, n, d, Q, lim, ee, eof, Lh2.stot({SNXS}), x, os, G, done, Dz>,
     ks: List<&2, Lg1.Cr>, ms: List<&2, C.Mk>, kk: U32, hlh: {{lh == Ljr.Hr{{x, I, N, n, d, ks, ms, n, inb, eof, vs, kk}} : Ljr.Hr}}}}

def RUNC.q({IDX0P.replace('+', '-')}, +r: {RN0}, -c: C.Ch, +base: U32, +fuel: Nat, +lc: U32, +ee: Nat, +s0: La.Sm, -oc: List<&1, C.Oc>, +hcb: {{C.Cb{{c, base}} == La.sta(s0, oc) : C.Cb}}, -cev: C.Ce,
    +eq: {{C.ac_list({RJF}, La.sta(s0, oc), ee, True{{}}, fuel, lc, {RK}) == cev : C.Ce}}) -> {{C.cr_of(C.ac_list(Ljr.jalln(z, Lrn1.rjobs({IDX0A}, r, []), []), C.Cb{{c, base}}, ee, True{{}}, fuel, lc, {RK}), {REST}) == C.cr_of(cev, {REST}) : C.Cr}}:
  %Equal.sym(List<&1, C.Jr>, Ljr.jalln(z, Lrn1.rjobs({IDX0A}, r, []), []), Ljr.jalln(z, [], {RJF}), Lrn2.JLL({IDX0A}, r, [], [])) : {{C.cr_of(C.ac_list(_, C.Cb{{c, base}}, ee, True{{}}, fuel, lc, {RK}), {REST}) == C.cr_of(cev, {REST}) : C.Cr}}
  %Equal.sym(C.Cb, C.Cb{{c, base}}, La.sta(s0, oc), hcb) : {{C.cr_of(C.ac_list({RJF}, _, ee, True{{}}, fuel, lc, {RK}), {REST}) == C.cr_of(cev, {REST}) : C.Cr}}
  Equal.cong(C.Ce, C.Cr, w => C.cr_of(w, {REST}), C.ac_list({RJF}, La.sta(s0, oc), ee, True{{}}, fuel, lc, {RK}), cev, eq)

def RUNC.e({IDX0P}, +Wb: List<&2, U32>, +r: {RN0}, -c: C.Ch, +base: U32, +fuel: Nat, +lc: U32, +ee: Nat, +s0: La.Sm, -oc: List<&1, C.Oc>, +hcb: {{C.Cb{{c, base}} == La.sta(s0, oc) : C.Cb}},
    +h1: {{{LHS} == C.cr_of(C.ac_list(Ljr.jalln(z, Lrn1.rjobs({IDX0A}, r, []), []), C.Cb{{c, base}}, ee, True{{}}, fuel, lc, {RK}), {REST}) : C.Cr}},
    ce: Lrn2.CE<K, out, Q, lim, Wb, z, ee, fuel, lc, oc, s0, True{{}}, {RK}, [], {RJF}, {RLH}>) -> CF<K, out, Q, lim, Wb, z, ee, fuel, lc, oc, {LHS}, {REST}, {RLH}>:
  match ce:
    case Lrn2.CE{{+x, +y, +Dz, +s, +eof, +I, +N, +n, +d, +inb, +vs, +os, +e1, +G, +done, +hy, +hOx, +h2x, +hBx, +svx, +eq, +bi, +ax, +ks, +ms, +kk, +hlh}}:
      CF{{x, y, Dz, s, eof, I, N, n, d, inb, vs, os, e1, G, done, hy, hOx, h2x, hBx, svx,
        Equal.trans(C.Cr, {LHS}, C.cr_of(C.ac_list(Ljr.jalln(z, Lrn1.rjobs({IDX0A}, r, []), []), C.Cb{{c, base}}, ee, True{{}}, fuel, lc, {RK}), {REST}), C.cr_of(C.ac_list([], Lh2.fin(s, oc, Lh2.crx(x, y, Dz, s, eof, z, I, N, n, d), inb), ee, False{{}}, fuel, lc, vs), {REST}), h1,
          RUNC.q({IDX0N}, r, c, base, fuel, lc, ee, s0, oc, hcb, C.ac_list([], Lh2.fin(s, oc, Lh2.crx(x, y, Dz, s, eof, z, I, N, n, d), inb), ee, False{{}}, fuel, lc, vs), eq)), bi, ax, ks, ms, kk, hlh}}

# Exported: the run from its first region (no jobs before) in ch_res:
# every region taken over in turn from s0 (at the first key: hq0, with
# its member's bytes: hD0), ending at the last one's end (the job count
# below 2^32: hn)
def RUNC({IDX0P}, +r: {RN0}, -c: C.Ch, +base: U32, +fuel: Nat, +lc: U32, +ee: Nat, +e32: Nat, +h32: {{e32 == 32n : Nat}},
    +hn: {{Nat.is_lt(Lj.lnm(Lj.ones(Lh1.rvo(Ljr.acc(Lrn1.rjobs({IDX0A}, r, [])), []))), 1n+Arr.AR.P2(e32)) == True{{}} : Bool}},
    +s0: La.Sm, +hq0: {{kc == La.sq(s0) : U32}}, +hD0: {{D0 == La.sD(s0) : List<&2, U32>}}, -oc: List<&1, C.Oc>, +hcb: {{C.Cb{{c, base}} == La.sta(s0, oc) : C.Cb}},
    +hw: U32, +ehw: {{C.hist() == hw : U32}}, +hQw: {{U32.to_nat(hw) == Q : Nat}}, +e15: Nat, +h15: {{e15 == 15n : Nat}}, +hQ: {{S.p2(e15) == Q : Nat}}, +Wb: List<&2, U32>, +bi0: Lput.BI(s0, oc, out, Wb, Lk.lapp(W0, G0))) -> CF<K, out, Q, lim, Wb, z, ee, fuel, lc, oc, {LHS}, {REST}, {RLH}>:
  RUNC.e({IDX0N}, Wb, r, c, base, fuel, lc, ee, s0, oc, hcb,
    Lrn1.RUNB({IDX0A}, r, c, base, fuel, lc, ee, e32, h32, hn),
    Lrn2.ACX({IDX0A}, r, s0, hq0, hD0, oc, [], ee, True{{}}, fuel, lc, {RK}, hw, ehw, hQw, e15, h15, hQ, Wb, bi0))
"""]
open("lrun3.bend", "w").write("".join(o3))
print("lrun3 written")

# ---------------------------------------------------------------------
# lrun4.bend: the first region's glue (PAR-PLAN.md 10, item 1 of the
# rest): lrun3's RUNC for the chain ch_win hands to ch_res (lful2's FULT:
# lmt2's sm0 at a member's floor AMem{seen}), the run's records from
# lrs3's FRJ (via lrg's RNR), the chain's key as sq(sm0) (KQS) and
# ch_win's list as the views' vsxs (FWV)
# ---------------------------------------------------------------------
FRJSRC = open("lrs3.bend").read()
_m = re.search(r"def FRJ\((.*?)\)\n    -> Lrs2\.NR<", FRJSRC, re.S)
FRJP = " ".join(_m.group(1).split())
def _names(ps):
    out, depth, cur = [], 0, ""
    for ch in ps:
        if ch in "<{(":
            depth += 1
        elif ch in ">})":
            depth -= 1
        if ch == "," and depth == 0:
            out.append(cur.strip()); cur = ""
        else:
            cur += ch
    if cur.strip():
        out.append(cur.strip())
    return [(p.split(":")[0].strip(), p) for p in out]
FRJL = _names(FRJP)
FRJA = ", ".join(n.lstrip("+-") for n, _ in FRJL)
CPN = [n.lstrip("+-") for n, _ in _names(CP)]
FRJP_REST = ", ".join(p for n, p in FRJL if n.lstrip("+-") not in CPN)

CHF = "C.Ch{Rr.Rd{W.Wz{D.Br{Array.new(U32, 0n, 0), bp, nn, buf, bc}, Arr.AR.toArr(w), pos, W.PHead{}, False{}}, crc, cnt, total, from, Rr.AMem{seen}, eofr, Rr.RGo{}}, em, oc}"
SMF = "Lm2.sm0(bp, nn, buf, bc, w, pos, Dm, total, from, eofr, em, inb)"
FCP = "+seen: U32, +bp: U32, +nn: U32, +buf: U32, +bc: U32, +w: Arr.D.BT, +pos: U32, +crc: U32, +cnt: U32, +Dm: List<&2, U32>, +total: U32, +from: U32, +eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, +inb: U32"
FCA = "seen, bp, nn, buf, bc, w, pos, crc, cnt, Dm, total, from, eofr, em, oc, inb"
FHP = "+hc: {crc == Crc32.list(0, Dm) : U32}, +hcn: {cnt == U32.from_nat(List.length(&2, U32, Dm)) : U32}"
LHSF = LHS.replace("c, base, fuel", CHF + ", inb, fuel")
ACLF = f"C.ac_list({RJF}, C.Cb{{{CHF}, inb}}, ee, True{{}}, fuel, lc, {RK})"
ACLS = f"C.ac_list({RJF}, La.sta({SMF}, oc), ee, True{{}}, fuel, lc, {RK})"
JALF = f"C.ac_list(Ljr.jalln(z, Lrn1.rjobs({IDX0A}, r, []), []), C.Cb{{{CHF}, inb}}, ee, True{{}}, fuel, lc, {RK})"
FINE = "C.ac_list([], Lh2.fin(s, oc, Lh2.crx(x, y, Dz, s, eof, z, I, N, n, d), inb2), ee, False{}, fuel, lc, vs)"
KQF = "(U32.shln(inb, 3n) + CK.ck_q(bp, bc) : U32)"
IDX0K = IDX0A.replace("kc", KQF)
IDX0PK = ", ".join(f"+{n}: {t}" for n, t in zip(IDXN_, IDXT_) if n not in ("rs0", "kc"))
IDX0NK = ", ".join(n for n in IDXN_ if n not in ("rs0", "kc"))
RN0K = f"Lrg.RN<{IDX0K}>"
def K_(s):
    return s.replace(IDX0A, IDX0K)
E8X = "{Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(bp), U32.to_nat(inb))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}"
QCX = "{Nat.add(U32.to_nat(CK.ck_q(bp, bc)), U32.to_nat(bc)) == Rd.e8(U32.to_nat(bp)) : Nat}"
o4 = [f"""# The first region of a run, glued (PAR-PLAN.md 10, the rest's item 1;
# written by gen_lrg.py). ch_full's True branch hands ch_res the chain of
# lful2's FULT, which stands at a block head at its member's floor
# AMem{{seen}}: lmt2's SM0 reads it as lac's sm0, whose jobs are taken
# over the same, given the first job's key (KHR, from the run's first
# region's JL by lkh's KHX). RUNF is lrun3's RUNC for that chain; KQS
# turns the chain's key 8 inb + ck_q into sq(sm0) = 8 (bp + inb) - cnt;
# FRR builds the run from lrs3's FRJ (lrg's RNR); FWV reads ch_win's list
# Con{{SGot{{..}}, t}} as the views' vsxs; FIRST joins them.
{IMP}import ../../../crc32/crc32.bend as Crc32
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../deflate/proof/reader.bend as Rd
import ../../../gzip-frame/reader.bend as Rr
import ../../chk.bend as CK
import ./lkey.bend as Lky
import ./lmt2.bend as Lm2
import ./lkh.bend as Lkh
import ./lrun1.bend as Lrn1
import ./lrun2.bend as Lrn2
import ./lrun3.bend as Lrn3
import ./lrs3.bend as Lrs3
import ./lput.bend as Lput
import ../../../byte-words/lists.bend as BL
import ../../../deflate/SPEC.bend as Sp
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/wput.bend as Wp
import ../../../deflate/proof/wrun.bend as Wr
import ../../../gzip-frame/proof/gsb.bend as Gb
import ../../../gzip-frame/proof/gsj.bend as Gj
import ./lround.bend as Lr
import ./lchk.bend as Lck

# The first job's key
# -------------------

# Exported: the first of the run's jobs stands at the key kc it starts
# from (lmt2's KH)
def KHR({idxp('+')}, +r: {RNT}, -tail: List<&1, C.Jr>, +q: U32, +hq: {{kc == q : U32}}) -> Lm2.KH(Lrn2.rjf({IDXA}, r, tail), q):
  match r:
    case {RSPAT}:
      Lkh.KHX(z, e0, lim, Q, T0, W0, G0, done0, D0, kk, inb, eof, vs, jl, T, W, G, done1, D1, key, jr, x, ms, I, N, n, d, tail, q, Equal.trans(U32, kk, kc, q, hk, hq))
    case {RXPAT}:
      Lkh.KHX(z, e0, lim, Q, T0, W0, G0, done0, D0, kk, inb, eof, vs, jl, T, W, G, done1, D1, key, jr, x, ms, I, N, n, d, {RESTX.replace('rjf(', 'Lrn2.rjf(')}, q, Equal.trans(U32, kk, kc, q, hk, hq))

# The run from FULT's chain
# -------------------------

def RUNF.q({IDX0P}, +r: {RN0}, {FCP}, +fuel: Nat, +lc: U32, +ee: Nat, +hk: {{kc == La.sq({SMF}) : U32}}, {FHP}, -cev: C.Ce,
    +eq: {{{ACLS} == cev : C.Ce}}) -> {{C.cr_of({JALF}, {REST}) == C.cr_of(cev, {REST}) : C.Cr}}:
  %Equal.sym(List<&1, C.Jr>, Ljr.jalln(z, Lrn1.rjobs({IDX0A}, r, []), []), Ljr.jalln(z, [], {RJF}), Lrn2.JLL({IDX0A}, r, [], [])) : {{C.cr_of(C.ac_list(_, C.Cb{{{CHF}, inb}}, ee, True{{}}, fuel, lc, {RK}), {REST}) == C.cr_of(cev, {REST}) : C.Cr}}
  Equal.cong(C.Ce, C.Cr, v => C.cr_of(v, {REST}), {ACLF}, cev,
    Equal.trans(C.Ce, {ACLF}, {ACLS}, cev,
      Lm2.SM0({FCA}, {RJF}, ee, True{{}}, fuel, lc, {RK}, hc, hcn, KHR({IDX0A}, r, [], La.sq({SMF}), hk)), eq))

def RUNF.e({IDX0P}, +Wb: List<&2, U32>, +r: {RN0}, {FCP}, +fuel: Nat, +lc: U32, +ee: Nat, +hk: {{kc == La.sq({SMF}) : U32}}, {FHP},
    +h1: {{{LHSF} == C.cr_of({JALF}, {REST}) : C.Cr}},
    ce: Lrn2.CE<K, out, Q, lim, Wb, z, ee, fuel, lc, oc, {SMF}, True{{}}, {RK}, [], {RJF}, {RLH}>) -> Lrn3.CF<K, out, Q, lim, Wb, z, ee, fuel, lc, oc, {LHSF}, {REST}, {RLH}>:
  match ce:
    case Lrn2.CE{{+x, +y, +Dz, +s, +eof, +I, +N, +n, +d, +inb2, +vs, +os, +e1, +G, +done, +hy, +hOx, +h2x, +hBx, +svx, +eq, +bi, +ax, +ks, +ms, +kk, +hlh}}:
      Lrn3.CF{{x, y, Dz, s, eof, I, N, n, d, inb2, vs, os, e1, G, done, hy, hOx, h2x, hBx, svx,
        Equal.trans(C.Cr, {LHSF}, C.cr_of({JALF}, {REST}), C.cr_of({FINE}, {REST}), h1,
          RUNF.q({IDX0N}, r, {FCA}, fuel, lc, ee, hk, hc, hcn, {FINE}, eq)), bi, ax, ks, ms, kk, hlh}}

# Exported: lrun3's RUNC for the chain FULT hands to ch_res (lmt2's sm0
# with its member's CRC and count: hc, hcn), standing at the run's key
# (hk, hD0)
def RUNF({IDX0P}, +r: {RN0}, {FCP}, +fuel: Nat, +lc: U32, +ee: Nat, +e32: Nat, +h32: {{e32 == 32n : Nat}},
    +hn: {{Nat.is_lt(Lj.lnm(Lj.ones(Lh1.rvo(Ljr.acc(Lrn1.rjobs({IDX0A}, r, [])), []))), 1n+Arr.AR.P2(e32)) == True{{}} : Bool}},
    +hk: {{kc == La.sq({SMF}) : U32}}, +hD0: {{D0 == La.sD({SMF}) : List<&2, U32>}}, {FHP},
    +hw: U32, +ehw: {{C.hist() == hw : U32}}, +hQw: {{U32.to_nat(hw) == Q : Nat}}, +e15: Nat, +h15: {{e15 == 15n : Nat}}, +hQ: {{S.p2(e15) == Q : Nat}}, +Wb: List<&2, U32>, +bi0: Lput.BI({SMF}, oc, out, Wb, Lk.lapp(W0, G0))) -> Lrn3.CF<K, out, Q, lim, Wb, z, ee, fuel, lc, oc, {LHSF}, {REST}, {RLH}>:
  RUNF.e({IDX0N}, Wb, r, {FCA}, fuel, lc, ee, hk, hc, hcn,
    Lrn1.RUNB({IDX0A}, r, {CHF}, inb, fuel, lc, ee, e32, h32, hn),
    Lrn2.ACX({IDX0A}, r, {SMF}, hk, hD0, oc, [], ee, True{{}}, fuel, lc, {RK}, hw, ehw, hQw, e15, h15, hQ, Wb, bi0))

# The key
# -------

def KQS.m(+inb: U32, +bp: U32, +cnt: U32, +S8: Nat, +Qn: Nat, +e32: Nat, +h32e: {{e32 == 32n : Nat}}, +s8: {{U32.to_nat(U32.shln(inb, 3n)) == S8 : Nat}}, +hq: {{U32.to_nat(CK.ck_q(bp, cnt)) == Qn : Nat}}, +ht: {{Nat.is_lt(Nat.add(S8, Qn), Arr.C4.Nat.up(e32, 1n)) == True{{}} : Bool}},
    u: Sigma<&2, &2, Bool, k => {{Nat.add(U32.to_nat(U32.add(U32.shln(inb, 3n), CK.ck_q(bp, cnt))), Arr.C4.Nat.up(32n, Arr.C4.Bit(k))) == Nat.add(U32.to_nat(U32.shln(inb, 3n)), U32.to_nat(CK.ck_q(bp, cnt))) : Nat}}>)
    -> {{U32.to_nat(U32.add(U32.shln(inb, 3n), CK.ck_q(bp, cnt))) == Nat.add(S8, Qn) : Nat}}:
  match u:
    case (+kb, +e):
      Arr.V.Fits(32n, U32.to_nat(U32.add(U32.shln(inb, 3n), CK.ck_q(bp, cnt))), Nat.add(S8, Qn), Arr.C4.Bit(kb),
        Equal.trans(Nat, Nat.add(U32.to_nat(U32.add(U32.shln(inb, 3n), CK.ck_q(bp, cnt))), Arr.C4.Nat.up(32n, Arr.C4.Bit(kb))), Nat.add(U32.to_nat(U32.shln(inb, 3n)), U32.to_nat(CK.ck_q(bp, cnt))), Nat.add(S8, Qn), e,
          Equal.trans(Nat, Nat.add(U32.to_nat(U32.shln(inb, 3n)), U32.to_nat(CK.ck_q(bp, cnt))), Nat.add(S8, U32.to_nat(CK.ck_q(bp, cnt))), Nat.add(S8, Qn),
            Equal.cong(Nat, Nat, v => Nat.add(v, U32.to_nat(CK.ck_q(bp, cnt))), U32.to_nat(U32.shln(inb, 3n)), S8, s8),
            Equal.cong(Nat, Nat, v => Nat.add(S8, v), U32.to_nat(CK.ck_q(bp, cnt)), Qn, hq))), (%h32e : {{Nat.is_lt(Nat.add(S8, Qn), Arr.C4.Nat.up(_, 1n)) == True{{}} : Bool}}; ht))

# Exported: the chain's key 8 inb + ck_q is sq's 8 (bp + inb) - cnt, when
# 8 (bp + inb) does not wrap (hX) and ck_q + cnt = 8 bp (hQC)
def KQS(+inb: U32, +bp: U32, +bc: U32, +e32: Nat, +h32e: {{e32 == 32n : Nat}}, +hX: {E8X}, +hQC: {QCX})
    -> {{{KQF} == (((bp + inb) << 3n) - bc : U32) : U32}}:
  +Bn = U32.to_nat(bp)
  +In = U32.to_nat(inb)
  +Qn = U32.to_nat(CK.ck_q(bp, bc))
  +R = (((bp + inb) << 3n) - bc : U32)
  +eA = Equal.trans(Nat, Rd.e8(Nat.add(Bn, In)), Nat.add(Rd.e8(Bn), Rd.e8(In)), Nat.add(Rd.e8(In), Rd.e8(Bn)), Lky.E8A(Bn, In), Nt.add.comm(Rd.e8(Bn), Rd.e8(In)))
  +hX2 = Equal.trans(Bool, Nat.is_lt(Nat.add(Rd.e8(In), Rd.e8(Bn)), Arr.C4.Nat.up(e32, 1n)), Nat.is_lt(Rd.e8(Nat.add(Bn, In)), Arr.C4.Nat.up(e32, 1n)), True{{}},
    Equal.cong(Nat, Bool, v => Nat.is_lt(v, Arr.C4.Nat.up(e32, 1n)), Nat.add(Rd.e8(In), Rd.e8(Bn)), Rd.e8(Nat.add(Bn, In)), Equal.sym(Nat, Rd.e8(Nat.add(Bn, In)), Nat.add(Rd.e8(In), Rd.e8(Bn)), eA)), hX)
  +hI8 = Arr.V.Lt.mono(Rd.e8(In), Rd.e8(Bn), Arr.C4.Nat.up(e32, 1n), hX2)
  +s8 = Lky.SHL3(inb, In, {{==}}, e32, h32e, hI8)
  +kq = Lky.KQ(inb, bp, bc, e32, h32e, hX, hQC)
  +kq2 = Equal.trans(Nat, U32.to_nat(R), Nat.add(Qn, Rd.e8(In)), Nat.add(Rd.e8(In), Qn), kq, Nt.add.comm(Qn, Rd.e8(In)))
  +ht = Equal.trans(Bool, Nat.is_lt(Nat.add(Rd.e8(In), Qn), Arr.C4.Nat.up(e32, 1n)), Nat.is_lt(U32.to_nat(R), Arr.C4.Nat.up(e32, 1n)), True{{}},
    Equal.cong(Nat, Bool, v => Nat.is_lt(v, Arr.C4.Nat.up(e32, 1n)), Nat.add(Rd.e8(In), Qn), U32.to_nat(R), Equal.sym(Nat, U32.to_nat(R), Nat.add(Rd.e8(In), Qn), kq2)),
      (%Equal.sym(Nat, e32, 32n, h32e) : {{Nat.is_lt(U32.to_nat(R), Arr.C4.Nat.up(_, 1n)) == True{{}} : Bool}}; Nt.u.val(R)))
  +fs = KQS.m(inb, bp, bc, Rd.e8(In), Qn, e32, h32e, s8, {{==}}, ht, Lky.UADD(U32.shln(inb, 3n), CK.ck_q(bp, bc)))
  Nt.uinj({KQF}, R, Equal.trans(Nat, U32.to_nat({KQF}), Nat.add(Rd.e8(In), Qn), U32.to_nat(R), fs, Equal.sym(Nat, U32.to_nat(R), Nat.add(Rd.e8(In), Qn), kq2)))

# ch_win's list
# -------------

# Exported: ch_win's ja_loop from the region at the key (lful2's FULT
# form) is lrun3's, when its list is the views' regions (hx) and its key
# the run's (hk)
def FWV(-a: Array<U32>, +nv: U32, +inb: U32, +eofv: Bool, +stop: U32, -xs: C.Xs, +key: U32, -t: List<&1, C.Sx>, +z: List<&2, U32>, +vds: List<&2, Lrg.Vd>, +m: Nat, +e0: Nat, -T0: Arr.D.BT, +kc: U32, -c: C.Ch, +base: U32, +fuel: Nat, +lc: U32, +ee: Nat,
    +hx: {{Con{{C.SGot{{C.Vw{{a, nv, inb, eofv, stop}}, xs, key}}, t}} == Lrg.vsxs(z, vds, m, e0) : List<&1, C.Sx>}}, +hk: {{key == kc : U32}})
    -> {{C.ch_res(C.ja_loop(Con{{C.SGot{{C.Vw{{a, nv, inb, eofv, stop}}, xs, key}}, t}}, C.Ja{{[], Arr.AR.toArr(T0), key, True{{}}, []}}), c, base, fuel, lc, ee) == {LHS} : C.Cr}}:
  Equal.trans(C.Cr, C.ch_res(C.ja_loop(Con{{C.SGot{{C.Vw{{a, nv, inb, eofv, stop}}, xs, key}}, t}}, C.Ja{{[], Arr.AR.toArr(T0), key, True{{}}, []}}), c, base, fuel, lc, ee), C.ch_res(C.ja_loop(Lrg.vsxs(z, vds, m, e0), C.Ja{{[], Arr.AR.toArr(T0), key, True{{}}, []}}), c, base, fuel, lc, ee), {LHS},
    Equal.cong(List<&1, C.Sx>, C.Cr, v => C.ch_res(C.ja_loop(v, C.Ja{{[], Arr.AR.toArr(T0), key, True{{}}, []}}), c, base, fuel, lc, ee), Con{{C.SGot{{C.Vw{{a, nv, inb, eofv, stop}}, xs, key}}, t}}, Lrg.vsxs(z, vds, m, e0), hx),
    Equal.cong(U32, C.Cr, v => C.ch_res(C.ja_loop(Lrg.vsxs(z, vds, m, e0), C.Ja{{[], Arr.AR.toArr(T0), v, True{{}}, []}}), c, base, fuel, lc, ee), key, kc, hk))
"""]
CKQR = "CK.ck_q(Hb.rpos(r), Hb.rcnt(r))"
KQR = f"(U32.shln(inb, 3n) + {CKQR} : U32)"
OUTJ = "List.append(&2, U32, Lk.rev_onto(J, []), out)"
DONEJ = "List.append(&2, U32, Lk.rev_onto(J, []), done)"
VD0 = f"Lrg.Vd{{I, N, n, d, True{{}}, {CKQR}, inb, veof, vs, stop}}"
FRRT = f"Lrg.RN<K, {OUTJ}, z, Q, lim, e0, m, P, Q6, T0, Lk.lapp(os, J), G, {DONEJ}, D, {KQR}, [], Con{{{VD0}, vt}}>"
LHSK = K_(LHSF).replace("Arr.AR.toArr(T0), kc, True", f"Arr.AR.toArr(T0), {KQF}, True")
RESTK = K_(REST)
CHW = "C.ch_res(C.ja_loop(Con{C.SGot{C.Vw{a, nv, inb, eofv, stop}, xs, key}, t}, C.Ja{[], Arr.AR.toArr(T0), key, True{}, []}), " + CHF + ", inb, fuel, lc, ee)"
FINEK = f"C.cr_of(C.ac_list([], Lh2.fin(s, oc, Lh2.crx(x, y, Dz, s, eof, z, I, N, n, d), inb2), ee, False{{}}, fuel, lc, vs), {RESTK})"
WVP = "-a: Array<U32>, +nv: U32, +eofv: Bool, +stop: U32, -xs: C.Xs, +key: U32, -t: List<&1, C.Sx>"
WVA = "a, nv, eofv, stop, xs, key, t"
o4.append(f"""
# The run from FRJ
# ----------------

# Exported: the run from the first region's records (lrs3's FRJ, at the
# view's key ck_q of the reader r, the window os ++ J) and the views
# after it (vc); hEdF, hV0: lrg's view facts of this view
def FRR({CP}, {FRJP_REST}, +vt: List<&2, Lrg.Vd>, +hEdF: {{Nat.is_lt(Wr.ew(8n, False{{}}, N), Lk.Bd(d)) == True{{}} : Bool}}, +hV0: {{Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(inb), N)), Arr.C4.Nat.up(e32, 1n)) == True{{}} : Bool}},
    +vc: Lrg.VC<z, Q, lim, e0, m, P, Q6, e32, I, N, n, d, inb, vt>) -> {FRRT}:
  Lrg.RNR({CA.replace('out', OUTJ, 1)}, I, N, n, d, True{{}}, {CKQR}, inb, veof, vs, stop, vt, T0, Lk.lapp(os, J), G, {DONEJ}, D, {KQR}, [], sx, {KQR}, hs, {{==}},
    Equal.trans(Nat, Pk.lenn(Lk.lapp(os, J)), Nat.add(Pk.lenn(os), Pk.lenn(J)), Q, Lr.LLEN(os, J), hl), ev, h6, hEdF, hV0, vc,
    Lrs3.FRJ({FRJA}))

# The first region glued
# ----------------------

def FIRST.e({IDX0PK}, {FCP}, +Wb: List<&2, U32>, +r: {RN0K}, {WVP}, +fuel: Nat, +lc: U32, +ee: Nat,
    +hwv: {{{CHW} == {LHSK} : C.Cr}}, cf: Lrn3.CF<K, out, Q, lim, Wb, z, ee, fuel, lc, oc, {LHSK}, {RESTK}, {K_(RLH)}>) -> Lrn3.CF<K, out, Q, lim, Wb, z, ee, fuel, lc, oc, {CHW}, {RESTK}, {K_(RLH)}>:
  match cf:
    case Lrn3.CF{{+x, +y, +Dz, +s, +eof, +I, +N, +n, +d, +inb2, +vs, +os, +e1, +G, +done, +hy, +hOx, +h2x, +hBx, +svx, +eq, +bi, +ax, +ks, +ms, +kk, +hlh}}:
      Lrn3.CF{{x, y, Dz, s, eof, I, N, n, d, inb2, vs, os, e1, G, done, hy, hOx, h2x, hBx, svx, Equal.trans(C.Cr, {CHW}, {LHSK}, {FINEK}, hwv, eq), bi, ax, ks, ms, kk, hlh}}

# Exported: ch_full's True branch from FULT's chain (lmt2's sm0 with its
# member's CRC and count, at 8 inb + ck_q(bp, bc): hX, hQC) and ch_win's
# list the views' regions (hx) with the run r's first key (hkey): ch_res
# takes over every region of r in turn and ends at the last one's end
def FIRST({IDX0PK}, {FCP}, +r: {RN0K}, {WVP}, +fuel: Nat, +lc: U32, +ee: Nat, +e32: Nat, +h32: {{e32 == 32n : Nat}},
    +hn: {{Nat.is_lt(Lj.lnm(Lj.ones(Lh1.rvo(Ljr.acc(Lrn1.rjobs({IDX0K}, r, [])), []))), 1n+Arr.AR.P2(e32)) == True{{}} : Bool}},
    +hX: {E8X}, +hQC: {QCX}, +hD0: {{D0 == La.sD({SMF}) : List<&2, U32>}}, {FHP},
    +hw: U32, +ehw: {{C.hist() == hw : U32}}, +hQw: {{U32.to_nat(hw) == Q : Nat}}, +e15: Nat, +h15: {{e15 == 15n : Nat}}, +hQ: {{S.p2(e15) == Q : Nat}}, +Wb: List<&2, U32>, +bi0: Lput.BI({SMF}, oc, out, Wb, Lk.lapp(W0, G0)),
    +hx: {{Con{{C.SGot{{C.Vw{{a, nv, inb, eofv, stop}}, xs, key}}, t}} == Lrg.vsxs(z, vds, m, e0) : List<&1, C.Sx>}}, +hkey: {{key == {KQF} : U32}}) -> Lrn3.CF<K, out, Q, lim, Wb, z, ee, fuel, lc, oc, {CHW}, {RESTK}, {K_(RLH)}>:
  FIRST.e({IDX0NK}, {FCA}, Wb, r, {WVA}, fuel, lc, ee,
    FWV(a, nv, inb, eofv, stop, xs, key, t, z, vds, m, e0, T0, {KQF}, {CHF}, inb, fuel, lc, ee, hx, hkey),
    RUNF({IDX0N.replace('kc', KQF)}, r, {FCA}, fuel, lc, ee, e32, h32, hn, KQS(inb, bp, bc, e32, h32, hX, hQC), hD0, hc, hcn, hw, ehw, hQw, e15, h15, hQ, Wb, bi0))
""")
open("lrun4.bend", "w").write("".join(o4))
print("lrun4 written")

# ---------------------------------------------------------------------
# lrun5.bend: a run's regions counted (H2 of the job count)
# ---------------------------------------------------------------------
o5 = [f"""# A run's regions counted (PAR-PLAN.md 10, the rest's item 2: H2 of the
# job count; written by gen_lrg.py): a run's regions are views whose
# spec_go ran (RNL), and from the first view's facts (lrg's VC: each next
# view at least a byte later, 8 inb < 2^32) a run has at most 2^29
# regions, so 6 jobs a region stay within 2^32 (RNB).
{IMP}import ../../../deflate/proof/reader.bend as Rd
import ./lrun1.bend as Lrn1
import ./lhn1.bend as Hn3
"""]
VCP5 = "+z: List<&2, U32>, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +e32: Nat, +I: Nat, +N: Nat, +n: U32, +d: Nat, +inb: U32, +vt: List<&2, Lrg.Vd>"
U5 = "Arr.C4.Nat.up(e32, 1n)"
def LDM(x):  # the motive over the views after a view
    return f"{{Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(inb), Hn3.lead({x}))), {U5}) == True{{}} : Bool}}"
VD2L = VD2.replace("Vd{", "Lrg.Vd{")
VDLOK = VDL.replace(" ok,", " _,")
o5.append(f"""
# The run's regions
# -----------------

# Exported: after a view of 8 inb < 2^32, 8 (inb + lead) < 2^32 too
def VLD(fu: Nat, {VCP5}, vc: Lrg.VC<z, Q, lim, e0, m, P, Q6, e32, I, N, n, d, inb, vt>, +hf: {{Lrg.VCZ(z, Q, lim, e0, m, P, Q6, e32, I, N, n, d, inb, vt, vc) == fu : Nat}}, +hX: {{Nat.is_lt(Rd.e8(U32.to_nat(inb)), {U5}) == True{{}} : Bool}}) -> {LDM("vt")}:
  match fu:
    case 0n:
      match vc:
        case Lrg.VE{{+e}}:
          %Equal.sym(List<&2, Lrg.Vd>, vt, [], e) : {LDM("_")}
          Hn3.VL0(U32.to_nat(inb), {U5}, hX)
        case Lrg.VF{{+I2, +N2, +n2, +d2, +k2, +inb2, +eof2, +vs2, +stop2, +vt2, +e, +pv}}:
          %Equal.sym(List<&2, Lrg.Vd>, vt, Con{{Lrg.Vd{{I2, N2, n2, d2, False{{}}, k2, inb2, eof2, vs2, stop2}}, vt2}}, e) : {LDM("_")}
          Hn3.VL0(U32.to_nat(inb), {U5}, hX)
        case Lrg.VZ{{+I2, +N2, +n2, +d2, +k2, +inb2, +eof2, +vs2, +stop2, +vt2, +e, +pv}}:
          %Equal.sym(List<&2, Lrg.Vd>, vt, Con{{Lrg.Vd{{I2, N2, n2, d2, False{{}}, k2, inb2, eof2, vs2, stop2}}, vt2}}, e) : {LDM("_")}
          Hn3.VL0(U32.to_nat(inb), {U5}, hX)
        case Lrg.VN{{+Sx, +N2, +n2, +d2, +ok2, +k2, +inb2, +eof2, +vs2, +stop2, +vt2, +e, +sw, +hsw, +hP1, +hN, +hI2, +hX2, +hK2, +hE2, +hS2, +ev2, +h6, +hEd, +pv}}:
          Nt.clash0({LDM("vt")}, Lrg.VCZ(z, Q, lim, e0, m, P, Q6, e32, Nat.add(I, Sx), N2, n2, d2, inb2, vt2, pv), Equal.sym(Nat, 1n+Lrg.VCZ(z, Q, lim, e0, m, P, Q6, e32, Nat.add(I, Sx), N2, n2, d2, inb2, vt2, pv), 0n, hf))
    case 1n+(+f2):
      match vc:
        case Lrg.VE{{+e}}:
          %Equal.sym(List<&2, Lrg.Vd>, vt, [], e) : {LDM("_")}
          Hn3.VL0(U32.to_nat(inb), {U5}, hX)
        case Lrg.VF{{+I2, +N2, +n2, +d2, +k2, +inb2, +eof2, +vs2, +stop2, +vt2, +e, +pv}}:
          %Equal.sym(List<&2, Lrg.Vd>, vt, Con{{Lrg.Vd{{I2, N2, n2, d2, False{{}}, k2, inb2, eof2, vs2, stop2}}, vt2}}, e) : {LDM("_")}
          Hn3.VL0(U32.to_nat(inb), {U5}, hX)
        case Lrg.VZ{{+I2, +N2, +n2, +d2, +k2, +inb2, +eof2, +vs2, +stop2, +vt2, +e, +pv}}:
          %Equal.sym(List<&2, Lrg.Vd>, vt, Con{{Lrg.Vd{{I2, N2, n2, d2, False{{}}, k2, inb2, eof2, vs2, stop2}}, vt2}}, e) : {LDM("_")}
          Hn3.VL0(U32.to_nat(inb), {U5}, hX)
        case Lrg.VN{{+Sx, +N2, +n2, +d2, +ok2, +k2, +inb2, +eof2, +vs2, +stop2, +vt2, +e, +sw, +hsw, +hP1, +hN, +hI2, +hX2, +hK2, +hE2, +hS2, +ev2, +h6, +hEd, +pv}}:
          %Equal.sym(List<&2, Lrg.Vd>, vt, Con{{{VD2L}, vt2}}, e) : {LDM("_")}
          Hn3.VLN(U32.to_nat(inb), U32.to_nat(sw), U32.to_nat(inb2), Hn3.lead(Con{{{VD2L}, vt2}}), Hn3.lead(vt2), {U5},
            (%Equal.sym(Nat, U32.to_nat(sw), Sx, hsw) : {{Nat.is_lt(0n, _) == True{{}} : Bool}}; hP1), hI2,
            Hn3.LDC(Nat.add(I, Sx), N2, n2, d2, ok2, k2, inb2, eof2, vs2, stop2, vt2),
            VLD(f2, z, Q, lim, e0, m, P, Q6, e32, Nat.add(I, Sx), N2, n2, d2, inb2, vt2, pv, Equal.cong(Nat, Nat, w => Nt.prd(w), 1n+Lrg.VCZ(z, Q, lim, e0, m, P, Q6, e32, Nat.add(I, Sx), N2, n2, d2, inb2, vt2, pv), 1n+f2, hf), hX2))

# Exported: a run's regions are views that ran
def RNL({idxp('-', live=('z', 'm', 'e0'))}, r: {RNT}) -> {{Nat.is_lt(Lrn1.RNZ({IDXA}, r), Hn3.lead(vds)) == True{{}} : Bool}}:
  match r:
    case {RSPAT}:
      %Equal.sym(List<&2, Lrg.Vd>, vds, Con{{{VDL}, vt}}, evd) : {{Nat.is_lt(0n, Hn3.lead(_)) == True{{}} : Bool}}
      %Equal.sym(Bool, ok, True{{}}, Hn3.OKH(z, I, N, n, d, ok, k, inb, eof, vs, stop, m, e0, {HL}, hs)) : {{Nat.is_lt(0n, Hn3.lead(Con{{{VDLOK}, vt}})) == True{{}} : Bool}}
      {{==}}
    case {RXPAT}:
      %Equal.sym(List<&2, Lrg.Vd>, vds, Con{{{VDL}, vt}}, evd) : {{Nat.is_lt(1n+Lrn1.RNZ({IDXNX}, pv), Hn3.lead(_)) == True{{}} : Bool}}
      %Equal.sym(Bool, ok, True{{}}, Hn3.OKH(z, I, N, n, d, ok, k, inb, eof, vs, stop, m, e0, {HL}, hs)) : {{Nat.is_lt(1n+Lrn1.RNZ({IDXNX}, pv), Hn3.lead(Con{{{VDLOK}, vt}})) == True{{}} : Bool}}
      RNL({IDXNX}, pv)

# Exported: a run of 6 jobs a region stays within 2^32 jobs (lrun3's
# hn, with the regions' 6 jobs each)
def RNB({IDX0P}, +r: {RN0}, +e32: Nat, +h32e: {{e32 == 32n : Nat}}, +I0: Nat, +N0: Nat, +n0: U32, +d0: Nat, +ok0: Bool, +k0: U32, +inb0: U32, +eof0: Bool, +vs0: U32, +stop0: U32, +vt0: List<&2, Lrg.Vd>,
    +ev: {{vds == Con{{Lrg.Vd{{I0, N0, n0, d0, ok0, k0, inb0, eof0, vs0, stop0}}, vt0}} : List<&2, Lrg.Vd>}}, +vc: Lrg.VC<z, Q, lim, e0, m, P, Q6, e32, I0, N0, n0, d0, inb0, vt0>,
    +hX0: {{Nat.is_lt(Rd.e8(U32.to_nat(inb0)), {U5}) == True{{}} : Bool}})
    -> {{Nat.is_lt(Hn3.b6(Lrn1.RNZ({IDX0A}, r)), 1n+Arr.AR.P2(e32)) == True{{}} : Bool}}:
  Hn3.FIN(Lrn1.RNZ({IDX0A}, r), Hn3.lead(vds), Hn3.lead(vt0), U32.to_nat(inb0), e32, h32e, RNL({IDX0A}, r),
    (%Equal.sym(List<&2, Lrg.Vd>, vds, Con{{Lrg.Vd{{I0, N0, n0, d0, ok0, k0, inb0, eof0, vs0, stop0}}, vt0}}, ev) : {{Nat.is_lt(Hn3.lead(_), 2n+Hn3.lead(vt0)) == True{{}} : Bool}}; Hn3.LDC(I0, N0, n0, d0, ok0, k0, inb0, eof0, vs0, stop0, vt0)),
    VLD(Lrg.VCZ(z, Q, lim, e0, m, P, Q6, e32, I0, N0, n0, d0, inb0, vt0, vc), z, Q, lim, e0, m, P, Q6, e32, I0, N0, n0, d0, inb0, vt0, vc, {{==}}, hX0))
""")
open("lrun5.bend", "w").write("".join(o5))
print("lrun5 written")

# ---------------------------------------------------------------------
# lrun6.bend: H1 joined, the job count hn (lrun3's, lrun4's)
# ---------------------------------------------------------------------
o6 = [f"""# A run's jobs counted (PAR-PLAN.md 10, the rest's item 2: the job count
# hn; written by gen_lrg.py): each region of a run adds at most 6 jobs
# (lhn2's RJ6: at most 5 chunks, one job each, and its end), so the run's
# regions' jobs are at most b6(RNZ(r)) (RJS); with lrun5's RNB they stay
# within 2^32 (HN, lrun3's and lrun4's hn).
{IMP}import ../../../deflate/proof/reader.bend as Rd
import ./lrun1.bend as Lrn1
import ./lhn1.bend as Hn3
import ./lhn2.bend as Hn2
import ./lrun5.bend as Lrn5
"""]
RG6 = "Ljr.Rg{jl, " + JXC + "}"
TES6 = f"Hn2.TES(z, {HL}, rs0, T0, kc, rsc, qr, T0c, qt, kcc, qk, jl, {JXC}, T2, Lfin.xq(x, inb), Lfin.xk(x, z, I, N, d), es)"
RJ66 = f"Hn2.RJ6(z, {VDL}, m, e0, {HL}, hs, rsc, T0c, kcc, jl, {JXC}, T2, Lfin.xq(x, inb), Lfin.xk(x, z, I, N, d), {TES6})"
CPY = "+rsc: List<&2, Ljr.Rg>, +qr: {rsc == rs0 : List<&2, Ljr.Rg>}, +T0c: Arr.D.BT, +qt: {T0c == T0 : Arr.D.BT}, +kcc: U32, +qk: {kcc == kc : U32}"
RJSG = "{{Nat.is_lt(Hn2.jr(Lrn1.rjobs({ix}, {r}, {rs})), 1n+Nat.add(Hn3.b6(Lrn1.RNZ({ix}, {r})), Hn2.jr({rs}))) == True{{}} : Bool}}"
JN = f"Hn2.jr(Lrn1.rjobs({IDXNX}, pv, Con{{{RG6}, rsc}}))"
HJ = f"Lj.lnm(Lj.ones(Lh1.rvo(Ljr.acc(Lrn1.rjobs({IDX0A}, r, [])), [])))"
HJ0 = f"Hn2.jr(Lrn1.rjobs({IDX0A}, r, []))"
HNT = f"{{Nat.is_lt({HJ}, 1n+Arr.AR.P2(e32)) == True{{}} : Bool}}"
o6.append(f"""
# The run's jobs
# --------------

# Exported: a run's regions add at most 6 jobs each to those of rsc, a
# live copy of the run's rs0 (T0c, kcc: of T0, kc; the indices stay
# erased so that the run itself is the shrinking argument)
def RJS({idxp('-', live=('z', 'm', 'e0'))}, r: {RNT}, {CPY}) -> {RJSG.format(ix=IDXA, r='r', rs='rsc')}:
  match r:
    case {RSPAT}:
      {RJ66}
    case {RXPAT}:
      Hn2.RJX(Lrn1.RNZ({IDXNX}, pv), Hn2.jr(rsc), Hn2.jr(Con{{{RG6}, rsc}}), {JN},
        RJS({IDXNX}, pv, Con{{{RG6}, rsc}}, Equal.cong(List<&2, Ljr.Rg>, List<&2, Ljr.Rg>, l => Con{{{RG6}, l}}, rsc, rs0, qr), T2, {{==}}, Lfin.xq(x, inb), {{==}}),
        {RJ66})

def HNB(+A: Nat, +B: Nat, +U: Nat, +h1: {{Nat.is_lt(A, 1n+Nat.add(B, 0n)) == True{{}} : Bool}}, +h2: {{Nat.is_lt(B, 1n+U) == True{{}} : Bool}}) -> {{Nat.is_lt(A, 1n+U) == True{{}} : Bool}}:
  Nt.le.trans(A, B, U, (%Arr.C4.Nat.add_zero(B) : {{Nat.is_lt(A, 1n+_) == True{{}} : Bool}}; h1), h2)

# Exported: lrun3's (and lrun4's) hn, from the first view's facts (as
# lrun5's RNB)
def HN({IDX0P}, +r: {RN0}, +e32: Nat, +h32e: {{e32 == 32n : Nat}}, +I0: Nat, +N0: Nat, +n0: U32, +d0: Nat, +ok0: Bool, +k0: U32, +inb0: U32, +eof0: Bool, +vs0: U32, +stop0: U32, +vt0: List<&2, Lrg.Vd>,
    +ev: {{vds == Con{{Lrg.Vd{{I0, N0, n0, d0, ok0, k0, inb0, eof0, vs0, stop0}}, vt0}} : List<&2, Lrg.Vd>}}, +vc: Lrg.VC<z, Q, lim, e0, m, P, Q6, e32, I0, N0, n0, d0, inb0, vt0>,
    +hX0: {{Nat.is_lt(Rd.e8(U32.to_nat(inb0)), Arr.C4.Nat.up(e32, 1n)) == True{{}} : Bool}})
    -> {HNT}:
  Hn2.RWL({HJ0}, {HJ}, 1n+Arr.AR.P2(e32),
    Equal.sym(Nat, {HJ}, {HJ0}, Hn2.ONR0(Ljr.acc(Lrn1.rjobs({IDX0A}, r, [])))),
    HNB({HJ0}, Hn3.b6(Lrn1.RNZ({IDX0A}, r)), Arr.AR.P2(e32), RJS({IDX0A}, r, [], {{==}}, T0, {{==}}, kc, {{==}}),
      Lrn5.RNB({IDX0N}, r, e32, h32e, I0, N0, n0, d0, ok0, k0, inb0, eof0, vs0, stop0, vt0, ev, vc, hX0)))
""")
open("lrun6.bend", "w").write("".join(o6))
