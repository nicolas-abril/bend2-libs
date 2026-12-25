# Generates gsk.bend: the streaming reader's header step (reader.bend's
# st_hdr) at a member's start w in the input window.
#   python3 gen_gsk.py > gsk.bend
import sys

A = "H2.AZ(d, z)"
AU = "Array<U32> & U32"
U = "Arr.C4.Nat.up(32n, 1n)"
L = "List<&2, U32>"
Z = "Pk.lenn(z)"
WL = "Pk.lenn(W)"
F10 = "[31, 139, 8, flg, m0, m1, m2, m3, xfl, os]"
R3 = "BL.app(c16, rest)"
R2 = f"BL.app(cm, {R3})"
R1 = f"BL.app(nm, {R2})"
R0 = f"BL.app(ex, {R1})"
P0 = f"BL.app(W, {F10})"
P1 = f"BL.app({P0}, ex)"
P2 = f"BL.app({P1}, nm)"
P3 = f"BL.app({P2}, cm)"
P4 = f"BL.app({P3}, c16)"
ZF = f"BL.app(W, BL.app({F10}, {R0}))"
W4 = "(w + 4 : U32)"
GBODY = f"Gzh.gz_body_from(Words.byte_at({A}, (w + 3 : U32)), w, n)"
K4 = f"Nat.sub({Z}, Nat.add({WL}, 4n))"
T4 = f"List.take(&2, U32, BL.app([m0, m1, m2, m3, xfl, os], {R0}), {K4})"
RT = f"List.take(&2, U32, rest, Nat.sub({Z}, Pk.lenn({P4})))"
ZA4 = "BL.app(W, Con{31, Con{139, Con{8, Con{flg, " + T4 + "}}}})"
ZR = f"BL.app(W, BL.app({F10}, BL.app(ex, BL.app(nm, BL.app(cm, BL.app(c16, {RT}))))))"


def ln(x):
    return f"Pk.lenn({x})"


def lt(a, b, v):
    return f"{{Nat.is_lt({a}, {b}) == {v} : Bool}}"


def chain(T, terms, proofs):
    """Equal.trans over terms[0] .. terms[-1], proofs[i] : terms[i] == terms[i+1]"""
    if len(terms) == 2:
        return proofs[0]
    return f"Equal.trans({T}, {terms[0]}, {terms[1]}, {terms[-1]}, {proofs[0]}, {chain(T, terms[1:], proofs[1:])})"


def HDAT(e, r, eof):
    return f"Rr.hd_at({e}, {r}, {A}, out, w, pos, n, total, {eof}, at, ok)"


def HMAG(m, eof):
    return f"Rr.hd_magic({m}, out, w, pos, n, total, {eof}, at)"


def HFIT(r, eof):
    return f"Rr.hd_fits({r}, out, w, pos, n, total, {eof}, at)"


def HHC(r, eof):
    return f"Rr.hd_hc({r}, out, w, q, pos, n, total, {eof}, at)"


def HHE(eof):
    HH = f"Hm.HM(d, hd, h2, z, hL, W, w, hw, flg, m0, m1, m2, m3, xfl, os, ex, nm, cm, G7.LT256(flg, hfb), c16, {RT}, ZFULL({CAn}, g4), hby, hok, q, hq)"
    return f"Equal.cong(Array<U32> & Bool, Rr.Rd, r => {HHC('r', eof)}, Gzh.hcrc_at({A}, w, q), ({A}, True{{}}), {HH})"


def HOK(c, q, eof):
    return f"Rr.hd_ok({c}, {A}, out, w, {q}, pos, n, total, {eof}, at)"


def T0(eof):
    return f"Rr.st_hdr(Rr.at_byte({A}, w, n, out, pos), total, {eof}, at, ok)"


def RGO(q, eof):
    return f"Rr.Rd{{Wn.Wz{{D.Br{{{A}, {q}, n, 0, 0}}, out, pos, Wn.PHead{{}}, False{{}}}}, 0, 0, total, pos, Rr.AMem{{0}}, {eof}, Rr.RGo{{}}}}"


def RIN(eof):
    return f"Rr.Rd{{Rr.at_byte({A}, w, n, out, pos), 0, 0, total, pos, at, {eof}, Rr.RIn{{}}}}"


ROOM = f"Bool.and(U32.is_le({W4}, n), U32.is_le(w, {W4}))"


def OKB(q):
    return f"Bool.and(U32.is_le(({q} + 1024 : U32), n), U32.is_le(w, {q}))"


# the context: the window z holds W then the member's header (as gsc's HWC)
HDR = "G.header(flg, [m0, m1, m2, m3], xfl, os, ex, nm, cm)"
CXL = [
    ("d", "Nat"), ("hd", "{Nat.is_lt(d, 32n) == True{} : Bool}"), ("h2", "{Nat.is_lt(2n+d, 32n) == True{} : Bool}"), ("z", L),
    ("hL15", lt(f"Nat.add({Z}, 15n)", "Lk.Bd(d)", "True{}")), ("n", "U32"), ("hn", f"{{U32.to_nat(n) == {Z} : Nat}}"),
    ("Qt", "Nat"), ("hU", lt("Nat.add(Qt, 1536n)", U, "True{}")),
    ("w", "U32"), ("W", L), ("hw", f"{{U32.to_nat(w) == {WL} : Nat}}"),
    ("flg", "U32"), ("m0", "U32"), ("m1", "U32"), ("m2", "U32"), ("m3", "U32"), ("xfl", "U32"), ("os", "U32"),
    ("ex", L), ("nm", L), ("cm", L), ("c16", L), ("rest", L),
    ("hzf", f"{{z == List.take(&2, U32, {ZF}, {Z}) : {L}}}"), ("hQ", f"{{{ln(P4)} == Qt : Nat}}"),
    ("hfb", "{U32.is_lt(flg, 32) == True{} : Bool}"),
    ("hbx", "{Sp.is_bytes(ex) == True{} : Bool}"), ("hbn", "{Sp.is_bytes(nm) == True{} : Bool}"), ("hbc", "{Sp.is_bytes(cm) == True{} : Bool}"),
    ("hx", "{G.extra_ok(flg, ex) == True{} : Bool}"), ("hnm", "{G.zstr_ok(flg, 3n, nm) == True{} : Bool}"), ("hcm", "{G.zstr_ok(flg, 4n, cm) == True{} : Bool}"),
    ("hby", f"{{Sp.is_bytes({HDR}) == True{{}} : Bool}}"), ("h16", "{H2.C2(c16, G.flag(flg, 1n)) == True{} : Bool}"),
]
CX = ", ".join(f"+{a}: {t}" for a, t in CXL)
CA = ", ".join(a for a, t in CXL)
# without hU (the helpers that do not need it)
CXLn = [(a, t) for a, t in CXL if a != "hU"]
CXn = ", ".join(f"+{a}: {t}" for a, t in CXLn)
CAn = ", ".join(a for a, t in CXLn)
# the cut case: hK, a bound on the window, in place of hU (the header's end
# Qt may be past 2^32)
CXLc = [(("hK", lt(f"Nat.add({Z}, 131072n)", U, "True{}")) if a == "hU" else (a, t)) for a, t in CXL]
CXc = ", ".join(f"+{a}: {t}" for a, t in CXLc)
CAc = ", ".join(a for a, t in CXLc)
RX = "-out: Array<U32>, +pos: U32, +total: U32, -at: Rr.At, -ok: Rr.Rs"
RA = "out, pos, total, at, ok"
GBA = ("w, d, hd, h2, z, hL, n, hn, W, hw, flg, m0, m1, m2, m3, xfl, os, ex, nm, cm, c16, {RT}, ZFULL({CAn}, g4), "
       "G7.LT256(flg, hfb), hbx, hbn, hbc, hx, hnm, hcm, H2C").replace("{RT}", RT).replace("{CAn}", CAn)
# the CRC16's shape as gch5's GBc reads FLG
GBA = GBA.replace("H2C", "Equal.trans(Bool, H2.C2(c16, U32.is_ne(U32.and(flg, 2), 0)), H2.C2(c16, G.flag(flg, 1n)), True{}, Equal.cong(Bool, Bool, b => H2.C2(c16, b), U32.is_ne(U32.and(flg, 2), 0), G.flag(flg, 1n), H1.FL1(flg)), h16)")
HOKT = f"+hok: {{G.hcrc_ok(flg, {HDR}, c16) == True{{}} : Bool}}"

out = []
w = out.append
w(f"""# The streaming reader's header step (law source_complete; gralha-deflate's
# PROOF-PLAN.md, "Streaming"): reader.bend's st_hdr with the reader at w
# of the input window z, where a member starts (z holds W, then the
# member's bytes, as gsc's HWC; Qt the header's end). HSG: when the header
# fits with 1024 bytes after it (or the window reaches the input's end, the
# header then in it), the reader goes on into the member's deflate data at
# Qt; HSI: else, with fewer than 4 bytes, it asks for more input, the
# reader unmoved; or (the header cut by the window's end: gsc's HWC; or
# whole, but too close to the end) the header scanner starts at w. HSB:
# where HSG goes on, a header whose CRC16 c0 c1 is not its own (law
# source_rejected) gives RBadData, the reader unmoved. The scanner's cases
# need only the CRC16's shape (gch2's C2), HSG / HSB its value.
# Generated by gen_gsk.py.
import Base
import ../../deflate/SPEC.bend as Sp
import ../../deflate/deflate.bend as D
import ../../deflate/window.bend as Wn
import ../SPEC.bend as G
import ../head.bend as Gzh
import ../reader.bend as Rr
import ./gch1.bend as H1
import ./gch2.bend as H2
import ./gch5.bend as H5
import ./gzw7.bend as G7
import ./ghm.bend as Hm
import ./gsh.bend as Gh
import ./gsc.bend as Gc
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/divmod.bend as DM
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL

# Small facts
# -----------

def ULE(+a: U32, +b: U32, +A: Nat, +B: Nat, +ha: {{U32.to_nat(a) == A : Nat}}, +hb: {{U32.to_nat(b) == B : Nat}}, +v: Bool, +h: {{Nat.is_lt(B, A) == v : Bool}}) -> {{U32.is_le(a, b) == Bool.not(v) : Bool}}:
  +e = Equal.trans(Bool, Nat.is_lt(U32.to_nat(b), U32.to_nat(a)), Nat.is_lt(B, U32.to_nat(a)), v, Equal.cong(Nat, Bool, x => Nat.is_lt(x, U32.to_nat(a)), U32.to_nat(b), B, hb),
    Equal.trans(Bool, Nat.is_lt(B, U32.to_nat(a)), Nat.is_lt(B, A), v, Equal.cong(Nat, Bool, x => Nat.is_lt(B, x), U32.to_nat(a), A, ha), h))
  Equal.trans(Bool, U32.is_le(a, b), Bool.not(Nat.is_lt(U32.to_nat(b), U32.to_nat(a))), Bool.not(v), Arr.BP.U.le(a, b), Equal.cong(Bool, Bool, x => Bool.not(x), Nat.is_lt(U32.to_nat(b), U32.to_nat(a)), v, e))

def NEQ.go(c: Bool, +a: U32, +b: U32, +A: Nat, +B: Nat, +ha: {{U32.to_nat(a) == A : Nat}}, +hb: {{U32.to_nat(b) == B : Nat}}, +h: {{Nat.is_lt(A, B) == True{{}} : Bool}}, +e: {{U32.is_eq(a, b) == c : Bool}}) -> {{U32.is_eq(a, b) == False{{}} : Bool}}:
  match c:
    case False{{}}:
      e
    case True{{}}:
      +eab = Nt.ueq(a, b, e)
      +eAB = Equal.trans(Nat, A, U32.to_nat(a), B, Equal.sym(Nat, U32.to_nat(a), A, ha), Equal.trans(Nat, U32.to_nat(a), U32.to_nat(b), B, Equal.cong(U32, Nat, x => U32.to_nat(x), a, b, eab), hb))
      Arr.C1.Bool.clash.tf({{U32.is_eq(a, b) == False{{}} : Bool}}, Equal.trans(Bool, True{{}}, Nat.is_lt(A, B), False{{}}, Equal.sym(Bool, Nat.is_lt(A, B), True{{}}, h),
        Equal.trans(Bool, Nat.is_lt(A, B), Nat.is_lt(A, A), False{{}}, Equal.cong(Nat, Bool, x => Nat.is_lt(A, x), B, A, Equal.sym(Nat, A, B, eAB)), Pk.lt.irrefl(A))))

# a U32 below another is not equal to it
def NEQ(+a: U32, +b: U32, +A: Nat, +B: Nat, +ha: {{U32.to_nat(a) == A : Nat}}, +hb: {{U32.to_nat(b) == B : Nat}}, +h: {{Nat.is_lt(A, B) == True{{}} : Bool}}) -> {{U32.is_eq(a, b) == False{{}} : Bool}}:
  NEQ.go(U32.is_eq(a, b), a, b, A, B, ha, hb, h, {{==}})

def ADDR(x: Nat, y: Nat, +k: Nat, +h: {{Nat.is_lt(x, y) == True{{}} : Bool}}) -> {{Nat.is_lt(Nat.add(x, k), Nat.add(y, k)) == True{{}} : Bool}}:
  match x y:
    case 0n 0n:
      Arr.C1.Bool.clash.tf({{Nat.is_lt(Nat.add(0n, k), Nat.add(0n, k)) == True{{}} : Bool}}, Equal.sym(Bool, False{{}}, True{{}}, h))
    case 0n 1n+(+q):
      Nt.le.addl(q, k)
    case 1n+(+p) 0n:
      Arr.C1.Bool.clash.tf({{Nat.is_lt(Nat.add(1n+p, k), Nat.add(0n, k)) == True{{}} : Bool}}, Equal.sym(Bool, False{{}}, True{{}}, h))
    case 1n+(+p) 1n+(+q):
      ADDR(p, q, k, h)

def LTK(x: Nat, +k: Nat) -> {{Nat.is_lt(x, Nat.add(x, 1n+k)) == True{{}} : Bool}}:
  match x:
    case 0n:
      {{==}}
    case 1n+(+p):
      LTK(p, k)

def NOTT(b: Bool, +h: {{Bool.not(b) == True{{}} : Bool}}) -> {{b == False{{}} : Bool}}:
  match b:
    case False{{}}:
      {{==}}
    case True{{}}:
      Arr.C1.Bool.clash.tf({{True{{}} == False{{}} : Bool}}, Equal.sym(Bool, False{{}}, True{{}}, h))

def NOTF(b: Bool, +h: {{Bool.not(b) == False{{}} : Bool}}) -> {{b == True{{}} : Bool}}:
  match b:
    case True{{}}:
      {{==}}
    case False{{}}:
      Arr.C1.Bool.clash.tf({{False{{}} == True{{}} : Bool}}, h)

# Qt + K below 2^32 for K <= 1536
def QU(+Qt: Nat, +K: Nat, +hK: {{Nat.is_lt(K, 1537n) == True{{}} : Bool}}, +hU: {lt("Nat.add(Qt, 1536n)", U, "True{}")}) -> {lt("Nat.add(Qt, K)", U, "True{}")}:
  Nt.le.lt(Nat.add(Qt, K), Nat.add(Qt, 1536n), {U}, Nt.add.le.r(Qt, K, 1536n, hK), hU)

# the window from w: the magic, CM and FLG, then the rest
def ZW4({CXn}, +h4: {lt(Z, f"Nat.add({WL}, 4n)", "False{}")}) -> {{z == {ZA4} : {L}}}:
  +k = {K4}
  +eZ = Equal.trans(Nat, Nat.add({WL}, Nat.add(4n, k)), Nat.add(Nat.add({WL}, 4n), k), {Z}, Equal.sym(Nat, Nat.add(Nat.add({WL}, 4n), k), Nat.add({WL}, Nat.add(4n, k)), Arr.C4.Nat.add_assoc({WL}, 4n, k)), DM.add_sub(Nat.add({WL}, 4n), {Z}, h4))
  Equal.trans({L}, z, List.take(&2, U32, {ZF}, {Z}), {ZA4}, hzf,
    Equal.trans({L}, List.take(&2, U32, {ZF}, {Z}), List.take(&2, U32, {ZF}, Nat.add({WL}, Nat.add(4n, k))), {ZA4},
      Equal.cong(Nat, {L}, x => List.take(&2, U32, {ZF}, x), {Z}, Nat.add({WL}, Nat.add(4n, k)), Equal.sym(Nat, Nat.add({WL}, Nat.add(4n, k)), {Z}, eZ)),
      Gh.TKA(W, BL.app({F10}, {R0}), Nat.add(4n, k))))

# the whole header in the window: z is W, the header, then some of the rest
def ZFULL({CXn}, +g4: {lt(Z, ln(P4), "False{}")}) -> {{z == {ZR} : {L}}}:
  +hz0 = Equal.trans({L}, z, List.take(&2, U32, {ZF}, {Z}), List.take(&2, U32, BL.app({P0}, {R0}), {Z}), hzf, Equal.cong({L}, {L}, l => List.take(&2, U32, l, {Z}), {ZF}, BL.app({P0}, {R0}), Equal.sym({L}, BL.app({P0}, {R0}), {ZF}, Lk.app.assoc(W, {F10}, {R0}))))
  +hz3 = Gh.RE(z, {P2}, cm, {R3}, Gh.RE(z, {P1}, nm, {R2}, Gh.RE(z, {P0}, ex, {R1}, hz0)))
  +e4 = Gh.WFULL(z, {P3}, c16, rest, hz3, g4)
  +Y4 = BL.app(c16, {RT})
  +Y3 = BL.app(cm, Y4)
  +Y2 = BL.app(nm, Y3)
  +Y1 = BL.app(ex, Y2)
  {chain(L, ["z", f"BL.app({P3}, Y4)", f"BL.app({P2}, Y3)", f"BL.app({P1}, Y2)", f"BL.app({P0}, Y1)", ZR],
         ["e4", f"Lk.app.assoc({P2}, cm, Y4)", f"Lk.app.assoc({P1}, nm, Y3)", f"Lk.app.assoc({P0}, ex, Y2)", f"Lk.app.assoc(W, {F10}, Y1)"])}

# the lengths: W, then 10 bytes, within the header
def LW({CXn}) -> {lt("Qt", WL, "False{}")}:
  +q4 = Equal.trans(Bool, Nat.is_lt(Qt, {ln(P4)}), Nat.is_lt(Qt, Qt), False{{}}, Equal.cong(Nat, Bool, x => Nat.is_lt(Qt, x), {ln(P4)}, Qt, hQ), Pk.lt.irrefl(Qt))
  Gc.PLE(W, {F10}, Qt, Gc.PLE({P0}, ex, Qt, Gc.PLE({P1}, nm, Qt, Gc.PLE({P2}, cm, Qt, Gc.PLE({P3}, c16, Qt, q4)))))

def LW10({CXn}) -> {lt(f"Nat.add({WL}, 10n)", "Qt", "False{}")}:
  +q4 = Equal.trans(Bool, Nat.is_lt(Qt, {ln(P4)}), Nat.is_lt(Qt, Qt), False{{}}, Equal.cong(Nat, Bool, x => Nat.is_lt(Qt, x), {ln(P4)}, Qt, hQ), Pk.lt.irrefl(Qt))
  +q0 = Gc.PLE({P0}, ex, Qt, Gc.PLE({P1}, nm, Qt, Gc.PLE({P2}, cm, Qt, Gc.PLE({P3}, c16, Qt, q4))))
  Gc.RL({ln(P0)}, Nat.add({WL}, 10n), Qt, False{{}}, Lk.lenn.app(W, {F10}), Nt.nlt.le(Qt, {ln(P0)}, q0))
""")

out[-1] = out[-1].replace(f"""def LW10({CXn}) -> {lt(f"Nat.add({WL}, 10n)", "Qt", "False{}")}:""",
                          f"""def LW10({CXn}) -> {lt("Qt", f"Nat.add({WL}, 10n)", "False{}")}:""")
out[-1] = out[-1].replace(f"""  Gc.RL({ln(P0)}, Nat.add({WL}, 10n), Qt, False{{}}, Lk.lenn.app(W, {F10}), Nt.nlt.le(Qt, {ln(P0)}, q0))""",
                          f"""  Gc.RR(Qt, {ln(P0)}, Nat.add({WL}, 10n), False{{}}, Lk.lenn.app(W, {F10}), q0)""")

# shared lets: bounds on w
WLETS = f"""          +qW10 = LW10({CAn})
          +hw4 = Gh.UA(w, 4, {WL}, 4n, hw, {{==}}, Arr.BP.lt.trans(Nat.add({WL}, 4n), Nat.add(Qt, 1536n), {U}, Gh.LTA({WL}, Qt, 4n, 1536n, LW({CAn}), {{==}}), hU))
          +hwle = ULE(w, {W4}, {WL}, Nat.add({WL}, 4n), hw, hw4, False{{}}, Nt.nlt.le(Nat.add({WL}, 4n), {WL}, Nt.le.nlt({WL}, Nat.add({WL}, 4n), Nt.le.addr({WL}, 4n))))
"""
# hwle: is_lt(|W|+4, |W|) == False: from |W| <= |W| + 4 ... careful: ULE wants h: is_lt(B, A) == v with B = |W|+4, A = |W|
WLETS = WLETS.replace(
    "Nt.nlt.le(Nat.add({WL}, 4n), {WL}, Nt.le.nlt({WL}, Nat.add({WL}, 4n), Nt.le.addr({WL}, 4n)))".replace("{WL}", WL),
    f"Nt.le.nlt({WL}, Nat.add({WL}, 4n), Nt.le.addr({WL}, 4n))")

# |W| + 4 <= |W| + 10 <= Qt <= Z: the room, and w below n
ROOMT = f"""          +l4 = Nt.le.trans(Nat.add({WL}, 4n), Nat.add({WL}, 10n), {Z}, Nt.add.le.r({WL}, 4n, 10n, {{==}}), Nt.le.trans(Nat.add({WL}, 10n), Qt, {Z}, Nt.nlt.le(Nat.add({WL}, 10n), Qt, qW10), Nt.nlt.le(Qt, {Z}, gQ)))
          +hr1 = ULE({W4}, n, Nat.add({WL}, 4n), {Z}, hw4, hn, False{{}}, Nt.le.nlt(Nat.add({WL}, 4n), {Z}, l4))
"""

HQRES = f"Sigma<&2, &2, U32, q => Sigma<&2, &2, {{{T0('eof')} == {RGO('q', 'eof')} : Rr.Rd}}, _ => {{U32.to_nat(q) == Qt : Nat}}>>"


w(f"""
# The header fits
# ---------------
# (no dispatcher on eof: a match on eof against this Sigma type overflows
# the checker's stack, even with undefined cases; callers pick HSG.t/HSG.f)

# Exported: the window at the input's end, the header in it: the reader
# goes on into the deflate data at Qt (HSG.t); or the header in the window
# with 1024 bytes to spare (HSG.f)
""")

HQT = HQRES.replace("eof", "True{}")
HQF = HQRES.replace("eof", "False{}")


w(f"""
def HSG.t({CX}, {RX}, {HOKT}, +gQ: {lt(Z, "Qt", "False{}")}) -> {HQT}:
  +hL = Gh.L15({Z}, Lk.Bd(d), hL15)
  +g4 = Gc.RR({Z}, Qt, {ln(P4)}, False{{}}, Equal.sym(Nat, {ln(P4)}, Qt, hQ), gQ)
  HSG.t2({CA}, {RA}, hok, gQ, H5.GBc({GBA}))

def HSG.t2({CX}, {RX}, {HOKT}, +gQ: {lt(Z, "Qt", "False{}")}, s: H2.RS({A}, {GBODY}, {ln(P4)})) -> {HQT}:
  match s:
    case (+q, r):
      match r:
        case (+eq, +hq):
          +hL = Gh.L15({Z}, Lk.Bd(d), hL15)
          +g4 = Gc.RR({Z}, Qt, {ln(P4)}, False{{}}, Equal.sym(Nat, {ln(P4)}, Qt, hQ), gQ)
{WLETS}{ROOMT}          +h4 = Nt.le.nlt(Nat.add({WL}, 4n), {Z}, l4)
          +hmag = G7.MAG(d, hd, h2, z, hL, W, w, hw, 8, flg, {T4}, ZW4({CAn}, h4), {{==}}, hfb)
          +hne = NEQ(w, n, {WL}, {Z}, hw, hn, Nt.lt.le(Nat.add({WL}, 4n), {WL}, {Z}, LTK({WL}, 3n), l4))
          +ehq = Equal.trans(Nat, U32.to_nat(q), {ln(P4)}, Qt, hq, hQ)
          (q, ({chain('Rr.Rd', [T0('True{}'), HDAT('U32.is_eq(w, n)', 'True{}', 'True{}'), HDAT('False{}', 'True{}', 'True{}'), HMAG(f'({A}, True{{}})', 'True{}'), HFIT(f'({A}, q)', 'True{}'), HHC(f'Gzh.hcrc_at({A}, w, q)', 'True{}'), RGO('q', 'True{}')],
                       ['{==}', f"Equal.cong(Bool, Rr.Rd, b => {HDAT('b', 'True{}', 'True{}')}, U32.is_eq(w, n), False{{}}, hne)",
                        f"Equal.cong(Array<U32> & Bool, Rr.Rd, m => {HMAG('m', 'True{}')}, Gzh.magic_at({A}, w), ({A}, True{{}}), hmag)",
                        f"Equal.cong({AU}, Rr.Rd, r => {HFIT('r', 'True{}')}, Gzh.gz_body_at({A}, w, n), ({A}, q), eq)",
                        '{==}', HHE('True{}')])}, ehq))
""")

w(f"""
def HSG.f({CX}, {RX}, {HOKT}, +hf: {lt(Z, "Nat.add(Qt, 1024n)", "False{}")}) -> {HQF}:
  +hL = Gh.L15({Z}, Lk.Bd(d), hL15)
  +gQ = Nt.le.nlt(Qt, {Z}, Nt.le.trans(Qt, Nat.add(Qt, 1024n), {Z}, Nt.le.addr(Qt, 1024n), Nt.nlt.le(Nat.add(Qt, 1024n), {Z}, hf)))
  +g4 = Gc.RR({Z}, Qt, {ln(P4)}, False{{}}, Equal.sym(Nat, {ln(P4)}, Qt, hQ), gQ)
  HSG.f2({CA}, {RA}, hok, hf, H5.GBc({GBA}))

def HSG.f2({CX}, {RX}, {HOKT}, +hf: {lt(Z, "Nat.add(Qt, 1024n)", "False{}")}, s: H2.RS({A}, {GBODY}, {ln(P4)})) -> {HQF}:
  match s:
    case (+q, r):
      match r:
        case (+eq, +hq):
          +hL = Gh.L15({Z}, Lk.Bd(d), hL15)
          +gQ = Nt.le.nlt(Qt, {Z}, Nt.le.trans(Qt, Nat.add(Qt, 1024n), {Z}, Nt.le.addr(Qt, 1024n), Nt.nlt.le(Nat.add(Qt, 1024n), {Z}, hf)))
          +g4 = Gc.RR({Z}, Qt, {ln(P4)}, False{{}}, Equal.sym(Nat, {ln(P4)}, Qt, hQ), gQ)
{WLETS}{ROOMT}          +h4 = Nt.le.nlt(Nat.add({WL}, 4n), {Z}, l4)
          +hmag = G7.MAG(d, hd, h2, z, hL, W, w, hw, 8, flg, {T4}, ZW4({CAn}, h4), {{==}}, hfb)
          +ehq = Equal.trans(Nat, U32.to_nat(q), {ln(P4)}, Qt, hq, hQ)
          +hq10 = Gh.UA(q, 1024, Qt, 1024n, ehq, {{==}}, QU(Qt, 1024n, {{==}}, hU))
          +ok1 = ULE((q + 1024 : U32), n, Nat.add(Qt, 1024n), {Z}, hq10, hn, False{{}}, hf)
          +ok2 = ULE(w, q, {WL}, Qt, hw, ehq, False{{}}, Nt.le.nlt({WL}, Qt, Nt.le.trans({WL}, Nat.add({WL}, 10n), Qt, Nt.le.addr({WL}, 10n), Nt.nlt.le(Nat.add({WL}, 10n), Qt, qW10))))
          (q, ({chain('Rr.Rd', [T0('False{}'), HDAT('False{}', ROOM, 'False{}'), HDAT('False{}', f"Bool.and(True{{}}, U32.is_le(w, {W4}))", 'False{}'), HDAT('False{}', 'True{}', 'False{}'), HMAG(f'({A}, True{{}})', 'False{}'), HFIT(f'({A}, q)', 'False{}'), HOK(OKB('q'), 'q', 'False{}'), HOK(f"Bool.and(True{{}}, U32.is_le(w, q))", 'q', 'False{}'), HOK('True{}', 'q', 'False{}'), HHC(f'Gzh.hcrc_at({A}, w, q)', 'False{}'), RGO('q', 'False{}')],
                       ['{==}',
                        f"Equal.cong(Bool, Rr.Rd, b => {HDAT('False{}', f'Bool.and(b, U32.is_le(w, {W4}))', 'False{}')}, U32.is_le({W4}, n), True{{}}, hr1)",
                        f"Equal.cong(Bool, Rr.Rd, b => {HDAT('False{}', 'b', 'False{}')}, U32.is_le(w, {W4}), True{{}}, hwle)",
                        f"Equal.cong(Array<U32> & Bool, Rr.Rd, m => {HMAG('m', 'False{}')}, Gzh.magic_at({A}, w), ({A}, True{{}}), hmag)",
                        f"Equal.cong({AU}, Rr.Rd, r => {HFIT('r', 'False{}')}, Gzh.gz_body_at({A}, w, n), ({A}, q), eq)",
                        '{==}',
                        f"Equal.cong(Bool, Rr.Rd, b => {HOK('Bool.and(b, U32.is_le(w, q))', 'q', 'False{}')}, U32.is_le((q + 1024 : U32), n), True{{}}, ok1)",
                        f"Equal.cong(Bool, Rr.Rd, b => {HOK('b', 'q', 'False{}')}, U32.is_le(w, q), True{{}}, ok2)", '{==}', HHE('False{}')])}, ehq))
""")

# the header scanner from w (reader.bend: hd_ok on False)
RINF = f"Rr.hd_scan(Words.byte_at({A}, (w + 3 : U32)), out, w, pos, n, total, False{{}})"
QN = "U32.to_nat(q)"
Q10 = "(q + 1024 : U32)"


def reind(t, k=4):
    return "".join((" " * k + l if l.strip() else l) for l in t.splitlines(True))


# q at or past the window's end n (Z <= q) and below Qt + 512: q + 1024
# does not wrap and is past n (lZ: Z < q + 1024 given)
FITIN = f"""          +b1 = Nt.lt.add2({QN}, Nat.add(Qt, 512n), 1024n, 1024n, hlt, Nt.le.refl(1024n))
          +b2 = Nt.lt.sub2(Nat.add({QN}, 1024n), Nat.add(Qt, 1536n), Nat.add(Nat.add(Qt, 512n), 1024n), Equal.sym(Nat, Nat.add(Nat.add(Qt, 512n), 1024n), Nat.add(Qt, 1536n), Arr.C4.Nat.add_assoc(Qt, 512n, 1024n)), b1)
          +hq10 = Gh.UA(q, 1024, {QN}, 1024n, {{==}}, {{==}}, Arr.BP.lt.trans(Nat.add({QN}, 1024n), Nat.add(Qt, 1536n), {U}, b2, hU))
          +ok1 = ULE({Q10}, n, Nat.add({QN}, 1024n), {Z}, hq10, hn, True{{}}, lZ)
"""

WLETSC = f"""          +hw4 = Gh.UA(w, 4, {WL}, 4n, hw, {{==}}, Gc.ZK0(Nat.add({WL}, 4n), {Z}, Nt.nlt.le(Nat.add({WL}, 4n), {Z}, h4), hK))
          +hwle = ULE(w, {W4}, {WL}, Nat.add({WL}, 4n), hw, hw4, False{{}}, Nt.le.nlt({WL}, Nat.add({WL}, 4n), Nt.le.addr({WL}, 4n)))
"""
FITINC = f"""          +hq10 = Gh.UA(q, 1024, {QN}, 1024n, {{==}}, {{==}}, Gc.QK({QN}, {Z}, hlt, hK))
          +ok1 = ULE({Q10}, n, Nat.add({QN}, 1024n), {Z}, hq10, hn, True{{}}, lZ)
"""

# the chain from st_hdr to RIn, the header's end q found (eq) and past the
# window's end by its 1024 bytes (ok1)
INCHAIN = chain('Rr.Rd', [T0('False{}'), HDAT('False{}', ROOM, 'False{}'), HDAT('False{}', f"Bool.and(True{{}}, U32.is_le(w, {W4}))", 'False{}'), HDAT('False{}', 'True{}', 'False{}'), HMAG(f'({A}, True{{}})', 'False{}'), HFIT(f'({A}, q)', 'False{}'), HOK(OKB('q'), 'q', 'False{}'), HOK(f"Bool.and(False{{}}, U32.is_le(w, q))", 'q', 'False{}'), RINF],
                ['{==}',
                 f"Equal.cong(Bool, Rr.Rd, b => {HDAT('False{}', f'Bool.and(b, U32.is_le(w, {W4}))', 'False{}')}, U32.is_le({W4}, n), True{{}}, hr1)",
                 f"Equal.cong(Bool, Rr.Rd, b => {HDAT('False{}', 'b', 'False{}')}, U32.is_le(w, {W4}), True{{}}, hwle)",
                 f"Equal.cong(Array<U32> & Bool, Rr.Rd, m => {HMAG('m', 'False{}')}, Gzh.magic_at({A}, w), ({A}, True{{}}), hmag)",
                 f"Equal.cong({AU}, Rr.Rd, r => {HFIT('r', 'False{}')}, Gzh.gz_body_at({A}, w, n), ({A}, q), eq)",
                 '{==}',
                 f"Equal.cong(Bool, Rr.Rd, b => {HOK('Bool.and(b, U32.is_le(w, q))', 'q', 'False{}')}, U32.is_le({Q10}, n), False{{}}, ok1)",
                 '{==}'])
RINT = f"{{{T0('False{}')} == {RINF} : Rr.Rd}}"
H4T = lt(Z, f"Nat.add({WL}, 4n)", "False{}")
HCT = lt(Z, "Qt", "True{}")
GQT = lt(Z, "Qt", "False{}")
HFT = lt(Z, "Nat.add(Qt, 1024n)", "True{}")

w(f"""
# The reader asks for input
# -------------------------
# Exported: before the input's end, st_hdr at w stays at w and asks for
# more input (RIn) when fewer than 4 bytes are in the window from w (HSI.r,
# any array); it starts the header scanner at w (Rr.hd_scan) when the
# window ends inside the header (HSI.c, from gsc's HWC) or when the header
# is whole but fewer than 1024 bytes follow it (HSI.w). HSI.c takes hK,
# |z| + 2^17 < 2^32, in place of hU: the header's end Qt may be past 2^32

def HSI.r(-a: Array<U32>, +w: U32, +n: U32, +Wl: Nat, +Z: Nat, +hw: {{U32.to_nat(w) == Wl : Nat}}, +hn: {{U32.to_nat(n) == Z : Nat}}, +h: {lt("Z", "Nat.add(Wl, 4n)", "True{}")}, +hU: {lt("Nat.add(Wl, 4n)", U, "True{}")}, {RX}) -> {{Rr.st_hdr(Rr.at_byte(a, w, n, out, pos), total, False{{}}, at, ok) == Rr.Rd{{Rr.at_byte(a, w, n, out, pos), 0, 0, total, pos, at, False{{}}, Rr.RIn{{}}}} : Rr.Rd}}:
  +hw4 = Gh.UA(w, 4, Wl, 4n, hw, {{==}}, hU)
  +hr0 = ULE({W4}, n, Nat.add(Wl, 4n), Z, hw4, hn, True{{}}, h)
  Equal.trans(Rr.Rd, Rr.st_hdr(Rr.at_byte(a, w, n, out, pos), total, False{{}}, at, ok), Rr.hd_at(False{{}}, Bool.and(U32.is_le({W4}, n), U32.is_le(w, {W4})), a, out, w, pos, n, total, False{{}}, at, ok), Rr.Rd{{Rr.at_byte(a, w, n, out, pos), 0, 0, total, pos, at, False{{}}, Rr.RIn{{}}}}, {{==}},
    Equal.cong(Bool, Rr.Rd, b => Rr.hd_at(False{{}}, Bool.and(b, U32.is_le(w, {W4})), a, out, w, pos, n, total, False{{}}, at, ok), U32.is_le({W4}, n), False{{}}, hr0))

def HSI.c({CXc}, {RX}, +h4: {H4T}, +hcut: {HCT}) -> {RINT}:
  HSI.c2({CAc}, {RA}, h4, hcut, Gc.HWC(d, hd, h2, z, hL15, n, hn, Qt, hK, w, W, hw, flg, m0, m1, m2, m3, xfl, os, ex, nm, cm, c16, rest, hzf, h4, hQ, hcut, G7.LT256(flg, hfb), hbx, hbn, hbc, hx, hnm, hcm, h16))

def HSI.c2({CXc}, {RX}, +h4: {H4T}, +hcut: {HCT}, s: Gh.HQ({A}, {GBODY}, {Z}, Nat.add({Z}, 65600n))) -> {RINT}:
  match s:
    case (+q, r):
      match r:
        case (+eq, r2):
          match r2:
            case (+hge, +hlt):
              +hL = Gh.L15({Z}, Lk.Bd(d), hL15)
{reind(WLETSC)}              +hr1 = ULE({W4}, n, Nat.add({WL}, 4n), {Z}, hw4, hn, False{{}}, h4)
              +hmag = G7.MAG(d, hd, h2, z, hL, W, w, hw, 8, flg, {T4}, ZW4({CAn}, h4), {{==}}, hfb)
              +lZ = Nt.le.lt({Z}, {QN}, Nat.add({QN}, 1024n), Nt.nlt.le({Z}, {QN}, hge), LTK({QN}, 1023n))
{reind(FITINC)}              {INCHAIN}

def HSI.w({CX}, {RX}, +gQ: {GQT}, +hf: {HFT}) -> {RINT}:
  +hL = Gh.L15({Z}, Lk.Bd(d), hL15)
  +g4 = Gc.RR({Z}, Qt, {ln(P4)}, False{{}}, Equal.sym(Nat, {ln(P4)}, Qt, hQ), gQ)
  HSI.w2({CA}, {RA}, gQ, hf, H5.GBc({GBA}))

def HSI.w2({CX}, {RX}, +gQ: {GQT}, +hf: {HFT}, s: H2.RS({A}, {GBODY}, {ln(P4)})) -> {RINT}:
  match s:
    case (+q, r):
      match r:
        case (+eq, +hq):
          +hL = Gh.L15({Z}, Lk.Bd(d), hL15)
{WLETS}{ROOMT}          +h4 = Nt.le.nlt(Nat.add({WL}, 4n), {Z}, l4)
          +hmag = G7.MAG(d, hd, h2, z, hL, W, w, hw, 8, flg, {T4}, ZW4({CAn}, h4), {{==}}, hfb)
          +ehq = Equal.trans(Nat, U32.to_nat(q), {ln(P4)}, Qt, hq, hQ)
          +hq10 = Gh.UA(q, 1024, Qt, 1024n, ehq, {{==}}, QU(Qt, 1024n, {{==}}, hU))
          +ok1 = ULE({Q10}, n, Nat.add(Qt, 1024n), {Z}, hq10, hn, True{{}}, hf)
          {INCHAIN}
""")


# The bad CRC16 (law source_rejected: G.Damaged's BadHcrc): a header of
# Member's shape, FHCRC set, its CRC16 c0 c1 not the header's. HSB.t / HSB.f
# as HSG.t / HSG.f to the header's check, which fails there (ghm's HMB):
# RBadData, the reader unmoved. c16 is [c0, c1] throughout
def RBD(eof):
    return f"Rr.Rd{{Rr.at_byte({A}, w, n, out, pos), 0, 0, total, pos, at, {eof}, Rr.RBadData{{}}}}"


def HHB(eof):
    HH = f"Hm.HMB(d, hd, h2, z, hL, W, w, hw, flg, m0, m1, m2, m3, xfl, os, ex, nm, cm, c0, c1, {RT}, ZFULL({CAn}, g4), q, hq, G7.LT256(flg, hfb), hs, hby, hb0, hb1, hbad)"
    return f"Equal.cong(Array<U32> & Bool, Rr.Rd, r => {HHC('r', eof)}, Gzh.hcrc_at({A}, w, q), ({A}, False{{}}), {HH})"


BADT = ("+hs: {G.flag(flg, 1n) == True{} : Bool}, +hb0: {U32.is_lt(c0, 256) == True{} : Bool}, +hb1: {U32.is_lt(c1, 256) == True{} : Bool}, "
        f"+hbad: {{G.hcrc_ok(flg, {HDR}, c16) == False{{}} : Bool}}")
BADA = "hs, hb0, hb1, hbad"
BT = f"{{{T0('True{}')} == {RBD('True{}')} : Rr.Rd}}"
BF = f"{{{T0('False{}')} == {RBD('False{}')} : Rr.Rd}}"
bad_txt = f"""
def HSB.t({CX}, {RX}, {BADT}, +gQ: {lt(Z, "Qt", "False{}")}) -> {BT}:
  +hL = Gh.L15({Z}, Lk.Bd(d), hL15)
  +g4 = Gc.RR({Z}, Qt, {ln(P4)}, False{{}}, Equal.sym(Nat, {ln(P4)}, Qt, hQ), gQ)
  HSB.t2({CA}, {RA}, {BADA}, gQ, H5.GBc({GBA}))

def HSB.t2({CX}, {RX}, {BADT}, +gQ: {lt(Z, "Qt", "False{}")}, s: H2.RS({A}, {GBODY}, {ln(P4)})) -> {BT}:
  match s:
    case (+q, r):
      match r:
        case (+eq, +hq):
          +hL = Gh.L15({Z}, Lk.Bd(d), hL15)
          +g4 = Gc.RR({Z}, Qt, {ln(P4)}, False{{}}, Equal.sym(Nat, {ln(P4)}, Qt, hQ), gQ)
{WLETS}{ROOMT}          +h4 = Nt.le.nlt(Nat.add({WL}, 4n), {Z}, l4)
          +hmag = G7.MAG(d, hd, h2, z, hL, W, w, hw, 8, flg, {T4}, ZW4({CAn}, h4), {{==}}, hfb)
          +hne = NEQ(w, n, {WL}, {Z}, hw, hn, Nt.lt.le(Nat.add({WL}, 4n), {WL}, {Z}, LTK({WL}, 3n), l4))
          {chain('Rr.Rd', [T0('True{}'), HDAT('U32.is_eq(w, n)', 'True{}', 'True{}'), HDAT('False{}', 'True{}', 'True{}'), HMAG(f'({A}, True{{}})', 'True{}'), HFIT(f'({A}, q)', 'True{}'), HHC(f'Gzh.hcrc_at({A}, w, q)', 'True{}'), RBD('True{}')],
                       ['{==}', f"Equal.cong(Bool, Rr.Rd, b => {HDAT('b', 'True{}', 'True{}')}, U32.is_eq(w, n), False{{}}, hne)",
                        f"Equal.cong(Array<U32> & Bool, Rr.Rd, m => {HMAG('m', 'True{}')}, Gzh.magic_at({A}, w), ({A}, True{{}}), hmag)",
                        f"Equal.cong({AU}, Rr.Rd, r => {HFIT('r', 'True{}')}, Gzh.gz_body_at({A}, w, n), ({A}, q), eq)",
                        '{==}', HHB('True{}')])}

def HSB.f({CX}, {RX}, {BADT}, +hf: {lt(Z, "Nat.add(Qt, 1024n)", "False{}")}) -> {BF}:
  +hL = Gh.L15({Z}, Lk.Bd(d), hL15)
  +gQ = Nt.le.nlt(Qt, {Z}, Nt.le.trans(Qt, Nat.add(Qt, 1024n), {Z}, Nt.le.addr(Qt, 1024n), Nt.nlt.le(Nat.add(Qt, 1024n), {Z}, hf)))
  +g4 = Gc.RR({Z}, Qt, {ln(P4)}, False{{}}, Equal.sym(Nat, {ln(P4)}, Qt, hQ), gQ)
  HSB.f2({CA}, {RA}, {BADA}, hf, H5.GBc({GBA}))

def HSB.f2({CX}, {RX}, {BADT}, +hf: {lt(Z, "Nat.add(Qt, 1024n)", "False{}")}, s: H2.RS({A}, {GBODY}, {ln(P4)})) -> {BF}:
  match s:
    case (+q, r):
      match r:
        case (+eq, +hq):
          +hL = Gh.L15({Z}, Lk.Bd(d), hL15)
          +gQ = Nt.le.nlt(Qt, {Z}, Nt.le.trans(Qt, Nat.add(Qt, 1024n), {Z}, Nt.le.addr(Qt, 1024n), Nt.nlt.le(Nat.add(Qt, 1024n), {Z}, hf)))
          +g4 = Gc.RR({Z}, Qt, {ln(P4)}, False{{}}, Equal.sym(Nat, {ln(P4)}, Qt, hQ), gQ)
{WLETS}{ROOMT}          +h4 = Nt.le.nlt(Nat.add({WL}, 4n), {Z}, l4)
          +hmag = G7.MAG(d, hd, h2, z, hL, W, w, hw, 8, flg, {T4}, ZW4({CAn}, h4), {{==}}, hfb)
          +ehq = Equal.trans(Nat, U32.to_nat(q), {ln(P4)}, Qt, hq, hQ)
          +hq10 = Gh.UA(q, 1024, Qt, 1024n, ehq, {{==}}, QU(Qt, 1024n, {{==}}, hU))
          +ok1 = ULE((q + 1024 : U32), n, Nat.add(Qt, 1024n), {Z}, hq10, hn, False{{}}, hf)
          +ok2 = ULE(w, q, {WL}, Qt, hw, ehq, False{{}}, Nt.le.nlt({WL}, Qt, Nt.le.trans({WL}, Nat.add({WL}, 10n), Qt, Nt.le.addr({WL}, 10n), Nt.nlt.le(Nat.add({WL}, 10n), Qt, qW10))))
          {chain('Rr.Rd', [T0('False{}'), HDAT('False{}', ROOM, 'False{}'), HDAT('False{}', f"Bool.and(True{{}}, U32.is_le(w, {W4}))", 'False{}'), HDAT('False{}', 'True{}', 'False{}'), HMAG(f'({A}, True{{}})', 'False{}'), HFIT(f'({A}, q)', 'False{}'), HOK(OKB('q'), 'q', 'False{}'), HOK(f"Bool.and(True{{}}, U32.is_le(w, q))", 'q', 'False{}'), HOK('True{}', 'q', 'False{}'), HHC(f'Gzh.hcrc_at({A}, w, q)', 'False{}'), RBD('False{}')],
                       ['{==}',
                        f"Equal.cong(Bool, Rr.Rd, b => {HDAT('False{}', f'Bool.and(b, U32.is_le(w, {W4}))', 'False{}')}, U32.is_le({W4}, n), True{{}}, hr1)",
                        f"Equal.cong(Bool, Rr.Rd, b => {HDAT('False{}', 'b', 'False{}')}, U32.is_le(w, {W4}), True{{}}, hwle)",
                        f"Equal.cong(Array<U32> & Bool, Rr.Rd, m => {HMAG('m', 'False{}')}, Gzh.magic_at({A}, w), ({A}, True{{}}), hmag)",
                        f"Equal.cong({AU}, Rr.Rd, r => {HFIT('r', 'False{}')}, Gzh.gz_body_at({A}, w, n), ({A}, q), eq)",
                        '{==}',
                        f"Equal.cong(Bool, Rr.Rd, b => {HOK('Bool.and(b, U32.is_le(w, q))', 'q', 'False{}')}, U32.is_le((q + 1024 : U32), n), True{{}}, ok1)",
                        f"Equal.cong(Bool, Rr.Rd, b => {HOK('b', 'q', 'False{}')}, U32.is_le(w, q), True{{}}, ok2)", '{==}', HHB('False{}')])}
"""
bad_txt = bad_txt.replace("+c16: List<&2, U32>", "+c0: U32, +c1: U32").replace("c16", "[c0, c1]")
# the calls of HSB.t2 / HSB.f2 pass c0, c1 as two arguments
bad_txt = "".join((l.replace(", cm, [c0, c1], rest, hzf,", ", cm, c0, c1, rest, hzf,", 1) if l.startswith(("  HSB.t2(", "  HSB.f2(")) else l) for l in bad_txt.splitlines(True))
w("\n# The bad CRC16\n# -------------\n# (law source_rejected: G.Damaged's BadHcrc) a header of Member's shape,\n# FHCRC set, its CRC16 c0 c1 not the header's: as HSG.t / HSG.f up to the\n# header's check, which fails there (ghm's HMB): RBadData, the reader\n# unmoved\n" + bad_txt)

# a call to a def further down overflows the checker's stack: each X2
# goes before its caller X
import re
txt = "".join(out)
for x in ["HSG.t", "HSG.f", "HSI.c", "HSI.w", "HSB.t", "HSB.f"]:
    a = txt.index(f"def {x}(")
    b = txt.index(f"def {x}2(")
    m = re.search(r"^def ", txt[b + 1:], re.M)
    e = b + 1 + m.start() if m else len(txt)
    blk = txt[b:e].rstrip("\n") + "\n\n"
    txt = txt[:b].rstrip("\n") + "\n" + (("\n" + txt[e:]) if m else "")
    txt = txt[:a] + blk + txt[a:]
sys.stdout.write(txt)
