# Generates gsl.bend: the streaming reader's header step (gsk's HSG/HSI)
# over the file: the input window is gsj's ZW (z's N bytes from I), the
# member starts at the window's byte P (z's bytes from I + P are its
# header, c16, rest).
#   python3 gen_gsl.py > gsl.bend
U = "Arr.C4.Nat.up(32n, 1n)"
L = "List<&2, U32>"
F10 = "[31, 139, 8, flg, m0, m1, m2, m3, xfl, osb]"
Y = f"BL.app({F10}, BL.app(ex, BL.app(nm, BL.app(cm, BL.app(c16, rest)))))"
WP = "Gj.WP(z, I, P)"
ZW = "Gj.ZW(z, I, N)"
P4 = f"BL.app(BL.app(BL.app(BL.app(BL.app({WP}, {F10}), ex), nm), cm), c16)"
AZ = f"H2.AZ(d, {ZW})"

FILE = ("+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, "
        "+z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, "
        "+hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, "
        "+P: Nat, +p: U32, +hp: {U32.to_nat(p) == P : Nat}, +hPN: {Nat.is_lt(N, P) == False{} : Bool}")
FA = "d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, hPN"
MEMH = ("+Qt: Nat, +hU: {Nat.is_lt(Nat.add(Qt, 1536n), %s) == True{} : Bool}, "
        "+flg: U32, +m0: U32, +m1: U32, +m2: U32, +m3: U32, +xfl: U32, +osb: U32, +ex: %s, +nm: %s, +cm: %s, +c16: %s, +rest: %s, "
        "+hY: {List.drop(&2, U32, z, Nat.add(I, P)) == %s : %s}, +hQ: {Pk.lenn(%s) == Qt : Nat}, "
        "+hfb: {U32.is_lt(flg, 32) == True{} : Bool}, +hbx: {Sp.is_bytes(ex) == True{} : Bool}, +hbn: {Sp.is_bytes(nm) == True{} : Bool}, +hbc: {Sp.is_bytes(cm) == True{} : Bool}, "
        "+hx: {G.extra_ok(flg, ex) == True{} : Bool}, +hnm: {G.zstr_ok(flg, 3n, nm) == True{} : Bool}, +hcm: {G.zstr_ok(flg, 4n, cm) == True{} : Bool}, "
        "+hby: {Sp.is_bytes(G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm)) == True{} : Bool}, +h16: {H2.C2(c16, G.flag(flg, 1n)) == True{} : Bool}, -out: Array<U32>, +pos: U32, +total: U32, -at: Rr.At, -ok: Rr.Rs") % (U, L, L, L, L, L, Y, L, P4)
# HZF needs no bound; HL.c takes hK, a bound on the window, in place of hU
# (the header's end Qt may be past 2^32)
MEMH0 = MEMH.replace("+hU: {Nat.is_lt(Nat.add(Qt, 1536n), %s) == True{} : Bool}, " % U, "")
MEMHC = MEMH.replace("+hU: {Nat.is_lt(Nat.add(Qt, 1536n), %s) == True{} : Bool}, " % U, "+hK: {Nat.is_lt(Nat.add(N, 131072n), %s) == True{} : Bool}, " % U)
MA = "Qt, hU, flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16, rest, hY, hQ, hfb, hbx, hbn, hbc, hx, hnm, hcm, hby, h16, out, pos, total, at, ok"
MA0 = MA.replace("Qt, hU, ", "Qt, ")
MAC = MA.replace("Qt, hU, ", "Qt, hK, ")
HARGS = "flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16, rest"
HFACTS = "hfb, hbx, hbn, hbc, hx, hnm, hcm, hby, h16, out, pos, total, at, ok"

HDRS = "G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm)"
HOKT = "+hok: {G.hcrc_ok(flg, %s, c16) == True{} : Bool}" % HDRS
BADT = ("+hs: {G.flag(flg, 1n) == True{} : Bool}, +hb0: {U32.is_lt(c0, 256) == True{} : Bool}, +hb1: {U32.is_lt(c1, 256) == True{} : Bool}, "
        "+hbad: {G.hcrc_ok(flg, %s, [c0, c1]) == False{} : Bool}" % HDRS)
MEMHB = MEMH.replace("+c16: %s" % L, "+c0: U32, +c1: U32").replace("c16", "[c0, c1]")
BAD = lambda eof: (f"{{Rr.st_hdr(Rr.at_byte({AZ}, p, n, out, pos), total, {eof}, at, ok) == "
                   f"Rr.Rd{{Rr.at_byte({AZ}, p, n, out, pos), 0, 0, total, pos, at, {eof}, Rr.RBadData{{}}}} : Rr.Rd}}")

def WIN(hu="hU", ma="MA"):
    return f"d, hd, h2, {ZW}, HL15({FA}), n, HN({FA}), Qt, {hu}, p, {WP}, HW({FA}), {HARGS}, HZF({FA}, {MA0}), hQ, {HFACTS}"


# the bad CRC16's window: c16 is [c0, c1] (HSB takes c0, c1 apart)
BWIN = WIN().replace("c16", "[c0, c1]").replace(", cm, [c0, c1], rest, HZF(", ", cm, c0, c1, rest, HZF(", 1)

# hK over the window's length
HKZ = f"Wf.RWL(Nat.add(Pk.lenn({ZW}), 131072n), Nat.add(N, 131072n), {U}, True{{}}, Equal.cong(Nat, Nat, v => Nat.add(v, 131072n), Pk.lenn({ZW}), N, Gj.ZWL(z, I, N, hzI)), hK)"

GO = lambda eof: (f"Sigma<&2, &2, U32, q => Sigma<&2, &2, {{Rr.st_hdr(Rr.at_byte({AZ}, p, n, out, pos), total, {eof}, at, ok) == "
                  f"Rr.Rd{{Wn.Wz{{D.Br{{{AZ}, q, n, 0, 0}}, out, pos, Wn.PHead{{}}, False{{}}}}, 0, 0, total, pos, Rr.AMem{{0}}, {eof}, Rr.RGo{{}}}} : Rr.Rd}}, _ => {{U32.to_nat(q) == Qt : Nat}}>>")
IN = (f"{{Rr.st_hdr(Rr.at_byte({AZ}, p, n, out, pos), total, False{{}}, at, ok) == "
      f"Rr.hd_scan(Words.byte_at({AZ}, (p + 3 : U32)), out, p, pos, n, total, False{{}}) : Rr.Rd}}")

out = []
w = out.append
w(f'''# The streaming reader's header step over the file (law source_complete /
# source_rejected; gralha-deflate's PROOF-PLAN.md, "Streaming"): gsk's
# HSG/HSI with the input window gsj's ZW (z's N bytes from I) and the
# member at the window's byte P (z's bytes from I + P are the header, c16,
# rest; Qt the header's end in the window). HL.t: at the input's end the
# reader goes on into the deflate data at Qt; HL.f: so it does before the
# end with 1024 bytes after the header; HL.r: else, before the end, with
# fewer than 4 bytes it asks for input, unmoved; HL.c / HL.w: the header
# scanner starts at P (the window ends in the header; the header whole,
# fewer than 1024 bytes after it).
# QTL: Qt is P plus the header's length. Generated by gen_gsl.py.
import Base
import ../../deflate/SPEC.bend as Sp
import ../../deflate/deflate.bend as D
import ../../deflate/window.bend as Wn
import ../SPEC.bend as G
import ../reader.bend as Rr
import ./gch2.bend as H2
import ./gsh.bend as Gh
import ./gsk.bend as Gk
import ./gsj.bend as Gj
import ../../deflate/proof/wfill.bend as Wf
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/divmod.bend as DM
import ../../byte-words/lists.bend as BL
import ../../byte-words/words.bend as Words

# The window's facts gsk asks for
# -------------------------------

def HN({FILE}) -> {{U32.to_nat(n) == Pk.lenn({ZW}) : Nat}}:
  Equal.trans(Nat, U32.to_nat(n), N, Pk.lenn({ZW}), hn, Equal.sym(Nat, Pk.lenn({ZW}), N, Gj.ZWL(z, I, N, hzI)))

def HW({FILE}) -> {{U32.to_nat(p) == Pk.lenn({WP}) : Nat}}:
  Equal.trans(Nat, U32.to_nat(p), P, Pk.lenn({WP}), hp, Equal.sym(Nat, Pk.lenn({WP}), P, Gj.WPL(z, I, N, P, hzI, hPN)))

def HL15({FILE}) -> {{Nat.is_lt(Nat.add(Pk.lenn({ZW}), 15n), Lk.Bd(d)) == True{{}} : Bool}}:
  Wf.RWL(Nat.add(Pk.lenn({ZW}), 15n), Nat.add(N, 15n), Lk.Bd(d), True{{}}, Equal.cong(Nat, Nat, v => Nat.add(v, 15n), Pk.lenn({ZW}), N, Gj.ZWL(z, I, N, hzI)), hW)

# Exported: the window is a prefix of its first P bytes then the member
def HZF({FILE}, {MEMH0}) -> {{{ZW} == List.take(&2, U32, BL.app({WP}, {Y}), Pk.lenn({ZW})) : {L}}}:
  +K = Nat.sub(N, P)
  +eN = Equal.trans(Nat, Nat.add(Pk.lenn({WP}), K), Nat.add(P, K), Pk.lenn({ZW}), Equal.cong(Nat, Nat, v => Nat.add(v, K), Pk.lenn({WP}), P, Gj.WPL(z, I, N, P, hzI, hPN)),
    Equal.trans(Nat, Nat.add(P, K), N, Pk.lenn({ZW}), DM.add_sub(P, N, hPN), Equal.sym(Nat, Pk.lenn({ZW}), N, Gj.ZWL(z, I, N, hzI))))
  Equal.trans({L}, {ZW}, BL.app({WP}, List.take(&2, U32, List.drop(&2, U32, z, Nat.add(I, P)), K)), List.take(&2, U32, BL.app({WP}, {Y}), Pk.lenn({ZW})),
    Gj.WSP(z, I, N, P, hzI, hPN),
    Equal.trans({L}, BL.app({WP}, List.take(&2, U32, List.drop(&2, U32, z, Nat.add(I, P)), K)), BL.app({WP}, List.take(&2, U32, {Y}, K)), List.take(&2, U32, BL.app({WP}, {Y}), Pk.lenn({ZW})),
      Equal.cong({L}, {L}, l => BL.app({WP}, List.take(&2, U32, l, K)), List.drop(&2, U32, z, Nat.add(I, P)), {Y}, hY),
      Equal.trans({L}, BL.app({WP}, List.take(&2, U32, {Y}, K)), List.take(&2, U32, BL.app({WP}, {Y}), Nat.add(Pk.lenn({WP}), K)), List.take(&2, U32, BL.app({WP}, {Y}), Pk.lenn({ZW})),
        Equal.sym({L}, List.take(&2, U32, BL.app({WP}, {Y}), Nat.add(Pk.lenn({WP}), K)), BL.app({WP}, List.take(&2, U32, {Y}, K)), Gh.TKA({WP}, {Y}, K)),
        Equal.cong(Nat, {L}, v => List.take(&2, U32, BL.app({WP}, {Y}), v), Nat.add(Pk.lenn({WP}), K), Pk.lenn({ZW}), eN))))

def ZN({FILE}, +Qt: Nat, +c: Bool, +h: {{Nat.is_lt(N, Qt) == c : Bool}}) -> {{Nat.is_lt(Pk.lenn({ZW}), Qt) == c : Bool}}:
  Wf.RWL(Pk.lenn({ZW}), N, Qt, c, Gj.ZWL(z, I, N, hzI), h)

def ZN1({FILE}, +c: Bool, +Qt: Nat, +h: {{Nat.is_lt(N, Nat.add(Qt, 1024n)) == c : Bool}}) -> {{Nat.is_lt(Pk.lenn({ZW}), Nat.add(Qt, 1024n)) == c : Bool}}:
  Wf.RWL(Pk.lenn({ZW}), N, Nat.add(Qt, 1024n), c, Gj.ZWL(z, I, N, hzI), h)

# The steps
# ---------

# Exported: at the input's end (the header in the window), into the deflate
# data at Qt
def HL.t({FILE}, {MEMH}, {HOKT}, +gQ: {{Nat.is_lt(N, Qt) == False{{}} : Bool}}) -> {GO("True{}")}:
  Gk.HSG.t({WIN()}, hok, ZN({FA}, Qt, False{{}}, gQ))

# Exported: before the input's end, the header and 1024 bytes in the window:
# into the deflate data at Qt
def HL.f({FILE}, {MEMH}, {HOKT}, +hf: {{Nat.is_lt(N, Nat.add(Qt, 1024n)) == False{{}} : Bool}}) -> {GO("False{}")}:
  Gk.HSG.f({WIN()}, hok, ZN1({FA}, False{{}}, Qt, hf))

# Exported: the bad CRC16 (gsk's HSB; c16 is [c0, c1]): at the input's
# end, or before it with 1024 bytes after the header, RBadData
def HL.bt({FILE}, {MEMHB}, {BADT}, +gQ: {{Nat.is_lt(N, Qt) == False{{}} : Bool}}) -> {BAD("True{}")}:
  Gk.HSB.t({BWIN}, hs, hb0, hb1, hbad, ZN({FA}, Qt, False{{}}, gQ))

def HL.bf({FILE}, {MEMHB}, {BADT}, +hf: {{Nat.is_lt(N, Nat.add(Qt, 1024n)) == False{{}} : Bool}}) -> {BAD("False{}")}:
  Gk.HSB.f({BWIN}, hs, hb0, hb1, hbad, ZN1({FA}, False{{}}, Qt, hf))

# Exported: before the input's end, fewer than 4 bytes from P: RIn
def HL.r({FILE}, -a: Array<U32>, +h: {{Nat.is_lt(N, Nat.add(P, 4n)) == True{{}} : Bool}}, -out: Array<U32>, +pos: U32, +total: U32, -at: Rr.At, -ok: Rr.Rs) -> {{Rr.st_hdr(Rr.at_byte(a, p, n, out, pos), total, False{{}}, at, ok) == Rr.Rd{{Rr.at_byte(a, p, n, out, pos), 0, 0, total, pos, at, False{{}}, Rr.RIn{{}}}} : Rr.Rd}}:
  +hU = Nt.lelt(Nat.add(P, 4n), Nat.add(N, 15n), {U}, Nt.add.le.l(P, N, 4n, Nt.nlt.le(P, N, hPN)) , Nt.lt.le2(Nat.add(N, 15n), Lk.Bd(d), {U}, hW, Nt.lt.le1(Lk.Bd(d), {U}, Lk.Bd.lt(d, h2))))
  Gk.HSI.r(a, p, n, P, N, hp, hn, h, Nt.lelt(Nat.add(P, 4n), Nat.add(P, 15n), {U}, Nt.add.le.r(P, 4n, 15n, {{==}}), hU0({FA})), out, pos, total, at, ok)

# Exported: before the input's end, the window ends in the header: the
# header scanner (hK: N + 2^17 < 2^32; the header's end Qt may be past 2^32)
def HL.c({FILE}, {MEMHC}, +h4: {{Nat.is_lt(N, Nat.add(P, 4n)) == False{{}} : Bool}}, +hcut: {{Nat.is_lt(N, Qt) == True{{}} : Bool}}) -> {IN}:
  Gk.HSI.c({WIN(HKZ)}, Wf.RWL(Pk.lenn({ZW}), N, Nat.add(Pk.lenn({WP}), 4n), False{{}}, Gj.ZWL(z, I, N, hzI), Wf.RWR(N, Nat.add(Pk.lenn({WP}), 4n), Nat.add(P, 4n), False{{}}, Equal.cong(Nat, Nat, v => Nat.add(v, 4n), Pk.lenn({WP}), P, Gj.WPL(z, I, N, P, hzI, hPN)), h4)), ZN({FA}, Qt, True{{}}, hcut))

# Exported: before the input's end, the header whole, fewer than 1024
# bytes after it: the header scanner
def HL.w({FILE}, {MEMH}, +gQ: {{Nat.is_lt(N, Qt) == False{{}} : Bool}}, +hf: {{Nat.is_lt(N, Nat.add(Qt, 1024n)) == True{{}} : Bool}}) -> {IN}:
  Gk.HSI.w({WIN()}, ZN({FA}, Qt, False{{}}, gQ), ZN1({FA}, True{{}}, Qt, hf))
''')
s = '\n'.join(out)
# HL.r's bound: P + 15 below 2^32 from N + 15 < Bd(d)
s = s.replace("# The steps\n# ---------\n", f'''def hU0({FILE}) -> {{Nat.is_lt(Nat.add(P, 15n), {U}) == True{{}} : Bool}}:
  +hB = Nt.lelt(Nat.add(P, 15n), Nat.add(N, 15n), Lk.Bd(d), Nt.add.le.l(P, N, 15n, Nt.nlt.le(P, N, hPN)), hW)
  Nt.lt.le2(Nat.add(P, 15n), Lk.Bd(d), {U}, hB, Nt.lt.le1(Lk.Bd(d), {U}, Lk.Bd.lt(d, h2)))

# The steps
# ---------
''')
s = s.replace('''  +hU = Nt.lelt(Nat.add(P, 4n), Nat.add(N, 15n), Arr.C4.Nat.up(32n, 1n), Nt.add.le.l(P, N, 4n, Nt.nlt.le(P, N, hPN)) , Nt.lt.le2(Nat.add(N, 15n), Lk.Bd(d), Arr.C4.Nat.up(32n, 1n), hW, Nt.lt.le1(Lk.Bd(d), Arr.C4.Nat.up(32n, 1n), Lk.Bd.lt(d, h2))))\n''', '')
print(s, end='')
