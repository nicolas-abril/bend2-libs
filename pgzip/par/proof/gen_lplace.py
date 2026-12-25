# Writes lplace.bend: where the chain stands, its step, and adv. Run from its
# directory: python3 gen_lplace.py OUT
import sys

from genlib import F, LU, T, sigma, w, write

LT = lambda a, b: f"{{Nat.is_lt({a}, {b}) == {T}}}"
NLT = lambda a, b: f"{{Nat.is_lt({a}, {b}) == {F}}}"
LE = lambda a, b: LT(a, "1n+" + b)
EQN = lambda a, b: f"{{{a} == {b} : Nat}}"
B1 = lambda a: f"{{{a} == {T}}}"
w("""# The chain's place and steps (chain.bend's place, rebase then on, adv): the
# chain's invariant CI is kept by every step; a step goes on (fewer input
# bytes left or more output), or stands at a block boundary at or past the
# stop, or at a boundary with bits of the view before in its buffer (stk: its
# bit position is before its view). stk is not excluded here: deflate's STEP
# does not say that a slice cut by a full window or a short input only moves
# forward. Written by gen_lplace.py.
import Base
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/stream.bend as St
import ../../../deflate/proof/decoder.bend as Dc
import ../../../deflate/proof/topa.bend as Ta
import ../../../deflate/proof/lzs.bend as Lz
import ../../../deflate/proof/encblock.bend as Eb
import ../../../deflate/proof/wlim.bend as Wl
import ../../../deflate/proof/reader.bend as Rd
import ../../../deflate/proof/hblock.bend as Hb
import ../../../deflate/proof/wmodel.bend as Wm
import ../../../deflate/proof/wput.bend as Wp
import ../../../deflate/proof/wstep.bend as Ws
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/proof/gsb.bend as Gb
import ../../../gzip-frame/proof/gse.bend as Ge
import ../../../gzip-frame/proof/gsj.bend as Gj
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../gzip-frame/proof/gch2.bend as H2
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../../proof/accs.bend as As2
import ../../proof/segm.bend as Sm
import ../../proof/chstep2.bend as Cs2
import ../../../deflate/proof/wrun.bend as Wr
import ../chain.bend as C
import ./lfin.bend as Lf
import ./lac.bend as La
import ./lstepn.bend as Ln
import ./lround.bend as Lr

# Sums
# ----
""")
M4 = lambda a, b, c, d: f"M4({a}, {b}, {c}, {d})"
w(f"""def M4(+a: Nat, +b: Nat, +c: Nat, +d: Nat) -> {EQN("Nat.add(Nat.add(a, b), Nat.add(c, d))", "Nat.add(Nat.add(a, c), Nat.add(b, d))")}:
  Equal.trans(Nat, Nat.add(Nat.add(a, b), Nat.add(c, d)), Nat.add(a, Nat.add(b, Nat.add(c, d))), Nat.add(Nat.add(a, c), Nat.add(b, d)), Arr.C4.Nat.add_assoc(a, b, Nat.add(c, d)),
  Equal.trans(Nat, Nat.add(a, Nat.add(b, Nat.add(c, d))), Nat.add(a, Nat.add(c, Nat.add(b, d))), Nat.add(Nat.add(a, c), Nat.add(b, d)), Equal.cong(Nat, Nat, k => Nat.add(a, k), Nat.add(b, Nat.add(c, d)), Nat.add(c, Nat.add(b, d)),
    Equal.trans(Nat, Nat.add(b, Nat.add(c, d)), Nat.add(Nat.add(b, c), d), Nat.add(c, Nat.add(b, d)), Equal.sym(Nat, Nat.add(Nat.add(b, c), d), Nat.add(b, Nat.add(c, d)), Arr.C4.Nat.add_assoc(b, c, d)),
    Equal.trans(Nat, Nat.add(Nat.add(b, c), d), Nat.add(Nat.add(c, b), d), Nat.add(c, Nat.add(b, d)), Equal.cong(Nat, Nat, k => Nat.add(k, d), Nat.add(b, c), Nat.add(c, b), Arr.C4.Nat.add_comm(b, c)), Arr.C4.Nat.add_assoc(c, b, d)))),
  Equal.sym(Nat, Nat.add(Nat.add(a, c), Nat.add(b, d)), Nat.add(a, Nat.add(c, Nat.add(b, d))), Arr.C4.Nat.add_assoc(a, c, Nat.add(b, d)))))

# 2^j <= 2^k for j <= k
def P2LE(+j: Nat, +k: Nat, +h: {LE("j", "k")}) -> {LE("Arr.AR.P2(j)", "Arr.AR.P2(k)")}:
  match j k:
    case 0n +k:
      Arr.AR.p2.pos(k)
    case 1n+(+j) 0n:
      Nt.clash.ft({LE("Arr.AR.P2(1n+j)", "Arr.AR.P2(0n)")}, Equal.trans(Bool, False{{}}, Nat.is_lt(j, 0n), True{{}}, Equal.sym(Bool, Nat.is_lt(j, 0n), False{{}}, Nt.lt0(j)), h))
    case 1n+(+j) 1n+(+k):
      Nt.DM(Arr.AR.P2(j), Arr.AR.P2(k), P2LE(j, k, h))

# Eb.ix0 at e < 32 (x < 2^e doubles in a U32 for e <= 31)
def IX0W(+j: U32, +J: Nat, +eJ: {EQN("U32.to_nat(j)", "J")}, +e: Nat, +hJ: {LT("J", "Arr.AR.P2(e)")}, +he: {LT("e", "32n")}) -> {EQN("U32.to_nat((j << 1n : U32))", "Nat.double(J)")}:
  +h31 = Nt.lt.le(Arr.AR.P2(e), J, Arr.AR.P2(31n), hJ, P2LE(e, 31n, he))
  +hH = Equal.trans(Bool, Nat.is_lt(U32.to_nat(j), Arr.AR.H(32n)), Nat.is_lt(J, Arr.AR.P2(31n)), True{{}}, Equal.trans(Bool, Nat.is_lt(U32.to_nat(j), Arr.AR.H(32n)), Nat.is_lt(J, Arr.AR.H(32n)), Nat.is_lt(J, Arr.AR.P2(31n)), Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.H(32n)), U32.to_nat(j), J, eJ), Equal.cong(Nat, Bool, z => Nat.is_lt(J, z), Arr.AR.H(32n), Arr.AR.P2(31n), Arr.AR.Hp(31n))), h31)
  +sh = Arr.AR.u32.shl(j, hH)
  Equal.trans(Nat, U32.to_nat(U32.shl(j)), Nat.double(U32.to_nat(j)), Nat.double(J), sh, Equal.cong(Nat, Nat, z => Nat.double(z), U32.to_nat(j), J, eJ))

# x << 3 = 8 x
def SH3(+v: Nat, +hv: {LT("2n+v", "32n")}, +x: U32, +h: {LT("U32.to_nat(x)", "Arr.AR.P2(v)")}) -> {EQN("U32.to_nat((x << 3n : U32))", "Ta.d8(U32.to_nat(x))")}:
  +X = U32.to_nat(x)
  +h1 = Equal.trans(Bool, Nat.is_lt(Nat.double(X), Arr.AR.P2(1n+v)), Nat.is_lt(X, Arr.AR.P2(v)), True{{}}, Arr.BP.dbl.lt(X, Arr.AR.P2(v)), h)
  +h2 = Equal.trans(Bool, Nat.is_lt(Nat.double(Nat.double(X)), Arr.AR.P2(2n+v)), Nat.is_lt(Nat.double(X), Arr.AR.P2(1n+v)), True{{}}, Arr.BP.dbl.lt(Nat.double(X), Arr.AR.P2(1n+v)), h1)
  +e1 = Eb.ix0(x, X, {{==}}, v, h, Nt.lt.k(1n, v, 31n, hv))
  +e2 = Eb.ix0((x << 1n : U32), Nat.double(X), e1, 1n+v, h1, hv)
  IX0W(((x << 1n : U32) << 1n : U32), Nat.double(Nat.double(X)), e2, 2n+v, h2, hv)

# a + b, and 8 (a + b), below 2^32
def ADV2(+v: Nat, +hv: {LT("2n+v", "32n")}, +a: U32, +b: U32, +h: {LT("Nat.add(U32.to_nat(a), U32.to_nat(b))", "Arr.AR.P2(v)")}) -> {EQN("U32.to_nat((a + b : U32))", "Nat.add(U32.to_nat(a), U32.to_nat(b))")}:
  Arr.BP.U.add(a, b, PVL(v, 32n, Nat.add(U32.to_nat(a), U32.to_nat(b)), h, Nt.lt.k(2n, v, 32n, hv)))

def PVL(+v: Nat, +k: Nat, +a: Nat, +h: {LT("a", "Arr.AR.P2(v)")}, +hk: {LT("v", "k")}) -> {LT("a", "Arr.C4.Nat.up(k, 1n)")}:
  Arr.BP.lt.trans(a, Arr.AR.P2(v), Arr.C4.Nat.up(k, 1n), h, Arr.AR.p2.lt(v, k, hk))

def ADV8(+v: Nat, +hv: {LT("2n+v", "32n")}, +a: U32, +b: U32, +c: U32, +hc: {{c == (a + b : U32) : U32}}, +h: {LT("Nat.add(U32.to_nat(a), U32.to_nat(b))", "Arr.AR.P2(v)")}) -> {EQN("U32.to_nat((c << 3n : U32))", "Nat.add(Ta.d8(U32.to_nat(a)), Ta.d8(U32.to_nat(b)))")}:
  +ec = Equal.trans(Nat, U32.to_nat(c), U32.to_nat((a + b : U32)), Nat.add(U32.to_nat(a), U32.to_nat(b)), Equal.cong(U32, Nat, k => U32.to_nat(k), c, (a + b : U32), hc), ADV2(v, hv, a, b, h))
  Equal.trans(Nat, U32.to_nat((c << 3n : U32)), Ta.d8(U32.to_nat(c)), Nat.add(Ta.d8(U32.to_nat(a)), Ta.d8(U32.to_nat(b))), SH3(v, hv, c, Nt.lt.sub(U32.to_nat(c), Nat.add(U32.to_nat(a), U32.to_nat(b)), Arr.AR.P2(v), ec, h)),
    Equal.trans(Nat, Ta.d8(U32.to_nat(c)), Ta.d8(Nat.add(U32.to_nat(a), U32.to_nat(b))), Nat.add(Ta.d8(U32.to_nat(a)), Ta.d8(U32.to_nat(b))), Equal.cong(Nat, Nat, k => Ta.d8(k), U32.to_nat(c), Nat.add(U32.to_nat(a), U32.to_nat(b)), ec), Ta.d8.add(U32.to_nat(a), U32.to_nat(b))))

# st - b8 <= p8 - bc  gives  st <= x8 - bc, for x8 = p8 + b8
def SUBQ(+p8: U32, +b8: U32, +x8: U32, +bc: U32, +st: U32, +e3: {EQN("U32.to_nat(x8)", "Nat.add(U32.to_nat(p8), U32.to_nat(b8))")}, +hb: {NLT("U32.to_nat(p8)", "U32.to_nat(bc)")}, +ht: {NLT("U32.to_nat(st)", "U32.to_nat(b8)")}, +h: {{U32.is_le((st - b8 : U32), (p8 - bc : U32)) == {T}}}) -> {{U32.is_le(st, (x8 - bc : U32)) == {T}}}:
  +c = U32.to_nat(bc)
  +a = U32.to_nat((p8 - bc : U32))
  +g = U32.to_nat(b8)
  +s = U32.to_nat((st - b8 : U32))
  +q = U32.to_nat((x8 - bc : U32))
  +fa = SUBN(bc, p8, hb)
  +fs = SUBN(b8, st, ht)
  +fq = SUBN(bc, x8, (%Equal.sym(Nat, U32.to_nat(x8), Nat.add(U32.to_nat(p8), g), e3) : {NLT("_", "c")}; Nt.le.nlt(c, Nat.add(U32.to_nat(p8), g), Nt.le.trans(c, U32.to_nat(p8), Nat.add(U32.to_nat(p8), g), Nt.nlt.le(c, U32.to_nat(p8), hb), Nt.le.addr(U32.to_nat(p8), g)))))
  +eq = Arr.V.Cancel(c, q, Nat.add(a, g), Equal.trans(Nat, Nat.add(c, q), U32.to_nat(x8), Nat.add(c, Nat.add(a, g)), fq, Equal.trans(Nat, U32.to_nat(x8), Nat.add(U32.to_nat(p8), g), Nat.add(c, Nat.add(a, g)), e3,
          Equal.trans(Nat, Nat.add(U32.to_nat(p8), g), Nat.add(Nat.add(c, a), g), Nat.add(c, Nat.add(a, g)), Equal.cong(Nat, Nat, k => Nat.add(k, g), U32.to_nat(p8), Nat.add(c, a), Equal.sym(Nat, Nat.add(c, a), U32.to_nat(p8), fa)), Arr.C4.Nat.add_assoc(c, a, g)))))
  +es = Equal.trans(Nat, U32.to_nat(st), Nat.add(g, s), Nat.add(s, g), Equal.sym(Nat, Nat.add(g, s), U32.to_nat(st), fs), Arr.C4.Nat.add_comm(g, s))
  Lz.ule.of(st, (x8 - bc : U32), (%Equal.sym(Nat, U32.to_nat(st), Nat.add(s, g), es) : {LE("_", "q")}; %Equal.sym(Nat, q, Nat.add(a, g), eq) : {LE("Nat.add(s, g)", "_")}; Nt.add.le.l(s, a, g, Lz.ule.nat((st - b8 : U32), (p8 - bc : U32), h))))

# a stop and a boundary of the view, in the whole input
def STOPQ(+v: Nat, +hv: {LT("2n+v", "32n")}, +bp: U32, +base: U32, +bc: U32, +stop: U32, +hs: {LT("Nat.add(U32.to_nat(bp), U32.to_nat(base))", "Arr.AR.P2(v)")}, +hb: {NLT("Ta.d8(U32.to_nat(bp))", "U32.to_nat(bc)")}, +ht: {NLT("U32.to_nat(stop)", "Ta.d8(U32.to_nat(base))")}, +h: {{U32.is_le((stop - (base << 3n) : U32), ((bp << 3n) - bc : U32)) == {T}}}) -> {{U32.is_le(stop, (((bp + base) << 3n) - bc : U32)) == {T}}}:
  +e1 = SH3(v, hv, bp, Nt.le.lt(U32.to_nat(bp), Nat.add(U32.to_nat(bp), U32.to_nat(base)), Arr.AR.P2(v), Nt.le.addr(U32.to_nat(bp), U32.to_nat(base)), hs))
  +e2 = SH3(v, hv, base, Nt.le.lt(U32.to_nat(base), Nat.add(U32.to_nat(bp), U32.to_nat(base)), Arr.AR.P2(v), Nt.le.addl(U32.to_nat(bp), U32.to_nat(base)), hs))
  SUBQ((bp << 3n : U32), (base << 3n : U32), ((bp + base) << 3n : U32), bc, stop, STOPQ3(v, hv, bp, base, hs, e1, e2),
    (%Equal.sym(Nat, U32.to_nat((bp << 3n : U32)), Ta.d8(U32.to_nat(bp)), e1) : {NLT("_", "U32.to_nat(bc)")}; hb),
    (%Equal.sym(Nat, U32.to_nat((base << 3n : U32)), Ta.d8(U32.to_nat(base)), e2) : {NLT("U32.to_nat(stop)", "_")}; ht), h)

def STOPQ3(+v: Nat, +hv: {LT("2n+v", "32n")}, +bp: U32, +base: U32, +hs: {LT("Nat.add(U32.to_nat(bp), U32.to_nat(base))", "Arr.AR.P2(v)")}, +e1: {EQN("U32.to_nat((bp << 3n : U32))", "Ta.d8(U32.to_nat(bp))")}, +e2: {EQN("U32.to_nat((base << 3n : U32))", "Ta.d8(U32.to_nat(base))")}) -> {EQN("U32.to_nat(((bp + base) << 3n : U32))", "Nat.add(U32.to_nat((bp << 3n : U32)), U32.to_nat((base << 3n : U32)))")}:
  %Equal.sym(Nat, U32.to_nat((bp << 3n : U32)), Ta.d8(U32.to_nat(bp)), e1) : {EQN("U32.to_nat(((bp + base) << 3n : U32))", "Nat.add(_, U32.to_nat((base << 3n : U32)))")}
  %Equal.sym(Nat, U32.to_nat((base << 3n : U32)), Ta.d8(U32.to_nat(base)), e2) : {EQN("U32.to_nat(((bp + base) << 3n : U32))", "Nat.add(Ta.d8(U32.to_nat(bp)), _)")}
  ADV8(v, hv, bp, base, (bp + base : U32), {{==}}, hs)

def SUBN(+a: U32, +b: U32, +h: {NLT("U32.to_nat(b)", "U32.to_nat(a)")}) -> {EQN("Nat.add(U32.to_nat(a), U32.to_nat((b - a : U32)))", "U32.to_nat(b)")}:
  Equal.trans(Nat, Nat.add(U32.to_nat(a), U32.to_nat((b - a : U32))), Nat.add(U32.to_nat(a), Nat.sub(U32.to_nat(b), U32.to_nat(a))), U32.to_nat(b),
    Equal.cong(Nat, Nat, x => Nat.add(U32.to_nat(a), x), U32.to_nat((b - a : U32)), Nat.sub(U32.to_nat(b), U32.to_nat(a)), Arr.BP.U.sub(b, a, h)), Arr.V.Sub.back(U32.to_nat(b), U32.to_nat(a), h))

# The place
# ---------

def amem(at: Rr.At) -> Bool:
  match at:
    case Rr.AMem{{+seen}}:
      True{{}}
    case _:
      False{{}}

def hdm(m: Bool, ph: W.Ph) -> Bool:
  match m:
    case True{{}}:
      Lf.hdf(ph)
    case False{{}}:
      False{{}}

def INF(ph: W.Ph) -> {{C.in_mem(False{{}}, ph) == (ph, False{{}}) : W.Ph & Bool}}:
  match ph:
    case W.PFull{{q}}:
      match q:
        case W.PFull{{r}}:
          {{==}}
        case W.PIn{{r}}:
          {{==}}
        case W.PEnd{{}}:
          {{==}}
        case W.PHead{{}}:
          {{==}}
        case W.PHuf{{h}}:
          {{==}}
        case W.PSto{{l}}:
          {{==}}
    case W.PIn{{q}}:
      {{==}}
    case W.PEnd{{}}:
      {{==}}
    case W.PHead{{}}:
      {{==}}
    case W.PHuf{{h}}:
      {{==}}
    case W.PSto{{l}}:
      {{==}}

def INQ(m: Bool, ph: W.Ph) -> {{C.in_mem(m, ph) == (ph, hdm(m, ph)) : W.Ph & Bool}}:
  match m:
    case True{{}}:
      Lf.INM(ph)
    case False{{}}:
      INF(ph)
""")
BR5 = "-a: Array<U32>, +bp: U32, +n: U32, +buf: U32, +bc: U32"
RST = "-o: Array<U32>, +pos: U32, -ph: W.Ph, +last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32"
REST = "o, pos, ph, last, crc, cnt, total, from"
WZ = "W.Wz{D.Br{a, bp, n, buf, bc}, o, pos, ph, last}"
CHX = lambda at, st: f"C.Ch{{Rr.Rd{{{WZ}, crc, cnt, total, from, {at}, eofr, {st}}}, em, oc}}"
QQ = "(((bp + base) << 3n) - bc : U32)"
PP = lambda at, st: f"C.Pp{{{CHX(at, st)}, {QQ}, Bool.and(hdm(amem({at}), ph), Bool.not(last)), Lr.isgo({st})}}"
ALL = f"{BR5}, {RST}, -eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, +base: U32"
ALLa = f"a, bp, n, buf, bc, {REST}, eofr, em, oc, base"
P3 = lambda s, at, i: f"C.pp3({s}, {at}, {i}, D.Br{{a, bp, n, buf, bc}}, o, pos, last, crc, cnt, total, from, eofr, em, oc, base)"
ATS = ["AMem{seen}", "ATrl{}", "AHdr{}", "AFirst{}", "AScan{flg, hp}"]
STS = ["RGo{}", "RFull{}", "RIn{}", "RDone{}", "RBadCrc{}", "RBadSize{}", "RBadData{}"]
w(f"""# the place once in_mem is known
def PLS(-at: Rr.At, -st: Rr.Rs, {ALL}, -m: Bool, +i: {{C.in_mem(m, ph) == (ph, hdm(m, ph)) : W.Ph & Bool}}, +hm: {{m == amem(at) : Bool}}) -> {{{P3("(st, Lr.isgo(st))", "at", "C.in_mem(m, ph)")} == {PP("at", "st")} : C.Pp}}:
  %hm : {{{P3("(st, Lr.isgo(st))", "at", "C.in_mem(m, ph)")} == C.Pp{{{CHX("at", "st")}, {QQ}, Bool.and(hdm(_, ph), Bool.not(last)), Lr.isgo(st)}} : C.Pp}}
  %Equal.sym(W.Ph & Bool, C.in_mem(m, ph), (ph, hdm(m, ph)), i) : {{{P3("(st, Lr.isgo(st))", "at", "_")} == C.Pp{{{CHX("at", "st")}, {QQ}, Bool.and(hdm(m, ph), Bool.not(last)), Lr.isgo(st)}} : C.Pp}}
  {{==}}
""")
ls = []
for a in ATS:
    ls += [f"    case Rr.{a.replace('{seen}', '{+seen}')}:" if "Scan" not in a else "    case Rr.AScan{+flg, +hp}:", "      match st:"]
    m = "True{}" if a == "AMem{seen}" else "False{}"
    for s in STS:
        ls += [f"        case Rr.{s}:", f"          PLS(Rr.{a}, Rr.{s}, {ALLa}, {m}, INQ({m}, ph), {{==}})"]
w(f"""# Exported: the chain's place
def PLC(at: Rr.At, st: Rr.Rs, {ALL.replace("-ph", "ph")}) -> {{C.place({CHX("at", "st")}, base) == {PP("at", "st")} : C.Pp}}:
  match at:
""" + "\n".join(ls) + "\n")
w(f"""def dn(p: C.Pp, +stop: U32) -> Bool:
  match p:
    case C.Pp{{c, +q, +at, +go}}:
      Bool.or(Bool.not(go), Bool.and(at, U32.is_le(stop, q)))

def pc(p: C.Pp) -> C.Ch:
  match p:
    case C.Pp{{c, +q, +at, +go}}:
      c

# its bit position is before its view
def stk(c: C.Ch) -> Bool:
  match c:
    case C.Ch{{rd, +em, oc}}:
      match rd:
        case Rr.Rd{{zz, +crc, +cnt, +total, +from, at, +eofr, st}}:
          match zz:
            case W.Wz{{br, o, +pos, ph, +last}}:
              match br:
                case D.Br{{a, +bp, +n, +buf, +bc}}:
                  Nat.is_lt(Ta.d8(U32.to_nat(bp)), U32.to_nat(bc))

# The reader's bytes
# ------------------

def ENV.hE({", ".join(["+z: " + LU, "+I: Nat", "+N: Nat", "+n: U32", "+d: Nat", "+eof: Bool", "+e: Nat", "+lim: U32", "+Q: Nat"])}, +env: As2.ENV(8n, {{==}}, z, I, N, n, d, eof, e, lim, Q)) -> {{Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == {T}}}:
  match env:
    case (+a0, +b0):
      match b0:
        case (+a1, +b1):
          match b1:
            case (+a2, +b2):
              match b2:
                case (+a3, +b3):
                  match b3:
                    case (+a4, +b4):
                      a4

def PLE(eof: Bool, +I: Nat, +N: Nat, +P: Nat, +L: Nat, +hE: {{Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), L)) == {T}}}, +h1: {{Bool.and(Bool.not(eof), Nat.is_lt(N, P)) == {F}}}, +h2: {LE("Nat.add(12n, Nat.add(I, P))", "Nat.add(L, 8n)")}) -> {LE("P", "N")}:
  match eof:
    case False{{}}:
      Nt.nlt.le(P, N, h1)
    case True{{}}:
      +e1 = Equal.trans(Nat, Nat.add(L, 8n), Nat.add(8n, L), Nat.add(8n, Nat.add(I, N)), Arr.C4.Nat.add_comm(L, 8n), Equal.cong(Nat, Nat, k => 8n+k, L, Nat.add(I, N), Equal.sym(Nat, Nat.add(I, N), L, Pk.eq.true(Nat.add(I, N), L, hE))))
      Nt.nlt.le(P, N, Ge.CNL(I, N, P, Nt.le.nlt(Nat.add(I, P), Nat.add(I, N), Nt.lt.k(4n, Nat.add(I, P), 1n+Nat.add(I, N), Nt.le.rwb(Nat.add(12n, Nat.add(I, P)), Nat.add(L, 8n), Nat.add(8n, Nat.add(I, N)), e1, h2)))))

# in a member: the reader's next byte is in the view or at its end; elsewhere:
# at no block boundary
def zbp(zz: W.Wz) -> U32:
  match zz:
    case W.Wz{{br, o, +pos, ph, +last}}:
      match br:
        case D.Br{{a, +bp, +n, +buf, +bc}}:
          bp

def ATF(at: Rr.At, zz: W.Wz, +stop: U32, +N: Nat) -> Data:
  match at:
    case Rr.AMem{{+seen}}:
      {LE("U32.to_nat(zbp(zz))", "N")}
    case _:
      {{Sm.atb(zz, stop) == {F}}}
""")
CTX = f"+d: Nat, +z: {LU}, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: {LU}, +out: {LU}, +m: Nat"
CA = "d, z, I, N, n, e, lim, Q, G, out, m"
TY = {"RM": "R4.RM(K, zz, crc, cnt, from, eof, Rr.RGo{}, seen, ", "RT": "R4.RT(K, zz, crc, cnt, from, ", "RH": "R4.RH(K, zz, from, first, ", "RS": "R4.RS(K, zz, from, flg, hp, crc, cnt, "}
EX = {"RM": "+crc: U32, +cnt: U32, +eof: Bool, +seen: U32", "RT": "+crc: U32, +cnt: U32", "RH": "+first: Bool", "RS": "+flg: U32, +hp: Rr.Hp, +crc: U32, +cnt: U32"}
AT = "Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos)"
for nm in TY:
    ls, pad, cur, f = [], "  ", "h", {}
    fs = sigma(nm)
    for i, (b, ty) in enumerate(fs[:-1]):
        v = b or f"h{i}"
        for key, pat in (("ez", "zz =="), ("inv", "Ws.INV("), ("ht", "128n")):
            if pat in ty:
                f[key] = v
        ls += [f"{pad}match {cur}:", f"{pad}  case (+{v}, +q{i}):"]
        pad, cur = pad + "    ", f"q{i}"
    if nm == "RM":
        TM = "Gb.TM(pad, List.drop(&2, U32, z, B), z)"
        ia = lambda x: f"Ws.INV.{x}(Rr.mem_floor(pos, seen), 8n, z, I, N, eof, {TM}, Q, St.onto(o, St.onto(done, [])), os, G, pos, s, {f['inv']})"
        ls.append(f"{pad}%Equal.sym(W.Wz, zz, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, k), {f['ez']}) : {LE('U32.to_nat(zbp(_))', 'N')}")
        ls.append(f"{pad}%Equal.sym(Nat, U32.to_nat(Hb.rpos(Ws.srd(s))), Hb.rP(Ws.srd(s)), Hb.ri.P(Ws.srd(s), {ia('R')})) : {LE('_', 'N')}")
        ls.append(f"{pad}PLE(eof, I, N, Hb.rP(Ws.srd(s)), Pk.lenn(z), hE, {ia('P')}, Dc.VB(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), 8n), Nat.add(I, Hb.rP(Ws.srd(s))), Hb.rC(Ws.srd(s)), Hb.rbuf(Ws.srd(s)), Wm.menc(Ws.smod(s)), {TM}, {ia('V')}, {f['ht']}, Hb.ri.c33(Ws.srd(s), {ia('R')})))")
        w(f"def AF.RM(+K: R4.Km, -zz: W.Wz, +from: U32, {EX[nm]}, {CTX}, +hE: {{Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == {T}}}, h: {TY[nm]}{CA})) -> {LE('U32.to_nat(zbp(zz))', 'N')}:\n" + "\n".join(ls) + "\n")
    else:
        ls.append(f"{pad}%Equal.sym(W.Wz, zz, {AT}, {f['ez']}) : {{Sm.atb(_, stop) == {F}}}")
        ls.append(f"{pad}{{==}}")
        w(f"def AF.{nm}(+K: R4.Km, -zz: W.Wz, +from: U32, {EX[nm]}, {CTX}, +stop: U32, h: {TY[nm]}{CA})) -> {{Sm.atb(zz, stop) == {F}}}:\n" + "\n".join(ls) + "\n")
w(f"""def AF(+K: R4.Km, at: Rr.At, -zz: W.Wz, +from: U32, +crc: U32, +cnt: U32, +eof: Bool, {CTX}, +hE: {{Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == {T}}}, +stop: U32, h: R4.RA(K, at, zz, crc, cnt, from, eof, Rr.RGo{{}}, {CA})) -> ATF(at, zz, stop, N):
  match at:
    case Rr.AMem{{+seen}}:
      AF.RM(K, zz, from, crc, cnt, eof, seen, {CA}, hE, h)
    case Rr.ATrl{{}}:
      AF.RT(K, zz, from, crc, cnt, {CA}, stop, h)
    case Rr.AHdr{{}}:
      AF.RH(K, zz, from, False{{}}, {CA}, stop, h)
    case Rr.AFirst{{}}:
      AF.RH(K, zz, from, True{{}}, {CA}, stop, h)
    case Rr.AScan{{+flg, +hp}}:
      AF.RS(K, zz, from, flg, hp, crc, cnt, {CA}, stop, h)
""")
KP = f"+K: R4.Km, +d: Nat, +z: {LU}, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: {LU}, +Wb: {LU}"
KA = "K, d, z, I, N, n, eof, e, lim, Q, out, Wb"
ENVT = "As2.ENV(8n, {==}, z, I, N, n, d, eof, e, lim, Q)"


def bundle(name, params, args, fields):
    w(f"def {name}({params}) -> Data:\n  " + "".join(f"Sigma<&2, &2, {t}, _ => " for _, t in fields[:-1]) + fields[-1][1] + ">" * (len(fields) - 1) + "\n")
    for k, (f, t) in enumerate(fields):
        ls, pad, cur = [], "  ", "x"
        for i in range(min(k + 1, len(fields) - 1)):
            ls += [f"{pad}match {cur}:", f"{pad}  case (+a{i}, +b{i}):"]
            pad, cur = pad + "    ", f"b{i}"
        ls.append(pad + (f"a{k}" if k < len(fields) - 1 else cur))
        w(f"def {name}.{f}({params}, +x: {name}({args})) -> {t}:\n" + "\n".join(ls) + "\n")


HP = f"+d: Nat, +z: {LU}, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +P: Nat, +v: Nat, +base: U32, +stop: U32"
HA = "d, z, I, N, n, eof, e, lim, Q, P, v, base, stop"
w("""# The step
# --------

# the sizes: the view and its place in the input below 2^v bytes, the stop in
# or past the view
""")
bundle("HY", HP, HA, [("env", ENVT), ("cf", "Lr.CF(P, e, lim, Q)"), ("hW", LT("Nat.add(N, 15n)", "Lk.Bd(d)")), ("hNU", LT("Nat.add(N, 1536n)", "Arr.C4.Nat.up(32n, 1n)")),
    ("hK", LT("Nat.add(N, 131072n)", "Arr.C4.Nat.up(32n, 1n)")), ("hv", LT("2n+v", "32n")), ("hB", LT("Nat.add(N, U32.to_nat(base))", "Arr.AR.P2(v)")), ("ht", NLT("U32.to_nat(stop)", "Ta.d8(U32.to_nat(base))"))])
hy = lambda f: f"HY.{f}({HA}, hy)"
SR = "(stop - (base << 3n) : U32)"
w(f"""# the reader's windows, and the bytes put out, as data
type Zf is Data:
  ZM{{os: {LU}, pos: U32, s: Ws.Sp, k: Ws.Sk}}
  ZB{{p: U32, os: {LU}, pos: U32}}

type Od is Data:
  Od{{y: Arr.D.BT, s: U32, l: U32}}

def zd(+x: Zf, +d: Nat, +z: {LU}, +I: Nat, +N: Nat, +n: U32, +e: Nat) -> W.Wz:
  match x:
    case ZM{{+os, +pos, +s, +k}}:
      Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, k)
    case ZB{{+p, +os, +pos}}:
      {AT}

def ocd(+l: List<&2, Od>) -> List<&1, C.Oc>:
  match l:
    case Nil{{}}:
      []
    case Con{{+o, +t}}:
      match o:
        case Od{{+y, +s, +l1}}:
          Con{{C.Oc{{Arr.AR.toArr(y), s, l1}}, ocd(t)}}

def OCE(oc: List<&1, C.Oc>, +W: {LU}, +Wb: {LU}, h: Lr.OU(oc, W, Wb)) -> Sigma<&2, &2, List<&2, Od>, l => {{oc == ocd(l) : List<&1, C.Oc>}}>:
  match oc:
    case Nil{{}}:
      ([], {{==}})
    case Con{{o, t}}:
      match o:
        case C.Oc{{a, +s, +l1}}:
          match h:
            case (+y, +h0):
              match h0:
                case (+ey, +h1):
                  match h1:
                    case (+Y, +h2):
                      match h2:
                        case (+o0, +h3):
                          match h3:
                            case (+W0, +h4):
                              match h4:
                                case (+ea, +h5):
                                  match h5:
                                    case (+x1, +h6):
                                      match h6:
                                        case (+x2, +h7):
                                          match h7:
                                            case (+x3, +h8):
                                              match h8:
                                                case (+x4, +h9):
                                                  OCE1(a, s, l1, t, y, ea, OCE(t, W0, Wb, h9))

def OCE1(-a: Array<U32>, +s: U32, +l1: U32, -t: List<&1, C.Oc>, +y: Arr.D.BT, +ea: {{a == Arr.AR.toArr(y) : Array<U32>}}, r: Sigma<&2, &2, List<&2, Od>, l => {{t == ocd(l) : List<&1, C.Oc>}}>) -> Sigma<&2, &2, List<&2, Od>, l => {{Con{{C.Oc{{a, s, l1}}, t}} == ocd(l) : List<&1, C.Oc>}}>:
  match r:
    case (+l, +et):
      (Con{{Od{{y, s, l1}}, l}}, (%Equal.sym(Array<U32>, a, Arr.AR.toArr(y), ea) : {{Con{{C.Oc{{_, s, l1}}, t}} == Con{{C.Oc{{Arr.AR.toArr(y), s, l1}}, ocd(l)}} : List<&1, C.Oc>}}; %Equal.sym(List<&1, C.Oc>, t, ocd(l), et) : {{Con{{C.Oc{{Arr.AR.toArr(y), s, l1}}, _}} == Con{{C.Oc{{Arr.AR.toArr(y), s, l1}}, ocd(l)}} : List<&1, C.Oc>}}; {{==}}))
""")
ZS = "Sigma<&2, &2, Zf, x => {zz == zd(x, d, z, I, N, n, e) : W.Wz}>"
for nm in TY:
    ls, pad, cur = [], "  ", "h"
    ez = None
    for i, (b, ty) in enumerate(sigma(nm)[:-1]):
        v = b or f"h{i}"
        if "zz ==" in ty:
            ez = v
        ls += [f"{pad}match {cur}:", f"{pad}  case (+{v}, +q{i}):"]
        pad, cur = pad + "    ", f"q{i}"
        if ez:
            break
    ls.append(f"{pad}({'ZM{os, pos, s, k}' if nm == 'RM' else 'ZB{p, os, pos}'}, {ez})")
    w(f"def ZE.{nm}(+K: R4.Km, -zz: W.Wz, +from: U32, {EX[nm]}, {CTX}, h: {TY[nm]}{CA})) -> {ZS}:\n" + "\n".join(ls) + "\n")
w(f"""def ZE(+K: R4.Km, at: Rr.At, -zz: W.Wz, +from: U32, +crc: U32, +cnt: U32, +eof: Bool, {CTX}, h: R4.RA(K, at, zz, crc, cnt, from, eof, Rr.RGo{{}}, {CA})) -> {ZS}:
  match at:
    case Rr.AMem{{+seen}}:
      ZE.RM(K, zz, from, crc, cnt, eof, seen, {CA}, h)
    case Rr.ATrl{{}}:
      ZE.RT(K, zz, from, crc, cnt, {CA}, h)
    case Rr.AHdr{{}}:
      ZE.RH(K, zz, from, False{{}}, {CA}, h)
    case Rr.AFirst{{}}:
      ZE.RH(K, zz, from, True{{}}, {CA}, h)
    case Rr.AScan{{+flg, +hp}}:
      ZE.RS(K, zz, from, flg, hp, crc, cnt, {CA}, h)
""")
CIc = lambda c, G, m: f"Lr.CI({c}, {c}, {c}, {KA}, {G}, {m})"
GO = "Rr.RGo{}"
DNX = f"dn(C.place({CHX('at', GO)}, base), stop)"
SKX = f"stk({CHX('at', GO)})"
w(f"""# a boundary at or past the view's stop: the chain stands at or past the
# input's, or before its view
def DNK(k: Bool, {ALL}, +N: Nat, +v: Nat, +hv: {LT("2n+v", "32n")}, +hB: {LT("Nat.add(N, U32.to_nat(base))", "Arr.AR.P2(v)")}, +stop: U32, +ht: {NLT("U32.to_nat(stop)", "Ta.d8(U32.to_nat(base))")}, +hN: {LE("U32.to_nat(bp)", "N")},
    +h: {{Bool.and(Bool.not(last), U32.is_le({SR}, ((bp << 3n) - bc : U32))) == {T}}}, +ek: {{Nat.is_lt(Ta.d8(U32.to_nat(bp)), U32.to_nat(bc)) == k : Bool}}) -> {{Bool.or(Bool.and(Bool.not(last), U32.is_le(stop, {QQ})), Nat.is_lt(Ta.d8(U32.to_nat(bp)), U32.to_nat(bc))) == {T}}}:
  match k:
    case True{{}}:
      %Equal.sym(Bool, Nat.is_lt(Ta.d8(U32.to_nat(bp)), U32.to_nat(bc)), True{{}}, ek) : {{Bool.or(Bool.and(Bool.not(last), U32.is_le(stop, {QQ})), _) == {T}}}
      Lr.ORT(Bool.and(Bool.not(last), U32.is_le(stop, {QQ})))
    case False{{}}:
      Cs2.ORE(Bool.and(Bool.not(last), U32.is_le(stop, {QQ})), Nat.is_lt(Ta.d8(U32.to_nat(bp)), U32.to_nat(bc)), Arr.BP.and.mk(Bool.not(last), U32.is_le(stop, {QQ}), Arr.BP.and.l(Bool.not(last), U32.is_le({SR}, ((bp << 3n) - bc : U32)), h),
        STOPQ(v, hv, bp, base, bc, stop, Nt.le.lt(Nat.add(U32.to_nat(bp), U32.to_nat(base)), Nat.add(N, U32.to_nat(base)), Arr.AR.P2(v), Nt.add.le.l(U32.to_nat(bp), N, U32.to_nat(base), hN), hB), ek, ht, Arr.BP.and.r(Bool.not(last), U32.is_le({SR}, ((bp << 3n) - bc : U32)), h))))

def DNB(at: Rr.At, ph: W.Ph, {ALL.replace(" -ph: W.Ph,", "")}, +N: Nat, +v: Nat, +hv: {LT("2n+v", "32n")}, +hB: {LT("Nat.add(N, U32.to_nat(base))", "Arr.AR.P2(v)")}, +stop: U32, +ht: {NLT("U32.to_nat(stop)", "Ta.d8(U32.to_nat(base))")}, hf: ATF(at, {WZ}, {SR}, N), +h: {{Sm.atb({WZ}, {SR}) == {T}}}) -> {{Bool.or({DNX}, {SKX}) == {T}}}:
  match at:
    case Rr.AMem{{+seen}}:
      match ph:
        case W.PHead{{}}:
          DNK(Nat.is_lt(Ta.d8(U32.to_nat(bp)), U32.to_nat(bc)), a, bp, n, buf, bc, o, pos, W.PHead{{}}, last, crc, cnt, total, from, eofr, em, oc, base, N, v, hv, hB, stop, ht, hf, h, {{==}})
""" + "".join(f"        case W.{c}:\n          Arr.C1.Bool.clash.ft({{Bool.or(dn(C.place({CHX('Rr.AMem{seen}', GO).replace('ph', v)}, base), stop), stk({CHX('Rr.AMem{seen}', GO).replace('ph', v)})) == {T}}}, h)\n"
    for c, v in (("PFull{q}", "W.PFull{q}"), ("PIn{q}", "W.PIn{q}"), ("PEnd{}", "W.PEnd{}"), ("PHuf{h0}", "W.PHuf{h0}"), ("PSto{l0}", "W.PSto{l0}"))) +
"".join(f"    case Rr.{a}:\n      Arr.C1.Bool.clash.tf({{Bool.or(dn(C.place({CHX(b, GO)}, base), stop), stk({CHX(b, GO)})) == {T}}}, Equal.trans(Bool, True{{}}, Sm.atb({WZ}, {SR}), False{{}}, Equal.sym(Bool, Sm.atb({WZ}, {SR}), True{{}}, h), hf))\n"
    for a, b in (("ATrl{}", "Rr.ATrl{}"), ("AHdr{}", "Rr.AHdr{}"), ("AFirst{}", "Rr.AFirst{}"), ("AScan{+flg, +hp}", "Rr.AScan{flg, hp}"))))
L2 = lambda c: f"Nat.add(Lr.cps({c}), Pk.lenn(G))"
OUTC = lambda c4, c5, c6, m2: f"{{Bool.or(Nat.is_lt(Nat.add({m2}, L), Nat.add(m, {L2(c6)})), Bool.or(dn(C.place({c4}, base), stop), stk({c5}))) == {T}}}"
w(f"""# Exported: what a step from |G| + pos = L bytes put out and measure m gives
def ONR(c: C.Ch, c2: C.Ch, c3: C.Ch, c4: C.Ch, c5: C.Ch, c6: C.Ch, {KP}, +base: U32, +stop: U32, +G: {LU}, +L: Nat, +m: Nat) -> Data:
  Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, Lr.CI(c, c2, c3, {KA}, G, m2), _ => {OUTC("c4", "c5", "c6", "m2")}>>
""")
onr = lambda c: "ONR(" + ", ".join([c] * 6) + f", {KA}, base, stop, G, L, m)"
GOAL = f"{{Bool.or(Nat.is_lt(Nat.add(m2, L), Nat.add(m, Nat.add(f2, Pk.lenn(G)))), b) == {T}}}"
PPR = f"-b: Bool, +m: Nat, +m2: Nat, +L: Nat, +f2: Nat, +G: {LU}"
w(f"""def WFE(-zz: W.Wz, +from: U32, +G: {LU}, +out: {LU}, +d: Nat, +z: {LU}, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, h: Lr.WF(zz, zz, zz, from, G, out, d, z, I, N, n, e, lim)) -> {{from == Ln.wp(zz) : U32}}:
  match h:
    case (+os, +h0):
      match h0:
        case (+x0, +h1):
          match h1:
            case (+x1, +h2):
              match h2:
                case (+ef, +h3):
                  ef

# the measure fell, or the window filled up, or the reader is at a boundary
def PROG(a: Bool, q: Bool, f: Bool, t: Bool, {PPR}, +from: Nat, +lim: Nat, +P: Nat, +eL: {EQN("Nat.add(from, Pk.lenn(G))", "L")}, +hP: {LE("from", "P")}, +hl: {LE("Nat.add(P, 258n)", "lim")}, +hf: {NLT("f2", "from")},
    +ea: {{Nat.is_lt(m2, m) == a : Bool}}, +eq: {{Nat.is_eq(m2, m) == q : Bool}}, +ew: {{Nat.is_lt(lim, Nat.add(f2, 258n)) == f : Bool}}, +et: {{Bool.or(Bool.not(t), b) == {T}}}, +h: {{Bool.or(a, Bool.and(q, Bool.or(f, t))) == {T}}}) -> {GOAL}:
  match a:
    case True{{}}:
      PR1(b, m, m2, L, f2, G, Nt.lt.add2(m2, m, L, Nat.add(f2, Pk.lenn(G)), ea, (%eL : {LE("_", "Nat.add(f2, Pk.lenn(G))")}; Nt.add.le.l(from, f2, Pk.lenn(G), Nt.nlt.le(from, f2, hf)))))
    case False{{}}:
      match q:
        case False{{}}:
          Arr.C1.Bool.clash.ft({GOAL}, h)
        case True{{}}:
          match f:
            case True{{}}:
              PR1(b, m, m2, L, f2, G, (%Equal.sym(Nat, m2, m, Pk.eq.true(m2, m, eq)) : {LT("Nat.add(_, L)", "Nat.add(m, Nat.add(f2, Pk.lenn(G)))")}; Nt.lt.addl(m, L, Nat.add(f2, Pk.lenn(G)), (%eL : {LT("_", "Nat.add(f2, Pk.lenn(G))")}; Nt.lt.add2(from, f2, Pk.lenn(G), Pk.lenn(G), PR2(from, f2, lim, P, hP, hl, ew), Nt.le.refl(Pk.lenn(G)))))))
            case False{{}}:
              match t:
                case True{{}}:
                  (%Equal.sym(Bool, b, True{{}}, et) : {{Bool.or(Nat.is_lt(Nat.add(m2, L), Nat.add(m, Nat.add(f2, Pk.lenn(G)))), _) == {T}}}; Lr.ORT(Nat.is_lt(Nat.add(m2, L), Nat.add(m, Nat.add(f2, Pk.lenn(G))))))
                case False{{}}:
                  Arr.C1.Bool.clash.ft({GOAL}, h)

def PR1(-b: Bool, +h: {LT("Nat.add(m2, L)", "Nat.add(m, Nat.add(f2, Pk.lenn(G)))")}, +m: Nat, +m2: Nat, +L: Nat, +f2: Nat, +G: {LU}) -> {GOAL}:
  Cs2.ORE(Nat.is_lt(Nat.add(m2, L), Nat.add(m, Nat.add(f2, Pk.lenn(G)))), b, h)

def PR2(+from: Nat, +f2: Nat, +lim: Nat, +P: Nat, +hP: {LE("from", "P")}, +hl: {LE("Nat.add(P, 258n)", "lim")}, +ew: {LT("lim", "Nat.add(f2, 258n)")}) -> {LT("from", "f2")}:
  +h1 = Nt.le.lt(Nat.add(P, 258n), lim, Nat.add(f2, 258n), hl, ew)
  Nt.le.lt(from, P, f2, hP, PR3(258n, P, f2, h1))

def PR3(+k: Nat, +a: Nat, +b: Nat, +h: {LT("Nat.add(a, k)", "Nat.add(b, k)")}) -> {LT("a", "b")}:
  Nt.lt.addl.inv(k, a, b, (%Arr.C4.Nat.add_comm(a, k) : {LT("_", "Nat.add(k, b)")}; %Arr.C4.Nat.add_comm(b, k) : {LT("Nat.add(a, k)", "_")}; h))
""".replace("def PR1(-b: Bool, +h: " + LT("Nat.add(m2, L)", "Nat.add(m, Nat.add(f2, Pk.lenn(G)))") + ", +m: Nat, +m2: Nat, +L: Nat, +f2: Nat, +G: " + LU + ")", "def PR1(-b: Bool, +m: Nat, +m2: Nat, +L: Nat, +f2: Nat, +G: " + LU + ", +h: " + LT("Nat.add(m2, L)", "Nat.add(m, Nat.add(f2, Pk.lenn(G)))") + ")"))
RIa = lambda r, G, m: f"R4.RI(K, {r}, d, z, I, N, n, eof, e, lim, Q, {G}, out, {m})"
CSX = lambda r, st, m, fr: f"Ln.CSX(K, {r}, {r}, {r}, {r}, d, z, I, N, n, eof, e, lim, Q, G, out, {st}, {m}, {fr})"
HYP = f"+P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: HY({HA})"
HYa = "P, v, base, stop, hy"
RDX = "Rr.Rd{zz, crc, cnt, total, from, at, eofr, st}"
RDG = RDX.replace("st}", "Rr.RGo{}}")
RDW = lambda st: f"Rr.Rd{{{WZ}, crc, cnt, total, from, at, eofr, {st}}}"
CH = lambda r: f"C.Ch{{{r}, em, oc}}"
GX = f"+G: {LU}, +L: Nat, +m: Nat"
B5 = BR5.replace("+n:", "+n1:")
fx = lambda t: t.replace("n, buf, bc}", "n1, buf, bc}").replace("bp, n, buf", "bp, n1, buf")
DGO = f"Bool.or(dn(C.place({CH(RDW(GO))}, base), stop), stk({CH(RDW(GO))}))"
PLCg = lambda st: f"PLC(at, {st}, {ALLa})"
w(fx(f"""# a step's result: live
def OGL({B5}, {RST}, at: Rr.At, +eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, {KP}, {HYP}, {GX}, +m2: Nat, +from0: U32, +eL: {EQN("Nat.add(U32.to_nat(from0), Pk.lenn(G))", "L")}, +hP: {LE("U32.to_nat(from0)", "P")}, +hp: {NLT("U32.to_nat(pos)", "U32.to_nat(from0)")}, +ra: R4.RA(K, at, {WZ}, crc, cnt, from, eof, Rr.RGo{{}}, d, z, I, N, n, e, lim, Q, G, out, m2),
    +g: {{Sm.PG({RDW(GO)}, lim, {SR}, m2, m) == {T}}}, -ph1: W.Ph, +t: Bool, +eat: {{Sm.atb({WZ}, {SR}) == t : Bool}}, +eph: {{Bool.or(Bool.not(t), {DGO}) == {T}}}) -> {{Bool.or(Nat.is_lt(Nat.add(m2, L), Nat.add(m, Nat.add(U32.to_nat(pos), Pk.lenn(G)))), {DGO}) == {T}}}:
  +efp = WFE({WZ}, from, G, out, d, z, I, N, n, e, lim, Lr.WFL(K, at, {WZ}, from, crc, cnt, eof, d, z, I, N, n, e, lim, Q, G, out, m2, ra))
  PROG(Nat.is_lt(m2, m), Nat.is_eq(m2, m), Nat.is_lt(U32.to_nat(lim), Nat.add(U32.to_nat(pos), 258n)), t, {DGO}, m, m2, L, U32.to_nat(pos), G, U32.to_nat(from0), U32.to_nat(lim), P, eL, hP, Lr.CF.hL(P, e, lim, Q, {hy("cf")}), hp, {{==}}, {{==}}, {{==}}, eph,
    (%eat : {{Bool.or(Nat.is_lt(m2, m), Bool.and(Nat.is_eq(m2, m), Bool.or(Nat.is_lt(U32.to_nat(lim), Nat.add(U32.to_nat(pos), 258n)), _))) == {T}}}; %efp : {{Bool.or(Nat.is_lt(m2, m), Bool.and(Nat.is_eq(m2, m), Bool.or(Nat.is_lt(U32.to_nat(lim), Nat.add(U32.to_nat(_), 258n)), Sm.atb({WZ}, {SR})))) == {T}}}; g))
""".replace(", -ph1: W.Ph", "")))
w(f"""def ATB(t: Bool, at: Rr.At, ph: W.Ph, {BR5}, {RST.replace(" -ph: W.Ph,", "")}, -eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, +N: Nat, +v: Nat, +base: U32, +hv: {LT("2n+v", "32n")}, +hB: {LT("Nat.add(N, U32.to_nat(base))", "Arr.AR.P2(v)")}, +stop: U32, +ht: {NLT("U32.to_nat(stop)", "Ta.d8(U32.to_nat(base))")}, hf: ATF(at, {WZ}, {SR}, N), +et: {{Sm.atb({WZ}, {SR}) == t : Bool}}) -> {{Bool.or(Bool.not(t), Bool.or({DNX}, {SKX})) == {T}}}:
  match t:
    case True{{}}:
      DNB(at, ph, a, bp, n, buf, bc, o, pos, last, crc, cnt, total, from, eofr, em, oc, base, N, v, hv, hB, stop, ht, hf, et)
    case False{{}}:
      {{==}}
""")
ATCT = lambda at, ph: f"Sigma<&2, &2, Bool, t => Sigma<&2, &2, {{Sm.atb({WZ.replace('ph', ph)}, {SR}) == t : Bool}}, _ => {{Bool.or(Bool.not(t), Bool.or({DNX}, {SKX})) == {T}}}>>".replace("from, at, eofr", "from, " + at + ", eofr").replace("pos, ph, last", "pos, " + ph + ", last")
w(f"""def ATC(at: Rr.At, ph: W.Ph, {BR5}, {RST.replace(" -ph: W.Ph,", "")}, -eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, +N: Nat, +v: Nat, +base: U32, +hv: {LT("2n+v", "32n")}, +hB: {LT("Nat.add(N, U32.to_nat(base))", "Arr.AR.P2(v)")}, +stop: U32, +ht: {NLT("U32.to_nat(stop)", "Ta.d8(U32.to_nat(base))")}, hf: ATF(at, {WZ}, {SR}, N)) -> {ATCT("at", "ph")}:
  match at:
    case Rr.AMem{{+seen}}:
      match ph:
        case W.PHead{{}}:
          (Bool.and(Bool.not(last), U32.is_le({SR}, ((bp << 3n) - bc : U32))), ({{==}}, ATB(Bool.and(Bool.not(last), U32.is_le({SR}, ((bp << 3n) - bc : U32))), Rr.AMem{{seen}}, W.PHead{{}}, a, bp, n, buf, bc, {REST.replace("ph, ", "")}, eofr, em, oc, N, v, base, hv, hB, stop, ht, hf, {{==}})))
""" + "".join(f"        case W.{c}:\n          (False{{}}, ({{==}}, {{==}}))\n" for c in ("PFull{q}", "PIn{q}", "PEnd{}", "PHuf{h0}", "PSto{l0}"))
+ "".join(f"    case Rr.{a}:\n      (False{{}}, (hf, {{==}}))\n" for a in ("ATrl{}", "AHdr{}", "AFirst{}", "AScan{+flg, +hp}")))
BADS = [x for x in STS if x != "RGo{}"]
w(f"""# a step's result, from a window of at most P bytes
def ONG(r: Rr.Rd, +em: U32, -oc: List<&1, C.Oc>, {KP}, {HYP}, {GX}, +from0: U32, +hem: {NLT("U32.to_nat(from0)", "U32.to_nat(em)")}, +eL: {EQN("Nat.add(U32.to_nat(from0), Pk.lenn(G))", "L")}, +hP: {LE("U32.to_nat(from0)", "P")}, +ho: Lr.OUP(U32.to_nat(em), oc, out, G, Wb), h: {CSX("r", SR, "m", "from0")}) -> {onr(CH("r"))}:
  match h:
    case (+h0, +hp):
      match h0:
        case (+m2, +h1):
          match h1:
            case (+ri, +h2):
              match h2:
                case (+nf, +gp):
                  ONG1(r, em, oc, {KA}, {HYa}, G, L, m, from0, hem, eL, hP, ho, hp, m2, ri, gp)

def ONG1(r: Rr.Rd, +em: U32, -oc: List<&1, C.Oc>, {KP}, {HYP}, {GX}, +from0: U32, +hem: {NLT("U32.to_nat(from0)", "U32.to_nat(em)")}, +eL: {EQN("Nat.add(U32.to_nat(from0), Pk.lenn(G))", "L")}, +hP: {LE("U32.to_nat(from0)", "P")}, +ho: Lr.OUP(U32.to_nat(em), oc, out, G, Wb), +hp: {NLT("U32.to_nat(Ln.rpos(r))", "U32.to_nat(from0)")}, +m2: Nat, +ri: {RIa("r", "G", "m2")}, +gp: {{Cs2.gp(r, lim, {SR}, m2, m) == {T}}}) -> {onr(CH("r"))}:
  match r:
    case Rr.Rd{{zz, +crc, +cnt, +total, +from, at, +eofr, st}}:
      match zz:
        case W.Wz{{br, o, +pos, ph, +last}}:
          match br:
            case D.Br{{a, +bp, +n1, +buf, +bc}}:
              ONG2(a, bp, n1, buf, bc, {REST}, at, eofr, st, em, oc, {KA}, {HYa}, G, L, m, from0, hem, eL, hP, ho, hp, m2, ri, gp)
""")
GOALG = lambda at: f"{{Bool.or(Nat.is_lt(Nat.add(m2, L), Nat.add(m, Nat.add(U32.to_nat(pos), Pk.lenn(G)))), {DGO.replace('from, at, eofr', 'from, ' + at + ', eofr')}) == {T}}}"
RDA = lambda at: f"Rr.Rd{{{WZ}, crc, cnt, total, from, {at}, eofr, Rr.RGo{{}}}}"
GPT = lambda at: f"{{Cs2.gp({RDA(at)}, lim, {SR}, m2, m) == {T}}}"
RAT = lambda at: f"R4.RA(K, {at}, {WZ}, crc, cnt, from, eof, Rr.RGo{{}}, d, z, I, N, n, e, lim, Q, G, out, m2)"
OGH = f"+eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, {KP}, {HYP}, {GX}, +m2: Nat, +from0: U32, +eL: {EQN('Nat.add(U32.to_nat(from0), Pk.lenn(G))', 'L')}, +hP: {LE('U32.to_nat(from0)', 'P')}, +hp: {NLT('U32.to_nat(pos)', 'U32.to_nat(from0)')}"
OGA = f"eofr, em, oc, {KA}, {HYa}, G, L, m, m2, from0, eL, hP, hp"
PPA = PP("Lr.pa(p)", GO)
R_ = RST.replace("-ph", "ph")
w(fx(f"""def OGR({B5}, {R_}, at: Rr.At, {OGH}, ri: {RIa(RDW(GO), "G", "m2")}, +gp: {GPT("at")}) -> {GOALG("at")}:
  match ri:
    case (+ef, +r1):
      match r1:
        case (+sk, +ra):
          OGQ(a, bp, n, buf, bc, {REST}, at, {OGA}, ra, gp, Lr.PA(at))

def OGQ({B5}, {R_}, -at: Rr.At, {OGH}, +ra: {RAT("at")}, +gp: {GPT("at")}, pp: Sigma<&2, &2, Lr.Pl, p => {{at == Lr.pa(p) : Rr.At}}>) -> {GOALG("at")}:
  match pp:
    case (+p, +ep):
      %Equal.sym(Rr.At, at, Lr.pa(p), ep) : {GOALG("_")}
      OGP(a, bp, n, buf, bc, {REST}, p, {OGA}, (%ep : {RAT("_")}; ra), (%ep : {GPT("_")}; gp))

def OGP({B5}, {R_}, +p: Lr.Pl, {OGH}, +ra: {RAT("Lr.pa(p)")}, +gp: {GPT("Lr.pa(p)")}) -> {GOALG("Lr.pa(p)")}:
  OGP1(a, bp, n, buf, bc, {REST}, p, {OGA}, ra, gp, ATC(Lr.pa(p), ph, a, bp, n, buf, bc, {REST.replace("ph, ", "")}, eofr, em, oc, N, v, base, {hy("hv")}, {hy("hB")}, stop, {hy("ht")},
       AF(K, Lr.pa(p), {WZ}, from, crc, cnt, eof, d, z, I, N, n_, e, lim, Q, G, out, m2, ENV.hE(d_), {SR}, ra)))

def OGP1({B5}, {RST}, +p: Lr.Pl, {OGH}, +ra: {RAT("Lr.pa(p)")}, +gp: {GPT("Lr.pa(p)")}, at: Sigma<&2, &2, Bool, t => Sigma<&2, &2, {{Sm.atb({WZ}, {SR}) == t : Bool}}, _ => {{Bool.or(Bool.not(t), {DGO.replace("from, at, eofr", "from, Lr.pa(p), eofr")}) == {T}}}>>) -> {GOALG("Lr.pa(p)")}:
  match at:
    case (+t, +h0):
      match h0:
        case (+eat, +eph):
          OGL(a, bp, n, buf, bc, {REST}, Lr.pa(p), {OGA}, ra, gp, t, eat, eph)
""").replace("N, n_, e", "N, n, e").replace("ENV.hE(d_)", f"ENV.hE(z, I, N, n, d, eof, e, lim, Q, {hy('env')})"))
w("")
w(fx(f"""def ONG2({B5}, {R_}, at: Rr.At, +eofr: Bool, st: Rr.Rs, +em: U32, -oc: List<&1, C.Oc>, {KP}, {HYP}, {GX}, +from0: U32, +hem: {NLT("U32.to_nat(from0)", "U32.to_nat(em)")}, +eL: {EQN("Nat.add(U32.to_nat(from0), Pk.lenn(G))", "L")}, +hP: {LE("U32.to_nat(from0)", "P")}, +ho: Lr.OUP(U32.to_nat(em), oc, out, G, Wb), +hp: {NLT("U32.to_nat(pos)", "U32.to_nat(from0)")}, +m2: Nat, +ri: {RIa(RDW("st"), "G", "m2")}, +gp: {{Cs2.gp({RDW("st")}, lim, {SR}, m2, m) == {T}}}) -> {onr(CH(RDW("st")))}:
  match st:
    case Rr.RGo{{}}:
      (m2, ((ri, (Nt.le.nlt(U32.to_nat(em), U32.to_nat(pos), Nt.le.trans(U32.to_nat(em), U32.to_nat(from0), U32.to_nat(pos), Nt.nlt.le(U32.to_nat(em), U32.to_nat(from0), hem), Nt.nlt.le(U32.to_nat(from0), U32.to_nat(pos), hp))), ho)), OGR(a, bp, n, buf, bc, {REST}, at, eofr, em, oc, {KA}, {HYa}, G, L, m, m2, from0, eL, hP, hp, ri, gp)))
""" + "".join(f"""    case Rr.{b}:
      (m2, ((ri, (Nt.le.nlt(U32.to_nat(em), U32.to_nat(pos), Nt.le.trans(U32.to_nat(em), U32.to_nat(from0), U32.to_nat(pos), Nt.nlt.le(U32.to_nat(em), U32.to_nat(from0), hem), Nt.nlt.le(U32.to_nat(from0), U32.to_nat(pos), hp))), ho)), (%Equal.sym(C.Pp, C.place({CHX("at", "Rr." + b)}, base), {PP("at", "Rr." + b)}, PLC(at, Rr.{b}, {ALLa})) : {{Bool.or(Nat.is_lt(Nat.add(m2, L), Nat.add(m, Nat.add(U32.to_nat(pos), Pk.lenn(G)))), Bool.or(dn(_, stop), stk({CHX("at", "Rr." + b)}))) == {T}}}; Lr.ORT(Nat.is_lt(Nat.add(m2, L), Nat.add(m, Nat.add(U32.to_nat(pos), Pk.lenn(G))))))))
""" for b in BADS)))
ZC = "zd(x, d, z, I, N, n, e)"
CH0 = lambda zz, at, oc: f"C.Ch{{Rr.Rd{{{zz}, crc, cnt, total, from, {at}, eofr, Rr.RGo{{}}}}, em, {oc}}}"
CHZ = CH0(ZC, "Lr.pa(p)", "ocd(ol)")
ON = lambda c: f"C.on({c}, lim, {SR})"
ONS0 = lambda c: f"Sigma<&2, &2, {LU}, G => {onr(ON(c))}>"
RAZ = lambda zz, at, G="G": f"R4.RA(K, {at}, {zz}, crc, cnt, from, eof, Rr.RGo{{}}, d, z, I, N, n, e, lim, Q, {G}, out, m)"
RDP = "+crc: U32, +cnt: U32, +total: U32, +from: U32"
write(sys.argv[1])
