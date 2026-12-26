# python3 gen_lvx.py > lvx.bend
# Liveness (S6, source_ends; xgs 22): the 48-bit lemma. Every entry of a
# block table's fast table (hft's FTt) has extra-bit fields within DEFLATE's:
# a literal/length table's (e >> 13) & 7 <= 5, a distance table's
# (e >> 20) & 15 <= 13 (the miss 2^31 has 0 in both). The fill part is
# lvt.bend's (TNB's induction over flF / stF / ffill) with lvt's ok(e)
# replaced by xk(kd, e); the payloads' fields are checked by computation
# over the 286 literal/length and 30 distance symbols (rich_of is constant
# past them). So a symbol takes at most 15 + 5 + 15 + 13 = 48 bits.
import os, re
here = os.path.dirname(os.path.abspath(__file__))
lvt = open(os.path.join(here, "lvt.bend")).read()
fill = lvt[lvt.index("# The fill\n"):lvt.index("# Exported: every entry")]
fill = fill.replace("ok(", "xk(kd, ")
fill = fill.replace("def HIT(c: Bool, +v: U32", "def HIT(c: Bool, +kd: D.Tk, +v: U32")
fill = fill.replace("HIT(Ft.hitf(Q, r, L, 0n, idx), v, x, hv, hok)", "HIT(Ft.hitf(Q, r, L, 0n, idx), kd, v, x, hv, hok)")
fill = fill.replace("OKV(kd, hb, 1n+m, lU, iU, ev, ec)", "XKV(kd, hb, 1n+m, lU, iU, ev, ec)")
fill = fill.replace("(+kd: D.Tk, +hb: {blk(kd)", "(+kd: D.Tk, +hb: {Lv.blk(kd)").replace(", +hb: {blk(kd)", ", +hb: {Lv.blk(kd)")
tnb = lvt[lvt.index("# Exported: every entry"):lvt.index("# Exported: ffz's TG")]
tnb = tnb.replace("ok(", "xk(kd, ").replace("OKM(kd, hb)", "XKM(kd)").replace("{blk(kd)", "{Lv.blk(kd)")
tnb = tnb.replace("def TNB(", "def TNX(").replace("is ok\n", "is within the extra-bit fields\n")
tgo = lvt[lvt.index("# Exported: ffz's TG"):]
body = tgo[tgo.index("  +A6 ="):]
last = body.rstrip("\n").split("\n")[-1]
body = "\n".join(body.rstrip("\n").split("\n")[:-1])

def isT(x): return "{" + x + " == True{} : Bool}"
def eq(a, b, t): return "{" + a + " == " + b + " : " + t + "}"

def enum(name, pred, rich, N, doc):
    P = lambda j: f"{pred}(D.rich({rich}, U32.from_nat({j})))"
    return f'''# {doc}
def {name}(m: Nat, +j: Nat) -> Bool:
  match m:
    case 0n:
      True{{}}
    case 1n+(+p):
      Bool.and({P('j')}, {name}(p, 1n+j))

def {name}.at(m: Nat, +j: Nat, +h: {isT(f'{name}(m, j)')}, k: Nat, +hk: {isT('Nat.is_lt(k, m)')}) -> {isT(P('Nat.add(k, j)'))}:
  match m k:
    case 0n 0n:
      Nt.clash.ft({isT(P('Nat.add(0n, j)'))}, hk)
    case 0n 1n+(+q):
      Nt.clash.ft({isT(P('Nat.add(1n+q, j)'))}, hk)
    case 1n+(+p) 0n:
      Arr.BP.and.l({P('j')}, {name}(p, 1n+j), h)
    case 1n+(+p) 1n+(+q):
      Equal.trans(Bool, {P('Nat.add(1n+q, j)')}, {P('Nat.add(q, 1n+j)')}, True{{}}, Equal.cong(Nat, Bool, z => {P('z')}, 1n+Nat.add(q, j), Nat.add(q, 1n+j), Equal.sym(Nat, Nat.add(q, 1n+j), 1n+Nat.add(q, j), Arr.C4.Nat.add_succ(q, j))), {name}.at(p, 1n+j, Arr.BP.and.r({P('j')}, {name}(p, 1n+j), h), q, hk))

# checked by computation
def {name}.ok() -> {isT(f'{name}({N}n, 0n)')}:
  {{==}}

# at a U32 below {N}
def {name}.u(+iU: U32, +hk: {isT(f'Nat.is_lt(U32.to_nat(iU), {N}n)')}) -> {isT(f'{pred}(D.rich({rich}, iU))')}:
  +k = U32.to_nat(iU)
  +e1 : {eq('U32.from_nat(Nat.add(k, 0n))', 'iU', 'U32')} = Equal.trans(U32, U32.from_nat(Nat.add(k, 0n)), U32.from_nat(k), iU, Equal.cong(Nat, U32, z => U32.from_nat(z), Nat.add(k, 0n), k, Arr.C4.Nat.add_zero(k)), Nt.fn.tn(iU))
  Equal.trans(Bool, {pred}(D.rich({rich}, iU)), {P('Nat.add(k, 0n)')}, True{{}}, Equal.cong(U32, Bool, z => {pred}(D.rich({rich}, z)), iU, U32.from_nat(Nat.add(k, 0n)), Equal.sym(U32, U32.from_nat(Nat.add(k, 0n)), iU, e1)), {name}.at({N}n, 0n, {name}.ok(), k, hk))
'''

XL = "(4096 .|. (D.b2u(U32.is_eq(iU, 284)) << 13n) .|. (D.len_extra((iU - 257 : U32)) << 9n) .|. D.len_base((iU - 257 : U32)) : U32)"
XD = "(D.dist_base(iU) .|. (D.dist_extra(iU) << 16n) : U32)"

o = []
o.append('''# Liveness (S6, source_ends; xgs 22): the 48-bit lemma. Every entry of a
# block table's fast table (hft's FTt for KL, KF or KD) has its extra-bit
# field within DEFLATE's: a literal/length table's (e >> 13) & 7 <= 5, a
# distance table's (e >> 20) & 15 <= 13 (the miss 2^31 has 0 in both); and
# so has a symbol the canonical walk gives (rich: (v >> 9) & 7 <= 5, and a
# distance's v >> 16 <= 13 when v < 2^20). The fill is lvt.bend's (TNB's
# induction) with ok(e) replaced by xk(kd, e); the payloads' fields are
# checked by computation over the 286 literal/length and 30 distance
# symbols (rich_of is constant past them). So a symbol (a code, a length's
# extra bits, a distance code and its extra bits) takes at most 15 + 5 +
# 15 + 13 = 48 bits.
# python3 gen_lvx.py > lvx.bend
import Base
import ./spec.bend as S
import ./hmath.bend as H
import ./hbits.bend as B
import ./hcnt.bend as K
import ./henc.bend as E
import ./hdec.bend as W
import ./hft.bend as Ft
import ./hrich.bend as Hr
import ./hblock.bend as Hb
import ./fsym.bend as Fs
import ./rbits.bend as RB
import ./lvt.bend as Lv
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/amod.bend as Am
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/nat.bend as Nt
import ../deflate.bend as D

# The fields
# ----------
# a fast entry's: a length's extra bits, a distance's
def xlen(+e: U32) -> Bool:
  Nat.is_lt(U32.to_nat(U32.and(U32.shrn(e, 13n), 7)), 6n)

def xdst(+e: U32) -> Bool:
  Nat.is_lt(U32.to_nat(U32.and(U32.shrn(e, 20n), 15)), 14n)

def xl(+dist: Bool, +e: U32) -> Bool:
  match dist:
    case False{}:
      xlen(e)
    case True{}:
      xdst(e)

# a table kind's (the code-length code's: none)
def xk(+kd: D.Tk, +e: U32) -> Bool:
  match kd:
    case D.KP{}:
      True{}
    case D.KL{}:
      xlen(e)
    case D.KF{}:
      xlen(e)
    case D.KD{}:
      xdst(e)

# a payload's (rich): a length's, a distance's in the fast entry, a
# distance's as the checked step reads it
def plen(+R: U32) -> Bool:
  Nat.is_lt(U32.to_nat(U32.and(U32.shrn(R, 9n), 7)), 6n)

def pdf(+R: U32) -> Bool:
  Nat.is_lt(U32.to_nat(U32.and(U32.shrn(R, 16n), 15)), 14n)

def pds(+R: U32) -> Bool:
  Nat.is_lt(U32.to_nat(U32.shrn(R, 16n)), 14n)

# The payloads, by computation
# ----------------------------
''')
o.append(enum("ENL", "plen", "False{}", 286, "the literal/length symbols below m + j from j: plen"))
o.append("\n")
o.append(enum("END", "pdf", "True{}", 30, "the distance symbols: pdf"))
o.append("\n")
o.append(enum("ENS", "pds", "True{}", 30, "the distance symbols: pds"))
o.append(f'''
# past the symbols rich_of is constant
def PK2(b1: Bool, b2: Bool, +a: U32, +x: U32, +h1: {isT('Bool.not(b1)')}, +h2: {isT('Bool.not(b2)')}) -> {eq('D.pick(b1, a, D.pick(b2, x, 16385))', '16385', 'U32')}:
  match b1 b2:
    case False{{}} False{{}}:
      {{==}}
    case True{{}} b:
      Nt.clash.ft({eq('D.pick(True{}, a, D.pick(b, x, 16385))', '16385', 'U32')}, h1)
    case False{{}} True{{}}:
      Nt.clash.ft({eq('D.pick(False{}, a, D.pick(True{}, x, 16385))', '16385', 'U32')}, h2)

def PK1(b1: Bool, +x: U32, +h1: {isT('Bool.not(b1)')}) -> {eq('D.pick(b1, x, 1048576)', '1048576', 'U32')}:
  match b1:
    case False{{}}:
      {{==}}
    case True{{}}:
      Nt.clash.ft({eq('D.pick(True{}, x, 1048576)', '1048576', 'U32')}, h1)

# a U32 at or past N, as U32.is_lt says
def UGE(+iU: U32, +N: U32, +h: {eq('Nat.is_lt(U32.to_nat(iU), U32.to_nat(N))', 'False{}', 'Bool')}) -> {isT('Bool.not(U32.is_lt(iU, N))')}:
  Equal.cong(Bool, Bool, z => Bool.not(z), U32.is_lt(iU, N), False{{}}, Equal.trans(Bool, U32.is_lt(iU, N), Nat.is_lt(U32.to_nat(iU), U32.to_nat(N)), False{{}}, Arr.AR.u32.lt(iU, N), h))

# k >= 286 is >= 257
def GE2(c: Bool, +k: Nat, +ec: {eq('Nat.is_lt(k, 257n)', 'c', 'Bool')}, +h: {eq('Nat.is_lt(k, 286n)', 'False{}', 'Bool')}) -> {eq('Nat.is_lt(k, 257n)', 'False{}', 'Bool')}:
  match c:
    case False{{}}:
      ec
    case True{{}}:
      Nt.clash.ft({eq('Nat.is_lt(k, 257n)', 'False{}', 'Bool')}, Equal.trans(Bool, False{{}}, Nat.is_lt(k, 286n), True{{}}, Equal.sym(Bool, Nat.is_lt(k, 286n), False{{}}, h), Nt.lt.le2(k, 257n, 286n, ec, {{==}})))

# a literal/length symbol's length field
def RLc(c: Bool, +iU: U32, +ec: {eq('Nat.is_lt(U32.to_nat(iU), 286n)', 'c', 'Bool')}) -> {isT('plen(D.rich(False{}, iU))')}:
  match c:
    case True{{}}:
      ENL.u(iU, ec)
    case False{{}}:
      +k = U32.to_nat(iU)
      +h286 = UGE(iU, 286, ec)
      +h257 = UGE(iU, 257, GE2(Nat.is_lt(k, 257n), k, {{==}}, ec))
      +q : {eq('D.rich_of(False{}, iU)', '16385', 'U32')} = PK2(U32.is_lt(iU, 257), U32.is_lt(iU, 286), iU, {XL}, h257, h286)
      Equal.trans(Bool, plen(U32.and(D.rich_of(False{{}}, iU), 67108863)), plen(U32.and(16385, 67108863)), True{{}}, Equal.cong(U32, Bool, z => plen(U32.and(z, 67108863)), D.rich_of(False{{}}, iU), 16385, q), {{==}})

def RL(+iU: U32) -> {isT('plen(D.rich(False{}, iU))')}:
  RLc(Nat.is_lt(U32.to_nat(iU), 286n), iU, {{==}})

# a distance symbol's fast field
def RDFc(c: Bool, +iU: U32, +ec: {eq('Nat.is_lt(U32.to_nat(iU), 30n)', 'c', 'Bool')}) -> {isT('pdf(D.rich(True{}, iU))')}:
  match c:
    case True{{}}:
      END.u(iU, ec)
    case False{{}}:
      +q : {eq('D.rich_of(True{}, iU)', '1048576', 'U32')} = PK1(U32.is_lt(iU, 30), {XD}, UGE(iU, 30, ec))
      Equal.trans(Bool, pdf(U32.and(D.rich_of(True{{}}, iU), 67108863)), pdf(U32.and(1048576, 67108863)), True{{}}, Equal.cong(U32, Bool, z => pdf(U32.and(z, 67108863)), D.rich_of(True{{}}, iU), 1048576, q), {{==}})

def RDF(+iU: U32) -> {isT('pdf(D.rich(True{}, iU))')}:
  RDFc(Nat.is_lt(U32.to_nat(iU), 30n), iU, {{==}})

# Exported: a distance symbol the checked step takes (below 2^20) has at
# most 13 extra bits
def RDSc(c: Bool, +iU: U32, +ec: {eq('Nat.is_lt(U32.to_nat(iU), 30n)', 'c', 'Bool')}, +h: {isT('U32.is_lt(D.rich(True{}, iU), 1048576)')}) -> {isT('pds(D.rich(True{}, iU))')}:
  match c:
    case True{{}}:
      ENS.u(iU, ec)
    case False{{}}:
      +q : {eq('D.rich_of(True{}, iU)', '1048576', 'U32')} = PK1(U32.is_lt(iU, 30), {XD}, UGE(iU, 30, ec))
      +h2 : {isT('U32.is_lt(U32.and(1048576, 67108863), 1048576)')} = Equal.trans(Bool, U32.is_lt(U32.and(1048576, 67108863), 1048576), U32.is_lt(U32.and(D.rich_of(True{{}}, iU), 67108863), 1048576), True{{}}, Equal.cong(U32, Bool, z => U32.is_lt(U32.and(z, 67108863), 1048576), 1048576, D.rich_of(True{{}}, iU), Equal.sym(U32, D.rich_of(True{{}}, iU), 1048576, q)), h)
      Nt.clash.ft({isT('pds(D.rich(True{}, iU))')}, h2)

def RDS(+iU: U32, +h: {isT('U32.is_lt(D.rich(True{}, iU), 1048576)')}) -> {isT('pds(D.rich(True{}, iU))')}:
  RDSc(Nat.is_lt(U32.to_nat(iU), 30n), iU, {{==}}, h)

# The entries
# -----------
# (R << 4 | lU) >> 13 is R >> 9, >> 20 is R >> 16
def SH(+R: U32, +lU: U32, +a: Nat, +hR: {isT('Nat.is_lt(U32.to_nat(R), S.p2(26n))')}, +hl: {isT('Nat.is_lt(U32.to_nat(lU), S.p2(4n))')}) -> {eq('U32.shrn(U32.or(U32.shln(R, 4n), lU), Nat.add(a, 4n))', 'U32.shrn(R, a)', 'U32')}:
  +e = U32.or(U32.shln(R, 4n), lU)
  Equal.trans(U32, U32.shrn(e, Nat.add(a, 4n)), U32.shrn(U32.shrn(e, 4n), a), U32.shrn(R, a), Equal.sym(U32, U32.shrn(U32.shrn(e, 4n), a), U32.shrn(e, Nat.add(a, 4n)), RB.shrn.add(e, 4n, a)), Equal.cong(U32, U32, z => U32.shrn(z, a), U32.shrn(e, 4n), R, Hr.ent.pay(R, lU, hR, hl)))

def XEL(+R: U32, +lU: U32, +hR: {isT('Nat.is_lt(U32.to_nat(R), S.p2(26n))')}, +hl: {isT('Nat.is_lt(U32.to_nat(lU), S.p2(4n))')}, +hp: {isT('plen(R)')}) -> {isT('xlen(U32.or(U32.shln(R, 4n), lU))')}:
  +e = U32.or(U32.shln(R, 4n), lU)
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32.and(U32.shrn(e, Nat.add(9n, 4n)), 7)), 6n), plen(R), True{{}}, Equal.cong(U32, Bool, z => Nat.is_lt(U32.to_nat(U32.and(z, 7)), 6n), U32.shrn(e, Nat.add(9n, 4n)), U32.shrn(R, 9n), SH(R, lU, 9n, hR, hl)), hp)

def XED(+R: U32, +lU: U32, +hR: {isT('Nat.is_lt(U32.to_nat(R), S.p2(26n))')}, +hl: {isT('Nat.is_lt(U32.to_nat(lU), S.p2(4n))')}, +hp: {isT('pdf(R)')}) -> {isT('xdst(U32.or(U32.shln(R, 4n), lU))')}:
  +e = U32.or(U32.shln(R, 4n), lU)
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32.and(U32.shrn(e, Nat.add(16n, 4n)), 15)), 14n), pdf(R), True{{}}, Equal.cong(U32, Bool, z => Nat.is_lt(U32.to_nat(U32.and(z, 15)), 14n), U32.shrn(e, Nat.add(16n, 4n)), U32.shrn(R, 16n), SH(R, lU, 16n, hR, hl)), hp)

# the miss is within
def XKM(+kd: D.Tk) -> {isT('xk(kd, D.tk_miss(kd))')}:
  match kd:
    case D.KP{{}}:
      {{==}}
    case D.KL{{}}:
      {{==}}
    case D.KF{{}}:
      {{==}}
    case D.KD{{}}:
      {{==}}

# a block entry with a length below 16 is within
def XKL(+kd: D.Tk, +lU: U32, +iU: U32, +hl: {isT('Nat.is_lt(U32.to_nat(lU), S.p2(4n))')}) -> {isT('xk(kd, Ft.fv(kd, lU, iU))')}:
  match kd:
    case D.KP{{}}:
      {{==}}
    case D.KL{{}}:
      XEL(D.rich(False{{}}, iU), lU, Hr.R.lt(False{{}}, iU), hl, RL(iU))
    case D.KF{{}}:
      XEL(D.rich(False{{}}, iU), lU, Hr.R.lt(False{{}}, iU), hl, RL(iU))
    case D.KD{{}}:
      XED(D.rich(True{{}}, iU), lU, Hr.R.lt(True{{}}, iU), hl, RDF(iU))

# the entry of a length the table takes is within
def XKV(+kd: D.Tk, +hb: {isT('Lv.blk(kd)')}, +h: Nat, +lU: U32, +iU: U32, +ev: {eq('U32.to_nat(lU)', 'h', 'Nat')}, +hv: {isT('Ft.lv9(kd, h)')}) -> {isT('xk(kd, Ft.fv(kd, lU, iU))')}:
  +hL = Ft.LVlt(kd, h, hv)
  +hl : {isT('Nat.is_lt(U32.to_nat(lU), S.p2(4n))')} = Equal.trans(Bool, Nat.is_lt(U32.to_nat(lU), 16n), Nat.is_lt(h, 16n), True{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 16n), U32.to_nat(lU), h, ev), Arr.BP.lt.trans(h, 1n+Ft.Rt(kd), 16n, hL, Ft.rt16(kd)))
  XKL(kd, lU, iU, hl)

''')
o.append(fill)
o.append(tnb)
o.append(f'''# a block kind's field is the table's (literal/length or distance)
def XLit(b: Bool, +e: U32, +h: {isT('xk(D.tk_lit(b), e)')}) -> {isT('xlen(e)')}:
  match b:
    case True{{}}:
      h
    case False{{}}:
      h

def XO(dist: Bool, +nU: U32, +e: U32, +h: {isT('xk(D.tk_of(dist, nU), e)')}) -> {isT('xl(dist, e)')}:
  match dist:
    case True{{}}:
      h
    case False{{}}:
      XLit(U32.is_eq(nU, 288), e, h)

# Exported: lvt's TGO with the extra-bit field: rich_build's fast table
# holds at any index an entry that is ok and within xl(dist, ..)
def TGX(+dl: Nat, +Lt: Arr.D.BT, +l: List<&2, Nat>, +nU: U32, +Q: Nat, +hQ: {eq('S.p2(15n)', 'Q', 'Nat')}, +ht: {isT('Hb.tbv(dl, Lt, l, nU, Q)')}, +dist: Bool, +b: U32) -> Sigma<&2, &2, U32, e => Sigma<&2, &2, {eq('Array.get(U32, Fs.FA(Lt, l, nU, dist), b)', '(Fs.FA(Lt, l, nU, dist), e)', 'Array<U32> & U32')}, _ => Sigma<&2, &2, {isT('Lv.ok(e)')}, _ => {isT('xl(dist, e)')}>>>:
''')
body2 = body.replace("Am.GET(", "Am.GET(").replace("TNB(kd, blk.of(dist, nU)", "TNB(kd, blk.of(dist, nU)")
o.append(body2 + "\n")
# the last line: (at, (GET, TNB(..))) -> (at, (GET, (Lv.TNB(..), XO(.., TNX(..)))))
m = re.match(r"(\s*)\(Arr\.AR\.A\.at\(Ft\.Rt\(kd\), Ft\.FTt\(kd, l, dl, Lt\), U32\.to_nat\(j\)\), \((Am\.GET\(.*\)), TNB\((.*)\)\)\)$", last)
assert m, last
at = "Arr.AR.A.at(Ft.Rt(kd), Ft.FTt(kd, l, dl, Lt), U32.to_nat(j))"
tnbargs = m.group(3).replace("blk.of(", "Lv.blk.of(")
o.append(f"{m.group(1)}({at}, ({m.group(2)}, (Lv.TNB({tnbargs}), XO(dist, nU, {at}, TNX({tnbargs})))))\n")
print("".join(o).rstrip("\n"))
