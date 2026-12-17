# Generates fsym.bend: python3 gen_fsym.py > fsym.bend (run from this
# directory)
from gen_lib import *
o = []
w = o.append
w('''# One symbol of the fast loop (fast.bend): what a table entry says (LIT,
# EOBT, LENT, DIST: fz_look and fz_dent on an entry, in the payload's
# terms), and what the tables hold for a code the buffer starts with (TE).
import Base
import ./spec.bend as S
import ./stream.bend as St
import ./rbits.bend as RB
import ./hbits.bend as B
import ./hcnt.bend as K
import ./hdec.bend as W
import ./htab.bend as T
import ./hft.bend as Ft
import ./hdcd.bend as Hc
import ./hrich.bend as Hr
import ./tables.bend as Tb
import ./reader.bend as Rd
import ./hblock.bend as Hb
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../fast.bend as F
import ../deflate.bend as D

# Comparisons by shifts
# ---------------------

def HZ(+x: U32, +k: Nat, +h: {U32.shrn(x, k) == 0 : U32}) -> {Nat.is_lt(U32.to_nat(x), S.p2(k)) == True{} : Bool}:
''')
N = "Nat"; U = "U32"; BO = "Bool"
X = "U32.to_nat(x)"
lsb = f"S.val(B.lsb(k, {X}))"
w(schain(N, X, [(f"Ft.DEC(k, {X})", f"Nat.add(W.U(k, W.hj(k, {X})), {lsb})"),
    ("<" + cong(N, N, f"z => Nat.add(W.U(k, z), {lsb})", "U32.to_nat(U32.shrn(x, k))", f"W.hj(k, {X})", "W.shrn.hj(x, k)"), f"Nat.add(W.U(k, U32.to_nat(U32.shrn(x, k))), {lsb})"),
    (cong(U, N, f"z => Nat.add(W.U(k, U32.to_nat(z)), {lsb})", "U32.shrn(x, k)", "0", "h"), f"Nat.add(W.U(k, 0n), {lsb})"),
    (cong(N, N, f"z => Nat.add(z, {lsb})", "W.U(k, 0n)", "0n", "Ft.up0(k)"), lsb)]).replace("  Equal.trans", "  +e = Equal.trans", 1))
w(f'''
  Nt.lt.rw({X}, {lsb}, S.p2(k), e, Hc.VLT(k, {X}))

# K is 2^k
def KP(+k: Nat, +KK: U32, +hk: {lt("k", "32n")}, +hK: {eq("U32.shln(1, k)", "KK", U)}) -> {eq("U32.to_nat(KK)", "S.p2(k)", N)}:
  {chain(N, "U32.to_nat(KK)", ("<" + cong(U, N, "z => U32.to_nat(z)", "U32.shln(1, k)", "KK", "hK"), "U32.to_nat(U32.shln(1, k))"), ("Ft.pwv(k, hk)", "Arr.AR.P2(k)"), ("<B.p2.P2(k)", "S.p2(k)"))}

def ULT(+x: U32, +k: Nat, +KK: U32, +hk: {lt("k", "32n")}, +hK: {eq("U32.shln(1, k)", "KK", U)}, +h: {eq("U32.shrn(x, k)", "0", U)}) -> {eq("U32.is_lt(x, KK)", "True{}", BO)}:
  {chain(BO, "U32.is_lt(x, KK)", ("Arr.AR.u32.lt(x, KK)", "Nat.is_lt(U32.to_nat(x), U32.to_nat(KK))"), (cong(N, BO, "z => Nat.is_lt(U32.to_nat(x), z)", "U32.to_nat(KK)", "S.p2(k)", "KP(k, KK, hk, hK)"), "Nat.is_lt(U32.to_nat(x), S.p2(k))"), ("HZ(x, k, h)", "True{}"))}

def UGE.c(c: Bool, +x: U32, +k: Nat, +KK: U32, +hk: {lt("k", "32n")}, +hK: {eq("U32.shln(1, k)", "KK", U)}, +h: {eq("U32.is_eq(U32.shrn(x, k), 0)", "False{}", BO)}, +e: {eq("U32.is_lt(x, KK)", "c", BO)}) -> {eq("U32.is_lt(x, KK)", "False{}", BO)}:
  match c:
    case False{{}}:
      e
    case True{{}}:
      +hx = {chain(BO, "Nat.is_lt(U32.to_nat(x), S.p2(k))", ("<" + cong(N, BO, "z => Nat.is_lt(U32.to_nat(x), z)", "U32.to_nat(KK)", "S.p2(k)", "KP(k, KK, hk, hK)"), "Nat.is_lt(U32.to_nat(x), U32.to_nat(KK))"), ("<Arr.AR.u32.lt(x, KK)", "U32.is_lt(x, KK)"), ("e", "True{}"))}
      +e0 = Nt.uinj(U32.shrn(x, k), 0, {chain(N, "U32.to_nat(U32.shrn(x, k))", ("W.shrn.hj(x, k)", "W.hj(k, U32.to_nat(x))"), ("Hc.HJZ(k, U32.to_nat(x), k, hx, NS(k))", "0n"))})
      Nt.clash.ft({eq("U32.is_lt(x, KK)", "False{}", BO)}, {chain(BO, "False{}", ("<h", "U32.is_eq(U32.shrn(x, k), 0)"), (cong(U, BO, "z => U32.is_eq(z, 0)", "U32.shrn(x, k)", "0", "e0"), "True{}"))})

def UGE(+x: U32, +k: Nat, +KK: U32, +hk: {lt("k", "32n")}, +hK: {eq("U32.shln(1, k)", "KK", U)}, +h: {eq("U32.is_eq(U32.shrn(x, k), 0)", "False{}", BO)}) -> {eq("U32.is_lt(x, KK)", "False{}", BO)}:
  UGE.c(U32.is_lt(x, KK), x, k, KK, hk, hK, h, {{==}})
''')
# NS before UGE.c
i = next(i for i, s in enumerate(o) if "def UGE.c" in s)
o[i] = o[i].replace("def UGE.c", '''def NS(k: Nat) -> {Nat.is_lt(k, k) == False{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      NS(p)

def UGE.c''', 1)
w('''
# Entries
# -------
# the entry of payload R for a code of lU bits
def EN(+R: U32, +lU: U32) -> U32:
  U32.or(U32.shln(R, 4n), lU)
''')
hR = lambda R: lt(f"U32.to_nat({R})", "S.p2(26n)")
hl4 = lt("U32.to_nat(lU)", "S.p2(4n)")
E = lambda R: f"EN({R}, lU)"
EH = f"+R: U32, +lU: U32, +hR: {hR('R')}, +hl: {hl4}"
for nm, k, j in (("E12", 12, 8), ("E13", 13, 9), ("E17", 17, 13), ("E20", 20, 16), ("E24", 24, 20)):
    w(f'''def {nm}({EH}) -> {eq(f"U32.shrn({E('R')}, {k}n)", f"U32.shrn(R, {j}n)", U)}:
  {chain(U, f"U32.shrn({E('R')}, {k}n)", (f"<RB.shrn.add({E('R')}, 4n, {j}n)", f"U32.shrn(U32.shrn({E('R')}, 4n), {j}n)"), (cong(U, U, f"z => U32.shrn(z, {j}n)", f"U32.shrn({E('R')}, 4n)", "R", "Hr.ent.pay(R, lU, hR, hl)"), f"U32.shrn(R, {j}n)"))}
''')
w(f'''# an entry is no miss
def EHIT({EH}) -> {eq(f"U32.is_lt({E('R')}, 2147483648)", "True{}", BO)}:
  ULT({E('R')}, 31n, 2147483648, {{==}}, {{==}}, Hr.ent.hit(R, lU, hR, hl))

# the fast loop's hits: an entry of a payload below 2^13 (the end of
# block, a length), below 2^20 (a distance)
def LHIT({EH}, +h13: {eq("U32.shrn(R, 13n)", "0", U)}) -> {eq(f"U32.is_lt({E('R')}, 131072)", "True{}", BO)}:
  ULT({E('R')}, 17n, 131072, {{==}}, {{==}}, {chain(U, f"U32.shrn({E('R')}, 17n)", ("E17(R, lU, hR, hl)", "U32.shrn(R, 13n)"), ("h13", "0"))})
def DHIT({EH}, +h20: {eq("U32.shrn(R, 20n)", "0", U)}) -> {eq(f"U32.is_lt({E('R')}, 16777216)", "True{}", BO)}:
  ULT({E('R')}, 24n, 16777216, {{==}}, {{==}}, {chain(U, f"U32.shrn({E('R')}, 24n)", ("E24(R, lU, hR, hl)", "U32.shrn(R, 20n)"), ("h20", "0"))})

# x below 2^k is its low k bits
def ANDS(+k: Nat, +x: U32, +hk: {lt("k", "17n")}, +h: {lt("U32.to_nat(x)", "S.p2(k)")}) -> {eq("U32.and(x, Rd.mask(k))", "x", U)}:
  Nt.uinj(U32.and(x, Rd.mask(k)), x, {chain(N, "U32.to_nat(U32.and(x, Rd.mask(k)))", ("Rd.tk.val(k, x, hk)", "S.val(S.bitsn(k, x))"), (cong(LB, N, "z => S.val(z)", "S.bitsn(k, x)", "B.lsb(k, U32.to_nat(x))", "B.bitsn.lsb(k, x)"), "S.val(B.lsb(k, U32.to_nat(x)))"), ("Ft.VL(k, U32.to_nat(x), h)", "U32.to_nat(x)"))})

# k bits read as x's are x
def BITV(+k: Nat, +v: U32, +x: U32, +hk: {lt("k", "17n")}, +h: {lt("U32.to_nat(x)", "S.p2(k)")}, +e: {eq("S.bitsn(k, v)", "S.bitsn(k, x)", LB)}) -> {eq("U32.and(v, Rd.mask(k))", "x", U)}:
  Nt.uinj(U32.and(v, Rd.mask(k)), x, {chain(N, "U32.to_nat(U32.and(v, Rd.mask(k)))", ("Rd.tk.val(k, v, hk)", "S.val(S.bitsn(k, v))"), (cong(LB, N, "z => S.val(z)", "S.bitsn(k, v)", "S.bitsn(k, x)", "e"), "S.val(S.bitsn(k, x))"), (cong(LB, N, "z => S.val(z)", "S.bitsn(k, x)", "B.lsb(k, U32.to_nat(x))", "B.bitsn.lsb(k, x)"), "S.val(B.lsb(k, U32.to_nat(x)))"), ("Ft.VL(k, U32.to_nat(x), h)", "U32.to_nat(x)"))})
''')
exec(open("gen_fsym2.py").read())
exec(open("gen_fsym3.py").read())
import mbparam
print(mbparam.generic(mbparam.prog("".join(o), "fsym.bend"), "fsym.bend"), end="")
