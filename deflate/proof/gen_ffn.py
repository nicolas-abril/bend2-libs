# python3 gen_ffn.py > ffn.bend
# Liveness (S6, source_ends; xgs 21): ffl's fl_loop turns with progress
# (ffm's FZWP for the fast loop, ffq's CPQ / DPQ for the slow steps).
SUB = {
  "@CY@": "Fc.cy(d, rs, E)",
  "@A@": "Arr.AR.toArr(Pk.packr(d, rs))",
  "@F1@": "Fs.FA(Lt1, l1, nU1, False{})",
  "@F2@": "Fs.FA(Lt2, l2, nU2, True{})",
  "@H1@": "Hb.RHF(Lt1, l1, nU1, False{})",
  "@H2@": "Hb.RHF(Lt2, l2, nU2, True{})",
  "@HS@": "D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}",
  "@AR@": "Arr.AR.toArr(K.Cz(l1)), Arr.AR.toArr(T.SY(l1)), Arr.AR.toArr(K.Cz(l2)), Arr.AR.toArr(T.SY(l2))",
  "@G@": "+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +mb: U32",
  "@GA@": "d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, Q, hQ, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, mb",
  "@GS@": "d, hd, dE, hdE, rs, hl, n, hn, E, hEd",
  "@T1@": "dl1, Lt1, l1, nU1, Q, hQ, ht1",
  "@T2@": "dl2, Lt2, l2, nU2, ht2",
  "@LB@": "List<&2, Bool>",
  "@U@": "Arr.C4.Nat.up(32n, 1n)",
}
def R(s):
    for k, v in SUB.items():
        s = s.replace(k, v)
    return s
def isT(x): return "{" + x + " == True{} : Bool}"
def isF(x): return "{" + x + " == False{} : Bool}"
def eq(a, b, t): return "{" + a + " == " + b + " : " + t + "}"
def LR(r): return f"S.blen(Hb.rview(rs, E, {r}))"
def LC(r): return f"S.blen(Hb.rview(@CY@, E, {r}))"
def POTT(L, left, f): return isF(f"Nat.is_lt({L}, Nat.add(Fz.N52({left}), Nat.add({f}, 200n)))")
def CD(r, out, cap, pos, done): return f"D.Cd{{D.Inf{{Hb.BR(d, rs, n, {r}), {out}, {cap}, {pos}, last}}, @HS@, {done}}}"
def HPm(pos, KK): return eq(f"U32.to_nat({pos})", f"Nat.add(B0, {KK})", "Nat")
def HKm(KK, c): return isT(f"Nat.is_lt({KK}, 1n+Fm.W7({c}))")
def HWm(pos, LL): return isT(f"Nat.is_lt(Nat.add(U32.to_nat({pos}), Fm.W7({LL})), @U@)")
def INV(pos, c, LL, KK="KK"): return f"+B0: Nat, +KK: Nat, +hp: {HPm(pos, KK)}, +hKK: {HKm(KK, c)}, +hW: {HWm(pos, LL)}"
INVA = "B0, KK, hp, hKK, hW"
o = []
P = lambda s: o.append(R(s))
STP = "-d: Nat, -rs: List<&2, U32>, -n: U32, -E: Nat, -lit: D.Huf, -dst: D.Huf, -last: Bool, -f: Nat, -L0: Nat, -B0: Nat, -Sb: Nat"
FRP = "-d: Nat, -rs: List<&2, U32>, -n: U32, -E: Nat, -lit: D.Huf, -dst: D.Huf, -last: Bool, -L0: Nat, -B0: Nat, -Sb: Nat"
CDL = "D.Cd{D.Inf{Hb.BR(d, rs, n, r), out, cap, pos, last}, D.Hs{lit, dst}, done}"
W0LA = HWm("X", "j").replace("U32.to_nat(X)", "x")
W0LB = HWm("X", "0n").replace("U32.to_nat(X)", "x")
P(f'''# Liveness (S6, source_ends; xgs 21): ffl's turns (F.fl_loop) with
# progress, by ffm's FZWP (the fast loop) and ffq's CPQ / DPQ (the slow
# steps): from pos B0, fl_loop puts out KK bytes, KK <= 766 c for the c
# bits it takes, as long as pos + 766 left stays below 2^32 (a turn's
# symbols are at most its left, and the slow step after a stop one more).
# python3 gen_ffn.py > ffn.bend
import Base
import ./spec.bend as S
import ./reader.bend as Rd
import ./hcnt.bend as K
import ./htab.bend as T
import ./hblock.bend as Hb
import ./fsym.bend as Fs
import ./fview.bend as Fv
import ./fviewc.bend as Fc
import ./sv6.bend as V6
import ./sf5.bend as F5
import ./ffz.bend as Fz
import ./ffl.bend as Ffl
import ./ffq.bend as Ffq
import ./ffm.bend as Fm
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/amod.bend as Am
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../fast.bend as F
import ../deflate.bend as D

# Numbers
# -------
# no room needed for symbols past the end
def W0L(+x: Nat, +j: Nat, +h: {W0LA}) -> {W0LB}:
  Nt.le.lt(Nat.add(x, Fm.W7(0n)), Nat.add(x, Fm.W7(j)), @U@, Nt.add.le.r(x, Fm.W7(0n), Fm.W7(j), {{==}}), h)

# the fast loop's bytes after the turn's: from B0, KK + KK2 bytes
def COMBp(+B0: Nat, +KK: Nat, +KK2: Nat, +Bs: Nat, +x: Nat, +h1: {eq('Bs', 'Nat.add(B0, KK)', 'Nat')}, +h2: {eq('x', 'Nat.add(Bs, KK2)', 'Nat')}) -> {eq('x', 'Nat.add(B0, Nat.add(KK, KK2))', 'Nat')}:
  Equal.trans(Nat, x, Nat.add(Bs, KK2), Nat.add(B0, Nat.add(KK, KK2)), h2, Equal.trans(Nat, Nat.add(Bs, KK2), Nat.add(Nat.add(B0, KK), KK2), Nat.add(B0, Nat.add(KK, KK2)), Equal.cong(Nat, Nat, z => Nat.add(z, KK2), Bs, Nat.add(B0, KK), h1), Fv.aas(B0, KK, KK2)))

def COMBk(+KK: Nat, +KK2: Nat, +ca: Nat, +c: Nat, +h1: {HKm('KK', 'ca')}, +h2: {HKm('KK2', 'c')}) -> {HKm('Nat.add(KK, KK2)', 'Nat.add(ca, c)')}:
  Nt.le.rwb(Nat.add(KK, KK2), Nat.add(Fm.W7(ca), Fm.W7(c)), Fm.W7(Nat.add(ca, c)), Equal.sym(Nat, Fm.W7(Nat.add(ca, c)), Nat.add(Fm.W7(ca), Fm.W7(c)), Fm.W7A(ca, c)), Nt.add.le(KK, KK2, Fm.W7(ca), Fm.W7(c), h1, h2))

# The 48-bit budget (lvx): Sb bits for the symbols, 48 a symbol
# a slow step of c <= K bits paid from its budget
def SPAY(+ca: Nat, +c: Nat, +K: Nat, +Y: Nat, +Sb: Nat, +hc: {isT('Nat.is_lt(c, 1n+K)')}, +hS: {isT('Nat.is_lt(Nat.add(ca, Nat.add(K, Y)), 1n+Sb)')}) -> {isT('Nat.is_lt(Nat.add(Nat.add(ca, c), Y), 1n+Sb)')}:
  +h1 : {isT('Nat.is_lt(Nat.add(ca, Nat.add(c, Y)), 1n+Nat.add(ca, Nat.add(K, Y)))')} = Nt.add.le(ca, Nat.add(c, Y), ca, Nat.add(K, Y), Nt.le.refl(ca), Nt.add.le(c, Y, K, Y, hc, Nt.le.refl(Y)))
  Nt.le.rw(Nat.add(Nat.add(ca, c), Y), Nat.add(ca, Nat.add(c, Y)), Sb, Fv.aas(ca, c, Y), Nt.le.trans(Nat.add(ca, Nat.add(c, Y)), Nat.add(ca, Nat.add(K, Y)), Sb, h1, hS))

# the fast loop's c bits (c + Y <= M of its own budget M) after ca
def CMB(+ca: Nat, +c: Nat, +Y: Nat, +M: Nat, +Sb: Nat, +h1: {isT('Nat.is_lt(Nat.add(c, Y), 1n+M)')}, +h2: {isT('Nat.is_lt(Nat.add(ca, M), 1n+Sb)')}) -> {isT('Nat.is_lt(Nat.add(Nat.add(ca, c), Y), 1n+Sb)')}:
  Nt.le.rw(Nat.add(Nat.add(ca, c), Y), Nat.add(ca, Nat.add(c, Y)), Sb, Fv.aas(ca, c, Y), Nt.le.trans(Nat.add(ca, Nat.add(c, Y)), Nat.add(ca, M), Sb, Nt.add.le.r(ca, Nat.add(c, Y), M, h1), h2))

# no symbols left to pay for
def DROP(+ca: Nat, +X: Nat, +Sb: Nat, +h: {isT('Nat.is_lt(Nat.add(ca, Fm.N48(X)), 1n+Sb)')}) -> {isT('Nat.is_lt(Nat.add(ca, Fm.N48(0n)), 1n+Sb)')}:
  Nt.le.trans(Nat.add(ca, Fm.N48(0n)), Nat.add(ca, Fm.N48(X)), Sb, Nt.add.le.r(ca, Fm.N48(0n), Fm.N48(X), {{==}}), h)

# the bits taken are within the budget
def CUT(+c: Nat, +Y: Nat, +Sb: Nat, +h: {isT('Nat.is_lt(Nat.add(c, Y), 1n+Sb)')}) -> {isT('Nat.is_lt(c, 1n+Sb)')}:
  Nt.le.trans(c, Nat.add(c, Y), Sb, Nt.le.addr(c, Y), h)

# States and results
# ------------------
# ffl's ST with progress from pos B0
type STQ<{STP}, -x: F.Fl> is Type:
  TP{{+r: Hb.RS, out: Array<U32>, +cap: U32, +pos: U32, +done: Bool, +left: Nat, +c: Nat, +hi: {isT('Hb.rinv(r)')}, +hL: {eq('Nat.add(c, ' + LR('r') + ')', 'L0', 'Nat')}, +hR: {POTT(LR('r'), 'left', 'Ffl.N80(f)')}, +hs: {isT('Nat.is_lt(Nat.add(c, Fm.N48(left)), 1n+Sb)')}, +KK: Nat, +hp: {HPm('pos', 'KK')}, +hK: {HKm('KK', 'c')}, +hW: {HWm('pos', 'left')}, he: {eq('x', 'F.Fl{' + CDL + ', left}', 'F.Fl')}}}
  TB{{-br: D.Br, out: Array<U32>, +pos: U32, +left: Nat, he: {eq('x', 'F.Fl{D.bad(br, out, pos, lit, dst, last), left}', 'F.Fl')}}}

def STQ.tr({STP}, -x: F.Fl, -y: F.Fl, +q: {eq('x', 'y', 'F.Fl')}, h: STQ<d, rs, n, E, lit, dst, last, f, L0, B0, Sb, y>) -> STQ<d, rs, n, E, lit, dst, last, f, L0, B0, Sb, x>:
  match h:
    case TP{{+r, out, +cap, +pos, +done, +left, +c, +hi, +hL, +hR, +hs, +KK, +hp, +hK, +hW, he}}:
      TP{{r, out, cap, pos, done, left, c, hi, hL, hR, hs, KK, hp, hK, hW, Equal.trans(F.Fl, x, y, F.Fl{{{CDL}, left}}, q, he)}}
    case TB{{br, out, +pos, +left, he}}:
      TB{{br, out, pos, left, Equal.trans(F.Fl, x, y, F.Fl{{D.bad(br, out, pos, lit, dst, last), left}}, q, he)}}

# Exported: ffl's FR with progress: fl_loop's end, bad, or a plain reader
# c bits on, pos B0 + KK, KK <= 766 c
type FRQ<{FRP}, -x: D.Cd> is Type:
  NBad{{-br: D.Br, out: Array<U32>, +pos: U32, he: {eq('x', 'D.bad(br, out, pos, lit, dst, last)', 'D.Cd')}}}
  NOk{{+r: Hb.RS, out: Array<U32>, +cap: U32, +pos: U32, +done: Bool, +c: Nat, +hi: {isT('Hb.rinv(r)')}, +hL: {eq('Nat.add(c, ' + LR('r') + ')', 'L0', 'Nat')}, +KK: Nat, +hp: {HPm('pos', 'KK')}, +hK: {HKm('KK', 'c')}, +hs: {isT('Nat.is_lt(c, 1n+Sb)')}, he: {eq('x', CDL, 'D.Cd')}}}

def FRQ.tr({FRP}, -x: D.Cd, -y: D.Cd, +q: {eq('x', 'y', 'D.Cd')}, h: FRQ<d, rs, n, E, lit, dst, last, L0, B0, Sb, y>) -> FRQ<d, rs, n, E, lit, dst, last, L0, B0, Sb, x>:
  match h:
    case NBad{{br, out, +pos, he}}:
      NBad{{br, out, pos, Equal.trans(D.Cd, x, y, D.bad(br, out, pos, lit, dst, last), q, he)}}
    case NOk{{+r, out, +cap, +pos, +done, +c, +hi, +hL, +KK, +hp, +hK, +hs, he}}:
      NOk{{r, out, cap, pos, done, c, hi, hL, KK, hp, hK, hs, Equal.trans(D.Cd, x, y, {CDL}, q, he)}}
''')
STG = "@G@, +g: Nat, +L0: Nat, +cap: U32, +last: Bool, +Sb: Nat"
STGA = "@GA@, g, L0, cap, last, Sb"
ST_ = lambda x: f"STQ<d, rs, n, E, @H1@, @H2@, last, g, L0, B0, Sb, {x}>"
P(f'''
# The slow steps
# --------------
# a slow step's end (ffq's SRQ): bad, or a plain reader c (1 <= c <= K <=
# 80) bits on and k (< 767) bytes on
def SLOW({STG}, +ca: Nat, +Lb: Nat, +hA: {eq('Nat.add(ca, Lb)', 'L0', 'Nat')}, +left: Nat, +K: Nat, +hK: {isT('Nat.is_lt(K, 1n+80n)')}, +hR: {isF('Nat.is_lt(Lb, Nat.add(Fz.N52(left), Nat.add(Nat.add(80n, Ffl.N80(g)), 200n)))')}, +hS: {isT('Nat.is_lt(Nat.add(ca, Nat.add(K, Fm.N48(left))), 1n+Sb)')}, -out0: Array<U32>, +pos0: U32, {INV('pos0', 'ca', '1n+left')}, -y: D.Cd, sr: Ffq.SRQ<d, rs, n, E, Lb, K, out0, pos0, @H1@, @H2@, last, y>) -> {ST_('F.Fl{y, left}')}:
  match sr:
    case Ffq.QBad{{br, out, he}}:
      TB{{br, out, pos0, left, Equal.cong(D.Cd, F.Fl, z => F.Fl{{z, left}}, y, D.bad(br, out, pos0, @H1@, @H2@, last), he)}}
    case Ffq.QOk{{+r, out, +cap2, +pos, +done, +c, +hi, +hc, +hL, +h1, +k, +hk, +hpk, he}}:
      +hL2 : {eq('Nat.add(Nat.add(ca, c), ' + LR('r') + ')', 'L0', 'Nat')} = Equal.trans(Nat, Nat.add(Nat.add(ca, c), {LR('r')}), Nat.add(ca, Nat.add(c, {LR('r')})), L0, Fv.aas(ca, c, {LR('r')}), Equal.trans(Nat, Nat.add(ca, Nat.add(c, {LR('r')})), Nat.add(ca, Lb), L0, Equal.cong(Nat, Nat, z => Nat.add(ca, z), Nat.add(c, {LR('r')}), Lb, hL), hA))
      TP{{r, out, cap2, pos, done, left, Nat.add(ca, c), hi, hL2, Ffl.POT(c, {LR('r')}, Lb, Fz.N52(left), Ffl.N80(g), hL, Nt.le.trans(c, K, 80n, hc, hK), hR), SPAY(ca, c, K, Fm.N48(left), Sb, hc, hS), Nat.add(KK, U32.to_nat(k)), Fm.NPOS(pos0, k, pos, B0, KK, left, hpk, hp, hk, hW), Fm.STEP(KK, U32.to_nat(k), ca, c, hKK, hk, h1), Fm.NROOM(pos0, k, pos, left, hpk, hk, hW), Equal.cong(D.Cd, F.Fl, z => F.Fl{{z, left}}, y, {CD('r', 'out', 'cap2', 'pos', 'done')}, he)}}
''')
# the stops, one def each
H0 = lambda: f"""      +hP = Ffl.POT(0n, {LR('r')}, {LR('r')}, Fz.N52(left), Ffl.N80(g), {{{{==}}}}, {{{{==}}}}, hR)
      +h0 : {POTT(LR('r'), '0n', 'Ffl.N80(g)')} = Ffl.LESS({LR('r')}, Nat.add(Ffl.N80(g), 200n), Nat.add(Fz.N52(left), Nat.add(Ffl.N80(g), 200n)), hP, Nt.le.addl(Fz.N52(left), Nat.add(Ffl.N80(g), 200n)))
      +h200 = Ffl.LESS({LR('r')}, 200n, Nat.add(Ffl.N80(g), 200n), h0, Nt.le.addl(Ffl.N80(g), 200n))
""".replace("{{", "{").replace("}}", "}")
SBY = {"0": "Fm.N48(left)", "1": "Fm.N48(left)", "2": "Fm.N48(1n+left)", "3": "Nat.add(28n, Fm.N48(left))"}
HSB = lambda s, ca="ca": isT(f"Nat.is_lt(Nat.add({ca}, {SBY[s]}), 1n+Sb)")
OXSH = lambda s, LL, extra: f"def OXS{s}({STG}, +ca: Nat, +left: Nat, +r: Hb.RS, +hi: {isT('Hb.rinv(r)')}, +hA: {eq('Nat.add(ca, ' + LR('r') + ')', 'L0', 'Nat')}, +hR: {isF('Nat.is_lt(' + LR('r') + ', Nat.add(Fz.N52(left), Nat.add(Nat.add(80n, Ffl.N80(g)), 200n)))')}, +hS: {HSB(s)}, out: Array<U32>, +pos: U32, +len: U32, {INV('pos', 'ca', LL)}{extra}) -> {ST_(f'F.fl_stop({s}, Hb.BR(d, rs, n, r), Arr.AR.toArr(K.Cz(l1)), Arr.AR.toArr(T.SY(l1)), @F1@, Arr.AR.toArr(K.Cz(l2)), Arr.AR.toArr(T.SY(l2)), @F2@, out, cap, pos, len, last, left, mb)')}:\n"
HLN = ", +hln: " + isT("Nat.is_lt(U32.to_nat(len), 767n)")
P(f'''
# The loop's exits
# ----------------
# fl_stop on the plain reader: 0 / 1 end the run (no symbols left), 2 a
# code step, 3 a distance (ffq's CPQ / DPQ)
''' + OXSH("0", "left", "") + H0() + f'''      TP{{r, out, cap, pos, False{{}}, 0n, ca, hi, hA, h0, DROP(ca, left, Sb, hS), KK, hp, hKK, W0L(U32.to_nat(pos), left, hW), {{==}}}}

''' + OXSH("1", "left", "") + H0() + f'''      TP{{r, out, cap, pos, True{{}}, 0n, ca, hi, hA, h0, DROP(ca, left, Sb, hS), KK, hp, hKK, W0L(U32.to_nat(pos), left, hW), {{==}}}}

''' + OXSH("2", "1n+left", "") + H0() + f'''      SLOW({STGA}, ca, {LR('r')}, hA, left, 48n, {{==}}, hR, hS, out, pos, {INVA}, D.code_stepc(D.Inf{{Hb.BR(d, rs, n, r), out, cap, pos, last}}, @HS@, mb), Ffq.CPQ(@GS@, @T1@, @T2@, r, hi, Ffl.LESS({LR('r')}, 180n, 200n, h200, {{==}}), out, cap, pos, last, mb))

''' + OXSH("3", "1n+left", HLN) + H0() + f'''      SLOW({STGA}, ca, {LR('r')}, hA, left, 28n, {{==}}, hR, hS, out, pos, {INVA}, D.dist_symc(D.huf_rdec(Hb.BR(d, rs, n, r), @H2@, True{{}}), @H1@, out, cap, pos, len, last, mb), Ffq.DPQ(@GS@, Q, hQ, @T2@, r, hi, Ffl.LESS({LR('r')}, 156n, 200n, h200, {{==}}), @H1@, out, cap, pos, len, hln, last, mb))
''')
for s, LL, extra, ea in (("0", "left", "", ""), ("1", "left", "", ""), ("2", "1n+left", "", ""), ("3", "1n+left", HLN, ", hln")):
    P(f'''
# the plain reader fl_out leaves (fviewc's OUTc), then fl_stop {s}
def OX{s}({STG}, +ca: Nat, +ip: U32, +lo: U32, +hi: U32, +bc: U32, out: Array<U32>, +pos: U32, +len: U32, +left: Nat, +V2: @LB@, +hA: {eq('Nat.add(ca, S.blen(V2))', 'L0', 'Nat')}, +hR: {isF('Nat.is_lt(S.blen(V2), Nat.add(Fz.N52(left), Nat.add(Nat.add(80n, Ffl.N80(g)), 200n)))')}, +hS: {HSB(s)}, {INV('pos', 'ca', LL)}{extra}, +ox: Sigma<&2, &2, Nat, P => Sigma<&2, &2, {eq('U32.to_nat((U32.shln(ip, 2n) - Fv.kO(bc) : U32))', 'P', 'Nat')}, _ => Sigma<&2, &2, {eq('U32.shrn(U32.and(lo, Rd.mask(U32.to_nat(Fv.rO(bc)))), U32.to_nat(Fv.rO(bc)))', '0', 'U32')}, _ => Sigma<&2, &2, {isT('Nat.is_lt(U32.to_nat(Fv.rO(bc)), 32n)')}, _ => {eq('S.app(S.bitsn(U32.to_nat(Fv.rO(bc)), U32.and(lo, Rd.mask(U32.to_nat(Fv.rO(bc))))), Fv.byt(@CY@, E, P))', 'V2', '@LB@')}>>>>) -> {ST_('F.fl_out(F.Fe{F.Fz{@A@, ip, lo, hi, bc, @F1@, @F2@, out, pos, ' + s + ', len}, left}, @AR@, n, cap, last, mb)')}:
  match ox:
    case (+P, +r1):
      match r1:
        case (+q1, +r2):
          match r2:
            case (+q2, +r3):
              match r3:
                case (+q3, +q4):
                  +r : Hb.RS = Hb.RS{{(U32.shln(ip, 2n) - Fv.kO(bc) : U32), U32.and(lo, Rd.mask(U32.to_nat(Fv.rO(bc)))), Fv.rO(bc), P, U32.to_nat(Fv.rO(bc))}}
                  +hi = Hb.ri.mk(r, q1, {{==}}, q2, Nt.lt.succ(U32.to_nat(Fv.rO(bc)), 32n, q3))
                  +eL : {eq(LR('r'), 'S.blen(V2)', 'Nat')} = Equal.trans(Nat, {LR('r')}, {LC('r')}, S.blen(V2), Ffl.VXL(rs, @CY@, E, r), Equal.cong(@LB@, Nat, z => S.blen(z), Hb.rview(@CY@, E, r), V2, q4))
                  +hA2 : {eq('Nat.add(ca, ' + LR('r') + ')', 'L0', 'Nat')} = Equal.trans(Nat, Nat.add(ca, {LR('r')}), Nat.add(ca, S.blen(V2)), L0, Equal.cong(Nat, Nat, z => Nat.add(ca, z), {LR('r')}, S.blen(V2), eL), hA)
                  +hR2 : {isF('Nat.is_lt(' + LR('r') + ', Nat.add(Fz.N52(left), Nat.add(Nat.add(80n, Ffl.N80(g)), 200n)))')} = Equal.trans(Bool, Nat.is_lt({LR('r')}, Nat.add(Fz.N52(left), Nat.add(Nat.add(80n, Ffl.N80(g)), 200n))), Nat.is_lt(S.blen(V2), Nat.add(Fz.N52(left), Nat.add(Nat.add(80n, Ffl.N80(g)), 200n))), False{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.add(Fz.N52(left), Nat.add(Nat.add(80n, Ffl.N80(g)), 200n))), {LR('r')}, S.blen(V2), eL), hR)
                  OXS{s}({STGA}, ca, left, r, hi, hA2, hR2, hS, F.wipe(out, pos), pos, len, {INVA}{ea})
''')
P(f'''
# the loop's result (ffm's ZWP from the turn's pos0, a view of length Lc =
# ca's complement)
def EXW({STG}, +q: Nat, +ca: Nat, +V: @LB@, +hA: {eq('Nat.add(ca, S.blen(V))', 'L0', 'Nat')}, +hR: {isF('Nat.is_lt(S.blen(V), Nat.add(Fz.N52(1n+q), Nat.add(Nat.add(80n, Ffl.N80(g)), 200n)))')}, +hS: {isT('Nat.is_lt(Nat.add(ca, Fm.N48(1n+q)), 1n+Sb)')}, +pos0: U32, +B0: Nat, +KK: Nat, +hp: {HPm('pos0', 'KK')}, +hKK: {HKm('KK', 'ca')}, -x: F.Fe, w: Fm.ZWP<d, rs, E, V, @F1@, @F2@, Fz.N52(1n+q), Fm.N48(1n+q), U32.to_nat(pos0), x>) -> {ST_('F.fl_out(x, @AR@, n, cap, last, mb)')}:
  match w:
''')
SBW = {"W0": "Fm.N48(0n)", "W1": "Fm.N48(left)", "W2": "Fm.N48(1n+left)", "W3": "Nat.add(28n, Fm.N48(left))"}
for name, s, left in (("W0", "0", False), ("W1", "1", True), ("W2", "2", True), ("W3", "3", True)):
    lf = "+left, " if left else ""
    lv = "left" if left else "0n"
    hb = ", +hln" if name == "W3" else ""
    ha = ", hln" if name == "W3" else ""
    fe = f"F.Fe{{F.Fz{{@A@, ip, lo, hi, bc, @F1@, @F2@, out, pos, {s}, len}}, {lv}}}"
    P(f'''    case Fm.{name}{{+ip, +lo, +hi, +bc, out, +pos, +len, {lf}+V2, +c, +hc, +hs, +hL, +hw, +KK2, +hp2, +hK2, +hW2{hb}, he}}:
      +hA2 : {eq('Nat.add(Nat.add(ca, c), S.blen(V2))', 'L0', 'Nat')} = Equal.trans(Nat, Nat.add(Nat.add(ca, c), S.blen(V2)), Nat.add(ca, Nat.add(c, S.blen(V2))), L0, Fv.aas(ca, c, S.blen(V2)), Equal.trans(Nat, Nat.add(ca, Nat.add(c, S.blen(V2))), Nat.add(ca, S.blen(V)), L0, Equal.cong(Nat, Nat, z => Nat.add(ca, z), Nat.add(c, S.blen(V2)), S.blen(V), hL), hA))
      +hR2 = Ffl.SUBL(c, S.blen(V2), S.blen(V), Fz.N52(1n+q), Fz.N52({lv}), Nat.add(Nat.add(80n, Ffl.N80(g)), 200n), hL, hR, hc)
      STQ.tr(d, rs, n, E, @H1@, @H2@, last, g, L0, B0, Sb, F.fl_out(x, @AR@, n, cap, last, mb), F.fl_out({fe}, @AR@, n, cap, last, mb), Equal.cong(F.Fe, F.Fl, z => F.fl_out(z, @AR@, n, cap, last, mb), x, {fe}, he), OX{s}({STGA}, Nat.add(ca, c), ip, lo, hi, bc, out, pos, len, {lv}, V2, hA2, hR2, CMB(ca, c, {SBW[name]}, Fm.N48(1n+q), Sb, hs, hS), B0, Nat.add(KK, KK2), COMBp(B0, KK, KK2, U32.to_nat(pos0), U32.to_nat(pos), hp, hp2), COMBk(KK, KK2, ca, c, hKK, hK2), hW2{ha}, Fc.OUTc(dE, hdE, d, rs, E, hEd, ip, lo, hi, bc, V2, Ffl.LESS(S.blen(V2), 128n, Nat.add(Fz.N52({lv}), Nat.add(Nat.add(80n, Ffl.N80(g)), 200n)), hR2, Nt.le.trans(128n, 200n, Nat.add(Fz.N52({lv}), Nat.add(Nat.add(80n, Ffl.N80(g)), 200n)), {{==}}, Nt.le.trans(200n, Nat.add(Nat.add(80n, Ffl.N80(g)), 200n), Nat.add(Fz.N52({lv}), Nat.add(Nat.add(80n, Ffl.N80(g)), 200n)), Nt.le.addl(Nat.add(80n, Ffl.N80(g)), 200n), Nt.le.addl(Fz.N52({lv}), Nat.add(Nat.add(80n, Ffl.N80(g)), 200n))))), hw)))
''')
WSX = "(U32.shrn(Hb.rpos(r), 2n) + 1 : U32), U32.or(Hb.rbuf(r), U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), U32.to_nat(U32.and(U32.shrn(Hb.rpos(r), 2n), U32.sub(Arr.AR.A.pow(d), 1)))), U32.to_nat(U32.shln(U32.and(Hb.rpos(r), 3), 3n))), U32.to_nat(Hb.rcnt(r)))), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), U32.to_nat(U32.and(U32.shrn(Hb.rpos(r), 2n), U32.sub(Arr.AR.A.pow(d), 1)))), U32.to_nat(U32.shln(U32.and(Hb.rpos(r), 3), 3n)))), U32.to_nat((31 - Hb.rcnt(r) : U32))), ((Hb.rcnt(r) + 32) - U32.shln(U32.and(Hb.rpos(r), 3), 3n) : U32)"
TRYX = "F.fl_try(c, 1n+q, @A@, Hb.rpos(r), n, Hb.rbuf(r), Hb.rcnt(r), @HS@, out, cap, pos, last, mb)"
GETQ = "Am.GET(d, @A@, Pk.packr(d, rs), {==}, Pk.packr.perf(d, rs), hd, U32.shrn(Hb.rpos(r), 2n))"
GETV = "(@A@, Arr.AR.A.at(d, Pk.packr(d, rs), U32.to_nat(U32.and(U32.shrn(Hb.rpos(r), 2n), U32.sub(Arr.AR.A.pow(d), 1)))))"
FLIN = lambda a: f"F.fl_in({a}, 1n+q, Hb.rpos(r), n, Hb.rbuf(r), Hb.rcnt(r), @HS@, out, cap, pos, last, mb)"
P(f'''
# The turn
# --------
def TRY(c: Bool, {STG}, +q: Nat, +ca: Nat, +r: Hb.RS, +hi: {isT('Hb.rinv(r)')}, +hA: {eq('Nat.add(ca, ' + LR('r') + ')', 'L0', 'Nat')}, +hR: {POTT(LR('r'), '1n+q', 'Nat.add(80n, Ffl.N80(g))')}, +hS: {isT('Nat.is_lt(Nat.add(ca, Fm.N48(1n+q)), 1n+Sb)')}, +hc: {eq('U32.is_lt(Hb.rcnt(r), 32)', 'c', 'Bool')}, out: Array<U32>, +pos: U32, {INV('pos', 'ca', '1n+q')}) -> {ST_(TRYX)}:
  match c:
    case False{{}}:
      +hRq = Ffl.LESS({LR('r')}, Nat.add(Fz.N52(q), Nat.add(Nat.add(80n, Ffl.N80(g)), 200n)), Nat.add(Fz.N52(1n+q), Nat.add(Nat.add(80n, Ffl.N80(g)), 200n)), hR, Nt.add.le(Fz.N52(q), Nat.add(Nat.add(80n, Ffl.N80(g)), 200n), Fz.N52(1n+q), Nat.add(Nat.add(80n, Ffl.N80(g)), 200n), Nt.le.addl(52n, Fz.N52(q)), Nt.le.refl(Nat.add(Nat.add(80n, Ffl.N80(g)), 200n))))
      +h200 = Ffl.LESS({LR('r')}, 180n, Nat.add(Fz.N52(1n+q), Nat.add(Nat.add(80n, Ffl.N80(g)), 200n)), hR, Nt.le.trans(180n, 200n, Nat.add(Fz.N52(1n+q), Nat.add(Nat.add(80n, Ffl.N80(g)), 200n)), {{==}}, Nt.le.trans(200n, Nat.add(Nat.add(80n, Ffl.N80(g)), 200n), Nat.add(Fz.N52(1n+q), Nat.add(Nat.add(80n, Ffl.N80(g)), 200n)), Nt.le.addl(Nat.add(80n, Ffl.N80(g)), 200n), Nt.le.addl(Fz.N52(1n+q), Nat.add(Nat.add(80n, Ffl.N80(g)), 200n)))))
      SLOW({STGA}, ca, {LR('r')}, hA, q, 48n, {{==}}, hRq, hS, out, pos, {INVA}, D.code_stepc(D.Inf{{Hb.BR(d, rs, n, r), out, cap, pos, last}}, @HS@, mb), Ffq.CPQ(@GS@, @T1@, @T2@, r, hi, h200, out, cap, pos, last, mb))
    case True{{}}:
      +V = Hb.rview(@CY@, E, r)
      +eV : {eq('S.blen(V)', LR('r'), 'Nat')} = Ffl.VXL(@CY@, rs, E, r)
      +hRV : {isF('Nat.is_lt(S.blen(V), Nat.add(Fz.N52(1n+q), Nat.add(Nat.add(80n, Ffl.N80(g)), 200n)))')} = Equal.trans(Bool, Nat.is_lt(S.blen(V), Nat.add(Fz.N52(1n+q), Nat.add(Nat.add(80n, Ffl.N80(g)), 200n))), Nat.is_lt({LR('r')}, Nat.add(Fz.N52(1n+q), Nat.add(Nat.add(80n, Ffl.N80(g)), 200n))), False{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.add(Fz.N52(1n+q), Nat.add(Nat.add(80n, Ffl.N80(g)), 200n))), S.blen(V), {LR('r')}, eV), hR)
      +hAV : {eq('Nat.add(ca, S.blen(V))', 'L0', 'Nat')} = Equal.trans(Nat, Nat.add(ca, S.blen(V)), Nat.add(ca, {LR('r')}), L0, Equal.cong(Nat, Nat, z => Nat.add(ca, z), S.blen(V), {LR('r')}, eV), hA)
      +hF = Ffl.LESS(S.blen(V), Nat.add(Fz.N52(1n+q), 180n), Nat.add(Fz.N52(1n+q), Nat.add(Nat.add(80n, Ffl.N80(g)), 200n)), hRV, Nt.add.le(Fz.N52(1n+q), 180n, Fz.N52(1n+q), Nat.add(Nat.add(80n, Ffl.N80(g)), 200n), Nt.le.refl(Fz.N52(1n+q)), Nt.le.trans(180n, 200n, Nat.add(Nat.add(80n, Ffl.N80(g)), 200n), {{==}}, Nt.le.addl(Nat.add(80n, Ffl.N80(g)), 200n))))
      +hC = Hb.ri.C(r, hi)
      +h128 = Ffl.LESS(S.blen(V), 128n, Nat.add(Fz.N52(1n+q), 180n), hF, Nt.le.trans(128n, 180n, Nat.add(Fz.N52(1n+q), 180n), {{==}}, Nt.le.addl(Fz.N52(1n+q), 180n)))
      +hw = Fc.INc(d, hd, rs, hl, E, Arr.BP.lt.trans(E, Lk.Bd(dE), Arr.C4.Nat.up(32n, 1n), hEd, Lk.Bd.lt(dE, hdE)), Hb.rpos(r), Hb.rbuf(r), Hb.rcnt(r), Hb.rP(r), Hb.rC(r), V, Hb.ri.P(r, hi), hC, Hb.ri.z(r, hi), Equal.trans(Bool, Nat.is_lt(Hb.rC(r), 32n), Nat.is_lt(U32.to_nat(Hb.rcnt(r)), 32n), True{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 32n), Hb.rC(r), U32.to_nat(Hb.rcnt(r)), Equal.sym(Nat, U32.to_nat(Hb.rcnt(r)), Hb.rC(r), hC)), Nt.u.lt(Hb.rcnt(r), 32, hc)), {{==}}, h128)
      STQ.tr(d, rs, n, E, @H1@, @H2@, last, g, L0, B0, Sb, {FLIN('Array.get(U32, @A@, U32.shrn(Hb.rpos(r), 2n))')}, {FLIN(GETV)}, Equal.cong(Array<U32> & U32, F.Fl, z => {FLIN('z')}, Array.get(U32, @A@, U32.shrn(Hb.rpos(r), 2n)), {GETV}, {GETQ}), EXW({STGA}, q, ca, V, hAV, hRV, hS, pos, B0, KK, hp, hKK, F.fz_loop(1n+q, F.Fz{{@A@, {WSX}, @F1@, @F2@, out, pos, 0, 0}}, mb), Fm.FZWP(1n+q, @GA@, {WSX}, out, pos, 0, V, hF, hw, hW)))
''')
FLX = "F.Fl{D.Cd{D.Inf{Hb.BR(d, rs, n, r), out, cap, pos, last}, @HS@, done}, left}"
FL0X = "F.Fl{D.Cd{D.Inf{Hb.BR(d, rs, n, r), out, cap, pos, last}, @HS@, done}, 0n}"
CDT = "D.Cd{D.Inf{Hb.BR(d, rs, n, r), out, cap, pos, last}, @HS@, True{}}"
FLT_ = "F.Fl{D.Cd{D.Inf{Hb.BR(d, rs, n, r), out, cap, pos, last}, @HS@, True{}}, 1n+q}"
FLF_ = "F.Fl{D.Cd{D.Inf{Hb.BR(d, rs, n, r), out, cap, pos, last}, @HS@, False{}}, 1n+q}"
TRYC = "F.fl_try(U32.is_lt(Hb.rcnt(r), 32), 1n+q, @A@, Hb.rpos(r), n, Hb.rbuf(r), Hb.rcnt(r), @HS@, out, cap, pos, last, mb)"
FRT = "FRQ.tr(d, rs, n, E, @H1@, @H2@, last, L0, B0, Sb, "
P(f'''
# Exported: ffl's FLW with progress: fl_loop with f turns from a turn's state
def FLWQ(+f: Nat, @G@, +L0: Nat, +last: Bool, +B0: Nat, +Sb: Nat, -x: F.Fl, st: STQ<d, rs, n, E, @H1@, @H2@, last, f, L0, B0, Sb, x>) -> FRQ<d, rs, n, E, @H1@, @H2@, last, L0, B0, Sb, F.fl_loop(f, x, mb)>:
  match f st:
    case 0n TB{{br, out, +pos, +left, he}}:
      {FRT}F.fl_loop(0n, x, mb), F.fl_loop(0n, F.Fl{{D.bad(br, out, pos, @H1@, @H2@, last), left}}, mb), Equal.cong(F.Fl, D.Cd, z => F.fl_loop(0n, z, mb), x, F.Fl{{D.bad(br, out, pos, @H1@, @H2@, last), left}}, he), NBad{{br, out, pos, {{==}}}})
    case 1n+(+g) TB{{br, out, +pos, +left, he}}:
      {FRT}F.fl_loop(1n+g, x, mb), F.fl_loop(1n+g, F.Fl{{D.bad(br, out, pos, @H1@, @H2@, last), left}}, mb), Equal.cong(F.Fl, D.Cd, z => F.fl_loop(1n+g, z, mb), x, F.Fl{{D.bad(br, out, pos, @H1@, @H2@, last), left}}, he), NBad{{br, out, pos, F5.FLB(1n+g, left, br, out, pos, @H1@, @H2@, last, mb)}})
    case 0n TP{{+r, out, +cap, +pos, +done, +left, +c, +hi, +hL, +hR, +hs, +KK, +hp, +hK, +hW, he}}:
      {FRT}F.fl_loop(0n, x, mb), F.fl_loop(0n, {FLX}, mb), Equal.cong(F.Fl, D.Cd, z => F.fl_loop(0n, z, mb), x, {FLX}, he), NOk{{r, out, cap, pos, done, c, hi, hL, KK, hp, hK, CUT(c, Fm.N48(left), Sb, hs), {{==}}}})
    case 1n+(+g) TP{{+r, out, +cap, +pos, +done, +left, +c, +hi, +hL, +hR, +hs, +KK, +hp, +hK, +hW, he}}:
      match done left:
        case done 0n:
          {FRT}F.fl_loop(1n+g, x, mb), F.fl_loop(1n+g, {FL0X}, mb), Equal.cong(F.Fl, D.Cd, z => F.fl_loop(1n+g, z, mb), x, {FL0X}, he), NOk{{r, out, cap, pos, done, c, hi, hL, KK, hp, hK, CUT(c, Fm.N48(0n), Sb, hs), {{==}}}})
        case True{{}} 1n+(+q):
          {FRT}F.fl_loop(1n+g, x, mb), F.fl_loop(g, F.Fl{{{CDT}, 0n}}, mb), Equal.cong(F.Fl, D.Cd, z => F.fl_loop(1n+g, z, mb), x, {FLT_}, he), {FRT}F.fl_loop(g, F.Fl{{{CDT}, 0n}}, mb), {CDT}, Ffl.FL0(g, {CDT}, mb), NOk{{r, out, cap, pos, True{{}}, c, hi, hL, KK, hp, hK, CUT(c, Fm.N48(1n+q), Sb, hs), {{==}}}}))
        case False{{}} 1n+(+q):
          {FRT}F.fl_loop(1n+g, x, mb), F.fl_loop(g, {TRYC}, mb), Equal.cong(F.Fl, D.Cd, z => F.fl_loop(1n+g, z, mb), x, {FLF_}, he), FLWQ(g, @GA@, L0, last, B0, Sb, {TRYC}, TRY(U32.is_lt(Hb.rcnt(r), 32), @GA@, g, L0, cap, last, Sb, q, c, r, hi, hL, hR, hs, {{==}}, out, pos, B0, KK, hp, hK, hW)))
''')

CK = "U32.to_nat(k)"
CDS = "D.Cd{D.Inf{Hb.BR(d, rs, n, r), out, k, pos, last}, @HS@, False{}}"
P(f"""
# Exported: F.codes with progress from its start: k symbols of a block
# from a plain reader whose view has room for them (N52(k) + N80(1 + k) +
# 200 bits) and pos + 766 k < 2^32: bad, or a plain reader c bits on and
# pos's value KK more, KK <= 766 c, and c <= 48 k (xgs 22: lvx's 48 bits a
# symbol; a stop's slow step pays from its symbol's budget)
def CODESQ(@G@, +k: U32, +r: Hb.RS, +hi: {isT('Hb.rinv(r)')}, +hR: {POTT(LR('r'), CK, 'Ffl.N80(1n+' + CK + ')')}, out: Array<U32>, +pos: U32, +last: Bool, +hW: {HWm('pos', CK)}) -> FRQ<d, rs, n, E, @H1@, @H2@, last, {LR('r')}, U32.to_nat(pos), Fm.N48({CK}), F.codes(k, Hb.BR(d, rs, n, r), out, pos, @HS@, last, mb)>:
  FLWQ(1n+{CK}, @GA@, {LR('r')}, last, U32.to_nat(pos), Fm.N48({CK}), F.Fl{{{CDS}, {CK}}}, TP{{r, out, k, pos, False{{}}, {CK}, 0n, hi, {{==}}, hR, Nt.le.refl(Fm.N48({CK})), 0n, Fm.HP0(pos), {{==}}, hW, {{==}}}})
""")
print("".join(o).rstrip("\n"))
