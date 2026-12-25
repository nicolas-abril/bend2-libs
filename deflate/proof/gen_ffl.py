# python3 gen_ffl.py > ffl.bend
# The fast loop's turns (F.fl_loop) on any bits (the far induction, S5).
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
o = []
P = lambda s: o.append(R(s))
STP = "-d: Nat, -rs: List<&2, U32>, -n: U32, -E: Nat, -lit: D.Huf, -dst: D.Huf, -last: Bool, -f: Nat, -L0: Nat"
FRP = "-d: Nat, -rs: List<&2, U32>, -n: U32, -E: Nat, -lit: D.Huf, -dst: D.Huf, -last: Bool, -L0: Nat"
CDL = "D.Cd{D.Inf{Hb.BR(d, rs, n, r), out, cap, pos, last}, D.Hs{lit, dst}, done}"
P(f'''# The fast loop's turns (F.fl_loop) on any bits (the far induction, S5):
# from a plain reader whose view has room for the turns (200 + 52 left + 80
# f bits), fl_loop ends bad (D.bad) or with a plain reader whose view is c
# bits shorter: the reader never moves back. Lengths only: a view on the
# cyclic list (the loop's) and on the input (the slow steps') are equally
# long (fnear's VL / SBL).
# python3 gen_ffl.py > ffl.bend
import Base
import ./spec.bend as S
import ./reader.bend as Rd
import ./hcnt.bend as K
import ./htab.bend as T
import ./hblock.bend as Hb
import ./fsym.bend as Fs
import ./fview.bend as Fv
import ./fviewc.bend as Fc
import ./fnear.bend as Fn
import ./sv6.bend as V6
import ./sf5.bend as F5
import ./ffs.bend as Ffs
import ./ffz.bend as Fz
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/amod.bend as Am
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../fast.bend as F
import ../deflate.bend as D

# Numbers
# -------
def N80(k: Nat) -> Nat:
  match k:
    case 0n:
      0n
    case 1n+(+j):
      Nat.add(80n, N80(j))

# B + (80 + G + 200) is 80 + (B + (G + 200))
def R80(+B: Nat, +G: Nat) -> {eq('Nat.add(B, Nat.add(Nat.add(80n, G), 200n))', 'Nat.add(80n, Nat.add(B, Nat.add(G, 200n)))', 'Nat')}:
  +W = Nat.add(G, 200n)
  Equal.trans(Nat, Nat.add(B, Nat.add(Nat.add(80n, G), 200n)), Nat.add(B, Nat.add(80n, W)), Nat.add(80n, Nat.add(B, W)), Equal.cong(Nat, Nat, z => Nat.add(B, z), Nat.add(Nat.add(80n, G), 200n), Nat.add(80n, W), Fv.aas(80n, G, 200n)), Equal.trans(Nat, Nat.add(B, Nat.add(80n, W)), Nat.add(Nat.add(80n, W), B), Nat.add(80n, Nat.add(B, W)), Arr.C4.Nat.add_comm(B, Nat.add(80n, W)), Equal.trans(Nat, Nat.add(Nat.add(80n, W), B), Nat.add(80n, Nat.add(W, B)), Nat.add(80n, Nat.add(B, W)), Fv.aas(80n, W, B), Equal.cong(Nat, Nat, z => Nat.add(80n, z), Nat.add(W, B), Nat.add(B, W), Arr.C4.Nat.add_comm(W, B)))))

# a step of c <= 80 bits off a view with room for a turn more
def POT(+c: Nat, +L: Nat, +Lb: Nat, +B: Nat, +G: Nat, +e: {eq('Nat.add(c, L)', 'Lb', 'Nat')}, +hc: {isT('Nat.is_lt(c, 1n+80n)')}, +h: {isF('Nat.is_lt(Lb, Nat.add(B, Nat.add(Nat.add(80n, G), 200n)))')}) -> {isF('Nat.is_lt(L, Nat.add(B, Nat.add(G, 200n)))')}:
  +h2 : {isF('Nat.is_lt(Lb, Nat.add(80n, Nat.add(B, Nat.add(G, 200n))))')} = Equal.trans(Bool, Nat.is_lt(Lb, Nat.add(80n, Nat.add(B, Nat.add(G, 200n)))), Nat.is_lt(Lb, Nat.add(B, Nat.add(Nat.add(80n, G), 200n))), False{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(Lb, z), Nat.add(80n, Nat.add(B, Nat.add(G, 200n))), Nat.add(B, Nat.add(Nat.add(80n, G), 200n)), Equal.sym(Nat, Nat.add(B, Nat.add(Nat.add(80n, G), 200n)), Nat.add(80n, Nat.add(B, Nat.add(G, 200n))), R80(B, G))), h)
  Ffs.GEs(c, L, Lb, 80n, Nat.add(B, Nat.add(G, 200n)), e, h2, hc)

# c + B <= A bits taken off a view of A + M or more
def SUBL(+c: Nat, +L2: Nat, +L: Nat, +A: Nat, +B: Nat, +M: Nat, +e: {eq('Nat.add(c, L2)', 'L', 'Nat')}, +h: {isF('Nat.is_lt(L, Nat.add(A, M))')}, +hc: {isT('Nat.is_lt(Nat.add(c, B), 1n+A)')}) -> {isF('Nat.is_lt(L2, Nat.add(B, M))')}:
  +h1 : {isT('Nat.is_lt(Nat.add(Nat.add(c, B), M), 1n+Nat.add(A, M))')} = Nt.add.le(Nat.add(c, B), M, A, M, hc, Nt.le.refl(M))
  +h2 : {isT('Nat.is_lt(Nat.add(c, Nat.add(B, M)), 1n+Nat.add(A, M))')} = Nt.le.rw(Nat.add(c, Nat.add(B, M)), Nat.add(Nat.add(c, B), M), Nat.add(A, M), Equal.sym(Nat, Nat.add(Nat.add(c, B), M), Nat.add(c, Nat.add(B, M)), Fv.aas(c, B, M)), h1)
  +h3 = V6.GE.tr(L, Nat.add(A, M), Nat.add(c, Nat.add(B, M)), h, Nt.le.nlt(Nat.add(c, Nat.add(B, M)), Nat.add(A, M), h2))
  Ffs.GEs(c, L2, L, c, Nat.add(B, M), e, h3, Nt.le.refl(c))

# fewer bits needed
def LESS(+L: Nat, +X: Nat, +Y: Nat, +h: {isF('Nat.is_lt(L, Y)')}, +hl: {isT('Nat.is_lt(X, 1n+Y)')}) -> {isF('Nat.is_lt(L, X)')}:
  V6.GE.tr(L, Y, X, h, Nt.le.nlt(X, Y, hl))

# a view on any list is as long
def VXL(+X: List<&2, U32>, +Y: List<&2, U32>, +E: Nat, +r: Hb.RS) -> {eq('S.blen(Hb.rview(X, E, r))', 'S.blen(Hb.rview(Y, E, r))', 'Nat')}:
  Equal.trans(Nat, S.blen(Hb.rview(X, E, r)), Nat.add(Hb.rC(r), S.blen(Fv.byt(X, E, Hb.rP(r)))), S.blen(Hb.rview(Y, E, r)), Fn.VL(X, E, r), Equal.trans(Nat, Nat.add(Hb.rC(r), S.blen(Fv.byt(X, E, Hb.rP(r)))), Nat.add(Hb.rC(r), S.blen(Fv.byt(Y, E, Hb.rP(r)))), S.blen(Hb.rview(Y, E, r)), Equal.cong(Nat, Nat, z => Nat.add(Hb.rC(r), z), S.blen(Fv.byt(X, E, Hb.rP(r))), S.blen(Fv.byt(Y, E, Hb.rP(r))), Fn.SBL(Nat.sub(E, Hb.rP(r)), X, Y, Hb.rP(r))), Equal.sym(Nat, S.blen(Hb.rview(Y, E, r)), Nat.add(Hb.rC(r), S.blen(Fv.byt(Y, E, Hb.rP(r)))), Fn.VL(Y, E, r))))

# States and results
# ------------------
# a turn's state: a plain reader with room, or bad
type ST<{STP}, -x: F.Fl> is Type:
  SP{{+r: Hb.RS, out: Array<U32>, +cap: U32, +pos: U32, +done: Bool, +left: Nat, +c: Nat, +hi: {isT('Hb.rinv(r)')}, +hL: {eq('Nat.add(c, ' + LR('r') + ')', 'L0', 'Nat')}, +hR: {POTT(LR('r'), 'left', 'N80(f)')}, he: {eq('x', 'F.Fl{' + CDL + ', left}', 'F.Fl')}}}
  SB{{-br: D.Br, out: Array<U32>, +pos: U32, +left: Nat, he: {eq('x', 'F.Fl{D.bad(br, out, pos, lit, dst, last), left}', 'F.Fl')}}}

def ST.tr({STP}, -x: F.Fl, -y: F.Fl, +q: {eq('x', 'y', 'F.Fl')}, h: ST<d, rs, n, E, lit, dst, last, f, L0, y>) -> ST<d, rs, n, E, lit, dst, last, f, L0, x>:
  match h:
    case SP{{+r, out, +cap, +pos, +done, +left, +c, +hi, +hL, +hR, he}}:
      SP{{r, out, cap, pos, done, left, c, hi, hL, hR, Equal.trans(F.Fl, x, y, F.Fl{{{CDL}, left}}, q, he)}}
    case SB{{br, out, +pos, +left, he}}:
      SB{{br, out, pos, left, Equal.trans(F.Fl, x, y, F.Fl{{D.bad(br, out, pos, lit, dst, last), left}}, q, he)}}

# Exported: fl_loop's end: bad, or a plain reader c bits on
type FR<{FRP}, -x: D.Cd> is Type:
  FBad{{-br: D.Br, out: Array<U32>, +pos: U32, he: {eq('x', 'D.bad(br, out, pos, lit, dst, last)', 'D.Cd')}}}
  FOk{{+r: Hb.RS, out: Array<U32>, +cap: U32, +pos: U32, +done: Bool, +c: Nat, +hi: {isT('Hb.rinv(r)')}, +hL: {eq('Nat.add(c, ' + LR('r') + ')', 'L0', 'Nat')}, he: {eq('x', CDL, 'D.Cd')}}}

def FR.tr({FRP}, -x: D.Cd, -y: D.Cd, +q: {eq('x', 'y', 'D.Cd')}, h: FR<d, rs, n, E, lit, dst, last, L0, y>) -> FR<d, rs, n, E, lit, dst, last, L0, x>:
  match h:
    case FBad{{br, out, +pos, he}}:
      FBad{{br, out, pos, Equal.trans(D.Cd, x, y, D.bad(br, out, pos, lit, dst, last), q, he)}}
    case FOk{{+r, out, +cap, +pos, +done, +c, +hi, +hL, he}}:
      FOk{{r, out, cap, pos, done, c, hi, hL, Equal.trans(D.Cd, x, y, {CDL}, q, he)}}

# no symbols left: the state as it is
def FL0(+g: Nat, -cd: D.Cd, +mb: U32) -> {eq('F.fl_loop(g, F.Fl{cd, 0n}, mb)', 'cd', 'D.Cd')}:
  match g:
    case 0n:
      {{==}}
    case 1n+(+h):
      {{==}}
''')
STG = "@G@, +g: Nat, +L0: Nat, +cap: U32, +last: Bool"
STGA = "@GA@, g, L0, cap, last"
ST_ = lambda x: f"ST<d, rs, n, E, @H1@, @H2@, last, g, L0, {x}>"
P(f'''
# The slow steps
# --------------
# a slow step's end (ffs's SR): bad, or a plain reader c <= K <= 80 bits on
def SLOW({STG}, +ca: Nat, +Lb: Nat, +hA: {eq('Nat.add(ca, Lb)', 'L0', 'Nat')}, +left: Nat, +K: Nat, +hK: {isT('Nat.is_lt(K, 1n+80n)')}, +hR: {isF('Nat.is_lt(Lb, Nat.add(Fz.N52(left), Nat.add(Nat.add(80n, N80(g)), 200n)))')}, -out0: Array<U32>, +pos0: U32, -y: D.Cd, sr: Ffs.SR<d, rs, n, E, Lb, K, out0, pos0, @H1@, @H2@, last, y>) -> {ST_('F.Fl{y, left}')}:
  match sr:
    case Ffs.SBad{{br, out, he}}:
      SB{{br, out, pos0, left, Equal.cong(D.Cd, F.Fl, z => F.Fl{{z, left}}, y, D.bad(br, out, pos0, @H1@, @H2@, last), he)}}
    case Ffs.SOk{{+r, out, +cap2, +pos, +done, +c, +hi, +hc, +hL, he}}:
      +hL2 : {eq('Nat.add(Nat.add(ca, c), ' + LR('r') + ')', 'L0', 'Nat')} = Equal.trans(Nat, Nat.add(Nat.add(ca, c), {LR('r')}), Nat.add(ca, Nat.add(c, {LR('r')})), L0, Fv.aas(ca, c, {LR('r')}), Equal.trans(Nat, Nat.add(ca, Nat.add(c, {LR('r')})), Nat.add(ca, Lb), L0, Equal.cong(Nat, Nat, z => Nat.add(ca, z), Nat.add(c, {LR('r')}), Lb, hL), hA))
      SP{{r, out, cap2, pos, done, left, Nat.add(ca, c), hi, hL2, POT(c, {LR('r')}, Lb, Fz.N52(left), N80(g), hL, Nt.le.trans(c, K, 80n, hc, hK), hR), Equal.cong(D.Cd, F.Fl, z => F.Fl{{z, left}}, y, {CD('r', 'out', 'cap2', 'pos', 'done')}, he)}}
''')
# exits of the loop
P(f'''
# The loop's exits
# ----------------
# the plain reader fl_out leaves (OUTc), then fl_stop
def OX(s: U32, {STG}, +ca: Nat, +ip: U32, +lo: U32, +hi: U32, +bc: U32, out: Array<U32>, +pos: U32, +len: U32, +left: Nat, +V2: @LB@, +hA: {eq('Nat.add(ca, S.blen(V2))', 'L0', 'Nat')}, +hR: {isF('Nat.is_lt(S.blen(V2), Nat.add(Fz.N52(left), Nat.add(Nat.add(80n, N80(g)), 200n)))')}, +ox: Sigma<&2, &2, Nat, P => Sigma<&2, &2, {eq('U32.to_nat((U32.shln(ip, 2n) - Fv.kO(bc) : U32))', 'P', 'Nat')}, _ => Sigma<&2, &2, {eq('U32.shrn(U32.and(lo, Rd.mask(U32.to_nat(Fv.rO(bc)))), U32.to_nat(Fv.rO(bc)))', '0', 'U32')}, _ => Sigma<&2, &2, {isT('Nat.is_lt(U32.to_nat(Fv.rO(bc)), 32n)')}, _ => {eq('S.app(S.bitsn(U32.to_nat(Fv.rO(bc)), U32.and(lo, Rd.mask(U32.to_nat(Fv.rO(bc))))), Fv.byt(@CY@, E, P))', 'V2', '@LB@')}>>>>) -> {ST_('F.fl_out(F.Fe{F.Fz{@A@, ip, lo, hi, bc, @F1@, @F2@, out, pos, s, len}, left}, @AR@, n, cap, last, mb)')}:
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
                  +eL : {eq(LR('r'), 'S.blen(V2)', 'Nat')} = Equal.trans(Nat, {LR('r')}, {LC('r')}, S.blen(V2), VXL(rs, @CY@, E, r), Equal.cong(@LB@, Nat, z => S.blen(z), Hb.rview(@CY@, E, r), V2, q4))
                  +hA2 : {eq('Nat.add(ca, ' + LR('r') + ')', 'L0', 'Nat')} = Equal.trans(Nat, Nat.add(ca, {LR('r')}), Nat.add(ca, S.blen(V2)), L0, Equal.cong(Nat, Nat, z => Nat.add(ca, z), {LR('r')}, S.blen(V2), eL), hA)
                  +hR2 : {isF('Nat.is_lt(' + LR('r') + ', Nat.add(Fz.N52(left), Nat.add(Nat.add(80n, N80(g)), 200n)))')} = Equal.trans(Bool, Nat.is_lt({LR('r')}, Nat.add(Fz.N52(left), Nat.add(Nat.add(80n, N80(g)), 200n))), Nat.is_lt(S.blen(V2), Nat.add(Fz.N52(left), Nat.add(Nat.add(80n, N80(g)), 200n))), False{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.add(Fz.N52(left), Nat.add(Nat.add(80n, N80(g)), 200n))), {LR('r')}, S.blen(V2), eL), hR)
                  OXS(s, {STGA}, ca, left, r, hi, hA2, hR2, F.wipe(out, pos), pos, len)
''')
# OXS must come before OX: build it and insert before
oxs = f'''
# fl_stop on the plain reader: 0 / 1 end the run (no symbols left), 2 a
# code step, 3 a distance (ffs's CP / DP)
def OXS(s: U32, {STG}, +ca: Nat, +left: Nat, +r: Hb.RS, +hi: {isT('Hb.rinv(r)')}, +hA: {eq('Nat.add(ca, ' + LR('r') + ')', 'L0', 'Nat')}, +hR: {isF('Nat.is_lt(' + LR('r') + ', Nat.add(Fz.N52(left), Nat.add(Nat.add(80n, N80(g)), 200n)))')}, out: Array<U32>, +pos: U32, +len: U32) -> {ST_('F.fl_stop(s, Hb.BR(d, rs, n, r), Arr.AR.toArr(K.Cz(l1)), Arr.AR.toArr(T.SY(l1)), @F1@, Arr.AR.toArr(K.Cz(l2)), Arr.AR.toArr(T.SY(l2)), @F2@, out, cap, pos, len, last, left, mb)')}:
  match s:
    case 0:
      +hP = POT(0n, {LR('r')}, {LR('r')}, Fz.N52(left), N80(g), {{==}}, {{==}}, hR)
      +h0 : {POTT(LR('r'), '0n', 'N80(g)')} = LESS({LR('r')}, Nat.add(N80(g), 200n), Nat.add(Fz.N52(left), Nat.add(N80(g), 200n)), hP, Nt.le.addl(Fz.N52(left), Nat.add(N80(g), 200n)))
      +h200 = LESS({LR('r')}, 200n, Nat.add(N80(g), 200n), h0, Nt.le.addl(N80(g), 200n))
      SP{{r, out, cap, pos, False{{}}, 0n, ca, hi, hA, h0, {{==}}}}
    case 1:
      +hP = POT(0n, {LR('r')}, {LR('r')}, Fz.N52(left), N80(g), {{==}}, {{==}}, hR)
      +h0 : {POTT(LR('r'), '0n', 'N80(g)')} = LESS({LR('r')}, Nat.add(N80(g), 200n), Nat.add(Fz.N52(left), Nat.add(N80(g), 200n)), hP, Nt.le.addl(Fz.N52(left), Nat.add(N80(g), 200n)))
      +h200 = LESS({LR('r')}, 200n, Nat.add(N80(g), 200n), h0, Nt.le.addl(N80(g), 200n))
      SP{{r, out, cap, pos, True{{}}, 0n, ca, hi, hA, h0, {{==}}}}
    case 2:
      +hP = POT(0n, {LR('r')}, {LR('r')}, Fz.N52(left), N80(g), {{==}}, {{==}}, hR)
      +h0 : {POTT(LR('r'), '0n', 'N80(g)')} = LESS({LR('r')}, Nat.add(N80(g), 200n), Nat.add(Fz.N52(left), Nat.add(N80(g), 200n)), hP, Nt.le.addl(Fz.N52(left), Nat.add(N80(g), 200n)))
      +h200 = LESS({LR('r')}, 200n, Nat.add(N80(g), 200n), h0, Nt.le.addl(N80(g), 200n))
      SLOW({STGA}, ca, {LR('r')}, hA, left, 50n, {{==}}, hR, out, pos, D.code_stepc(D.Inf{{Hb.BR(d, rs, n, r), out, cap, pos, last}}, @HS@, mb), Ffs.CP(@GS@, @T1@, @T2@, r, hi, LESS({LR('r')}, 180n, 200n, h200, {{==}}), out, cap, pos, last, mb))
    case k:
      +hP = POT(0n, {LR('r')}, {LR('r')}, Fz.N52(left), N80(g), {{==}}, {{==}}, hR)
      +h0 : {POTT(LR('r'), '0n', 'N80(g)')} = LESS({LR('r')}, Nat.add(N80(g), 200n), Nat.add(Fz.N52(left), Nat.add(N80(g), 200n)), hP, Nt.le.addl(Fz.N52(left), Nat.add(N80(g), 200n)))
      +h200 = LESS({LR('r')}, 200n, Nat.add(N80(g), 200n), h0, Nt.le.addl(N80(g), 200n))
      SLOW({STGA}, ca, {LR('r')}, hA, left, 28n, {{==}}, hR, out, pos, D.dist_symc(D.huf_rdec(Hb.BR(d, rs, n, r), @H2@, True{{}}), @H1@, out, cap, pos, len, last, mb), Ffs.DP(@GS@, Q, hQ, @T2@, r, hi, LESS({LR('r')}, 156n, 200n, h200, {{==}}), @H1@, out, cap, pos, len, last, mb))
'''
o.insert(len(o) - 1, R(oxs))
P(f'''
# the loop's result (ffz's ZW, from a view of length Lc = ca's complement)
def EXW({STG}, +q: Nat, +ca: Nat, +V: @LB@, +hA: {eq('Nat.add(ca, S.blen(V))', 'L0', 'Nat')}, +hR: {isF('Nat.is_lt(S.blen(V), Nat.add(Fz.N52(1n+q), Nat.add(Nat.add(80n, N80(g)), 200n)))')}, -x: F.Fe, w: Fz.ZW<d, rs, E, V, @F1@, @F2@, Fz.N52(1n+q), x>) -> {ST_('F.fl_out(x, @AR@, n, cap, last, mb)')}:
  match w:
''')
for name, s, left in (("W0", "0", False), ("W1", "1", True), ("W2", "2", True), ("W3", "3", True)):
    lf = "+left, " if left else ""
    lv = "left" if left else "0n"
    fe = f"F.Fe{{F.Fz{{@A@, ip, lo, hi, bc, @F1@, @F2@, out, pos, {s}, len}}, {lv}}}"
    P(f'''    case Fz.{name}{{+ip, +lo, +hi, +bc, out, +pos, +len, {lf}+V2, +c, +hc, +hL, +hw, he}}:
      +hA2 : {eq('Nat.add(Nat.add(ca, c), S.blen(V2))', 'L0', 'Nat')} = Equal.trans(Nat, Nat.add(Nat.add(ca, c), S.blen(V2)), Nat.add(ca, Nat.add(c, S.blen(V2))), L0, Fv.aas(ca, c, S.blen(V2)), Equal.trans(Nat, Nat.add(ca, Nat.add(c, S.blen(V2))), Nat.add(ca, S.blen(V)), L0, Equal.cong(Nat, Nat, z => Nat.add(ca, z), Nat.add(c, S.blen(V2)), S.blen(V), hL), hA))
      +hR2 = SUBL(c, S.blen(V2), S.blen(V), Fz.N52(1n+q), Fz.N52({lv}), Nat.add(Nat.add(80n, N80(g)), 200n), hL, hR, hc)
      ST.tr(d, rs, n, E, @H1@, @H2@, last, g, L0, F.fl_out(x, @AR@, n, cap, last, mb), F.fl_out({fe}, @AR@, n, cap, last, mb), Equal.cong(F.Fe, F.Fl, z => F.fl_out(z, @AR@, n, cap, last, mb), x, {fe}, he), OX({s}, {STGA}, Nat.add(ca, c), ip, lo, hi, bc, out, pos, len, {lv}, V2, hA2, hR2, Fc.OUTc(dE, hdE, d, rs, E, hEd, ip, lo, hi, bc, V2, LESS(S.blen(V2), 128n, Nat.add(Fz.N52({lv}), Nat.add(Nat.add(80n, N80(g)), 200n)), hR2, Nt.le.trans(128n, 200n, Nat.add(Fz.N52({lv}), Nat.add(Nat.add(80n, N80(g)), 200n)), {{==}}, Nt.le.trans(200n, Nat.add(Nat.add(80n, N80(g)), 200n), Nat.add(Fz.N52({lv}), Nat.add(Nat.add(80n, N80(g)), 200n)), Nt.le.addl(Nat.add(80n, N80(g)), 200n), Nt.le.addl(Fz.N52({lv}), Nat.add(Nat.add(80n, N80(g)), 200n))))), hw)))
''')
# the turn
WSX = "(U32.shrn(Hb.rpos(r), 2n) + 1 : U32), U32.or(Hb.rbuf(r), U32.shln(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), U32.to_nat(U32.and(U32.shrn(Hb.rpos(r), 2n), U32.sub(Arr.AR.A.pow(d), 1)))), U32.to_nat(U32.shln(U32.and(Hb.rpos(r), 3), 3n))), U32.to_nat(Hb.rcnt(r)))), U32.shrn(U32.shr(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, rs), U32.to_nat(U32.and(U32.shrn(Hb.rpos(r), 2n), U32.sub(Arr.AR.A.pow(d), 1)))), U32.to_nat(U32.shln(U32.and(Hb.rpos(r), 3), 3n)))), U32.to_nat((31 - Hb.rcnt(r) : U32))), ((Hb.rcnt(r) + 32) - U32.shln(U32.and(Hb.rpos(r), 3), 3n) : U32)"
TRYX = "F.fl_try(c, 1n+q, @A@, Hb.rpos(r), n, Hb.rbuf(r), Hb.rcnt(r), @HS@, out, cap, pos, last, mb)"
GETQ = "Am.GET(d, @A@, Pk.packr(d, rs), {==}, Pk.packr.perf(d, rs), hd, U32.shrn(Hb.rpos(r), 2n))"
GETV = "(@A@, Arr.AR.A.at(d, Pk.packr(d, rs), U32.to_nat(U32.and(U32.shrn(Hb.rpos(r), 2n), U32.sub(Arr.AR.A.pow(d), 1)))))"
FLIN = lambda a: f"F.fl_in({a}, 1n+q, Hb.rpos(r), n, Hb.rbuf(r), Hb.rcnt(r), @HS@, out, cap, pos, last, mb)"
P(f'''
# The turn
# --------
def TRY(c: Bool, {STG}, +q: Nat, +ca: Nat, +r: Hb.RS, +hi: {isT('Hb.rinv(r)')}, +hA: {eq('Nat.add(ca, ' + LR('r') + ')', 'L0', 'Nat')}, +hR: {POTT(LR('r'), '1n+q', 'Nat.add(80n, N80(g))')}, +hc: {eq('U32.is_lt(Hb.rcnt(r), 32)', 'c', 'Bool')}, out: Array<U32>, +pos: U32) -> {ST_(TRYX)}:
  match c:
    case False{{}}:
      +hRq = LESS({LR('r')}, Nat.add(Fz.N52(q), Nat.add(Nat.add(80n, N80(g)), 200n)), Nat.add(Fz.N52(1n+q), Nat.add(Nat.add(80n, N80(g)), 200n)), hR, Nt.add.le(Fz.N52(q), Nat.add(Nat.add(80n, N80(g)), 200n), Fz.N52(1n+q), Nat.add(Nat.add(80n, N80(g)), 200n), Nt.le.addl(52n, Fz.N52(q)), Nt.le.refl(Nat.add(Nat.add(80n, N80(g)), 200n))))
      +h200 = LESS({LR('r')}, 180n, Nat.add(Fz.N52(1n+q), Nat.add(Nat.add(80n, N80(g)), 200n)), hR, Nt.le.trans(180n, 200n, Nat.add(Fz.N52(1n+q), Nat.add(Nat.add(80n, N80(g)), 200n)), {{==}}, Nt.le.trans(200n, Nat.add(Nat.add(80n, N80(g)), 200n), Nat.add(Fz.N52(1n+q), Nat.add(Nat.add(80n, N80(g)), 200n)), Nt.le.addl(Nat.add(80n, N80(g)), 200n), Nt.le.addl(Fz.N52(1n+q), Nat.add(Nat.add(80n, N80(g)), 200n)))))
      SLOW({STGA}, ca, {LR('r')}, hA, q, 50n, {{==}}, hRq, out, pos, D.code_stepc(D.Inf{{Hb.BR(d, rs, n, r), out, cap, pos, last}}, @HS@, mb), Ffs.CP(@GS@, @T1@, @T2@, r, hi, h200, out, cap, pos, last, mb))
    case True{{}}:
      +V = Hb.rview(@CY@, E, r)
      +eV : {eq('S.blen(V)', LR('r'), 'Nat')} = VXL(@CY@, rs, E, r)
      +hRV : {isF('Nat.is_lt(S.blen(V), Nat.add(Fz.N52(1n+q), Nat.add(Nat.add(80n, N80(g)), 200n)))')} = Equal.trans(Bool, Nat.is_lt(S.blen(V), Nat.add(Fz.N52(1n+q), Nat.add(Nat.add(80n, N80(g)), 200n))), Nat.is_lt({LR('r')}, Nat.add(Fz.N52(1n+q), Nat.add(Nat.add(80n, N80(g)), 200n))), False{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.add(Fz.N52(1n+q), Nat.add(Nat.add(80n, N80(g)), 200n))), S.blen(V), {LR('r')}, eV), hR)
      +hAV : {eq('Nat.add(ca, S.blen(V))', 'L0', 'Nat')} = Equal.trans(Nat, Nat.add(ca, S.blen(V)), Nat.add(ca, {LR('r')}), L0, Equal.cong(Nat, Nat, z => Nat.add(ca, z), S.blen(V), {LR('r')}, eV), hA)
      +hF = LESS(S.blen(V), Nat.add(Fz.N52(1n+q), 180n), Nat.add(Fz.N52(1n+q), Nat.add(Nat.add(80n, N80(g)), 200n)), hRV, Nt.add.le(Fz.N52(1n+q), 180n, Fz.N52(1n+q), Nat.add(Nat.add(80n, N80(g)), 200n), Nt.le.refl(Fz.N52(1n+q)), Nt.le.trans(180n, 200n, Nat.add(Nat.add(80n, N80(g)), 200n), {{==}}, Nt.le.addl(Nat.add(80n, N80(g)), 200n))))
      +hC = Hb.ri.C(r, hi)
      +h128 = LESS(S.blen(V), 128n, Nat.add(Fz.N52(1n+q), 180n), hF, Nt.le.trans(128n, 180n, Nat.add(Fz.N52(1n+q), 180n), {{==}}, Nt.le.addl(Fz.N52(1n+q), 180n)))
      +hw = Fc.INc(d, hd, rs, hl, E, Arr.BP.lt.trans(E, Lk.Bd(dE), Arr.C4.Nat.up(32n, 1n), hEd, Lk.Bd.lt(dE, hdE)), Hb.rpos(r), Hb.rbuf(r), Hb.rcnt(r), Hb.rP(r), Hb.rC(r), V, Hb.ri.P(r, hi), hC, Hb.ri.z(r, hi), Equal.trans(Bool, Nat.is_lt(Hb.rC(r), 32n), Nat.is_lt(U32.to_nat(Hb.rcnt(r)), 32n), True{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 32n), Hb.rC(r), U32.to_nat(Hb.rcnt(r)), Equal.sym(Nat, U32.to_nat(Hb.rcnt(r)), Hb.rC(r), hC)), Nt.u.lt(Hb.rcnt(r), 32, hc)), {{==}}, h128)
      ST.tr(d, rs, n, E, @H1@, @H2@, last, g, L0, {FLIN('Array.get(U32, @A@, U32.shrn(Hb.rpos(r), 2n))')}, {FLIN(GETV)}, Equal.cong(Array<U32> & U32, F.Fl, z => {FLIN('z')}, Array.get(U32, @A@, U32.shrn(Hb.rpos(r), 2n)), {GETV}, {GETQ}), EXW({STGA}, q, ca, V, hAV, hRV, F.fz_loop(1n+q, F.Fz{{@A@, {WSX}, @F1@, @F2@, out, pos, 0, 0}}, mb), Fz.FZW(1n+q, @GA@, {WSX}, out, pos, 0, V, hF, hw)))
''')
FLX = "F.Fl{D.Cd{D.Inf{Hb.BR(d, rs, n, r), out, cap, pos, last}, @HS@, done}, left}"
FL0X = "F.Fl{D.Cd{D.Inf{Hb.BR(d, rs, n, r), out, cap, pos, last}, @HS@, done}, 0n}"
CDT = "D.Cd{D.Inf{Hb.BR(d, rs, n, r), out, cap, pos, last}, @HS@, True{}}"
FLT_ = "F.Fl{D.Cd{D.Inf{Hb.BR(d, rs, n, r), out, cap, pos, last}, @HS@, True{}}, 1n+q}"
FLF_ = "F.Fl{D.Cd{D.Inf{Hb.BR(d, rs, n, r), out, cap, pos, last}, @HS@, False{}}, 1n+q}"
TRYC = "F.fl_try(U32.is_lt(Hb.rcnt(r), 32), 1n+q, @A@, Hb.rpos(r), n, Hb.rbuf(r), Hb.rcnt(r), @HS@, out, cap, pos, last, mb)"
P(f'''
# Exported: fl_loop with f turns from a turn's state
def FLW(+f: Nat, @G@, +L0: Nat, +last: Bool, -x: F.Fl, st: ST<d, rs, n, E, @H1@, @H2@, last, f, L0, x>) -> FR<d, rs, n, E, @H1@, @H2@, last, L0, F.fl_loop(f, x, mb)>:
  match f st:
    case 0n SB{{br, out, +pos, +left, he}}:
      FR.tr(d, rs, n, E, @H1@, @H2@, last, L0, F.fl_loop(0n, x, mb), F.fl_loop(0n, F.Fl{{D.bad(br, out, pos, @H1@, @H2@, last), left}}, mb), Equal.cong(F.Fl, D.Cd, z => F.fl_loop(0n, z, mb), x, F.Fl{{D.bad(br, out, pos, @H1@, @H2@, last), left}}, he), FBad{{br, out, pos, {{==}}}})
    case 1n+(+g) SB{{br, out, +pos, +left, he}}:
      FR.tr(d, rs, n, E, @H1@, @H2@, last, L0, F.fl_loop(1n+g, x, mb), F.fl_loop(1n+g, F.Fl{{D.bad(br, out, pos, @H1@, @H2@, last), left}}, mb), Equal.cong(F.Fl, D.Cd, z => F.fl_loop(1n+g, z, mb), x, F.Fl{{D.bad(br, out, pos, @H1@, @H2@, last), left}}, he), FBad{{br, out, pos, F5.FLB(1n+g, left, br, out, pos, @H1@, @H2@, last, mb)}})
    case 0n SP{{+r, out, +cap, +pos, +done, +left, +c, +hi, +hL, +hR, he}}:
      FR.tr(d, rs, n, E, @H1@, @H2@, last, L0, F.fl_loop(0n, x, mb), F.fl_loop(0n, {FLX}, mb), Equal.cong(F.Fl, D.Cd, z => F.fl_loop(0n, z, mb), x, {FLX}, he), FOk{{r, out, cap, pos, done, c, hi, hL, {{==}}}})
    case 1n+(+g) SP{{+r, out, +cap, +pos, +done, +left, +c, +hi, +hL, +hR, he}}:
      match done left:
        case done 0n:
          FR.tr(d, rs, n, E, @H1@, @H2@, last, L0, F.fl_loop(1n+g, x, mb), F.fl_loop(1n+g, {FL0X}, mb), Equal.cong(F.Fl, D.Cd, z => F.fl_loop(1n+g, z, mb), x, {FL0X}, he), FOk{{r, out, cap, pos, done, c, hi, hL, {{==}}}})
        case True{{}} 1n+(+q):
          FR.tr(d, rs, n, E, @H1@, @H2@, last, L0, F.fl_loop(1n+g, x, mb), F.fl_loop(g, F.Fl{{{CDT}, 0n}}, mb), Equal.cong(F.Fl, D.Cd, z => F.fl_loop(1n+g, z, mb), x, {FLT_}, he), FR.tr(d, rs, n, E, @H1@, @H2@, last, L0, F.fl_loop(g, F.Fl{{{CDT}, 0n}}, mb), {CDT}, FL0(g, {CDT}, mb), FOk{{r, out, cap, pos, True{{}}, c, hi, hL, {{==}}}}))
        case False{{}} 1n+(+q):
          FR.tr(d, rs, n, E, @H1@, @H2@, last, L0, F.fl_loop(1n+g, x, mb), F.fl_loop(g, {TRYC}, mb), Equal.cong(F.Fl, D.Cd, z => F.fl_loop(1n+g, z, mb), x, {FLF_}, he), FLW(g, @GA@, L0, last, {TRYC}, TRY(U32.is_lt(Hb.rcnt(r), 32), @GA@, g, L0, cap, last, q, c, r, hi, hL, hR, {{==}}, out, pos)))
''')
txt = "".join(o).rstrip("\n")
import re as _re
def _block(name):
    i = txt.index("def " + name + "(")
    j = txt.index("\n\n", i)
    return i, j
i, j = _block("OXS")
oxs = txt[i:j]
head, body = oxs.split("\n  match s:\n")
cases = _re.split(r"\n    case (0|1|2|k):\n", "\n" + body)
parts = {}
for k in range(1, len(cases), 2):
    parts[cases[k]] = cases[k + 1]
outs = []
for lit, key in (("0", "0"), ("1", "1"), ("2", "2"), ("3", "k")):
    h = head.replace("def OXS(s: U32, ", "def OXS" + lit + "(").replace("F.fl_stop(s,", "F.fl_stop(" + lit + ",")
    b = "\n".join(l[4:] for l in parts[key].strip("\n").split("\n"))
    outs.append(h + "\n" + b)
txt = txt[:i] + "\n\n".join(outs) + txt[j:]
i, j = _block("OX")
ox = txt[i:j]
outs = []
for lit in "0123":
    outs.append(ox.replace("def OX(s: U32, ", "def OX" + lit + "(").replace(", s, len}", ", " + lit + ", len}").replace("OXS(s, ", "OXS" + lit + "("))
txt = txt[:i] + "\n\n".join(outs) + txt[j:]
txt = _re.sub(r"OX\((\d), ", r"OX\1(", txt)
print(txt)
