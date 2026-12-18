# python3 gen_ffw.py > ffw.bend
# The far walk from sf4c's far stop (LFar, sf5c's FFar): its state (floopc's
# STT) into ffl's FLW. The state's fuel is at most 1 + cap (floopc's hF), so
# a view of N52(cap) + N80(1 + cap) + 200 bits is room for every turn left.
SUB = {
  "@CY@": "Fc.cy(d, rs, E)",
  "@A@": "Arr.AR.toArr(Pk.packr(d, rs))",
  "@O@": "Arr.AR.toArr(Pk.packr(e, os))",
  "@F1@": "Fs.FA(Lt1, l1, nU1, False{})",
  "@F2@": "Fs.FA(Lt2, l2, nU2, True{})",
  "@H1@": "Hb.RHF(Lt1, l1, nU1, False{})",
  "@H2@": "Hb.RHF(Lt2, l2, nU2, True{})",
  "@HS@": "D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}",
  "@AR@": "Arr.AR.toArr(K.Cz(l1)), Arr.AR.toArr(T.SY(l1)), Arr.AR.toArr(K.Cz(l2)), Arr.AR.toArr(T.SY(l2))",
  "@G@": "+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +mfl: U32",
  "@GA@": "d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, Q, hQ, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, mfl",
  "@S@": "+e: Nat, +cap: U32, +last: Bool, +q: Nat, +os: List<&2, U32>, +pos: U32, +Vf: List<&2, Bool>",
  "@SA@": "e, cap, last, q, os, pos, Vf",
  "@FR@": "Ffl.FR<d, rs, n, E, Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{}), last, S.blen(Vf), ",
  "@LB@": "List<&2, Bool>",
}
def R(s):
    for k, v in SUB.items():
        s = s.replace(k, v)
    return s
def isT(x): return "{" + x + " == True{} : Bool}"
def isF(x): return "{" + x + " == False{} : Bool}"
def eq(a, b, t): return "{" + a + " == " + b + " : " + t + "}"
o = []
P = lambda s: o.append(R(s))
C = "U32.to_nat(cap)"
# the room: N52(cap) + N80(1 + cap) + 200 bits
ROOMY = f"Nat.add(Fz.N52({C}), Nat.add(Ffl.N80(1n+{C}), 200n))"
HRM = isF(f"Nat.is_lt(S.blen(Vf), {ROOMY})")
WS = "Fl.wip(w), Fl.wlo(w), Fl.whi(w), Fl.wbc(w)"
CDA = "F.fl_loop(f, F.Fl{D.Cd{D.Inf{Hb.BR(d, rs, n, r), @O@, cap, pos, last}, @HS@, False{}}, 1n+q}, mfl)"
FZ = "F.fz_loop(1n+q, F.Fz{@A@, " + WS + ", @F1@, @F2@, Arr.AR.toArr(Fo.pks(e, G, Pk.packr(e, os), Pk.lenn(os))), pos, 0, 0}, mfl)"
OUT = f"F.fl_out({FZ}, @AR@, n, cap, last, mfl)"
CDB = f"F.fl_loop(f, {OUT}, mfl)"
def le(a, b): return isT(f"Nat.is_lt({a}, 1n+{b})")
def ge_tr(L, X, Y, h, hl): return f"Ffl.LESS({L}, {X}, {Y}, {h}, {hl})"
P(f'''# The far walk from sf4c's far stop (sf5c's FFar): the walk's state (floopc's
# STT, plain reader LA or inside fz_loop LB) goes into ffl's FLW, so the
# rest of F.codes ends bad or with a plain reader whose view is shorter than
# the stop's: the reader never moves back. The state's fuel is at most
# 1 + cap (floopc's hF: codes starts with fuel 1 + k, cap k), so a view of
# N52(cap) + N80(1 + cap) + 200 bits or more is room for all of it.
# python3 gen_ffw.py > ffw.bend
import Base
import ./spec.bend as S
import ./hcnt.bend as K
import ./htab.bend as T
import ./hblock.bend as Hb
import ./fsym.bend as Fs
import ./fview.bend as Fv
import ./fviewc.bend as Fc
import ./fout.bend as Fo
import ./floop.bend as Fl
import ./floopc.bend as Flc
import ./ffz.bend as Fz
import ./ffl.bend as Ffl
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../fast.bend as F
import ../deflate.bend as D

# Numbers
# -------
# N52 and N80 grow with their argument
def M52(+a: Nat, +b: Nat, +h: {le("a", "b")}) -> {le("Fz.N52(a)", "Fz.N52(b)")}:
  match a b:
    case 0n b0:
      {{==}}
    case 1n+(+i) 0n:
      Nt.clash.lt0({le("Fz.N52(1n+i)", "Fz.N52(0n)")}, i, h)
    case 1n+(+i) 1n+(+j):
      Nt.add.le.r(52n, Fz.N52(i), Fz.N52(j), M52(i, j, h))

def M80(+a: Nat, +b: Nat, +h: {le("a", "b")}) -> {le("Ffl.N80(a)", "Ffl.N80(b)")}:
  match a b:
    case 0n b0:
      {{==}}
    case 1n+(+i) 0n:
      Nt.clash.lt0({le("Ffl.N80(1n+i)", "Ffl.N80(0n)")}, i, h)
    case 1n+(+i) 1n+(+j):
      Nt.add.le.r(80n, Ffl.N80(i), Ffl.N80(j), M80(i, j, h))

# the room for p symbols and g turns, from the room for cap
def RM(+p: Nat, +g: Nat, +c: Nat, +L: Nat, +hp: {le("p", "c")}, +hg: {le("g", "1n+c")}, +h: {isF("Nat.is_lt(L, Nat.add(Fz.N52(c), Nat.add(Ffl.N80(1n+c), 200n)))")}) -> {isF("Nat.is_lt(L, Nat.add(Fz.N52(p), Nat.add(Ffl.N80(g), 200n)))")}:
  {ge_tr("L", "Nat.add(Fz.N52(p), Nat.add(Ffl.N80(g), 200n))", "Nat.add(Fz.N52(c), Nat.add(Ffl.N80(1n+c), 200n))", "h", "Nt.add.le(Fz.N52(p), Nat.add(Ffl.N80(g), 200n), Fz.N52(c), Nat.add(Ffl.N80(1n+c), 200n), M52(p, c, hp), Nt.add.le(Ffl.N80(g), 200n, Ffl.N80(1n+c), 200n, M80(g, 1n+c, hg), Nt.le.refl(200n)))")}

# fz_loop's 180 bits from the room for cap
def RZ(+p: Nat, +c: Nat, +L: Nat, +hp: {le("p", "c")}, +h: {isF("Nat.is_lt(L, Nat.add(Fz.N52(c), Nat.add(Ffl.N80(1n+c), 200n)))")}) -> {isF("Nat.is_lt(L, Nat.add(Fz.N52(p), 180n))")}:
  {ge_tr("L", "Nat.add(Fz.N52(p), 180n)", "Nat.add(Fz.N52(c), Nat.add(Ffl.N80(1n+c), 200n))", "h", "Nt.add.le(Fz.N52(p), 180n, Fz.N52(c), Nat.add(Ffl.N80(1n+c), 200n), M52(p, c, hp), Nt.le.trans(180n, 200n, Nat.add(Ffl.N80(1n+c), 200n), {==}, Nt.le.addl(Ffl.N80(1n+c), 200n)))")}

# The two states
# --------------
# a plain reader (LA) with fuel f <= 1 + cap: a turn's state SP
def FA(@G@, @S@, +f: Nat, +r: Hb.RS, +hf: {isT("Nat.is_lt(1n+q, f)")}, +hF: {isT(f"Nat.is_lt(f, 2n+{C})")}, +hi: {isT("Hb.rinv(r)")}, +hv: {eq("Hb.rview(@CY@, E, r)", "Vf", "@LB@")}, +hRm: {HRM}) -> @FR@{CDA}>:
  +eL : {eq("S.blen(Hb.rview(rs, E, r))", "S.blen(Vf)", "Nat")} = Equal.trans(Nat, S.blen(Hb.rview(rs, E, r)), S.blen(Hb.rview(@CY@, E, r)), S.blen(Vf), Ffl.VXL(rs, @CY@, E, r), Equal.cong(@LB@, Nat, z => S.blen(z), Hb.rview(@CY@, E, r), Vf, hv))
  +hRr : {isF(f"Nat.is_lt(S.blen(Hb.rview(rs, E, r)), {ROOMY})")} = Equal.trans(Bool, Nat.is_lt(S.blen(Hb.rview(rs, E, r)), {ROOMY}), Nat.is_lt(S.blen(Vf), {ROOMY}), False{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, {ROOMY}), S.blen(Hb.rview(rs, E, r)), S.blen(Vf), eL), hRm)
  +hp : {le("1n+q", C)} = Nt.lt.le2(1n+q, f, 1n+{C}, hf, hF)
  +hR = RM(1n+q, f, {C}, S.blen(Hb.rview(rs, E, r)), hp, hF, hRr)
  Ffl.FLW(f, @GA@, S.blen(Vf), last, F.Fl{{D.Cd{{D.Inf{{Hb.BR(d, rs, n, r), @O@, cap, pos, last}}, @HS@, False{{}}}}, 1n+q}}, Ffl.SP{{r, @O@, cap, pos, False{{}}, 1n+q, 0n, hi, eL, hR, {{==}}}})

# inside fz_loop (LB) with fuel 1 + f <= 1 + cap: FZW's walk, then EXW's exit
def FB(@G@, @S@, +f: Nat, +w: Fl.WS, +G: List<&2, U32>, +hf: {isT("Nat.is_lt(1n+q, 1n+f)")}, +hF: {isT(f"Nat.is_lt(1n+f, 2n+{C})")}, +hw: Fv.WF(@CY@, E, {WS}, Vf), +hRm: {HRM}) -> @FR@{CDB}>:
  +hp : {le("1n+q", C)} = Nt.lt.le2(q, f, {C}, hf, hF)
  +hZ = RZ(1n+q, {C}, S.blen(Vf), hp, hRm)
  +hR = RM(1n+q, 1n+f, {C}, S.blen(Vf), hp, hF, hRm)
  Ffl.FLW(f, @GA@, S.blen(Vf), last, {OUT}, Ffl.EXW(@GA@, f, S.blen(Vf), cap, last, q, 0n, Vf, {{==}}, hR, {FZ}, Fz.FZW(1n+q, @GA@, {WS}, Arr.AR.toArr(Fo.pks(e, G, Pk.packr(e, os), Pk.lenn(os))), pos, 0, Vf, hZ, hw)))

# Exported: the state at a far stop (p = 1 + q symbols left) with room for
# cap: F.codes' result x is bad or a plain reader whose view is c bits
# shorter than Vf
def FFW(@G@, @S@, -x: D.Cd, +hRm: {HRM}, h: Flc.STT(mfl, x, d, rs, n, e, Lt1, l1, nU1, Lt2, l2, nU2, cap, last, E, 1n+q, os, pos, Vf)) -> @FR@x>:
  match h:
    case (+s, +r1):
      match s:
        case Fl.LA{{+r}}:
          match r1:
            case (+f, +r2):
              match r2:
                case (+q1, +r3):
                  match r3:
                    case (+hf, +r4):
                      match r4:
                        case (+hF, +r5):
                          match r5:
                            case (+hi, +hv):
                              Ffl.FR.tr(d, rs, n, E, @H1@, @H2@, last, S.blen(Vf), x, {CDA}, q1, FA(@GA@, @SA@, f, r, hf, hF, hi, hv, hRm))
        case Fl.LB{{+w, +G}}:
          match r1:
            case (+f, +r2):
              match r2:
                case (+q1, +r3):
                  match r3:
                    case (+hf, +r4):
                      match r4:
                        case (+hF, +r5):
                          match r5:
                            case (+hG, +hw):
                              Ffl.FR.tr(d, rs, n, E, @H1@, @H2@, last, S.blen(Vf), x, {CDB}, q1, FB(@GA@, @SA@, f, w, G, hf, hF, hw, hRm))
''')
print("".join(o).rstrip("\n"))
