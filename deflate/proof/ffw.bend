# The far walk from sf4c's far stop (sf5c's FFar): the walk's state (floopc's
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
def M52(+a: Nat, +b: Nat, +h: {Nat.is_lt(a, 1n+b) == True{} : Bool}) -> {Nat.is_lt(Fz.N52(a), 1n+Fz.N52(b)) == True{} : Bool}:
  match a b:
    case 0n b0:
      {==}
    case 1n+(+i) 0n:
      Nt.clash.lt0({Nat.is_lt(Fz.N52(1n+i), 1n+Fz.N52(0n)) == True{} : Bool}, i, h)
    case 1n+(+i) 1n+(+j):
      Nt.add.le.r(52n, Fz.N52(i), Fz.N52(j), M52(i, j, h))

def M80(+a: Nat, +b: Nat, +h: {Nat.is_lt(a, 1n+b) == True{} : Bool}) -> {Nat.is_lt(Ffl.N80(a), 1n+Ffl.N80(b)) == True{} : Bool}:
  match a b:
    case 0n b0:
      {==}
    case 1n+(+i) 0n:
      Nt.clash.lt0({Nat.is_lt(Ffl.N80(1n+i), 1n+Ffl.N80(0n)) == True{} : Bool}, i, h)
    case 1n+(+i) 1n+(+j):
      Nt.add.le.r(80n, Ffl.N80(i), Ffl.N80(j), M80(i, j, h))

# the room for p symbols and g turns, from the room for cap
def RM(+p: Nat, +g: Nat, +c: Nat, +L: Nat, +hp: {Nat.is_lt(p, 1n+c) == True{} : Bool}, +hg: {Nat.is_lt(g, 1n+1n+c) == True{} : Bool}, +h: {Nat.is_lt(L, Nat.add(Fz.N52(c), Nat.add(Ffl.N80(1n+c), 200n))) == False{} : Bool}) -> {Nat.is_lt(L, Nat.add(Fz.N52(p), Nat.add(Ffl.N80(g), 200n))) == False{} : Bool}:
  Ffl.LESS(L, Nat.add(Fz.N52(p), Nat.add(Ffl.N80(g), 200n)), Nat.add(Fz.N52(c), Nat.add(Ffl.N80(1n+c), 200n)), h, Nt.add.le(Fz.N52(p), Nat.add(Ffl.N80(g), 200n), Fz.N52(c), Nat.add(Ffl.N80(1n+c), 200n), M52(p, c, hp), Nt.add.le(Ffl.N80(g), 200n, Ffl.N80(1n+c), 200n, M80(g, 1n+c, hg), Nt.le.refl(200n))))

# fz_loop's 180 bits from the room for cap
def RZ(+p: Nat, +c: Nat, +L: Nat, +hp: {Nat.is_lt(p, 1n+c) == True{} : Bool}, +h: {Nat.is_lt(L, Nat.add(Fz.N52(c), Nat.add(Ffl.N80(1n+c), 200n))) == False{} : Bool}) -> {Nat.is_lt(L, Nat.add(Fz.N52(p), 180n)) == False{} : Bool}:
  Ffl.LESS(L, Nat.add(Fz.N52(p), 180n), Nat.add(Fz.N52(c), Nat.add(Ffl.N80(1n+c), 200n)), h, Nt.add.le(Fz.N52(p), 180n, Fz.N52(c), Nat.add(Ffl.N80(1n+c), 200n), M52(p, c, hp), Nt.le.trans(180n, 200n, Nat.add(Ffl.N80(1n+c), 200n), {==}, Nt.le.addl(Ffl.N80(1n+c), 200n))))

# The two states
# --------------
# a plain reader (LA) with fuel f <= 1 + cap: a turn's state SP
def FA(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +mfl: U32, +e: Nat, +cap: U32, +last: Bool, +q: Nat, +os: List<&2, U32>, +pos: U32, +Vf: List<&2, Bool>, +f: Nat, +r: Hb.RS, +hf: {Nat.is_lt(1n+q, f) == True{} : Bool}, +hF: {Nat.is_lt(f, 2n+U32.to_nat(cap)) == True{} : Bool}, +hi: {Hb.rinv(r) == True{} : Bool}, +hv: {Hb.rview(Fc.cy(d, rs, E), E, r) == Vf : List<&2, Bool>}, +hRm: {Nat.is_lt(S.blen(Vf), Nat.add(Fz.N52(U32.to_nat(cap)), Nat.add(Ffl.N80(1n+U32.to_nat(cap)), 200n))) == False{} : Bool}) -> Ffl.FR<d, rs, n, E, Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{}), last, S.blen(Vf), F.fl_loop(f, F.Fl{D.Cd{D.Inf{Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), cap, pos, last}, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, False{}}, 1n+q}, mfl)>:
  +eL : {S.blen(Hb.rview(rs, E, r)) == S.blen(Vf) : Nat} = Equal.trans(Nat, S.blen(Hb.rview(rs, E, r)), S.blen(Hb.rview(Fc.cy(d, rs, E), E, r)), S.blen(Vf), Ffl.VXL(rs, Fc.cy(d, rs, E), E, r), Equal.cong(List<&2, Bool>, Nat, z => S.blen(z), Hb.rview(Fc.cy(d, rs, E), E, r), Vf, hv))
  +hRr : {Nat.is_lt(S.blen(Hb.rview(rs, E, r)), Nat.add(Fz.N52(U32.to_nat(cap)), Nat.add(Ffl.N80(1n+U32.to_nat(cap)), 200n))) == False{} : Bool} = Equal.trans(Bool, Nat.is_lt(S.blen(Hb.rview(rs, E, r)), Nat.add(Fz.N52(U32.to_nat(cap)), Nat.add(Ffl.N80(1n+U32.to_nat(cap)), 200n))), Nat.is_lt(S.blen(Vf), Nat.add(Fz.N52(U32.to_nat(cap)), Nat.add(Ffl.N80(1n+U32.to_nat(cap)), 200n))), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.add(Fz.N52(U32.to_nat(cap)), Nat.add(Ffl.N80(1n+U32.to_nat(cap)), 200n))), S.blen(Hb.rview(rs, E, r)), S.blen(Vf), eL), hRm)
  +hp : {Nat.is_lt(1n+q, 1n+U32.to_nat(cap)) == True{} : Bool} = Nt.lt.le2(1n+q, f, 1n+U32.to_nat(cap), hf, hF)
  +hR = RM(1n+q, f, U32.to_nat(cap), S.blen(Hb.rview(rs, E, r)), hp, hF, hRr)
  Ffl.FLW(f, d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, Q, hQ, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, mfl, S.blen(Vf), last, F.Fl{D.Cd{D.Inf{Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), cap, pos, last}, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, False{}}, 1n+q}, Ffl.SP{r, Arr.AR.toArr(Pk.packr(e, os)), cap, pos, False{}, 1n+q, 0n, hi, eL, hR, {==}})

# inside fz_loop (LB) with fuel 1 + f <= 1 + cap: FZW's walk, then EXW's exit
def FB(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +mfl: U32, +e: Nat, +cap: U32, +last: Bool, +q: Nat, +os: List<&2, U32>, +pos: U32, +Vf: List<&2, Bool>, +f: Nat, +w: Fl.WS, +G: List<&2, U32>, +hf: {Nat.is_lt(1n+q, 1n+f) == True{} : Bool}, +hF: {Nat.is_lt(1n+f, 2n+U32.to_nat(cap)) == True{} : Bool}, +hw: Fv.WF(Fc.cy(d, rs, E), E, Fl.wip(w), Fl.wlo(w), Fl.whi(w), Fl.wbc(w), Vf), +hRm: {Nat.is_lt(S.blen(Vf), Nat.add(Fz.N52(U32.to_nat(cap)), Nat.add(Ffl.N80(1n+U32.to_nat(cap)), 200n))) == False{} : Bool}) -> Ffl.FR<d, rs, n, E, Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{}), last, S.blen(Vf), F.fl_loop(f, F.fl_out(F.fz_loop(1n+q, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), Fl.wip(w), Fl.wlo(w), Fl.whi(w), Fl.wbc(w), Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), Arr.AR.toArr(Fo.pks(e, G, Pk.packr(e, os), Pk.lenn(os))), pos, 0, 0}, mfl), Arr.AR.toArr(K.Cz(l1)), Arr.AR.toArr(T.SY(l1)), Arr.AR.toArr(K.Cz(l2)), Arr.AR.toArr(T.SY(l2)), n, cap, last, mfl), mfl)>:
  +hp : {Nat.is_lt(1n+q, 1n+U32.to_nat(cap)) == True{} : Bool} = Nt.lt.le2(q, f, U32.to_nat(cap), hf, hF)
  +hZ = RZ(1n+q, U32.to_nat(cap), S.blen(Vf), hp, hRm)
  +hR = RM(1n+q, 1n+f, U32.to_nat(cap), S.blen(Vf), hp, hF, hRm)
  Ffl.FLW(f, d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, Q, hQ, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, mfl, S.blen(Vf), last, F.fl_out(F.fz_loop(1n+q, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), Fl.wip(w), Fl.wlo(w), Fl.whi(w), Fl.wbc(w), Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), Arr.AR.toArr(Fo.pks(e, G, Pk.packr(e, os), Pk.lenn(os))), pos, 0, 0}, mfl), Arr.AR.toArr(K.Cz(l1)), Arr.AR.toArr(T.SY(l1)), Arr.AR.toArr(K.Cz(l2)), Arr.AR.toArr(T.SY(l2)), n, cap, last, mfl), Ffl.EXW(d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, Q, hQ, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, mfl, f, S.blen(Vf), cap, last, q, 0n, Vf, {==}, hR, F.fz_loop(1n+q, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), Fl.wip(w), Fl.wlo(w), Fl.whi(w), Fl.wbc(w), Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), Arr.AR.toArr(Fo.pks(e, G, Pk.packr(e, os), Pk.lenn(os))), pos, 0, 0}, mfl), Fz.FZW(1n+q, d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, Q, hQ, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, mfl, Fl.wip(w), Fl.wlo(w), Fl.whi(w), Fl.wbc(w), Arr.AR.toArr(Fo.pks(e, G, Pk.packr(e, os), Pk.lenn(os))), pos, 0, Vf, hZ, hw)))

# Exported: the state at a far stop (p = 1 + q symbols left) with room for
# cap: F.codes' result x is bad or a plain reader whose view is c bits
# shorter than Vf
def FFW(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +mfl: U32, +e: Nat, +cap: U32, +last: Bool, +q: Nat, +os: List<&2, U32>, +pos: U32, +Vf: List<&2, Bool>, -x: D.Cd, +hRm: {Nat.is_lt(S.blen(Vf), Nat.add(Fz.N52(U32.to_nat(cap)), Nat.add(Ffl.N80(1n+U32.to_nat(cap)), 200n))) == False{} : Bool}, h: Flc.STT(mfl, x, d, rs, n, e, Lt1, l1, nU1, Lt2, l2, nU2, cap, last, E, 1n+q, os, pos, Vf)) -> Ffl.FR<d, rs, n, E, Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{}), last, S.blen(Vf), x>:
  match h:
    case (+s, +r1):
      match s:
        case Fl.LA{+r}:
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
                              Ffl.FR.tr(d, rs, n, E, Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{}), last, S.blen(Vf), x, F.fl_loop(f, F.Fl{D.Cd{D.Inf{Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), cap, pos, last}, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, False{}}, 1n+q}, mfl), q1, FA(d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, Q, hQ, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, mfl, e, cap, last, q, os, pos, Vf, f, r, hf, hF, hi, hv, hRm))
        case Fl.LB{+w, +G}:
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
                              Ffl.FR.tr(d, rs, n, E, Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{}), last, S.blen(Vf), x, F.fl_loop(f, F.fl_out(F.fz_loop(1n+q, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), Fl.wip(w), Fl.wlo(w), Fl.whi(w), Fl.wbc(w), Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), Arr.AR.toArr(Fo.pks(e, G, Pk.packr(e, os), Pk.lenn(os))), pos, 0, 0}, mfl), Arr.AR.toArr(K.Cz(l1)), Arr.AR.toArr(T.SY(l1)), Arr.AR.toArr(K.Cz(l2)), Arr.AR.toArr(T.SY(l2)), n, cap, last, mfl), mfl), q1, FB(d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, Q, hQ, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, mfl, e, cap, last, q, os, pos, Vf, f, w, G, hf, hF, hw, hRm))
