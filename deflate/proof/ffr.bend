# ffl's FLW and ffw's FFW with the room kept (S5's far walk): FR2 is ffl's
# FR whose FOk also says the reader's view has 200 bits or more left, so the
# reader stays before the view's end. Every turn state (ffl's SP) carries
# room N52(left) + N80(f) + 200, which the end inherits (R200). The defs are
# ffl.bend's FR / FR.tr / FLW and ffw.bend's FA / FB / FFW, renamed.
# python3 gen_ffr.py > ffr.bend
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
import ./sf5.bend as F5
import ./ffz.bend as Fz
import ./ffl.bend as Ffl
import ./ffw.bend as Ffw
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../fast.bend as F
import ../deflate.bend as D

# a view with room A + (B + 200) has 200 bits
def R200(+L: Nat, +A: Nat, +B: Nat, +h: {Nat.is_lt(L, Nat.add(A, Nat.add(B, 200n))) == False{} : Bool}) -> {Nat.is_lt(L, 200n) == False{} : Bool}:
  Ffl.LESS(L, 200n, Nat.add(A, Nat.add(B, 200n)), h, Nt.lelt(200n, Nat.add(B, 200n), 1n+Nat.add(A, Nat.add(B, 200n)), Nt.le.addl(B, 200n), Nt.le.addl(A, Nat.add(B, 200n))))

# Exported: fl_loop's end: bad, or a plain reader c bits on with 200 bits
# of view left
type FR2<-d: Nat, -rs: List<&2, U32>, -n: U32, -E: Nat, -lit: D.Huf, -dst: D.Huf, -last: Bool, -L0: Nat, -x: D.Cd> is Type:
  FBad{-br: D.Br, -out: Array<U32>, +pos: U32, he: {x == D.bad(br, out, pos, lit, dst, last) : D.Cd}}
  FOk{+r: Hb.RS, out: Array<U32>, +cap: U32, +pos: U32, +done: Bool, +c: Nat, +hi: {Hb.rinv(r) == True{} : Bool}, +hL: {Nat.add(c, S.blen(Hb.rview(rs, E, r))) == L0 : Nat}, +hR: {Nat.is_lt(S.blen(Hb.rview(rs, E, r)), 200n) == False{} : Bool}, he: {x == D.Cd{D.Inf{Hb.BR(d, rs, n, r), out, cap, pos, last}, D.Hs{lit, dst}, done} : D.Cd}}

def FR2.tr(-d: Nat, -rs: List<&2, U32>, -n: U32, -E: Nat, -lit: D.Huf, -dst: D.Huf, -last: Bool, -L0: Nat, -x: D.Cd, -y: D.Cd, +q: {x == y : D.Cd}, h: FR2<d, rs, n, E, lit, dst, last, L0, y>) -> FR2<d, rs, n, E, lit, dst, last, L0, x>:
  match h:
    case FBad{br, out, +pos, he}:
      FBad{br, out, pos, Equal.trans(D.Cd, x, y, D.bad(br, out, pos, lit, dst, last), q, he)}
    case FOk{+r, out, +cap, +pos, +done, +c, +hi, +hL, +hR, he}:
      FOk{r, out, cap, pos, done, c, hi, hL, hR, Equal.trans(D.Cd, x, y, D.Cd{D.Inf{Hb.BR(d, rs, n, r), out, cap, pos, last}, D.Hs{lit, dst}, done}, q, he)}

# Exported: fl_loop with f turns from a turn state (ffl's FLW)
def FLW2(+f: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +mb: U32, +L0: Nat, +last: Bool, -x: F.Fl, st: Ffl.ST<d, rs, n, E, Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{}), last, f, L0, x>) -> FR2<d, rs, n, E, Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{}), last, L0, F.fl_loop(f, x, mb)>:
  match f st:
    case 0n Ffl.SB{br, out, +pos, +left, he}:
      FR2.tr(d, rs, n, E, Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{}), last, L0, F.fl_loop(0n, x, mb), F.fl_loop(0n, F.Fl{D.bad(br, out, pos, Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{}), last), left}, mb), Equal.cong(F.Fl, D.Cd, z => F.fl_loop(0n, z, mb), x, F.Fl{D.bad(br, out, pos, Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{}), last), left}, he), FBad{br, out, pos, {==}})
    case 1n+(+g) Ffl.SB{br, out, +pos, +left, he}:
      FR2.tr(d, rs, n, E, Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{}), last, L0, F.fl_loop(1n+g, x, mb), F.fl_loop(1n+g, F.Fl{D.bad(br, out, pos, Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{}), last), left}, mb), Equal.cong(F.Fl, D.Cd, z => F.fl_loop(1n+g, z, mb), x, F.Fl{D.bad(br, out, pos, Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{}), last), left}, he), FBad{br, out, pos, F5.FLB(1n+g, left, br, out, pos, Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{}), last, mb)})
    case 0n Ffl.SP{+r, out, +cap, +pos, +done, +left, +c, +hi, +hL, +hR, he}:
      FR2.tr(d, rs, n, E, Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{}), last, L0, F.fl_loop(0n, x, mb), F.fl_loop(0n, F.Fl{D.Cd{D.Inf{Hb.BR(d, rs, n, r), out, cap, pos, last}, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, done}, left}, mb), Equal.cong(F.Fl, D.Cd, z => F.fl_loop(0n, z, mb), x, F.Fl{D.Cd{D.Inf{Hb.BR(d, rs, n, r), out, cap, pos, last}, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, done}, left}, he), FOk{r, out, cap, pos, done, c, hi, hL, R200(S.blen(Hb.rview(rs, E, r)), Fz.N52(left), Ffl.N80(0n), hR), {==}})
    case 1n+(+g) Ffl.SP{+r, out, +cap, +pos, +done, +left, +c, +hi, +hL, +hR, he}:
      match done left:
        case done 0n:
          FR2.tr(d, rs, n, E, Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{}), last, L0, F.fl_loop(1n+g, x, mb), F.fl_loop(1n+g, F.Fl{D.Cd{D.Inf{Hb.BR(d, rs, n, r), out, cap, pos, last}, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, done}, 0n}, mb), Equal.cong(F.Fl, D.Cd, z => F.fl_loop(1n+g, z, mb), x, F.Fl{D.Cd{D.Inf{Hb.BR(d, rs, n, r), out, cap, pos, last}, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, done}, 0n}, he), FOk{r, out, cap, pos, done, c, hi, hL, R200(S.blen(Hb.rview(rs, E, r)), Fz.N52(0n), Ffl.N80(1n+g), hR), {==}})
        case True{} 1n+(+q):
          FR2.tr(d, rs, n, E, Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{}), last, L0, F.fl_loop(1n+g, x, mb), F.fl_loop(g, F.Fl{D.Cd{D.Inf{Hb.BR(d, rs, n, r), out, cap, pos, last}, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, True{}}, 0n}, mb), Equal.cong(F.Fl, D.Cd, z => F.fl_loop(1n+g, z, mb), x, F.Fl{D.Cd{D.Inf{Hb.BR(d, rs, n, r), out, cap, pos, last}, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, True{}}, 1n+q}, he), FR2.tr(d, rs, n, E, Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{}), last, L0, F.fl_loop(g, F.Fl{D.Cd{D.Inf{Hb.BR(d, rs, n, r), out, cap, pos, last}, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, True{}}, 0n}, mb), D.Cd{D.Inf{Hb.BR(d, rs, n, r), out, cap, pos, last}, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, True{}}, Ffl.FL0(g, D.Cd{D.Inf{Hb.BR(d, rs, n, r), out, cap, pos, last}, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, True{}}, mb), FOk{r, out, cap, pos, True{}, c, hi, hL, R200(S.blen(Hb.rview(rs, E, r)), Fz.N52(1n+q), Ffl.N80(1n+g), hR), {==}}))
        case False{} 1n+(+q):
          FR2.tr(d, rs, n, E, Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{}), last, L0, F.fl_loop(1n+g, x, mb), F.fl_loop(g, F.fl_try(U32.is_lt(Hb.rcnt(r), 32), 1n+q, Arr.AR.toArr(Pk.packr(d, rs)), Hb.rpos(r), n, Hb.rbuf(r), Hb.rcnt(r), D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, out, cap, pos, last, mb), mb), Equal.cong(F.Fl, D.Cd, z => F.fl_loop(1n+g, z, mb), x, F.Fl{D.Cd{D.Inf{Hb.BR(d, rs, n, r), out, cap, pos, last}, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, False{}}, 1n+q}, he), FLW2(g, d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, Q, hQ, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, mb, L0, last, F.fl_try(U32.is_lt(Hb.rcnt(r), 32), 1n+q, Arr.AR.toArr(Pk.packr(d, rs)), Hb.rpos(r), n, Hb.rbuf(r), Hb.rcnt(r), D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, out, cap, pos, last, mb), Ffl.TRY(U32.is_lt(Hb.rcnt(r), 32), d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, Q, hQ, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, mb, g, L0, cap, last, q, c, r, hi, hL, hR, {==}, out, pos)))

# a plain reader (LA) with fuel f <= 1 + cap (ffw's FA)
def FA2(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +mfl: U32, +e: Nat, +cap: U32, +last: Bool, +q: Nat, +os: List<&2, U32>, +pos: U32, +Vf: List<&2, Bool>, +f: Nat, +r: Hb.RS, +hf: {Nat.is_lt(1n+q, f) == True{} : Bool}, +hF: {Nat.is_lt(f, 2n+U32.to_nat(cap)) == True{} : Bool}, +hi: {Hb.rinv(r) == True{} : Bool}, +hv: {Hb.rview(Fc.cy(d, rs, E), E, r) == Vf : List<&2, Bool>}, +hRm: {Nat.is_lt(S.blen(Vf), Nat.add(Fz.N52(U32.to_nat(cap)), Nat.add(Ffl.N80(1n+U32.to_nat(cap)), 200n))) == False{} : Bool}) -> FR2<d, rs, n, E, Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{}), last, S.blen(Vf), F.fl_loop(f, F.Fl{D.Cd{D.Inf{Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), cap, pos, last}, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, False{}}, 1n+q}, mfl)>:
  +eL : {S.blen(Hb.rview(rs, E, r)) == S.blen(Vf) : Nat} = Equal.trans(Nat, S.blen(Hb.rview(rs, E, r)), S.blen(Hb.rview(Fc.cy(d, rs, E), E, r)), S.blen(Vf), Ffl.VXL(rs, Fc.cy(d, rs, E), E, r), Equal.cong(List<&2, Bool>, Nat, z => S.blen(z), Hb.rview(Fc.cy(d, rs, E), E, r), Vf, hv))
  +hRr : {Nat.is_lt(S.blen(Hb.rview(rs, E, r)), Nat.add(Fz.N52(U32.to_nat(cap)), Nat.add(Ffl.N80(1n+U32.to_nat(cap)), 200n))) == False{} : Bool} = Equal.trans(Bool, Nat.is_lt(S.blen(Hb.rview(rs, E, r)), Nat.add(Fz.N52(U32.to_nat(cap)), Nat.add(Ffl.N80(1n+U32.to_nat(cap)), 200n))), Nat.is_lt(S.blen(Vf), Nat.add(Fz.N52(U32.to_nat(cap)), Nat.add(Ffl.N80(1n+U32.to_nat(cap)), 200n))), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.add(Fz.N52(U32.to_nat(cap)), Nat.add(Ffl.N80(1n+U32.to_nat(cap)), 200n))), S.blen(Hb.rview(rs, E, r)), S.blen(Vf), eL), hRm)
  +hp : {Nat.is_lt(1n+q, 1n+U32.to_nat(cap)) == True{} : Bool} = Nt.lt.le2(1n+q, f, 1n+U32.to_nat(cap), hf, hF)
  +hR = Ffw.RM(1n+q, f, U32.to_nat(cap), S.blen(Hb.rview(rs, E, r)), hp, hF, hRr)
  FLW2(f, d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, Q, hQ, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, mfl, S.blen(Vf), last, F.Fl{D.Cd{D.Inf{Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), cap, pos, last}, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, False{}}, 1n+q}, Ffl.SP{r, Arr.AR.toArr(Pk.packr(e, os)), cap, pos, False{}, 1n+q, 0n, hi, eL, hR, {==}})

# inside fz_loop (LB) (ffw's FB)
def FB2(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +mfl: U32, +e: Nat, +cap: U32, +last: Bool, +q: Nat, +os: List<&2, U32>, +pos: U32, +Vf: List<&2, Bool>, +f: Nat, +w: Fl.WS, +G: List<&2, U32>, +hf: {Nat.is_lt(1n+q, 1n+f) == True{} : Bool}, +hF: {Nat.is_lt(1n+f, 2n+U32.to_nat(cap)) == True{} : Bool}, +hw: Fv.WF(Fc.cy(d, rs, E), E, Fl.wip(w), Fl.wlo(w), Fl.whi(w), Fl.wbc(w), Vf), +hRm: {Nat.is_lt(S.blen(Vf), Nat.add(Fz.N52(U32.to_nat(cap)), Nat.add(Ffl.N80(1n+U32.to_nat(cap)), 200n))) == False{} : Bool}) -> FR2<d, rs, n, E, Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{}), last, S.blen(Vf), F.fl_loop(f, F.fl_out(F.fz_loop(1n+q, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), Fl.wip(w), Fl.wlo(w), Fl.whi(w), Fl.wbc(w), Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), Arr.AR.toArr(Fo.pks(e, G, Pk.packr(e, os), Pk.lenn(os))), pos, 0, 0}, mfl), Arr.AR.toArr(K.Cz(l1)), Arr.AR.toArr(T.SY(l1)), Arr.AR.toArr(K.Cz(l2)), Arr.AR.toArr(T.SY(l2)), n, cap, last, mfl), mfl)>:
  +hp : {Nat.is_lt(1n+q, 1n+U32.to_nat(cap)) == True{} : Bool} = Nt.lt.le2(q, f, U32.to_nat(cap), hf, hF)
  +hZ = Ffw.RZ(1n+q, U32.to_nat(cap), S.blen(Vf), hp, hRm)
  +hR = Ffw.RM(1n+q, 1n+f, U32.to_nat(cap), S.blen(Vf), hp, hF, hRm)
  FLW2(f, d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, Q, hQ, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, mfl, S.blen(Vf), last, F.fl_out(F.fz_loop(1n+q, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), Fl.wip(w), Fl.wlo(w), Fl.whi(w), Fl.wbc(w), Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), Arr.AR.toArr(Fo.pks(e, G, Pk.packr(e, os), Pk.lenn(os))), pos, 0, 0}, mfl), Arr.AR.toArr(K.Cz(l1)), Arr.AR.toArr(T.SY(l1)), Arr.AR.toArr(K.Cz(l2)), Arr.AR.toArr(T.SY(l2)), n, cap, last, mfl), Ffl.EXW(d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, Q, hQ, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, mfl, f, S.blen(Vf), cap, last, q, 0n, Vf, {==}, hR, F.fz_loop(1n+q, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), Fl.wip(w), Fl.wlo(w), Fl.whi(w), Fl.wbc(w), Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), Arr.AR.toArr(Fo.pks(e, G, Pk.packr(e, os), Pk.lenn(os))), pos, 0, 0}, mfl), Fz.FZW(1n+q, d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, Q, hQ, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, mfl, Fl.wip(w), Fl.wlo(w), Fl.whi(w), Fl.wbc(w), Arr.AR.toArr(Fo.pks(e, G, Pk.packr(e, os), Pk.lenn(os))), pos, 0, Vf, hZ, hw)))

# Exported: the state at a far stop with room for cap (ffw's FFW): F.codes'
# result is bad or a plain reader c bits on, 200 bits of view left
def FFW2(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +mfl: U32, +e: Nat, +cap: U32, +last: Bool, +q: Nat, +os: List<&2, U32>, +pos: U32, +Vf: List<&2, Bool>, -x: D.Cd, +hRm: {Nat.is_lt(S.blen(Vf), Nat.add(Fz.N52(U32.to_nat(cap)), Nat.add(Ffl.N80(1n+U32.to_nat(cap)), 200n))) == False{} : Bool}, h: Flc.STT(mfl, x, d, rs, n, e, Lt1, l1, nU1, Lt2, l2, nU2, cap, last, E, 1n+q, os, pos, Vf)) -> FR2<d, rs, n, E, Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{}), last, S.blen(Vf), x>:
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
                              FR2.tr(d, rs, n, E, Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{}), last, S.blen(Vf), x, F.fl_loop(f, F.Fl{D.Cd{D.Inf{Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(e, os)), cap, pos, last}, D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}, False{}}, 1n+q}, mfl), q1, FA2(d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, Q, hQ, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, mfl, e, cap, last, q, os, pos, Vf, f, r, hf, hF, hi, hv, hRm))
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
                              FR2.tr(d, rs, n, E, Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{}), last, S.blen(Vf), x, F.fl_loop(f, F.fl_out(F.fz_loop(1n+q, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), Fl.wip(w), Fl.wlo(w), Fl.whi(w), Fl.wbc(w), Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), Arr.AR.toArr(Fo.pks(e, G, Pk.packr(e, os), Pk.lenn(os))), pos, 0, 0}, mfl), Arr.AR.toArr(K.Cz(l1)), Arr.AR.toArr(T.SY(l1)), Arr.AR.toArr(K.Cz(l2)), Arr.AR.toArr(T.SY(l2)), n, cap, last, mfl), mfl), q1, FB2(d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, Q, hQ, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, mfl, e, cap, last, q, os, pos, Vf, f, w, G, hf, hF, hw, hRm))
