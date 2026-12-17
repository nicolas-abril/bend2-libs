# Lemma C's accept step, assembled (PAR-PLAN.md 3, C, Accept). At a
# restart snapshot at key (b, j), with the true window W (K = 32768 bytes)
# as the output window and G older, the program decodes the region once
# with the two plane histories (acc.bend's acc_seg) and resolves the two
# windows through W (acc_res). ACCS: the state it gets is the true
# segment's from the key, which the program never runs, and that segment
# ends as lemma A's does (RQS for the true invariant).
#
# The proof device is a third paired run XT = seg2 of the true start with
# plane 1 beside it, never run either: its plane 1 is the true segment
# and its plane 2 the plane-1 segment (SEG1/SEG2, start_at only passes
# the output array along), so the true segment's reader, position, phase
# and last flag are the planes' (a paired state shares them). Nothing
# compares models: SEGS gives each of the three runs (the true one from
# the restart's INV, the planes from PINV1/PINV2 of it) its own RQS, the
# suffix facts (wdi's FSFX) with TF/PF1/PF2 give ACC3's three equations,
# the positions give the lengths, and ACCW closes.
import Base
import ../../deflate/SPEC.bend as Sp
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/stream.bend as St
import ../../deflate/proof/hblock.bend as Hb
import ../../deflate/proof/wmodel.bend as Wm
import ../../deflate/proof/wput.bend as Wp
import ../../deflate/proof/wrun.bend as Wr
import ../../deflate/proof/whuf.bend as Wh
import ../../gzip-frame/proof/gmf.bend as Mf
import ../../deflate/proof/wstep.bend as Ws
import ../../deflate/proof/wdi.bend as Wdi
import ../../deflate/wdrive.bend as Wd
import ../../deflate/deflate.bend as D
import ../../deflate/window.bend as W
import ../specx.bend as X
import ../seg.bend as SG
import ../pair.bend as P2
import ../acc.bend as Ac
import ./seg.bend as Sg
import ./aseg.bend as As
import ./pair.bend as Pr
import ./plst.bend as Ps
import ./pinv.bend as Pv
import ./rest.bend as Rs
import ./accr.bend as Ar
import ./accw.bend as Aw
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../byte-words/words.bend as Words

# A window state's fields
# -----------------------

def fbr(z: W.Wz) -> D.Br:
  match z:
    case W.Wz{br, out, pos, ph, last}:
      br

def fout(z: W.Wz) -> Array<U32>:
  match z:
    case W.Wz{br, out, pos, ph, last}:
      out

def fpos(z: W.Wz) -> U32:
  match z:
    case W.Wz{br, out, pos, ph, last}:
      pos

def fph(z: W.Wz) -> W.Ph:
  match z:
    case W.Wz{br, out, pos, ph, last}:
      ph

def flast(z: W.Wz) -> Bool:
  match z:
    case W.Wz{br, out, pos, ph, last}:
      last

# a paired state from field equations
def MK(-b1: D.Br, -b2: D.Br, -u1: Array<U32>, -u2: Array<U32>, -v1: Array<U32>, -v2: Array<U32>, +p1: U32, +p2: U32, -h1: W.Ph, -h2: W.Ph, +l1: Bool, +l2: Bool,
    +eb: {b1 == b2 : D.Br}, +eu: {u1 == u2 : Array<U32>}, +ev: {v1 == v2 : Array<U32>}, +ep: {p1 == p2 : U32}, +eh: {h1 == h2 : W.Ph}, +el: {l1 == l2 : Bool}) -> {P2.Wz2{b1, u1, v1, p1, h1, l1} == P2.Wz2{b2, u2, v2, p2, h2, l2} : P2.Wz2}:
  Equal.trans(P2.Wz2, P2.Wz2{b1, u1, v1, p1, h1, l1}, P2.Wz2{b2, u1, v1, p1, h1, l1}, P2.Wz2{b2, u2, v2, p2, h2, l2}, Equal.cong(D.Br, P2.Wz2, x => P2.Wz2{x, u1, v1, p1, h1, l1}, b1, b2, eb),
  Equal.trans(P2.Wz2, P2.Wz2{b2, u1, v1, p1, h1, l1}, P2.Wz2{b2, u2, v1, p1, h1, l1}, P2.Wz2{b2, u2, v2, p2, h2, l2}, Equal.cong(Array<U32>, P2.Wz2, x => P2.Wz2{b2, x, v1, p1, h1, l1}, u1, u2, eu),
  Equal.trans(P2.Wz2, P2.Wz2{b2, u2, v1, p1, h1, l1}, P2.Wz2{b2, u2, v2, p1, h1, l1}, P2.Wz2{b2, u2, v2, p2, h2, l2}, Equal.cong(Array<U32>, P2.Wz2, x => P2.Wz2{b2, u2, x, p1, h1, l1}, v1, v2, ev),
  Equal.trans(P2.Wz2, P2.Wz2{b2, u2, v2, p1, h1, l1}, P2.Wz2{b2, u2, v2, p2, h1, l1}, P2.Wz2{b2, u2, v2, p2, h2, l2}, Equal.cong(U32, P2.Wz2, x => P2.Wz2{b2, u2, v2, x, h1, l1}, p1, p2, ep),
  Equal.trans(P2.Wz2, P2.Wz2{b2, u2, v2, p2, h1, l1}, P2.Wz2{b2, u2, v2, p2, h2, l1}, P2.Wz2{b2, u2, v2, p2, h2, l2}, Equal.cong(W.Ph, P2.Wz2, x => P2.Wz2{b2, u2, v2, p2, x, l1}, h1, h2, eh),
    Equal.cong(Bool, P2.Wz2, x => P2.Wz2{b2, u2, v2, p2, h2, x}, l1, l2, el))))))

# the planes of a paired state share the reader, position, phase and last
# flag: two states equal to them share them too
def SM(y: P2.Wz2, -bT: D.Br, -uT: Array<U32>, +pT: U32, -hT: W.Ph, +lT: Bool, -b1: D.Br, -u1: Array<U32>, +p1: U32, -h1: W.Ph, +l1: Bool,
    +c: {Pr.p1(y) == W.Wz{bT, uT, pT, hT, lT} : W.Wz}, +dd: {Pr.p2(y) == W.Wz{b1, u1, p1, h1, l1} : W.Wz})
    -> Sigma<&2, &2, {b1 == bT : D.Br}, _ => Sigma<&2, &2, {p1 == pT : U32}, _ => Sigma<&2, &2, {h1 == hT : W.Ph}, _ => {l1 == lT : Bool}>>>:
  match y:
    case P2.Wz2{br, o1, o2, pos, ph, last}:
      (Equal.trans(D.Br, b1, br, bT, Equal.sym(D.Br, br, b1, Equal.cong(W.Wz, D.Br, w => fbr(w), W.Wz{br, o2, pos, ph, last}, W.Wz{b1, u1, p1, h1, l1}, dd)), Equal.cong(W.Wz, D.Br, w => fbr(w), W.Wz{br, o1, pos, ph, last}, W.Wz{bT, uT, pT, hT, lT}, c)),
       (Equal.trans(U32, p1, pos, pT, Equal.sym(U32, pos, p1, Equal.cong(W.Wz, U32, w => fpos(w), W.Wz{br, o2, pos, ph, last}, W.Wz{b1, u1, p1, h1, l1}, dd)), Equal.cong(W.Wz, U32, w => fpos(w), W.Wz{br, o1, pos, ph, last}, W.Wz{bT, uT, pT, hT, lT}, c)),
       (Equal.trans(W.Ph, h1, ph, hT, Equal.sym(W.Ph, ph, h1, Equal.cong(W.Wz, W.Ph, w => fph(w), W.Wz{br, o2, pos, ph, last}, W.Wz{b1, u1, p1, h1, l1}, dd)), Equal.cong(W.Wz, W.Ph, w => fph(w), W.Wz{br, o1, pos, ph, last}, W.Wz{bT, uT, pT, hT, lT}, c)),
        Equal.trans(Bool, l1, last, lT, Equal.sym(Bool, last, l1, Equal.cong(W.Wz, Bool, w => flast(w), W.Wz{br, o2, pos, ph, last}, W.Wz{b1, u1, p1, h1, l1}, dd)), Equal.cong(W.Wz, Bool, w => flast(w), W.Wz{br, o1, pos, ph, last}, W.Wz{bT, uT, pT, hT, lT}, c)))))

def COMB.x(x: P2.Wz2, -bT: D.Br, +pT: U32, -hT: W.Ph, +lT: Bool, -b1: D.Br, -u1: Array<U32>, +p1: U32, -h1: W.Ph, +l1: Bool, -b2: D.Br, -u2: Array<U32>, +p2: U32, -h2: W.Ph, +l2: Bool,
    +a: {Pr.p1(x) == W.Wz{b1, u1, p1, h1, l1} : W.Wz}, +b: {Pr.p2(x) == W.Wz{b2, u2, p2, h2, l2} : W.Wz},
    +eb: {b1 == bT : D.Br}, +ep: {p1 == pT : U32}, +eh: {h1 == hT : W.Ph}, +el: {l1 == lT : Bool}) -> Sigma<&2, &2, {x == P2.Wz2{bT, u1, u2, pT, hT, lT} : P2.Wz2}, _ => Sigma<&2, &2, {p1 == pT : U32}, _ => {p2 == pT : U32}>>:
  match x:
    case P2.Wz2{br, o1, o2, pos, ph, last}:
      (MK(br, bT, o1, u1, o2, u2, pos, pT, ph, hT, last, lT,
        Equal.trans(D.Br, br, b1, bT, Equal.cong(W.Wz, D.Br, w => fbr(w), W.Wz{br, o1, pos, ph, last}, W.Wz{b1, u1, p1, h1, l1}, a), eb),
        Equal.cong(W.Wz, Array<U32>, w => fout(w), W.Wz{br, o1, pos, ph, last}, W.Wz{b1, u1, p1, h1, l1}, a),
        Equal.cong(W.Wz, Array<U32>, w => fout(w), W.Wz{br, o2, pos, ph, last}, W.Wz{b2, u2, p2, h2, l2}, b),
        Equal.trans(U32, pos, p1, pT, Equal.cong(W.Wz, U32, w => fpos(w), W.Wz{br, o1, pos, ph, last}, W.Wz{b1, u1, p1, h1, l1}, a), ep),
        Equal.trans(W.Ph, ph, h1, hT, Equal.cong(W.Wz, W.Ph, w => fph(w), W.Wz{br, o1, pos, ph, last}, W.Wz{b1, u1, p1, h1, l1}, a), eh),
        Equal.trans(Bool, last, l1, lT, Equal.cong(W.Wz, Bool, w => flast(w), W.Wz{br, o1, pos, ph, last}, W.Wz{b1, u1, p1, h1, l1}, a), el)),
       (ep, Equal.trans(U32, p2, pos, pT, Equal.sym(U32, pos, p2, Equal.cong(W.Wz, U32, w => fpos(w), W.Wz{br, o2, pos, ph, last}, W.Wz{b2, u2, p2, h2, l2}, b)),
         Equal.trans(U32, pos, p1, pT, Equal.cong(W.Wz, U32, w => fpos(w), W.Wz{br, o1, pos, ph, last}, W.Wz{b1, u1, p1, h1, l1}, a), ep))))

def COMB.m(x: P2.Wz2, -bT: D.Br, +pT: U32, -hT: W.Ph, +lT: Bool, -b1: D.Br, -u1: Array<U32>, +p1: U32, -h1: W.Ph, +l1: Bool, -b2: D.Br, -u2: Array<U32>, +p2: U32, -h2: W.Ph, +l2: Bool,
    +a: {Pr.p1(x) == W.Wz{b1, u1, p1, h1, l1} : W.Wz}, +b: {Pr.p2(x) == W.Wz{b2, u2, p2, h2, l2} : W.Wz},
    +sm: Sigma<&2, &2, {b1 == bT : D.Br}, _ => Sigma<&2, &2, {p1 == pT : U32}, _ => Sigma<&2, &2, {h1 == hT : W.Ph}, _ => {l1 == lT : Bool}>>>) -> Sigma<&2, &2, {x == P2.Wz2{bT, u1, u2, pT, hT, lT} : P2.Wz2}, _ => Sigma<&2, &2, {p1 == pT : U32}, _ => {p2 == pT : U32}>>:
  match sm:
    case (+eb, +r1):
      match r1:
        case (+ep, +r2):
          match r2:
            case (+eh, +el):
              COMB.x(x, bT, pT, hT, lT, b1, u1, p1, h1, l1, b2, u2, p2, h2, l2, a, b, eb, ep, eh, el)

# Exported: the program's paired state x, whose planes are L1 and L2, beside
# a paired state y whose planes are LT and L1, is LT's reader, position,
# phase and last flag with L1's and L2's windows
def COMB(x: P2.Wz2, y: P2.Wz2, -bT: D.Br, -uT: Array<U32>, +pT: U32, -hT: W.Ph, +lT: Bool, -b1: D.Br, -u1: Array<U32>, +p1: U32, -h1: W.Ph, +l1: Bool, -b2: D.Br, -u2: Array<U32>, +p2: U32, -h2: W.Ph, +l2: Bool,
    +a: {Pr.p1(x) == W.Wz{b1, u1, p1, h1, l1} : W.Wz}, +b: {Pr.p2(x) == W.Wz{b2, u2, p2, h2, l2} : W.Wz}, +c: {Pr.p1(y) == W.Wz{bT, uT, pT, hT, lT} : W.Wz}, +dd: {Pr.p2(y) == W.Wz{b1, u1, p1, h1, l1} : W.Wz})
    -> Sigma<&2, &2, {x == P2.Wz2{bT, u1, u2, pT, hT, lT} : P2.Wz2}, _ => Sigma<&2, &2, {p1 == pT : U32}, _ => {p2 == pT : U32}>>:
  COMB.m(x, bT, pT, hT, lT, b1, u1, p1, h1, l1, b2, u2, p2, h2, l2, a, b, SM(y, bT, uT, pT, hT, lT, b1, u1, p1, h1, l1, c, dd))

# Starting states
# ---------------

def PB1(z: W.Wz, o2: Array<U32>) -> {Pr.p1(P2.beside(z, o2)) == z : W.Wz}:
  match z:
    case W.Wz{br, out, pos, ph, last}:
      {==}

def STG(r: Array<U32> & U32, +b: U32, +j: U32, +n: U32, o: Array<U32>, o2: Array<U32>, +pos: U32) -> {Pr.p2(P2.beside(SG.st_go(r, b, j, n, o, pos), o2)) == SG.st_go(r, b, j, n, o2, pos) : W.Wz}:
  match r:
    case (a, x):
      {==}

# plane 2 beside start_at's state is start_at's state with that output
def STB(a: Array<U32>, +b: U32, +j: U32, +n: U32, o: Array<U32>, o2: Array<U32>, +pos: U32) -> {Pr.p2(P2.beside(SG.start_at(a, b, j, n, o, pos), o2)) == SG.start_at(a, b, j, n, o2, pos) : W.Wz}:
  STG(Words.byte_at(a, b), b, j, n, o, o2, pos)

# The invariant's facts
# ---------------------

def GM(+xb: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +T: List<&2, Bool>, +Q: Nat, +F: List<&2, U32>, +m: Wm.Mp, +r: Hb.RS, +os: List<&2, U32>, +G: List<&2, U32>, +pos: U32, +g: Wh.GI(0, xb, z, I, N, eof, T, Q, F, m, r, os, G, pos)) -> {Wm.msem(m, Lk.lapp(os, G)) == F : List<&2, U32>}:
  match g:
    case (+hi, +g1):
      match g1:
        case (+hP, +g2):
          match g2:
            case (+hV, +g3):
              match g3:
                case (+hp, +g4):
                  match g4:
                    case (+hg, +g5):
                      match g5:
                        case (+hw, +hs):
                          hs

def GP(+xb: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +T: List<&2, Bool>, +Q: Nat, +F: List<&2, U32>, +m: Wm.Mp, +r: Hb.RS, +os: List<&2, U32>, +G: List<&2, U32>, +pos: U32, +g: Wh.GI(0, xb, z, I, N, eof, T, Q, F, m, r, os, G, pos)) -> {U32.to_nat(pos) == Pk.lenn(os) : Nat}:
  match g:
    case (+hi, +g1):
      match g1:
        case (+hP, +g2):
          match g2:
            case (+hV, +g3):
              match g3:
                case (+hp, +g4):
                  hp

def IG(+xb: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +T: List<&2, Bool>, +Q: Nat, +F: List<&2, U32>, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +hI: Ws.INV(0, xb, z, I, N, eof, T, Q, F, G, os, pos, s)) -> Wh.GI(0, xb, z, I, N, eof, T, Q, F, Ws.smod(s), Ws.srd(s), os, G, pos):
  match hI:
    case (+g, +q):
      g

# the whole output is the history with something in front
def ISF(+xb: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +T: List<&2, Bool>, +Q: Nat, +F: List<&2, U32>, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +hI: Ws.INV(0, xb, z, I, N, eof, T, Q, F, G, os, pos, s)) -> Ws.SFX(F, Lk.lapp(os, G)):
  Wdi.FSFX(F, Ws.smod(s), Lk.lapp(os, G), GM(xb, z, I, N, eof, T, Q, F, Ws.smod(s), Ws.srd(s), os, G, pos, IG(xb, z, I, N, eof, T, Q, F, G, os, pos, s, hI)))

def IPS(+xb: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +T: List<&2, Bool>, +Q: Nat, +F: List<&2, U32>, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +hI: Ws.INV(0, xb, z, I, N, eof, T, Q, F, G, os, pos, s)) -> {U32.to_nat(pos) == Pk.lenn(os) : Nat}:
  GP(xb, z, I, N, eof, T, Q, F, Ws.smod(s), Ws.srd(s), os, G, pos, IG(xb, z, I, N, eof, T, Q, F, G, os, pos, s, hI))

# The segments' common hypotheses
# --------------------------------
# SEGS's facts about the input window, the output window and the fixed
# tables, in one value (the checker overflows its stack on a def with all
# of them, the accept step's and an invariant as separate parameters)
def ENV(+xb: Nat, +hxb: {Nat.is_lt(16n, xb) == False{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat) -> Data:
  Sigma<&2, &2, {Nat.is_lt(d, 32n) == True{} : Bool}, _ => Sigma<&2, &2, {Nat.is_lt(2n+d, 32n) == True{} : Bool}, _ => Sigma<&2, &2, {U32.to_nat(n) == N : Nat}, _ => Sigma<&2, &2, {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, _ => Sigma<&2, &2, {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, _ => Sigma<&2, &2, {Nat.is_lt(Wr.ew(xb, eof, N), Lk.Bd(d)) == True{} : Bool}, _ => Sigma<&2, &2, {Nat.is_lt(e, 32n) == True{} : Bool}, _ => Sigma<&2, &2, {Nat.is_lt(2n+e, 32n) == True{} : Bool}, _ => Sigma<&2, &2, {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, _ => Sigma<&2, &2, {S.p2(15n) == Q : Nat}, _ => Sigma<&2, &2, Nat, dF1 => Sigma<&2, &2, Arr.D.BT, FL => Sigma<&2, &2, List<&2, Nat>, lf => Sigma<&2, &2, {St.fixlit() == lf : List<&2, Nat>}, _ => Sigma<&2, &2, Nat, dF2 => Sigma<&2, &2, Arr.D.BT, FD => Sigma<&2, &2, List<&2, Nat>, ld => Sigma<&2, &2, {St.fixdst() == ld : List<&2, Nat>}, _ => Sigma<&2, &2, {D.fixed_rich() == D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})} : D.Hs}, _ => Sigma<&2, &2, {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}, _ => Sigma<&2, &2, {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool}, _ => {Nat.is_lt(Nat.add(N, 64n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}>>>>>>>>>>>>>>>>>>>>>

# SEGS with its hypotheses in one value
def SEGE(+xb: Nat, +hxb: {Nat.is_lt(16n, xb) == False{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +stop: U32, +env: ENV(xb, hxb, z, I, N, n, d, eof, e, lim, Q), +T: List<&2, Bool>, +F: List<&2, U32>, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +b: U32, +j: U32, +hbn: {Nat.is_lt(U32.to_nat(b), N) == True{} : Bool}, +inv: Ws.INV(0, xb, z, I, N, eof, T, Q, F, G, os, pos, Ws.SH{As.r0(b, U32.to_nat(b), j, U32.to_nat((8 - j : U32)), Pk.Sp(Wp.win(z, I, N), U32.to_nat(b))), o, fs, ps, False{}}))
    -> Sigma<&2, &2, Ws.Rr, y => Sg.RQS(0, xb, SG.seg(Wd.wfuel(n, lim), SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ar.AR(e, os), pos), lim, eof, stop, 0), z, I, N, n, d, eof, e, Q, T, F, G, lim, stop, os, y)>:
  match env:
    case (+hd, +r0):
      match r0:
        case (+h2, +r1):
          match r1:
            case (+hn, +r2):
              match r2:
                case (+hzI, +r3):
                  match r3:
                    case (+hE, +r4):
                      match r4:
                        case (+hEd, +r5):
                          match r5:
                            case (+he, +r6):
                              match r6:
                                case (+h2e, +r7):
                                  match r7:
                                    case (+hlim, +r8):
                                      match r8:
                                        case (+hQ, +r9):
                                          match r9:
                                            case (+dF1, +r10):
                                              match r10:
                                                case (+FL, +r11):
                                                  match r11:
                                                    case (+lf, +r12):
                                                      match r12:
                                                        case (+ef, +r13):
                                                          match r13:
                                                            case (+dF2, +r14):
                                                              match r14:
                                                                case (+FD, +r15):
                                                                  match r15:
                                                                    case (+ld, +r16):
                                                                      match r16:
                                                                        case (+ed, +r17):
                                                                          match r17:
                                                                            case (+hh, +r18):
                                                                              match r18:
                                                                                case (+hF1, +r19):
                                                                                  match r19:
                                                                                    case (+hF2, +r20):
                                                                                      Rs.SEGS(0, xb, hxb, z, I, N, n, d, eof, e, lim, Q, hd, h2, hn, hzI, hE, hEd, he, h2e, hlim, hQ, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, r20, stop, T, F, G, os, pos, o, fs, ps, hT, hO, b, j, hbn, inv)

def ENV.he(+xb: Nat, +hxb: {Nat.is_lt(16n, xb) == False{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +env: ENV(xb, hxb, z, I, N, n, d, eof, e, lim, Q)) -> {Nat.is_lt(e, 32n) == True{} : Bool}:
  match env:
    case (+hd, +r0):
      match r0:
        case (+h2, +r1):
          match r1:
            case (+hn, +r2):
              match r2:
                case (+hzI, +r3):
                  match r3:
                    case (+hE, +r4):
                      match r4:
                        case (+hEd, +r5):
                          match r5:
                            case (+he, +rk):
                              he

def ENV.h2e(+xb: Nat, +hxb: {Nat.is_lt(16n, xb) == False{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +env: ENV(xb, hxb, z, I, N, n, d, eof, e, lim, Q)) -> {Nat.is_lt(2n+e, 32n) == True{} : Bool}:
  match env:
    case (+hd, +r0):
      match r0:
        case (+h2, +r1):
          match r1:
            case (+hn, +r2):
              match r2:
                case (+hzI, +r3):
                  match r3:
                    case (+hE, +r4):
                      match r4:
                        case (+hEd, +r5):
                          match r5:
                            case (+he, +r6):
                              match r6:
                                case (+h2e, +rk):
                                  h2e

def ENV.hlim(+xb: Nat, +hxb: {Nat.is_lt(16n, xb) == False{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +env: ENV(xb, hxb, z, I, N, n, d, eof, e, lim, Q)) -> {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}:
  match env:
    case (+hd, +r0):
      match r0:
        case (+h2, +r1):
          match r1:
            case (+hn, +r2):
              match r2:
                case (+hzI, +r3):
                  match r3:
                    case (+hE, +r4):
                      match r4:
                        case (+hEd, +r5):
                          match r5:
                            case (+he, +r6):
                              match r6:
                                case (+h2e, +r7):
                                  match r7:
                                    case (+hlim, +rk):
                                      hlim

def ENV.hQ(+xb: Nat, +hxb: {Nat.is_lt(16n, xb) == False{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +env: ENV(xb, hxb, z, I, N, n, d, eof, e, lim, Q)) -> {S.p2(15n) == Q : Nat}:
  match env:
    case (+hd, +r0):
      match r0:
        case (+h2, +r1):
          match r1:
            case (+hn, +r2):
              match r2:
                case (+hzI, +r3):
                  match r3:
                    case (+hE, +r4):
                      match r4:
                        case (+hEd, +r5):
                          match r5:
                            case (+he, +r6):
                              match r6:
                                case (+h2e, +r7):
                                  match r7:
                                    case (+hlim, +r8):
                                      match r8:
                                        case (+hQ, +rk):
                                          hQ

# A run's outcome, as the accept step uses it
# -------------------------------------------

# the state, its position is its window's length, the window is at most
# lim, and the whole output is the history with something in front
def RQC(lhs: W.Wz, +d: Nat, +rs: List<&2, U32>, +n: U32, +e: Nat, +lim: U32, +F: List<&2, U32>, +G: List<&2, U32>, +x: Ws.Rr) -> Data:
  match x:
    case Ws.Rr{+os2, +pos2, +s2, +k}:
      Sigma<&2, &2, {lhs == Ws.wz(d, rs, n, e, os2, pos2, s2, k) : W.Wz}, _ =>
      Sigma<&2, &2, {U32.to_nat(pos2) == Pk.lenn(os2) : Nat}, _ =>
      Sigma<&2, &2, {Nat.is_lt(Pk.lenn(os2), 1n+U32.to_nat(lim)) == True{} : Bool}, _ => Ws.SFX(F, Lk.lapp(os2, G))>>>

def TOC.go(+xb: Nat, +hxb: {Nat.is_lt(16n, xb) == False{} : Bool}, lhs: W.Wz, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +Q: Nat, +T: List<&2, Bool>, +F: List<&2, U32>, +G: List<&2, U32>, +lim: U32, +stop: U32, +os: List<&2, U32>, +y: Ws.Rr, ry: Sg.RQS(0, xb, lhs, z, I, N, n, d, eof, e, Q, T, F, G, lim, stop, os, y))
    -> Sigma<&2, &2, Ws.Rr, x => RQC(lhs, d, Wp.win(z, I, N), n, e, lim, F, G, x)>:
  match y:
    case Ws.Rr{+os2, +pos2, +s2, +k}:
      match ry:
        case (+eq, +r1):
          match r1:
            case (+inv, +r2):
              match r2:
                case (+fn, +r3):
                  match r3:
                    case (+ow, +sx):
                      (Ws.Rr{os2, pos2, s2, k}, (eq, (IPS(xb, z, I, N, eof, T, Q, F, G, os2, pos2, s2, inv), (ow, ISF(xb, z, I, N, eof, T, Q, F, G, os2, pos2, s2, inv)))))

# Exported: RQS's outcome as RQC's
def TOC(+xb: Nat, +hxb: {Nat.is_lt(16n, xb) == False{} : Bool}, lhs: W.Wz, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +Q: Nat, +T: List<&2, Bool>, +F: List<&2, U32>, +G: List<&2, U32>, +lim: U32, +stop: U32, +os: List<&2, U32>, st: Sigma<&2, &2, Ws.Rr, y => Sg.RQS(0, xb, lhs, z, I, N, n, d, eof, e, Q, T, F, G, lim, stop, os, y)>)
    -> Sigma<&2, &2, Ws.Rr, x => RQC(lhs, d, Wp.win(z, I, N), n, e, lim, F, G, x)>:
  match st:
    case (+y, +ry):
      TOC.go(xb, hxb, lhs, z, I, N, n, d, eof, e, Q, T, F, G, lim, stop, os, y, ry)

# The equation
# ------------
# for any paired states x (the program's) and y (the proof device's) with
# planes L1, L2 and LT, L1, and the three runs' outcomes

def CORE.e(-x: P2.Wz2, -LT: W.Wz, +d: Nat, +rs: List<&2, U32>, +n: U32, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +lim: U32, +W: List<&2, U32>, +K: Nat, +hK: {Nat.mul(128n, 256n) == K : Nat}, +hWl: {List.length(&2, U32, W) == K : Nat}, +hWb: {Sp.is_bytes(W) == True{} : Bool}, +ew: Nat, +hew: {Nat.is_lt(ew, 32n) == True{} : Bool}, +hWe: {Nat.is_lt(Pk.lenn(Lk.rev_onto(W, [])), Lk.Bd(ew)) == True{} : Bool}, +Y: List<&2, U32>, +G: List<&2, U32>,
    +osT: List<&2, U32>, +posT: U32, +sT: Ws.Sp, +kT: Ws.Sk, +eqT: {LT == Ws.wz(d, rs, n, e, osT, posT, sT, kT) : W.Wz}, +hPT: {U32.to_nat(posT) == Pk.lenn(osT) : Nat}, +hb: {Nat.is_lt(Pk.lenn(osT), Lk.Bd(e)) == True{} : Bool}, +dT: List<&2, U32>, +eT: {Lk.lapp(X.rmap(W, Y), G) == Lk.lapp(dT, Lk.lapp(osT, G)) : List<&2, U32>},
    +os1: List<&2, U32>, +pos1: U32, +s1: Ws.Sp, +k1: Ws.Sk, +hP1: {U32.to_nat(pos1) == Pk.lenn(os1) : Nat}, +d1: List<&2, U32>, +e1: {Lk.lapp(X.rmap(X.plane1(X.marks_go(K, 0)), Y), []) == Lk.lapp(d1, Lk.lapp(os1, [])) : List<&2, U32>},
    +os2: List<&2, U32>, +pos2: U32, +s2: Ws.Sp, +k2: Ws.Sk, +hP2: {U32.to_nat(pos2) == Pk.lenn(os2) : Nat}, +d2: List<&2, U32>, +e2: {Lk.lapp(X.rmap(X.plane2(X.marks_go(K, 0)), Y), []) == Lk.lapp(d2, Lk.lapp(os2, [])) : List<&2, U32>},
    +cm3: Sigma<&2, &2, {x == P2.Wz2{Hb.BR(d, rs, n, Ws.srd(sT)), Ar.AR(e, os1), Ar.AR(e, os2), posT, Ws.wrap(kT, Ws.sph(sT)), Ws.slast(sT)} : P2.Wz2}, _ => Sigma<&2, &2, {pos1 == posT : U32}, _ => {pos2 == posT : U32}>>) -> {Ac.acc_res(x, Ar.AR(ew, Lk.rev_onto(W, [])), e) == LT : W.Wz}:
  match cm3:
    case (+cm, +r1):
      match r1:
        case (+e1p, +e2p):
          +h1 = Equal.trans(Nat, Pk.lenn(os1), U32.to_nat(pos1), Pk.lenn(osT), Equal.sym(Nat, U32.to_nat(pos1), Pk.lenn(os1), hP1), Equal.trans(Nat, U32.to_nat(pos1), U32.to_nat(posT), Pk.lenn(osT), Equal.cong(U32, Nat, q => U32.to_nat(q), pos1, posT, e1p), hPT))
          +h2 = Equal.trans(Nat, Pk.lenn(os2), U32.to_nat(pos2), Pk.lenn(osT), Equal.sym(Nat, U32.to_nat(pos2), Pk.lenn(os2), hP2), Equal.trans(Nat, U32.to_nat(pos2), U32.to_nat(posT), Pk.lenn(osT), Equal.cong(U32, Nat, q => U32.to_nat(q), pos2, posT, e2p), hPT))
          +aw = Aw.ACCW(W, ew, hew, hWe, hWb, K, hK, hWl, e, he, h2e, Y, G, osT, dT, eT, os1, d1, e1, os2, d2, e2, Pk.lenn(osT), {==}, h1, h2, Hb.BR(d, rs, n, Ws.srd(sT)), posT, Ws.wrap(kT, Ws.sph(sT)), Ws.slast(sT), hPT, hb)
          Equal.trans(W.Wz, Ac.acc_res(x, Ar.AR(ew, Lk.rev_onto(W, [])), e), Ac.acc_res(P2.Wz2{Hb.BR(d, rs, n, Ws.srd(sT)), Ar.AR(e, os1), Ar.AR(e, os2), posT, Ws.wrap(kT, Ws.sph(sT)), Ws.slast(sT)}, Ar.AR(ew, Lk.rev_onto(W, [])), e), LT,
            Equal.cong(P2.Wz2, W.Wz, q => Ac.acc_res(q, Ar.AR(ew, Lk.rev_onto(W, [])), e), x, P2.Wz2{Hb.BR(d, rs, n, Ws.srd(sT)), Ar.AR(e, os1), Ar.AR(e, os2), posT, Ws.wrap(kT, Ws.sph(sT)), Ws.slast(sT)}, cm),
            Equal.trans(W.Wz, Ac.acc_res(P2.Wz2{Hb.BR(d, rs, n, Ws.srd(sT)), Ar.AR(e, os1), Ar.AR(e, os2), posT, Ws.wrap(kT, Ws.sph(sT)), Ws.slast(sT)}, Ar.AR(ew, Lk.rev_onto(W, [])), e), Ws.wz(d, rs, n, e, osT, posT, sT, kT), LT, aw, Equal.sym(W.Wz, LT, Ws.wz(d, rs, n, e, osT, posT, sT, kT), eqT)))

def CORE.v(x: P2.Wz2, y: P2.Wz2, -LT: W.Wz, -L1: W.Wz, -L2: W.Wz, +d: Nat, +rs: List<&2, U32>, +n: U32, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +lim: U32, +W: List<&2, U32>, +K: Nat, +hK: {Nat.mul(128n, 256n) == K : Nat}, +hWl: {List.length(&2, U32, W) == K : Nat}, +hWb: {Sp.is_bytes(W) == True{} : Bool}, +ew: Nat, +hew: {Nat.is_lt(ew, 32n) == True{} : Bool}, +hWe: {Nat.is_lt(Pk.lenn(Lk.rev_onto(W, [])), Lk.Bd(ew)) == True{} : Bool}, +Y: List<&2, U32>, +G: List<&2, U32>,
    +p22: {Pr.p2(x) == L2 : W.Wz}, +F2: List<&2, U32>, +pf2: {F2 == Lk.lapp(X.rmap(X.plane2(X.marks_go(K, 0)), Y), []) : List<&2, U32>},
    +osT: List<&2, U32>, +posT: U32, +sT: Ws.Sp, +kT: Ws.Sk, +eqT: {LT == Ws.wz(d, rs, n, e, osT, posT, sT, kT) : W.Wz}, +c: {Pr.p1(y) == Ws.wz(d, rs, n, e, osT, posT, sT, kT) : W.Wz}, +hPT: {U32.to_nat(posT) == Pk.lenn(osT) : Nat}, +hb: {Nat.is_lt(Pk.lenn(osT), Lk.Bd(e)) == True{} : Bool}, +dT: List<&2, U32>, +eT: {Lk.lapp(X.rmap(W, Y), G) == Lk.lapp(dT, Lk.lapp(osT, G)) : List<&2, U32>},
    +os1: List<&2, U32>, +pos1: U32, +s1: Ws.Sp, +k1: Ws.Sk, +a: {Pr.p1(x) == Ws.wz(d, rs, n, e, os1, pos1, s1, k1) : W.Wz}, +dd: {Pr.p2(y) == Ws.wz(d, rs, n, e, os1, pos1, s1, k1) : W.Wz}, +hP1: {U32.to_nat(pos1) == Pk.lenn(os1) : Nat}, +d1: List<&2, U32>, +e1: {Lk.lapp(X.rmap(X.plane1(X.marks_go(K, 0)), Y), []) == Lk.lapp(d1, Lk.lapp(os1, [])) : List<&2, U32>},
    +y2: Ws.Rr, r2: RQC(L2, d, rs, n, e, lim, F2, [], y2)) -> {Ac.acc_res(x, Ar.AR(ew, Lk.rev_onto(W, [])), e) == LT : W.Wz}:
  match y2:
    case Ws.Rr{+os2, +pos2, +s2, +k2}:
      match r2:
        case (+eq2, +q1):
          match q1:
            case (+hP2, +q2):
              match q2:
                case (+ow2, +sf2):
                  match sf2:
                    case (+d2, +eF2):
                      +e2 = Equal.trans(List<&2, U32>, Lk.lapp(X.rmap(X.plane2(X.marks_go(K, 0)), Y), []), F2, Lk.lapp(d2, Lk.lapp(os2, [])), Equal.sym(List<&2, U32>, F2, Lk.lapp(X.rmap(X.plane2(X.marks_go(K, 0)), Y), []), pf2), eF2)
                      +bb = Equal.trans(W.Wz, Pr.p2(x), L2, Ws.wz(d, rs, n, e, os2, pos2, s2, k2), p22, eq2)
                      CORE.e(x, LT, d, rs, n, e, he, h2e, lim, W, K, hK, hWl, hWb, ew, hew, hWe, Y, G, osT, posT, sT, kT, eqT, hPT, hb, dT, eT, os1, pos1, s1, k1, hP1, d1, e1, os2, pos2, s2, k2, hP2, d2, e2,
                        COMB(x, y, Hb.BR(d, rs, n, Ws.srd(sT)), Ar.AR(e, osT), posT, Ws.wrap(kT, Ws.sph(sT)), Ws.slast(sT), Hb.BR(d, rs, n, Ws.srd(s1)), Ar.AR(e, os1), pos1, Ws.wrap(k1, Ws.sph(s1)), Ws.slast(s1), Hb.BR(d, rs, n, Ws.srd(s2)), Ar.AR(e, os2), pos2, Ws.wrap(k2, Ws.sph(s2)), Ws.slast(s2), a, bb, c, dd))

def CORE.u(x: P2.Wz2, y: P2.Wz2, -LT: W.Wz, -L1: W.Wz, -L2: W.Wz, +d: Nat, +rs: List<&2, U32>, +n: U32, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +lim: U32, +W: List<&2, U32>, +K: Nat, +hK: {Nat.mul(128n, 256n) == K : Nat}, +hWl: {List.length(&2, U32, W) == K : Nat}, +hWb: {Sp.is_bytes(W) == True{} : Bool}, +ew: Nat, +hew: {Nat.is_lt(ew, 32n) == True{} : Bool}, +hWe: {Nat.is_lt(Pk.lenn(Lk.rev_onto(W, [])), Lk.Bd(ew)) == True{} : Bool}, +Y: List<&2, U32>, +G: List<&2, U32>,
    +p11: {Pr.p1(x) == L1 : W.Wz}, +p22: {Pr.p2(x) == L2 : W.Wz}, +pT2: {Pr.p2(y) == L1 : W.Wz}, +F1: List<&2, U32>, +pf1: {F1 == Lk.lapp(X.rmap(X.plane1(X.marks_go(K, 0)), Y), []) : List<&2, U32>}, +F2: List<&2, U32>, +pf2: {F2 == Lk.lapp(X.rmap(X.plane2(X.marks_go(K, 0)), Y), []) : List<&2, U32>},
    +osT: List<&2, U32>, +posT: U32, +sT: Ws.Sp, +kT: Ws.Sk, +eqT: {LT == Ws.wz(d, rs, n, e, osT, posT, sT, kT) : W.Wz}, +c: {Pr.p1(y) == Ws.wz(d, rs, n, e, osT, posT, sT, kT) : W.Wz}, +hPT: {U32.to_nat(posT) == Pk.lenn(osT) : Nat}, +hb: {Nat.is_lt(Pk.lenn(osT), Lk.Bd(e)) == True{} : Bool}, +dT: List<&2, U32>, +eT: {Lk.lapp(X.rmap(W, Y), G) == Lk.lapp(dT, Lk.lapp(osT, G)) : List<&2, U32>},
    +y1: Ws.Rr, r1: RQC(L1, d, rs, n, e, lim, F1, [], y1), c2: Sigma<&2, &2, Ws.Rr, q => RQC(L2, d, rs, n, e, lim, F2, [], q)>) -> {Ac.acc_res(x, Ar.AR(ew, Lk.rev_onto(W, [])), e) == LT : W.Wz}:
  match y1:
    case Ws.Rr{+os1, +pos1, +s1, +k1}:
      match r1:
        case (+eq1, +q1):
          match q1:
            case (+hP1, +q2):
              match q2:
                case (+ow1, +sf1):
                  match sf1:
                    case (+d1, +eF1):
                      match c2:
                        case (+y2, +r2):
                          +e1 = Equal.trans(List<&2, U32>, Lk.lapp(X.rmap(X.plane1(X.marks_go(K, 0)), Y), []), F1, Lk.lapp(d1, Lk.lapp(os1, [])), Equal.sym(List<&2, U32>, F1, Lk.lapp(X.rmap(X.plane1(X.marks_go(K, 0)), Y), []), pf1), eF1)
                          +a = Equal.trans(W.Wz, Pr.p1(x), L1, Ws.wz(d, rs, n, e, os1, pos1, s1, k1), p11, eq1)
                          +dd = Equal.trans(W.Wz, Pr.p2(y), L1, Ws.wz(d, rs, n, e, os1, pos1, s1, k1), pT2, eq1)
                          CORE.v(x, y, LT, L1, L2, d, rs, n, e, he, h2e, lim, W, K, hK, hWl, hWb, ew, hew, hWe, Y, G, p22, F2, pf2, osT, posT, sT, kT, eqT, c, hPT, hb, dT, eT, os1, pos1, s1, k1, a, dd, hP1, d1, e1, y2, r2)

def CORE.t(x: P2.Wz2, y: P2.Wz2, -LT: W.Wz, -L1: W.Wz, -L2: W.Wz, +d: Nat, +rs: List<&2, U32>, +n: U32, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +lim: U32, +W: List<&2, U32>, +K: Nat, +hK: {Nat.mul(128n, 256n) == K : Nat}, +hWl: {List.length(&2, U32, W) == K : Nat}, +hWb: {Sp.is_bytes(W) == True{} : Bool}, +ew: Nat, +hew: {Nat.is_lt(ew, 32n) == True{} : Bool}, +hWe: {Nat.is_lt(Pk.lenn(Lk.rev_onto(W, [])), Lk.Bd(ew)) == True{} : Bool}, +Y: List<&2, U32>, +G: List<&2, U32>, +p11: {Pr.p1(x) == L1 : W.Wz}, +p22: {Pr.p2(x) == L2 : W.Wz}, +pT1: {Pr.p1(y) == LT : W.Wz}, +pT2: {Pr.p2(y) == L1 : W.Wz}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +F: List<&2, U32>, +tf: {F == Lk.lapp(X.rmap(W, Y), G) : List<&2, U32>}, +F1: List<&2, U32>, +pf1: {F1 == Lk.lapp(X.rmap(X.plane1(X.marks_go(K, 0)), Y), []) : List<&2, U32>}, +F2: List<&2, U32>, +pf2: {F2 == Lk.lapp(X.rmap(X.plane2(X.marks_go(K, 0)), Y), []) : List<&2, U32>},
    +yT: Ws.Rr, rT: RQC(LT, d, rs, n, e, lim, F, G, yT), c1: Sigma<&2, &2, Ws.Rr, q => RQC(L1, d, rs, n, e, lim, F1, [], q)>, c2: Sigma<&2, &2, Ws.Rr, q => RQC(L2, d, rs, n, e, lim, F2, [], q)>) -> {Ac.acc_res(x, Ar.AR(ew, Lk.rev_onto(W, [])), e) == LT : W.Wz}:
  match yT:
    case Ws.Rr{+osT, +posT, +sT, +kT}:
      match rT:
        case (+eqT, +q1):
          match q1:
            case (+hPT, +q2):
              match q2:
                case (+owT, +sfT):
                  match sfT:
                    case (+dT, +eFT):
                      match c1:
                        case (+y1, +r1):
                          +eT = Equal.trans(List<&2, U32>, Lk.lapp(X.rmap(W, Y), G), F, Lk.lapp(dT, Lk.lapp(osT, G)), Equal.sym(List<&2, U32>, F, Lk.lapp(X.rmap(W, Y), G), tf), eFT)
                          +c = Equal.trans(W.Wz, Pr.p1(y), LT, Ws.wz(d, rs, n, e, osT, posT, sT, kT), pT1, eqT)
                          +hb = Nt.lelt(Pk.lenn(osT), U32.to_nat(lim), Lk.Bd(e), owT, Nt.lt.add0(U32.to_nat(lim), Lk.Bd(e), hlim))
                          CORE.u(x, y, LT, L1, L2, d, rs, n, e, he, h2e, lim, W, K, hK, hWl, hWb, ew, hew, hWe, Y, G, p11, p22, pT2, F1, pf1, F2, pf2, osT, posT, sT, kT, eqT, c, hPT, hb, dT, eT, y1, r1, c2)

# Exported: the accept step's equation, for any x, y and outcomes
def CORE(x: P2.Wz2, y: P2.Wz2, -LT: W.Wz, -L1: W.Wz, -L2: W.Wz, +d: Nat, +rs: List<&2, U32>, +n: U32, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +lim: U32, +W: List<&2, U32>, +K: Nat, +hK: {Nat.mul(128n, 256n) == K : Nat}, +hWl: {List.length(&2, U32, W) == K : Nat}, +hWb: {Sp.is_bytes(W) == True{} : Bool}, +ew: Nat, +hew: {Nat.is_lt(ew, 32n) == True{} : Bool}, +hWe: {Nat.is_lt(Pk.lenn(Lk.rev_onto(W, [])), Lk.Bd(ew)) == True{} : Bool}, +Y: List<&2, U32>, +G: List<&2, U32>, +p11: {Pr.p1(x) == L1 : W.Wz}, +p22: {Pr.p2(x) == L2 : W.Wz}, +pT1: {Pr.p1(y) == LT : W.Wz}, +pT2: {Pr.p2(y) == L1 : W.Wz}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +F: List<&2, U32>, +tf: {F == Lk.lapp(X.rmap(W, Y), G) : List<&2, U32>}, +F1: List<&2, U32>, +pf1: {F1 == Lk.lapp(X.rmap(X.plane1(X.marks_go(K, 0)), Y), []) : List<&2, U32>}, +F2: List<&2, U32>, +pf2: {F2 == Lk.lapp(X.rmap(X.plane2(X.marks_go(K, 0)), Y), []) : List<&2, U32>},
    cT: Sigma<&2, &2, Ws.Rr, q => RQC(LT, d, rs, n, e, lim, F, G, q)>, c1: Sigma<&2, &2, Ws.Rr, q => RQC(L1, d, rs, n, e, lim, F1, [], q)>, c2: Sigma<&2, &2, Ws.Rr, q => RQC(L2, d, rs, n, e, lim, F2, [], q)>) -> {Ac.acc_res(x, Ar.AR(ew, Lk.rev_onto(W, [])), e) == LT : W.Wz}:
  match cT:
    case (+yT, +rT):
      CORE.t(x, y, LT, L1, L2, d, rs, n, e, he, h2e, lim, W, K, hK, hWl, hWb, ew, hew, hWe, Y, G, p11, p22, pT1, pT2, hlim, F, tf, F1, pf1, F2, pf2, yT, rT, c1, c2)

# The accept step
# ---------------

# Exported: the accept step. At a restart snapshot at key (b, j) whose
# invariant has the true window W (32768 bytes) as the output window, the
# planes' segment from the key (acc_seg, with plane histories
# onto(P1/P2, [])) resolved through W (acc_res) is the true segment's state
# from the key, and ends as lemma A's does
def ACCS(+mfl: U32, +xb: Nat, +hxb: {Nat.is_lt(16n, xb) == False{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +stop: U32, +env: ENV(xb, hxb, z, I, N, n, d, eof, e, lim, Q), +W: List<&2, U32>, +K: Nat, +hK: {Nat.mul(128n, 256n) == K : Nat}, +hWl: {List.length(&2, U32, W) == K : Nat}, +hWb: {Sp.is_bytes(W) == True{} : Bool}, +ew: Nat, +hew: {Nat.is_lt(ew, 32n) == True{} : Bool}, +hWe: {Nat.is_lt(Pk.lenn(Lk.rev_onto(W, [])), Lk.Bd(ew)) == True{} : Bool}, +T: List<&2, Bool>, +F: List<&2, U32>, +G: List<&2, U32>, +pos: U32, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(St.onto(W, [])), 1n+U32.to_nat(lim)) == True{} : Bool}, +b: U32, +j: U32, +hbn: {Nat.is_lt(U32.to_nat(b), N) == True{} : Bool}, +inv0: Ws.INV(mfl, xb, z, I, N, eof, T, Q, F, G, St.onto(W, []), pos, Ws.SH{As.r0(b, U32.to_nat(b), j, U32.to_nat((8 - j : U32)), Pk.Sp(Wp.win(z, I, N), U32.to_nat(b))), o, fs, ps, False{}})) -> Sigma<&2, &2, Ws.Rr, y => Sg.RQS(0, xb, Ac.acc_res(Ac.acc_seg(Wd.wfuel(n, lim), Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ar.AR(e, St.onto(X.plane1(X.marks_go(K, 0)), [])), Ar.AR(e, St.onto(X.plane2(X.marks_go(K, 0)), [])), pos, lim, eof, stop), Ar.AR(ew, Lk.rev_onto(W, [])), e), z, I, N, n, d, eof, e, Q, T, F, G, lim, stop, St.onto(W, []), y)>:
  +hQ = ENV.hQ(xb, hxb, z, I, N, n, d, eof, e, lim, Q, env)
  +inv = Mf.INV.z(mfl, xb, z, I, N, eof, T, Q, hQ, F, G, St.onto(W, []), pos, Ws.SH{As.r0(b, U32.to_nat(b), j, U32.to_nat((8 - j : U32)), Pk.Sp(Wp.win(z, I, N), U32.to_nat(b))), o, fs, ps, False{}}, inv0)
  +he = ENV.he(xb, hxb, z, I, N, n, d, eof, e, lim, Q, env)
  +h2e = ENV.h2e(xb, hxb, z, I, N, n, d, eof, e, lim, Q, env)
  +hlim = ENV.hlim(xb, hxb, z, I, N, n, d, eof, e, lim, Q, env)
  +eW = Pv.OL(W, K, hWl)
  +hO1 = Equal.trans(Bool, Nat.is_lt(Pk.lenn(St.onto(X.plane1(X.marks_go(K, 0)), [])), 1n+U32.to_nat(lim)), Nat.is_lt(Pk.lenn(St.onto(W, [])), 1n+U32.to_nat(lim)), True{},
    Equal.cong(Nat, Bool, q => Nat.is_lt(q, 1n+U32.to_nat(lim)), Pk.lenn(St.onto(X.plane1(X.marks_go(K, 0)), [])), Pk.lenn(St.onto(W, [])), Equal.trans(Nat, Pk.lenn(St.onto(X.plane1(X.marks_go(K, 0)), [])), K, Pk.lenn(St.onto(W, [])), Pv.OL(X.plane1(X.marks_go(K, 0)), K, Ps.PLEN1(K)), Equal.sym(Nat, Pk.lenn(St.onto(W, [])), K, eW))), hO)
  +hO2 = Equal.trans(Bool, Nat.is_lt(Pk.lenn(St.onto(X.plane2(X.marks_go(K, 0)), [])), 1n+U32.to_nat(lim)), Nat.is_lt(Pk.lenn(St.onto(W, [])), 1n+U32.to_nat(lim)), True{},
    Equal.cong(Nat, Bool, q => Nat.is_lt(q, 1n+U32.to_nat(lim)), Pk.lenn(St.onto(X.plane2(X.marks_go(K, 0)), [])), Pk.lenn(St.onto(W, [])), Equal.trans(Nat, Pk.lenn(St.onto(X.plane2(X.marks_go(K, 0)), [])), K, Pk.lenn(St.onto(W, [])), Pv.OL(X.plane2(X.marks_go(K, 0)), K, Ps.PLEN2(K)), Equal.sym(Nat, Pk.lenn(St.onto(W, [])), K, eW))), hO)
  +i1 = Pv.PINV1(0, xb, hxb, z, I, N, eof, T, Q, hQ, F, G, W, K, hK, hWl, pos, As.r0(b, U32.to_nat(b), j, U32.to_nat((8 - j : U32)), Pk.Sp(Wp.win(z, I, N), U32.to_nat(b))), o, fs, ps, inv)
  +i2 = Pv.PINV2(0, xb, hxb, z, I, N, eof, T, Q, hQ, F, G, W, K, hK, hWl, pos, As.r0(b, U32.to_nat(b), j, U32.to_nat((8 - j : U32)), Pk.Sp(Wp.win(z, I, N), U32.to_nat(b))), o, fs, ps, inv)
  +tf = Pv.TF(0, xb, hxb, z, I, N, eof, T, Q, hQ, F, G, W, K, hK, hWl, pos, As.r0(b, U32.to_nat(b), j, U32.to_nat((8 - j : U32)), Pk.Sp(Wp.win(z, I, N), U32.to_nat(b))), o, fs, ps, inv)
  +pf1 = Pv.PF1(0, xb, hxb, z, I, N, eof, T, Q, hQ, F, G, W, K, hK, hWl, pos, As.r0(b, U32.to_nat(b), j, U32.to_nat((8 - j : U32)), Pk.Sp(Wp.win(z, I, N), U32.to_nat(b))), o, fs, ps, inv)
  +pf2 = Pv.PF2(0, xb, hxb, z, I, N, eof, T, Q, hQ, F, G, W, K, hK, hWl, pos, As.r0(b, U32.to_nat(b), j, U32.to_nat((8 - j : U32)), Pk.Sp(Wp.win(z, I, N), U32.to_nat(b))), o, fs, ps, inv)
  +sT = SEGE(xb, hxb, z, I, N, n, d, eof, e, lim, Q, stop, env, T, F, G, St.onto(W, []), pos, o, fs, ps, hT, hO, b, j, hbn, inv)
  +s1 = SEGE(xb, hxb, z, I, N, n, d, eof, e, lim, Q, stop, env, T, St.sem(fs, Lk.lapp(St.onto(X.plane1(X.marks_go(K, 0)), []), [])), [], St.onto(X.plane1(X.marks_go(K, 0)), []), pos, o, fs, ps, hT, hO1, b, j, hbn, i1)
  +s2 = SEGE(xb, hxb, z, I, N, n, d, eof, e, lim, Q, stop, env, T, St.sem(fs, Lk.lapp(St.onto(X.plane2(X.marks_go(K, 0)), []), [])), [], St.onto(X.plane2(X.marks_go(K, 0)), []), pos, o, fs, ps, hT, hO2, b, j, hbn, i2)
  +pT1 = Equal.trans(W.Wz, Pr.p1(P2.seg2(Wd.wfuel(n, lim), P2.beside(SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ar.AR(e, St.onto(W, [])), pos), Ar.AR(e, St.onto(X.plane1(X.marks_go(K, 0)), []))), lim, eof, stop)), SG.seg(Wd.wfuel(n, lim), Pr.p1(P2.beside(SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ar.AR(e, St.onto(W, [])), pos), Ar.AR(e, St.onto(X.plane1(X.marks_go(K, 0)), [])))), lim, eof, stop, 0), SG.seg(Wd.wfuel(n, lim), SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ar.AR(e, St.onto(W, [])), pos), lim, eof, stop, 0), Pr.SEG1(Wd.wfuel(n, lim), P2.beside(SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ar.AR(e, St.onto(W, [])), pos), Ar.AR(e, St.onto(X.plane1(X.marks_go(K, 0)), []))), lim, eof, stop),
    Equal.cong(W.Wz, W.Wz, w => SG.seg(Wd.wfuel(n, lim), w, lim, eof, stop, 0), Pr.p1(P2.beside(SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ar.AR(e, St.onto(W, [])), pos), Ar.AR(e, St.onto(X.plane1(X.marks_go(K, 0)), [])))), SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ar.AR(e, St.onto(W, [])), pos), PB1(SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ar.AR(e, St.onto(W, [])), pos), Ar.AR(e, St.onto(X.plane1(X.marks_go(K, 0)), [])))))
  +pT2 = Equal.trans(W.Wz, Pr.p2(P2.seg2(Wd.wfuel(n, lim), P2.beside(SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ar.AR(e, St.onto(W, [])), pos), Ar.AR(e, St.onto(X.plane1(X.marks_go(K, 0)), []))), lim, eof, stop)), SG.seg(Wd.wfuel(n, lim), Pr.p2(P2.beside(SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ar.AR(e, St.onto(W, [])), pos), Ar.AR(e, St.onto(X.plane1(X.marks_go(K, 0)), [])))), lim, eof, stop, 0), SG.seg(Wd.wfuel(n, lim), SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ar.AR(e, St.onto(X.plane1(X.marks_go(K, 0)), [])), pos), lim, eof, stop, 0), Pr.SEG2(Wd.wfuel(n, lim), P2.beside(SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ar.AR(e, St.onto(W, [])), pos), Ar.AR(e, St.onto(X.plane1(X.marks_go(K, 0)), []))), lim, eof, stop),
    Equal.cong(W.Wz, W.Wz, w => SG.seg(Wd.wfuel(n, lim), w, lim, eof, stop, 0), Pr.p2(P2.beside(SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ar.AR(e, St.onto(W, [])), pos), Ar.AR(e, St.onto(X.plane1(X.marks_go(K, 0)), [])))), SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ar.AR(e, St.onto(X.plane1(X.marks_go(K, 0)), [])), pos), STB(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ar.AR(e, St.onto(W, [])), Ar.AR(e, St.onto(X.plane1(X.marks_go(K, 0)), [])), pos)))
  +p11 = Equal.trans(W.Wz, Pr.p1(Ac.acc_seg(Wd.wfuel(n, lim), Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ar.AR(e, St.onto(X.plane1(X.marks_go(K, 0)), [])), Ar.AR(e, St.onto(X.plane2(X.marks_go(K, 0)), [])), pos, lim, eof, stop)), SG.seg(Wd.wfuel(n, lim), Pr.p1(P2.beside(SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ar.AR(e, St.onto(X.plane1(X.marks_go(K, 0)), [])), pos), Ar.AR(e, St.onto(X.plane2(X.marks_go(K, 0)), [])))), lim, eof, stop, 0), SG.seg(Wd.wfuel(n, lim), SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ar.AR(e, St.onto(X.plane1(X.marks_go(K, 0)), [])), pos), lim, eof, stop, 0), Pr.SEG1(Wd.wfuel(n, lim), P2.beside(SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ar.AR(e, St.onto(X.plane1(X.marks_go(K, 0)), [])), pos), Ar.AR(e, St.onto(X.plane2(X.marks_go(K, 0)), []))), lim, eof, stop),
    Equal.cong(W.Wz, W.Wz, w => SG.seg(Wd.wfuel(n, lim), w, lim, eof, stop, 0), Pr.p1(P2.beside(SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ar.AR(e, St.onto(X.plane1(X.marks_go(K, 0)), [])), pos), Ar.AR(e, St.onto(X.plane2(X.marks_go(K, 0)), [])))), SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ar.AR(e, St.onto(X.plane1(X.marks_go(K, 0)), [])), pos), PB1(SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ar.AR(e, St.onto(X.plane1(X.marks_go(K, 0)), [])), pos), Ar.AR(e, St.onto(X.plane2(X.marks_go(K, 0)), [])))))
  +p22 = Equal.trans(W.Wz, Pr.p2(Ac.acc_seg(Wd.wfuel(n, lim), Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ar.AR(e, St.onto(X.plane1(X.marks_go(K, 0)), [])), Ar.AR(e, St.onto(X.plane2(X.marks_go(K, 0)), [])), pos, lim, eof, stop)), SG.seg(Wd.wfuel(n, lim), Pr.p2(P2.beside(SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ar.AR(e, St.onto(X.plane1(X.marks_go(K, 0)), [])), pos), Ar.AR(e, St.onto(X.plane2(X.marks_go(K, 0)), [])))), lim, eof, stop, 0), SG.seg(Wd.wfuel(n, lim), SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ar.AR(e, St.onto(X.plane2(X.marks_go(K, 0)), [])), pos), lim, eof, stop, 0), Pr.SEG2(Wd.wfuel(n, lim), P2.beside(SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ar.AR(e, St.onto(X.plane1(X.marks_go(K, 0)), [])), pos), Ar.AR(e, St.onto(X.plane2(X.marks_go(K, 0)), []))), lim, eof, stop),
    Equal.cong(W.Wz, W.Wz, w => SG.seg(Wd.wfuel(n, lim), w, lim, eof, stop, 0), Pr.p2(P2.beside(SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ar.AR(e, St.onto(X.plane1(X.marks_go(K, 0)), [])), pos), Ar.AR(e, St.onto(X.plane2(X.marks_go(K, 0)), [])))), SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ar.AR(e, St.onto(X.plane2(X.marks_go(K, 0)), [])), pos), STB(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ar.AR(e, St.onto(X.plane1(X.marks_go(K, 0)), [])), Ar.AR(e, St.onto(X.plane2(X.marks_go(K, 0)), [])), pos)))
  +eq = CORE(Ac.acc_seg(Wd.wfuel(n, lim), Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ar.AR(e, St.onto(X.plane1(X.marks_go(K, 0)), [])), Ar.AR(e, St.onto(X.plane2(X.marks_go(K, 0)), [])), pos, lim, eof, stop), P2.seg2(Wd.wfuel(n, lim), P2.beside(SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ar.AR(e, St.onto(W, [])), pos), Ar.AR(e, St.onto(X.plane1(X.marks_go(K, 0)), []))), lim, eof, stop), SG.seg(Wd.wfuel(n, lim), SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ar.AR(e, St.onto(W, [])), pos), lim, eof, stop, 0), SG.seg(Wd.wfuel(n, lim), SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ar.AR(e, St.onto(X.plane1(X.marks_go(K, 0)), [])), pos), lim, eof, stop, 0), SG.seg(Wd.wfuel(n, lim), SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ar.AR(e, St.onto(X.plane2(X.marks_go(K, 0)), [])), pos), lim, eof, stop, 0), d, Wp.win(z, I, N), n, e, he, h2e, lim, W, K, hK, hWl, hWb, ew, hew, hWe, St.sem(fs, St.onto(X.marks(K), [])), G, p11, p22, pT1, pT2, hlim, F, tf, St.sem(fs, Lk.lapp(St.onto(X.plane1(X.marks_go(K, 0)), []), [])), pf1, St.sem(fs, Lk.lapp(St.onto(X.plane2(X.marks_go(K, 0)), []), [])), pf2,
    TOC(xb, hxb, SG.seg(Wd.wfuel(n, lim), SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ar.AR(e, St.onto(W, [])), pos), lim, eof, stop, 0), z, I, N, n, d, eof, e, Q, T, F, G, lim, stop, St.onto(W, []), sT), TOC(xb, hxb, SG.seg(Wd.wfuel(n, lim), SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ar.AR(e, St.onto(X.plane1(X.marks_go(K, 0)), [])), pos), lim, eof, stop, 0), z, I, N, n, d, eof, e, Q, T, St.sem(fs, Lk.lapp(St.onto(X.plane1(X.marks_go(K, 0)), []), [])), [], lim, stop, St.onto(X.plane1(X.marks_go(K, 0)), []), s1), TOC(xb, hxb, SG.seg(Wd.wfuel(n, lim), SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ar.AR(e, St.onto(X.plane2(X.marks_go(K, 0)), [])), pos), lim, eof, stop, 0), z, I, N, n, d, eof, e, Q, T, St.sem(fs, Lk.lapp(St.onto(X.plane2(X.marks_go(K, 0)), []), [])), [], lim, stop, St.onto(X.plane2(X.marks_go(K, 0)), []), s2))
  Sg.RQT(0, xb, Ac.acc_res(Ac.acc_seg(Wd.wfuel(n, lim), Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ar.AR(e, St.onto(X.plane1(X.marks_go(K, 0)), [])), Ar.AR(e, St.onto(X.plane2(X.marks_go(K, 0)), [])), pos, lim, eof, stop), Ar.AR(ew, Lk.rev_onto(W, [])), e), SG.seg(Wd.wfuel(n, lim), SG.start_at(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), b, j, n, Ar.AR(e, St.onto(W, [])), pos), lim, eof, stop, 0), eq, z, I, N, n, d, eof, e, Q, T, F, G, lim, stop, St.onto(W, []), St.onto(W, []), ([], {==}), sT)
