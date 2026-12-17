# Lemma C's accept step: the planes' runs (PAR-PLAN.md 3, C, Accept). At a
# restart with the window W of K = 32768 elements (padded at a member's
# start) as the output window and G older, the true invariant's model is
# well formed after each plane Pi of the markers and writes rmap(Pi, Y)
# after it (lemma B's WFL and semw), so each plane's run from the key has
# the invariant for the same model (PINV1/PINV2: only the history and the
# output change), and the true output is rmap(W, Y) followed by G (TF).
import Base
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/stream.bend as St
import ../../deflate/proof/decoder.bend as Dc
import ../../deflate/proof/hblock.bend as Hb
import ../../deflate/proof/hdyn.bend as Hy
import ../../deflate/proof/wloc.bend as Wl
import ../../deflate/proof/cs5.bend as C5
import ../../deflate/proof/cr5.bend as C5r
import ../../deflate/deflate.bend as D
import ../../deflate/proof/cs11.bend as C11
import ../../deflate/proof/enloop.bend as El
import ../../deflate/proof/enhist.bend as Eh
import ../specx.bend as X
import ./subst.bend as Sb
import ./valid.bend as Va
import ./plst.bend as Ps
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

import ./accept.bend as Ac
import ../../deflate/proof/wmodel.bend as Wm
import ../../deflate/proof/wstep.bend as Ws
import ../../deflate/proof/whuf.bend as Wh
import ../../deflate/proof/wmem.bend as Mw
import ../../deflate/proof/hblock.bend as Hb2
import ../../deflate/proof/reader.bend as Rd

# a window of K elements, most recent first, has K elements
def OL(+w: List<&2, U32>, +K: Nat, +hl: {List.length(&2, U32, w) == K : Nat}) -> {Pk.lenn(St.onto(w, [])) == K : Nat}:
  Equal.trans(Nat, Pk.lenn(St.onto(w, [])), Nat.add(List.length(&2, U32, w), 0n), K, C5.onto.len(w, []), Equal.trans(Nat, Nat.add(List.length(&2, U32, w), 0n), List.length(&2, U32, w), K, Arr.C4.Nat.add_zero(List.length(&2, U32, w)), hl))

def INV.W(+mfl: U32, +xb: Nat, +hxb: {Nat.is_lt(16n, xb) == False{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +T: List<&2, Bool>, +Q: Nat, +eP: {S.p2(15n) == Q : Nat}, +F: List<&2, U32>, +G: List<&2, U32>, +W: List<&2, U32>, +K: Nat, +hK: {Nat.mul(128n, 256n) == K : Nat}, +hWl: {List.length(&2, U32, W) == K : Nat}, +pos: U32, +r: Hb2.RS, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +hI: Ws.INV(mfl, xb, z, I, N, eof, T, Q, F, G, St.onto(W, []), pos, Ws.SH{r, o, fs, ps, False{}})) -> {Dc.wfg(fs, Lk.lapp(St.onto(W, []), G), Q) == True{} : Bool}:
  match hI:
    case (+g, +q):
      match g:
        case (+hi, +g1):
          match g1:
            case (+hP, +g2):
              match g2:
                case (+hV, +g3):
                  match g3:
                    case (+hpos, +g4):
                      match g4:
                        case (+hg, +g5):
                          match g5:
                            case (+hW, +hS):
                              Arr.BP.and.l(Dc.wfg(fs, Lk.lapp(St.onto(W, []), G), Q), Mw.mwm(Wm.MH{o, fs, ps}, St.onto(W, []), mfl, Q), hW)

def INV.S(+mfl: U32, +xb: Nat, +hxb: {Nat.is_lt(16n, xb) == False{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +T: List<&2, Bool>, +Q: Nat, +eP: {S.p2(15n) == Q : Nat}, +F: List<&2, U32>, +G: List<&2, U32>, +W: List<&2, U32>, +K: Nat, +hK: {Nat.mul(128n, 256n) == K : Nat}, +hWl: {List.length(&2, U32, W) == K : Nat}, +pos: U32, +r: Hb2.RS, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +hI: Ws.INV(mfl, xb, z, I, N, eof, T, Q, F, G, St.onto(W, []), pos, Ws.SH{r, o, fs, ps, False{}})) -> {St.sem(fs, Lk.lapp(St.onto(W, []), G)) == F : List<&2, U32>}:
  match hI:
    case (+g, +q):
      match g:
        case (+hi, +g1):
          match g1:
            case (+hP, +g2):
              match g2:
                case (+hV, +g3):
                  match g3:
                    case (+hpos, +g4):
                      match g4:
                        case (+hg, +g5):
                          match g5:
                            case (+hW, +hS):
                              hS

# Exported: the true output is rmap(W, Y) then G
def TF(+mfl: U32, +xb: Nat, +hxb: {Nat.is_lt(16n, xb) == False{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +T: List<&2, Bool>, +Q: Nat, +eP: {S.p2(15n) == Q : Nat}, +F: List<&2, U32>, +G: List<&2, U32>, +W: List<&2, U32>, +K: Nat, +hK: {Nat.mul(128n, 256n) == K : Nat}, +hWl: {List.length(&2, U32, W) == K : Nat}, +pos: U32, +r: Hb2.RS, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +hI: Ws.INV(mfl, xb, z, I, N, eof, T, Q, F, G, St.onto(W, []), pos, Ws.SH{r, o, fs, ps, False{}})) -> {F == Lk.lapp(X.rmap(W, St.sem(fs, St.onto(X.marks(K), []))), G) : List<&2, U32>}:
  +hW = INV.W(mfl, xb, hxb, z, I, N, eof, T, Q, eP, F, G, W, K, hK, hWl, pos, r, o, fs, ps, hI)
  +hS = INV.S(mfl, xb, hxb, z, I, N, eof, T, Q, eP, F, G, W, K, hK, hWl, pos, r, o, fs, ps, hI)
  +ww = Ac.WFL(fs, Lk.lapp(St.onto(W, []), G), St.onto(W, []), Q, eP, hW, Ac.wlen(W, K, hK, hWl, Q, eP))
  +ext = Eh.sem.ext(fs, St.onto(W, []), G, Q, True{}, Equal.trans(Bool, El.wfc(fs, St.onto(W, []), Q, True{}), Dc.wfg(fs, St.onto(W, []), Q), True{}, El.wfc.wfg(fs, St.onto(W, []), Q), ww))
  Equal.trans(List<&2, U32>, F, St.sem(fs, Lk.lapp(St.onto(W, []), G)), Lk.lapp(X.rmap(W, St.sem(fs, St.onto(X.marks(K), []))), G), Equal.sym(List<&2, U32>, St.sem(fs, Lk.lapp(St.onto(W, []), G)), F, hS),
    Equal.trans(List<&2, U32>, St.sem(fs, Lk.lapp(St.onto(W, []), G)), Lk.lapp(St.sem(fs, St.onto(W, [])), G), Lk.lapp(X.rmap(W, St.sem(fs, St.onto(X.marks(K), []))), G), ext,
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.lapp(l, G), St.sem(fs, St.onto(W, [])), X.rmap(W, St.sem(fs, St.onto(X.marks(K), []))), Ac.semw(fs, Lk.lapp(St.onto(W, []), G), Q, hW, W, K, hK, hWl))))

def PINV1.go(+mfl: U32, +xb: Nat, +hxb: {Nat.is_lt(16n, xb) == False{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +T: List<&2, Bool>, +Q: Nat, +eP: {S.p2(15n) == Q : Nat}, +F: List<&2, U32>, +G: List<&2, U32>, +W: List<&2, U32>, +K: Nat, +hK: {Nat.mul(128n, 256n) == K : Nat}, +hWl: {List.length(&2, U32, W) == K : Nat}, +pos: U32, +r: Hb2.RS, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +hI: Ws.INV(mfl, xb, z, I, N, eof, T, Q, F, G, St.onto(W, []), pos, Ws.SH{r, o, fs, ps, False{}}), +mw: {Dc.wfg(fs, Lk.lapp(St.onto(X.plane1(X.marks_go(K, 0)), []), []), Q) == True{} : Bool}) -> Ws.INV(0, xb, z, I, N, eof, T, Q, St.sem(fs, Lk.lapp(St.onto(X.plane1(X.marks_go(K, 0)), []), [])), [], St.onto(X.plane1(X.marks_go(K, 0)), []), pos, Ws.SH{r, o, fs, ps, False{}}):
  match hI:
    case (+g, +q):
      match g:
        case (+hi, +g1):
          match g1:
            case (+hP, +g2):
              match g2:
                case (+hV, +g3):
                  match g3:
                    case (+hpos, +g4):
                      +hp = Equal.trans(Nat, U32.to_nat(pos), K, Pk.lenn(St.onto(X.plane1(X.marks_go(K, 0)), [])), Equal.trans(Nat, U32.to_nat(pos), Pk.lenn(St.onto(W, [])), K, hpos, OL(W, K, hWl)), Equal.sym(Nat, Pk.lenn(St.onto(X.plane1(X.marks_go(K, 0)), [])), K, OL(X.plane1(X.marks_go(K, 0)), K, Ps.PLEN1(K))))
                      (((hi, (hP, (hV, (hp, ({==}, (Eh.and.tt(Dc.wfg(fs, Lk.lapp(St.onto(X.plane1(X.marks_go(K, 0)), []), []), Q), Mw.mwm(Wm.MH{o, fs, ps}, St.onto(X.plane1(X.marks_go(K, 0)), []), 0, Q), mw, Wh.MW0(Wm.MH{o, fs, ps}, St.onto(X.plane1(X.marks_go(K, 0)), []), [], Q, eP, {==}, mw)), {==})))))), q))

# Exported: plane 1's run has the invariant for the same model
def PINV1(+mfl: U32, +xb: Nat, +hxb: {Nat.is_lt(16n, xb) == False{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +T: List<&2, Bool>, +Q: Nat, +eP: {S.p2(15n) == Q : Nat}, +F: List<&2, U32>, +G: List<&2, U32>, +W: List<&2, U32>, +K: Nat, +hK: {Nat.mul(128n, 256n) == K : Nat}, +hWl: {List.length(&2, U32, W) == K : Nat}, +pos: U32, +r: Hb2.RS, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +hI: Ws.INV(mfl, xb, z, I, N, eof, T, Q, F, G, St.onto(W, []), pos, Ws.SH{r, o, fs, ps, False{}})) -> Ws.INV(0, xb, z, I, N, eof, T, Q, St.sem(fs, Lk.lapp(St.onto(X.plane1(X.marks_go(K, 0)), []), [])), [], St.onto(X.plane1(X.marks_go(K, 0)), []), pos, Ws.SH{r, o, fs, ps, False{}}):
  +hW = INV.W(mfl, xb, hxb, z, I, N, eof, T, Q, eP, F, G, W, K, hK, hWl, pos, r, o, fs, ps, hI)
  +eN = Lk.lapp.nil(St.onto(X.plane1(X.marks_go(K, 0)), []))
  +hl = Equal.trans(Bool, Nat.is_lt(Pk.lenn(Lk.lapp(St.onto(X.plane1(X.marks_go(K, 0)), []), [])), Q), Nat.is_lt(Pk.lenn(St.onto(X.plane1(X.marks_go(K, 0)), [])), Q), False{}, Equal.cong(List<&2, U32>, Bool, l => Nat.is_lt(Pk.lenn(l), Q), Lk.lapp(St.onto(X.plane1(X.marks_go(K, 0)), []), []), St.onto(X.plane1(X.marks_go(K, 0)), []), eN), Ac.wlen(X.plane1(X.marks_go(K, 0)), K, hK, Ps.PLEN1(K), Q, eP))
  +mw = Ac.WFL(fs, Lk.lapp(St.onto(W, []), G), Lk.lapp(St.onto(X.plane1(X.marks_go(K, 0)), []), []), Q, eP, hW, hl)
  PINV1.go(mfl, xb, hxb, z, I, N, eof, T, Q, eP, F, G, W, K, hK, hWl, pos, r, o, fs, ps, hI, mw)

# Exported: plane 1's output is rmap(P1, Y)
def PF1(+mfl: U32, +xb: Nat, +hxb: {Nat.is_lt(16n, xb) == False{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +T: List<&2, Bool>, +Q: Nat, +eP: {S.p2(15n) == Q : Nat}, +F: List<&2, U32>, +G: List<&2, U32>, +W: List<&2, U32>, +K: Nat, +hK: {Nat.mul(128n, 256n) == K : Nat}, +hWl: {List.length(&2, U32, W) == K : Nat}, +pos: U32, +r: Hb2.RS, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +hI: Ws.INV(mfl, xb, z, I, N, eof, T, Q, F, G, St.onto(W, []), pos, Ws.SH{r, o, fs, ps, False{}})) -> {St.sem(fs, Lk.lapp(St.onto(X.plane1(X.marks_go(K, 0)), []), [])) == Lk.lapp(X.rmap(X.plane1(X.marks_go(K, 0)), St.sem(fs, St.onto(X.marks(K), []))), []) : List<&2, U32>}:
  +hW = INV.W(mfl, xb, hxb, z, I, N, eof, T, Q, eP, F, G, W, K, hK, hWl, pos, r, o, fs, ps, hI)
  Equal.trans(List<&2, U32>, St.sem(fs, Lk.lapp(St.onto(X.plane1(X.marks_go(K, 0)), []), [])), St.sem(fs, St.onto(X.plane1(X.marks_go(K, 0)), [])), Lk.lapp(X.rmap(X.plane1(X.marks_go(K, 0)), St.sem(fs, St.onto(X.marks(K), []))), []), Equal.cong(List<&2, U32>, List<&2, U32>, l => St.sem(fs, l), Lk.lapp(St.onto(X.plane1(X.marks_go(K, 0)), []), []), St.onto(X.plane1(X.marks_go(K, 0)), []), Lk.lapp.nil(St.onto(X.plane1(X.marks_go(K, 0)), []))),
    Equal.trans(List<&2, U32>, St.sem(fs, St.onto(X.plane1(X.marks_go(K, 0)), [])), X.rmap(X.plane1(X.marks_go(K, 0)), St.sem(fs, St.onto(X.marks(K), []))), Lk.lapp(X.rmap(X.plane1(X.marks_go(K, 0)), St.sem(fs, St.onto(X.marks(K), []))), []), Ac.semw(fs, Lk.lapp(St.onto(W, []), G), Q, hW, X.plane1(X.marks_go(K, 0)), K, hK, Ps.PLEN1(K)), Equal.sym(List<&2, U32>, Lk.lapp(X.rmap(X.plane1(X.marks_go(K, 0)), St.sem(fs, St.onto(X.marks(K), []))), []), X.rmap(X.plane1(X.marks_go(K, 0)), St.sem(fs, St.onto(X.marks(K), []))), Lk.lapp.nil(X.rmap(X.plane1(X.marks_go(K, 0)), St.sem(fs, St.onto(X.marks(K), [])))))))

def PINV2.go(+mfl: U32, +xb: Nat, +hxb: {Nat.is_lt(16n, xb) == False{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +T: List<&2, Bool>, +Q: Nat, +eP: {S.p2(15n) == Q : Nat}, +F: List<&2, U32>, +G: List<&2, U32>, +W: List<&2, U32>, +K: Nat, +hK: {Nat.mul(128n, 256n) == K : Nat}, +hWl: {List.length(&2, U32, W) == K : Nat}, +pos: U32, +r: Hb2.RS, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +hI: Ws.INV(mfl, xb, z, I, N, eof, T, Q, F, G, St.onto(W, []), pos, Ws.SH{r, o, fs, ps, False{}}), +mw: {Dc.wfg(fs, Lk.lapp(St.onto(X.plane2(X.marks_go(K, 0)), []), []), Q) == True{} : Bool}) -> Ws.INV(0, xb, z, I, N, eof, T, Q, St.sem(fs, Lk.lapp(St.onto(X.plane2(X.marks_go(K, 0)), []), [])), [], St.onto(X.plane2(X.marks_go(K, 0)), []), pos, Ws.SH{r, o, fs, ps, False{}}):
  match hI:
    case (+g, +q):
      match g:
        case (+hi, +g1):
          match g1:
            case (+hP, +g2):
              match g2:
                case (+hV, +g3):
                  match g3:
                    case (+hpos, +g4):
                      +hp = Equal.trans(Nat, U32.to_nat(pos), K, Pk.lenn(St.onto(X.plane2(X.marks_go(K, 0)), [])), Equal.trans(Nat, U32.to_nat(pos), Pk.lenn(St.onto(W, [])), K, hpos, OL(W, K, hWl)), Equal.sym(Nat, Pk.lenn(St.onto(X.plane2(X.marks_go(K, 0)), [])), K, OL(X.plane2(X.marks_go(K, 0)), K, Ps.PLEN2(K))))
                      (((hi, (hP, (hV, (hp, ({==}, (Eh.and.tt(Dc.wfg(fs, Lk.lapp(St.onto(X.plane2(X.marks_go(K, 0)), []), []), Q), Mw.mwm(Wm.MH{o, fs, ps}, St.onto(X.plane2(X.marks_go(K, 0)), []), 0, Q), mw, Wh.MW0(Wm.MH{o, fs, ps}, St.onto(X.plane2(X.marks_go(K, 0)), []), [], Q, eP, {==}, mw)), {==})))))), q))

# Exported: plane 2's run has the invariant for the same model
def PINV2(+mfl: U32, +xb: Nat, +hxb: {Nat.is_lt(16n, xb) == False{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +T: List<&2, Bool>, +Q: Nat, +eP: {S.p2(15n) == Q : Nat}, +F: List<&2, U32>, +G: List<&2, U32>, +W: List<&2, U32>, +K: Nat, +hK: {Nat.mul(128n, 256n) == K : Nat}, +hWl: {List.length(&2, U32, W) == K : Nat}, +pos: U32, +r: Hb2.RS, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +hI: Ws.INV(mfl, xb, z, I, N, eof, T, Q, F, G, St.onto(W, []), pos, Ws.SH{r, o, fs, ps, False{}})) -> Ws.INV(0, xb, z, I, N, eof, T, Q, St.sem(fs, Lk.lapp(St.onto(X.plane2(X.marks_go(K, 0)), []), [])), [], St.onto(X.plane2(X.marks_go(K, 0)), []), pos, Ws.SH{r, o, fs, ps, False{}}):
  +hW = INV.W(mfl, xb, hxb, z, I, N, eof, T, Q, eP, F, G, W, K, hK, hWl, pos, r, o, fs, ps, hI)
  +eN = Lk.lapp.nil(St.onto(X.plane2(X.marks_go(K, 0)), []))
  +hl = Equal.trans(Bool, Nat.is_lt(Pk.lenn(Lk.lapp(St.onto(X.plane2(X.marks_go(K, 0)), []), [])), Q), Nat.is_lt(Pk.lenn(St.onto(X.plane2(X.marks_go(K, 0)), [])), Q), False{}, Equal.cong(List<&2, U32>, Bool, l => Nat.is_lt(Pk.lenn(l), Q), Lk.lapp(St.onto(X.plane2(X.marks_go(K, 0)), []), []), St.onto(X.plane2(X.marks_go(K, 0)), []), eN), Ac.wlen(X.plane2(X.marks_go(K, 0)), K, hK, Ps.PLEN2(K), Q, eP))
  +mw = Ac.WFL(fs, Lk.lapp(St.onto(W, []), G), Lk.lapp(St.onto(X.plane2(X.marks_go(K, 0)), []), []), Q, eP, hW, hl)
  PINV2.go(mfl, xb, hxb, z, I, N, eof, T, Q, eP, F, G, W, K, hK, hWl, pos, r, o, fs, ps, hI, mw)

# Exported: plane 2's output is rmap(P2, Y)
def PF2(+mfl: U32, +xb: Nat, +hxb: {Nat.is_lt(16n, xb) == False{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +T: List<&2, Bool>, +Q: Nat, +eP: {S.p2(15n) == Q : Nat}, +F: List<&2, U32>, +G: List<&2, U32>, +W: List<&2, U32>, +K: Nat, +hK: {Nat.mul(128n, 256n) == K : Nat}, +hWl: {List.length(&2, U32, W) == K : Nat}, +pos: U32, +r: Hb2.RS, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +hI: Ws.INV(mfl, xb, z, I, N, eof, T, Q, F, G, St.onto(W, []), pos, Ws.SH{r, o, fs, ps, False{}})) -> {St.sem(fs, Lk.lapp(St.onto(X.plane2(X.marks_go(K, 0)), []), [])) == Lk.lapp(X.rmap(X.plane2(X.marks_go(K, 0)), St.sem(fs, St.onto(X.marks(K), []))), []) : List<&2, U32>}:
  +hW = INV.W(mfl, xb, hxb, z, I, N, eof, T, Q, eP, F, G, W, K, hK, hWl, pos, r, o, fs, ps, hI)
  Equal.trans(List<&2, U32>, St.sem(fs, Lk.lapp(St.onto(X.plane2(X.marks_go(K, 0)), []), [])), St.sem(fs, St.onto(X.plane2(X.marks_go(K, 0)), [])), Lk.lapp(X.rmap(X.plane2(X.marks_go(K, 0)), St.sem(fs, St.onto(X.marks(K), []))), []), Equal.cong(List<&2, U32>, List<&2, U32>, l => St.sem(fs, l), Lk.lapp(St.onto(X.plane2(X.marks_go(K, 0)), []), []), St.onto(X.plane2(X.marks_go(K, 0)), []), Lk.lapp.nil(St.onto(X.plane2(X.marks_go(K, 0)), []))),
    Equal.trans(List<&2, U32>, St.sem(fs, St.onto(X.plane2(X.marks_go(K, 0)), [])), X.rmap(X.plane2(X.marks_go(K, 0)), St.sem(fs, St.onto(X.marks(K), []))), Lk.lapp(X.rmap(X.plane2(X.marks_go(K, 0)), St.sem(fs, St.onto(X.marks(K), []))), []), Ac.semw(fs, Lk.lapp(St.onto(W, []), G), Q, hW, X.plane2(X.marks_go(K, 0)), K, hK, Ps.PLEN2(K)), Equal.sym(List<&2, U32>, Lk.lapp(X.rmap(X.plane2(X.marks_go(K, 0)), St.sem(fs, St.onto(X.marks(K), []))), []), X.rmap(X.plane2(X.marks_go(K, 0)), St.sem(fs, St.onto(X.marks(K), []))), Lk.lapp.nil(X.rmap(X.plane2(X.marks_go(K, 0)), St.sem(fs, St.onto(X.marks(K), [])))))))
