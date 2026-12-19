# The window the chain copies out for the first regions of a file is short:
# after the os bytes come junk bytes J up to 32 KiB (chain.bend's win_copy).
# A state at a block boundary over os with nothing older (G = []) is one
# over lapp(os, J) as well, for an output that has J's bytes before it: no
# copy reaches past the bytes it was well formed over (gzw1's wfg.mono and
# sem.app). Written by gen_lreg.py from linvx.in.
import Base
import ../../../byte-words/words.bend as Words
import ../../../byte-words/lists.bend as BL
import ../../../deflate/SPEC.bend as Sp
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../deflate/proof/cr2.bend as Cr2
import ../../../deflate/proof/cs5.bend as C5
import ../../../deflate/proof/cs1.bend as C1
import ../../../deflate/proof/decoder.bend as Dc
import ../../../deflate/proof/hblock.bend as Hb
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/stream.bend as St
import ../../../deflate/proof/whuf.bend as Wh
import ../../../deflate/proof/wfill.bend as Wf
import ../../../deflate/proof/wput.bend as Wp
import ../../../deflate/proof/wstep.bend as Ws
import ../../../gzip-frame/SPEC.bend as G
import ../../../gzip-frame/gzip.bend as Gz
import ../../../gzip-frame/proof/gsz.bend as Gsz
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/proof/gb1.bend as Gb1
import ../../../gzip-frame/proof/gch2.bend as H2
import ../../../gzip-frame/proof/gs2.bend as Gs2
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../gzip-frame/proof/gs6.bend as Gs6
import ../../../gzip-frame/proof/gs7.bend as R7
import ../../../gzip-frame/proof/gs8.bend as G8
import ../../../gzip-frame/proof/gsa.bend as Ga
import ../../../gzip-frame/proof/gsb.bend as Gb
import ../../../gzip-frame/proof/gsh.bend as Gh
import ../../../gzip-frame/proof/gch4.bend as Gh4
import ../../../deflate/proof/hft.bend as Hf
import ../../../gzip-frame/proof/gsi.bend as Gi
import ../../../gzip-frame/proof/gsj.bend as Gj
import ../../../gzip-frame/proof/gsk.bend as Gk
import ../../../gzip-frame/proof/gsl.bend as Gl
import ../../../gzip-frame/proof/gsn.bend as Gn
import ../../../gzip-frame/proof/gsp.bend as Gp
import ../../../gzip-frame/proof/gsq.bend as Gq
import ../../../gzip-frame/proof/gs9.bend as Gs9
import ../../../gzip-frame/proof/gsr.bend as Gr
import ../../../gzip-frame/proof/gzw7.bend as Z7
import ../../../gzip-frame/proof/gzwf.bend as Gwf
import ../../../gzip-frame/proof/gzwi.bend as Gwi
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/gget.bend as Gg
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/packed.bend as Pk
import ../../../gzip-frame/proof/gmf.bend as Mf
import ../../../deflate/proof/wmem.bend as Mw
import ../../../deflate/proof/wmodel.bend as Wm
import ../chain.bend as C
import ./lgr.bend as Lg1
import ./lseg.bend as Lg

import ./lmb.bend as Lmb
import ../../../gzip-frame/proof/gzw1.bend as W1

def LNL(a: List<&2, U32>) -> {Lk.lapp(a, []) == a : List<&2, U32>}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{x, l}, Lk.lapp(r, []), r, LNL(r))

# bytes put onto X over J
def ONL(o: List<&2, U32>, +X: List<&2, U32>, +J: List<&2, U32>) -> {St.onto(o, Lk.lapp(X, J)) == Lk.lapp(St.onto(o, X), J) : List<&2, U32>}:
  match o:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      ONL(t, Con{b, X}, J)

def OAP(a: List<&2, U32>, +b: List<&2, U32>, +h: List<&2, U32>) -> {St.onto(List.append(&2, U32, a, b), h) == St.onto(b, St.onto(a, h)) : List<&2, U32>}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      OAP(t, b, Con{x, h})

def LAS(a: List<&2, U32>, +b: List<&2, U32>, +c: List<&2, U32>) -> {Lk.lapp(Lk.lapp(a, b), c) == Lk.lapp(a, Lk.lapp(b, c)) : List<&2, U32>}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{x, l}, Lk.lapp(Lk.lapp(r, b), c), Lk.lapp(r, Lk.lapp(b, c)), LAS(r, b, c))

def ORV(J: List<&2, U32>, +acc: List<&2, U32>) -> {St.onto(Lk.rev_onto(J, acc), []) == Lk.lapp(St.onto(acc, []), J) : List<&2, U32>}:
  match J:
    case Nil{}:
      Equal.sym(List<&2, U32>, Lk.lapp(St.onto(acc, []), []), St.onto(acc, []), LNL(St.onto(acc, [])))
    case Con{+x, +t}:
      Equal.trans(List<&2, U32>, St.onto(Lk.rev_onto(t, Con{x, acc}), []), Lk.lapp(St.onto(Con{x, acc}, []), t), Lk.lapp(St.onto(acc, []), Con{x, t}), ORV(t, Con{x, acc}),
        Equal.trans(List<&2, U32>, Lk.lapp(St.onto(acc, Lk.lapp([], [x])), t), Lk.lapp(Lk.lapp(St.onto(acc, []), [x]), t), Lk.lapp(St.onto(acc, []), Con{x, t}), Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.lapp(l, t), St.onto(acc, Lk.lapp([], [x])), Lk.lapp(St.onto(acc, []), [x]), ONL(acc, [], [x])), LAS(St.onto(acc, []), [x], t)))

# the output before, with J's bytes before it
def DJE(+J: List<&2, U32>, +done: List<&2, U32>) -> {St.onto(List.append(&2, U32, Lk.rev_onto(J, []), done), []) == Lk.lapp(St.onto(done, []), J) : List<&2, U32>}:
  +RJ = Lk.rev_onto(J, [])
  Equal.trans(List<&2, U32>, St.onto(List.append(&2, U32, Lk.rev_onto(J, []), done), []), St.onto(done, St.onto(RJ, [])), Lk.lapp(St.onto(done, []), J), OAP(RJ, done, []),
    Equal.trans(List<&2, U32>, St.onto(done, St.onto(RJ, [])), St.onto(done, J), Lk.lapp(St.onto(done, []), J), Equal.cong(List<&2, U32>, List<&2, U32>, l => St.onto(done, l), St.onto(RJ, []), J, ORV(J, [])), ONL(done, [], J)))

# the whole output onto it
def FJE(+J: List<&2, U32>, +done: List<&2, U32>, +o: List<&2, U32>) -> {St.onto(o, St.onto(List.append(&2, U32, Lk.rev_onto(J, []), done), [])) == Lk.lapp(St.onto(o, St.onto(done, [])), J) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, St.onto(o, St.onto(List.append(&2, U32, Lk.rev_onto(J, []), done), [])), St.onto(o, Lk.lapp(St.onto(done, []), J)), Lk.lapp(St.onto(o, St.onto(done, [])), J), Equal.cong(List<&2, U32>, List<&2, U32>, l => St.onto(o, l), St.onto(List.append(&2, U32, Lk.rev_onto(J, []), done), []), Lk.lapp(St.onto(done, []), J), DJE(J, done)), ONL(o, St.onto(done, []), J))

# os then J then nothing
def OJE(+os: List<&2, U32>, +J: List<&2, U32>) -> {Lk.lapp(Lk.lapp(os, J), []) == Lk.lapp(Lk.lapp(os, []), J) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, Lk.lapp(Lk.lapp(os, J), []), Lk.lapp(os, J), Lk.lapp(Lk.lapp(os, []), J), LNL(Lk.lapp(os, J)),
    Equal.sym(List<&2, U32>, Lk.lapp(Lk.lapp(os, []), J), Lk.lapp(os, J), Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.lapp(l, J), Lk.lapp(os, []), os, LNL(os))))

def INVJ(+z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +T: List<&2, Bool>, +Q: Nat, +F: List<&2, U32>, +F2: List<&2, U32>, +os: List<&2, U32>, +J: List<&2, U32>, +pos: U32, +pos2: U32, +r: Hb.RS, +oN: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +last: Bool,
    +hp2: {U32.to_nat(pos2) == Pk.lenn(Lk.lapp(os, J)) : Nat}, +hF: {F2 == Lk.lapp(F, J) : List<&2, U32>}, h: Ws.INV(0, 8n, z, I, N, eof, T, Q, F, [], os, pos, Ws.SH{r, oN, fs, ps, last}))
    -> Ws.INV(0, 8n, z, I, N, eof, T, Q, F2, [], Lk.lapp(os, J), pos2, Ws.SH{r, oN, fs, ps, last}):
  match h:
    case (gi, h1):
      match gi:
        case (+a, g1):
          match g1:
            case (+b, g2):
              match g2:
                case (+c, g3):
                  match g3:
                    case (+hp, g4):
                      match g4:
                        case (+hg, g5):
                          match g5:
                            case (+w, +sm):
                              +H = Lk.lapp(os, [])
                              +w1 = Arr.BP.and.l(Dc.wfg(fs, Lk.lapp(os, []), Q), Mw.mwm(Wm.MH{oN, fs, ps}, os, 0, Q), w)
                              +E = OJE(os, J)
                              +w2 = Equal.trans(Bool, Dc.wfg(fs, Lk.lapp(Lk.lapp(os, J), []), Q), Dc.wfg(fs, Lk.lapp(H, J), Q), True{}, Equal.cong(List<&2, U32>, Bool, l => Dc.wfg(fs, l, Q), Lk.lapp(Lk.lapp(os, J), []), Lk.lapp(H, J), E), W1.wfg.mono(fs, H, J, Q, w1))
                              +s2 = Equal.trans(List<&2, U32>, St.sem(fs, Lk.lapp(Lk.lapp(os, J), [])), St.sem(fs, Lk.lapp(H, J)), F2, Equal.cong(List<&2, U32>, List<&2, U32>, l => St.sem(fs, l), Lk.lapp(Lk.lapp(os, J), []), Lk.lapp(H, J), E),
                                Equal.trans(List<&2, U32>, St.sem(fs, Lk.lapp(H, J)), Lk.lapp(St.sem(fs, H), J), F2, W1.sem.app(fs, H, J, Q, w1),
                                  Equal.trans(List<&2, U32>, Lk.lapp(St.sem(fs, H), J), Lk.lapp(F, J), F2, Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.lapp(l, J), St.sem(fs, H), F, sm), Equal.sym(List<&2, U32>, F2, Lk.lapp(F, J), hF))))
                              ((a, (b, (c, (hp2, ({==}, (Arr.BP.and.mk(Dc.wfg(fs, Lk.lapp(Lk.lapp(os, J), []), Q), Mw.mwm(Wm.MH{oN, fs, ps}, Lk.lapp(os, J), 0, Q), w2, Mf.MWH(Wm.MH{oN, fs, ps}, Lk.lapp(os, J), Q, Equal.trans(Bool, Dc.wfg(fs, Lk.lapp(os, J), Q), Dc.wfg(fs, Lk.lapp(Lk.lapp(os, J), []), Q), True{}, Equal.cong(List<&2, U32>, Bool, l => Dc.wfg(fs, l, Q), Lk.lapp(os, J), Lk.lapp(Lk.lapp(os, J), []), Equal.sym(List<&2, U32>, Lk.lapp(Lk.lapp(os, J), []), Lk.lapp(os, J), Lk.lapp.nil(Lk.lapp(os, J)))), w2))), s2)))))), h1)

# Exported: a region's key over the short window
def MTJ(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +I: Nat, +N: Nat, +Q: Nat, +os: List<&2, U32>, +J: List<&2, U32>, +pos: U32, +pos2: U32, +r: Hb.RS, +oN: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +last: Bool, +done: List<&2, U32>, +D: List<&2, U32>,
    +hp2: {U32.to_nat(pos2) == Pk.lenn(Lk.lapp(os, J)) : Nat}, mt: Lg1.MT<K, out, z, I, N, Q, [], os, pos, Ws.SH{r, oN, fs, ps, last}, done, D>)
    -> Lg1.MT<K, List.append(&2, U32, Lk.rev_onto(J, []), out), z, I, N, Q, [], Lk.lapp(os, J), pos2, Ws.SH{r, oN, fs, ps, last}, List.append(&2, U32, Lk.rev_onto(J, []), done), D>:
  match mt:
    case Lg1.MT{+o, +tl, +o2, +pad, +B, +inv, +hpd, +hT, +hBz, +hIB, +htl, +hob, +hD, +hout, +gz, +hxm}:
      +RJ = Lk.rev_onto(J, [])
      +W2 = List.append(&2, U32, o, o2)
      +hD2 = Equal.trans(List<&2, U32>, Lk.lapp(Lk.lapp(os, J), []), Lk.lapp(Lk.lapp(os, []), J), St.onto(D, St.onto(List.append(&2, U32, Lk.rev_onto(J, []), done), [])), OJE(os, J),
        Equal.trans(List<&2, U32>, Lk.lapp(Lk.lapp(os, []), J), Lk.lapp(St.onto(D, St.onto(done, [])), J), St.onto(D, St.onto(List.append(&2, U32, Lk.rev_onto(J, []), done), [])), Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.lapp(l, J), Lk.lapp(os, []), St.onto(D, St.onto(done, [])), hD),
          Equal.sym(List<&2, U32>, St.onto(D, St.onto(List.append(&2, U32, Lk.rev_onto(J, []), done), [])), Lk.lapp(St.onto(D, St.onto(done, [])), J), FJE(J, done, D))))
      +ho2 = Equal.trans(List<&2, U32>, List.append(&2, U32, RJ, out), List.append(&2, U32, RJ, List.append(&2, U32, done, W2)), List.append(&2, U32, List.append(&2, U32, Lk.rev_onto(J, []), done), W2), Equal.cong(List<&2, U32>, List<&2, U32>, l => List.append(&2, U32, RJ, l), out, List.append(&2, U32, done, W2), hout),
        Equal.sym(List<&2, U32>, List.append(&2, U32, List.append(&2, U32, Lk.rev_onto(J, []), done), W2), List.append(&2, U32, RJ, List.append(&2, U32, done, W2)), Gwi.APPA(RJ, done, W2)))
      Lg1.MT{o, tl, o2, pad, B, INVJ(z, I, N, False{}, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), St.onto(o, St.onto(List.append(&2, U32, Lk.rev_onto(J, []), done), [])), os, J, pos, pos2, r, oN, fs, ps, last, hp2, FJE(J, done, o), inv), hpd, hT, hBz, hIB, htl, hob, hD2, ho2, gz, hxm}
