# Multi-member gzip, part 1: a member's blocks over the output so far
# (PROOF-PLAN.md in gralha-deflate, "Multi-member gzip"). A member's
# deflate data refers back only within its own output (wfg over the empty
# history), so it decodes the same over any history in front of it, the
# earlier members' output: still well formed (wfg.mono), and its output
# lands in front of the history (sem.app). gralha-deflate's enhist.bend
# has these for the encoder's chunks (El.wfc); here for Dc.wfg.
import Base
import ../../deflate/proof/stream.bend as St
import ../../deflate/proof/decoder.bend as Dc
import ../../deflate/proof/enhist.bend as Eh
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/lists.bend as Lk

def sem.app(fs: List<&2, St.Fb>, +h: List<&2, U32>, +g: List<&2, U32>, +Q: Nat, +hw: {Dc.wfg(fs, h, Q) == True{} : Bool}) -> {St.sem(fs, Lk.lapp(h, g)) == Lk.lapp(St.sem(fs, h), g) : List<&2, U32>}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +r}:
      match f:
        case St.Fb{+fin, +b}:
          +ok = Dc.okb(b, h, Q)
          +c0 = Dc.beq(fin, Dc.isnilF(r))
          +wr = Dc.wfg(r, St.bsem(b, h), Q)
          Equal.trans(List<&2, U32>, St.sem(r, St.bsem(b, Lk.lapp(h, g))), St.sem(r, Lk.lapp(St.bsem(b, h), g)), Lk.lapp(St.sem(r, St.bsem(b, h)), g),
            Equal.cong(List<&2, U32>, List<&2, U32>, z => St.sem(r, z), St.bsem(b, Lk.lapp(h, g)), Lk.lapp(St.bsem(b, h), g), Eh.bsem.ext(b, h, g, Q, Arr.BP.and.l(ok, Bool.and(c0, wr), hw))),
            sem.app(r, St.bsem(b, h), g, Q, Arr.BP.and.r(c0, wr, Arr.BP.and.r(ok, Bool.and(c0, wr), hw))))

def wfg.mono(fs: List<&2, St.Fb>, +h: List<&2, U32>, +g: List<&2, U32>, +Q: Nat, +hw: {Dc.wfg(fs, h, Q) == True{} : Bool}) -> {Dc.wfg(fs, Lk.lapp(h, g), Q) == True{} : Bool}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +r}:
      match f:
        case St.Fb{+fin, +b}:
          +ok = Dc.okb(b, h, Q)
          +c0 = Dc.beq(fin, Dc.isnilF(r))
          +wr = Dc.wfg(r, St.bsem(b, h), Q)
          +hc = Arr.BP.and.l(c0, wr, Arr.BP.and.r(ok, Bool.and(c0, wr), hw))
          +hr = Arr.BP.and.r(c0, wr, Arr.BP.and.r(ok, Bool.and(c0, wr), hw))
          Eh.and.tt(Dc.okb(b, Lk.lapp(h, g), Q), Bool.and(c0, Dc.wfg(r, St.bsem(b, Lk.lapp(h, g)), Q)), Eh.okb.mono(b, h, g, Q, Arr.BP.and.l(ok, Bool.and(c0, wr), hw)),
            Eh.and.tt(c0, Dc.wfg(r, St.bsem(b, Lk.lapp(h, g)), Q), hc,
              Equal.trans(Bool, Dc.wfg(r, St.bsem(b, Lk.lapp(h, g)), Q), Dc.wfg(r, Lk.lapp(St.bsem(b, h), g), Q), True{},
                Equal.cong(List<&2, U32>, Bool, z => Dc.wfg(r, z, Q), St.bsem(b, Lk.lapp(h, g)), Lk.lapp(St.bsem(b, h), g), Eh.bsem.ext(b, h, g, Q, Arr.BP.and.l(ok, Bool.and(c0, wr), hw))),
                wfg.mono(r, St.bsem(b, h), g, Q, hr))))
