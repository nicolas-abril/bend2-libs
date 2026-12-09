# L7, encoder chunks, part 9: tiling the chunks. Each chunk's result (CKO:
# its blocks over its dictionary) moved to the whole input's history
# (enhist's sem.ext / wfc.mono, the dictionary and the chunk's bytes as
# segments of the input's bytes), then the chunks' Sinks folded into one
# stream: the bits of the concatenated Sinks are enc(fs, 0) then a pad,
# fs decodes the input's bytes before the first chunk's start to those
# before the last one's end, is well formed with only its last block
# final, and is nonempty. See PROOF-PLAN.md (Encoder chunks, part 4).
import Base
import ./spec.bend as Sp
import ./stream.bend as St
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ./decoder.bend as Dc
import ./lzp.bend as P
import ../../proof-kit/lists.bend as Lk
import ./chunks.bend as C
import ./ubits.bend as U
import ./enloop.bend as El
import ./entile.bend as Et
import ./enhist.bend as Eh
import ../roundtrip.bend as R
import ../deflate.bend as D
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL

def isnilK(+l: List<&2, C.CkD>) -> Bool:
  match l:
    case Nil{}:
      True{}
    case Con{+c, +r}:
      False{}

# A chunk at input positions A (its start) to E (its end): its result
# (CKO, over its own tree) and its dictionary / its bytes as the input's
# bytes before A / before E down to the chunk's base (G: the older bytes)
def CP(c: C.CkD, +ds: Nat, +S0: Arr.D.BT, +A: Nat, +E: Nat, +lx: Bool, +good: U32, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool, +Q: Nat) -> Data:
  match c:
    case C.CkD{+t, +start, +n, +d, +last}:
      Sigma<&2, &2, {last == lx : Bool}, _ => Sigma<&2, &2, List<&2, U32>, G => Sigma<&2, &2, {P.pre(ds, S0, A) == Lk.lapp(P.pre(17n, t, U32.to_nat(start)), G) : List<&2, U32>}, _ => Sigma<&2, &2, {P.pre(ds, S0, E) == Lk.lapp(P.pre(17n, t, U32.to_nat(n)), G) : List<&2, U32>}, _ => Et.CKO(t, 17n, start, n, d, last, good, lazy, nice, ch, slow, U32.to_nat(n), Q)>>>>

# the chunks from position A, each ending where the next starts, the last
# (and only it) last, ending at Nend
def EV(l: List<&2, C.CkD>, +ds: Nat, +S0: Arr.D.BT, +A: Nat, +Nend: Nat, +good: U32, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool, +Q: Nat) -> Data:
  match l:
    case Nil{}:
      {A == Nend : Nat}
    case Con{+c, +r}:
      Sigma<&2, &2, Nat, E => Sigma<&2, &2, CP(c, ds, S0, A, E, isnilK(r), good, lazy, nice, ch, slow, Q), _ => EV(r, ds, S0, E, Nend, good, lazy, nice, ch, slow, Q)>>

# a chunk's result over the whole input's history
def GC(c: C.CkD, +ds: Nat, +S0: Arr.D.BT, +A: Nat, +E: Nat, +lx: Bool, +good: U32, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool, +Q: Nat) -> Data:
  Sigma<&2, &2, List<&2, St.Fb>, fc => Sigma<&2, &2, List<&2, Bool>, Pd => Sigma<&2, &2, {Sp.bbits(BL.sink_onto(D.ck_run(C.rk(c), D.Cf{good, lazy, nice, ch, slow}), [])) == Sp.app(St.enc(fc, 0n), Pd) : List<&2, Bool>}, _ => Sigma<&2, &2, {Et.pl(lx, Pd) == True{} : Bool}, _ => Sigma<&2, &2, {St.sem(fc, P.pre(ds, S0, A)) == P.pre(ds, S0, E) : List<&2, U32>}, _ => Sigma<&2, &2, {El.wfc(fc, P.pre(ds, S0, A), Q, lx) == True{} : Bool}, _ => {Dc.isnilF(fc) == False{} : Bool}>>>>>>

# the chunks' Sinks as one stream from position A to Nend
def FR(l: List<&2, C.CkD>, +ds: Nat, +S0: Arr.D.BT, +A: Nat, +Nend: Nat, +good: U32, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool, +Q: Nat) -> Data:
  Sigma<&2, &2, List<&2, St.Fb>, fs => Sigma<&2, &2, List<&2, Bool>, Pd => Sigma<&2, &2, {Sp.bbits(Lk.catb(C.runs(C.rlk(l), D.Cf{good, lazy, nice, ch, slow}, []), [])) == Sp.app(St.enc(fs, 0n), Pd) : List<&2, Bool>}, _ => Sigma<&2, &2, {St.sem(fs, P.pre(ds, S0, A)) == P.pre(ds, S0, Nend) : List<&2, U32>}, _ => Sigma<&2, &2, {El.wfc(fs, P.pre(ds, S0, A), Q, True{}) == True{} : Bool}, _ => Sigma<&2, &2, {Dc.isnilF(fs) == False{} : Bool}, _ => {Et.pl(True{}, Pd) == True{} : Bool}>>>>>>

# One chunk to the whole history
# ------------------------------

def CPS(+fc: List<&2, St.Fb>, +ds: Nat, +S0: Arr.D.BT, +A: Nat, +Ee: Nat, +t: Arr.D.BT, +st: Nat, +nn: Nat, +G: List<&2, U32>, +last: Bool, +Q: Nat,
    +eA: {P.pre(ds, S0, A) == Lk.lapp(P.pre(17n, t, st), G) : List<&2, U32>}, +eE: {P.pre(ds, S0, Ee) == Lk.lapp(P.pre(17n, t, nn), G) : List<&2, U32>},
    +hs: {St.sem(fc, P.pre(17n, t, st)) == P.pre(17n, t, nn) : List<&2, U32>}, +hw: {El.wfc(fc, P.pre(17n, t, st), Q, last) == True{} : Bool})
    -> {St.sem(fc, P.pre(ds, S0, A)) == P.pre(ds, S0, Ee) : List<&2, U32>}:
  +H = P.pre(17n, t, st)
  Equal.trans(List<&2, U32>, St.sem(fc, P.pre(ds, S0, A)), St.sem(fc, Lk.lapp(H, G)), P.pre(ds, S0, Ee),
    Equal.cong(List<&2, U32>, List<&2, U32>, z => St.sem(fc, z), P.pre(ds, S0, A), Lk.lapp(H, G), eA),
    Equal.trans(List<&2, U32>, St.sem(fc, Lk.lapp(H, G)), Lk.lapp(St.sem(fc, H), G), P.pre(ds, S0, Ee), Eh.sem.ext(fc, H, G, Q, last, hw),
      Equal.trans(List<&2, U32>, Lk.lapp(St.sem(fc, H), G), Lk.lapp(P.pre(17n, t, nn), G), P.pre(ds, S0, Ee),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => Lk.lapp(z, G), St.sem(fc, H), P.pre(17n, t, nn), hs),
        Equal.sym(List<&2, U32>, P.pre(ds, S0, Ee), Lk.lapp(P.pre(17n, t, nn), G), eE))))

def CPW(+fc: List<&2, St.Fb>, +ds: Nat, +S0: Arr.D.BT, +A: Nat, +t: Arr.D.BT, +st: Nat, +G: List<&2, U32>, +last: Bool, +lx: Bool, +el: {last == lx : Bool}, +Q: Nat,
    +eA: {P.pre(ds, S0, A) == Lk.lapp(P.pre(17n, t, st), G) : List<&2, U32>}, +hw: {El.wfc(fc, P.pre(17n, t, st), Q, last) == True{} : Bool})
    -> {El.wfc(fc, P.pre(ds, S0, A), Q, lx) == True{} : Bool}:
  +H = P.pre(17n, t, st)
  Equal.trans(Bool, El.wfc(fc, P.pre(ds, S0, A), Q, lx), El.wfc(fc, Lk.lapp(H, G), Q, lx), True{},
    Equal.cong(List<&2, U32>, Bool, z => El.wfc(fc, z, Q, lx), P.pre(ds, S0, A), Lk.lapp(H, G), eA),
    Equal.trans(Bool, El.wfc(fc, Lk.lapp(H, G), Q, lx), El.wfc(fc, Lk.lapp(H, G), Q, last), True{},
      Equal.cong(Bool, Bool, b => El.wfc(fc, Lk.lapp(H, G), Q, b), lx, last, Equal.sym(Bool, last, lx, el)),
      Eh.wfc.mono(fc, H, G, Q, last, hw)))

def CPO(+t: Arr.D.BT, +start: U32, +n: U32, +d: U32, +last: Bool, +ds: Nat, +S0: Arr.D.BT, +A: Nat, +E: Nat, +lx: Bool, +good: U32, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool, +Q: Nat,
    +el: {last == lx : Bool}, +G: List<&2, U32>, +eA: {P.pre(ds, S0, A) == Lk.lapp(P.pre(17n, t, U32.to_nat(start)), G) : List<&2, U32>}, +eE: {P.pre(ds, S0, E) == Lk.lapp(P.pre(17n, t, U32.to_nat(n)), G) : List<&2, U32>},
    ko: Et.CKO(t, 17n, start, n, d, last, good, lazy, nice, ch, slow, U32.to_nat(n), Q))
    -> GC(C.CkD{t, start, n, d, last}, ds, S0, A, E, lx, good, lazy, nice, ch, slow, Q):
  match ko:
    case (+fc, k1):
      match k1:
        case (+Pd, k2):
          match k2:
            case (+eb, k3):
              match k3:
                case (+hp, k4):
                  match k4:
                    case (+hs, k5):
                      match k5:
                        case (+hw, +hne):
                          (fc, (Pd, (eb, (Equal.trans(Bool, Et.pl(lx, Pd), Et.pl(last, Pd), True{}, Equal.cong(Bool, Bool, b => Et.pl(b, Pd), lx, last, Equal.sym(Bool, last, lx, el)), hp),
                            (CPS(fc, ds, S0, A, E, t, U32.to_nat(start), U32.to_nat(n), G, last, Q, eA, eE, hs, hw),
                            (CPW(fc, ds, S0, A, t, U32.to_nat(start), G, last, lx, el, Q, eA, hw), hne))))))

# Exported: a chunk's result over the whole input's history
def CPG(c: C.CkD, +ds: Nat, +S0: Arr.D.BT, +A: Nat, +E: Nat, +lx: Bool, +good: U32, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool, +Q: Nat, cp: CP(c, ds, S0, A, E, lx, good, lazy, nice, ch, slow, Q))
    -> GC(c, ds, S0, A, E, lx, good, lazy, nice, ch, slow, Q):
  match c:
    case C.CkD{+t, +start, +n, +d, +last}:
      match cp:
        case (+el, r1):
          match r1:
            case (+G, r2):
              match r2:
                case (+eA, r3):
                  match r3:
                    case (+eE, ko):
                      CPO(t, start, n, d, last, ds, S0, A, E, lx, good, lazy, nice, ch, slow, Q, el, G, eA, eE, ko)

# Folding the chunks
# ------------------

def bb.lapp(+xs: List<&2, U32>, +ys: List<&2, U32>) -> {Sp.bbits(Lk.lapp(xs, ys)) == Sp.app(Sp.bbits(xs), Sp.bbits(ys)) : List<&2, Bool>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      Equal.trans(List<&2, Bool>, Sp.app(Sp.bitsn(8n, b), Sp.bbits(Lk.lapp(t, ys))), Sp.app(Sp.bitsn(8n, b), Sp.app(Sp.bbits(t), Sp.bbits(ys))), Sp.app(Sp.app(Sp.bitsn(8n, b), Sp.bbits(t)), Sp.bbits(ys)),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Sp.app(Sp.bitsn(8n, b), l), Sp.bbits(Lk.lapp(t, ys)), Sp.app(Sp.bbits(t), Sp.bbits(ys)), bb.lapp(t, ys)),
        Equal.sym(List<&2, Bool>, Sp.app(Sp.app(Sp.bitsn(8n, b), Sp.bbits(t)), Sp.bbits(ys)), Sp.app(Sp.bitsn(8n, b), Sp.app(Sp.bbits(t), Sp.bbits(ys))), U.app.assoc(Sp.bitsn(8n, b), Sp.bbits(t), Sp.bbits(ys))))

# a Sink then a list: its bits then the list's
def bb.so(+c: C.CkD, +good: U32, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool, +zr: List<&2, U32>) -> {Sp.bbits(BL.sink_onto(D.ck_run(C.rk(c), D.Cf{good, lazy, nice, ch, slow}), zr)) == Sp.app(Sp.bbits(BL.sink_onto(D.ck_run(C.rk(c), D.Cf{good, lazy, nice, ch, slow}), [])), Sp.bbits(zr)) : List<&2, Bool>}:
  +e1 = Lk.so.split2(D.ck_run(C.rk(c), D.Cf{good, lazy, nice, ch, slow}), [], zr)
  Equal.trans(List<&2, Bool>, Sp.bbits(BL.sink_onto(D.ck_run(C.rk(c), D.Cf{good, lazy, nice, ch, slow}), zr)), Sp.bbits(Lk.lapp(BL.sink_onto(D.ck_run(C.rk(c), D.Cf{good, lazy, nice, ch, slow}), []), zr)), Sp.app(Sp.bbits(BL.sink_onto(D.ck_run(C.rk(c), D.Cf{good, lazy, nice, ch, slow}), [])), Sp.bbits(zr)),
    Equal.cong(List<&2, U32>, List<&2, Bool>, l => Sp.bbits(l), BL.sink_onto(D.ck_run(C.rk(c), D.Cf{good, lazy, nice, ch, slow}), zr), Lk.lapp(BL.sink_onto(D.ck_run(C.rk(c), D.Cf{good, lazy, nice, ch, slow}), []), zr), e1),
    bb.lapp(BL.sink_onto(D.ck_run(C.rk(c), D.Cf{good, lazy, nice, ch, slow}), []), zr))

# the last chunk alone
def FIN1(c: C.CkD, +ds: Nat, +S0: Arr.D.BT, +A: Nat, +E: Nat, +Nend: Nat, +good: U32, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool, +Q: Nat, +eN: {E == Nend : Nat},
    g: GC(c, ds, S0, A, E, True{}, good, lazy, nice, ch, slow, Q)) -> FR([c], ds, S0, A, Nend, good, lazy, nice, ch, slow, Q):
  match g:
    case (+fc, g1):
      match g1:
        case (+Pd, g2):
          match g2:
            case (+eb, g3):
              match g3:
                case (+hp, g4):
                  match g4:
                    case (+hs, g5):
                      match g5:
                        case (+hw, +hne):
                          (fc, (Pd, (eb, (Equal.trans(List<&2, U32>, St.sem(fc, P.pre(ds, S0, A)), P.pre(ds, S0, E), P.pre(ds, S0, Nend), hs, Equal.cong(Nat, List<&2, U32>, z => P.pre(ds, S0, z), E, Nend, eN)), (hw, (hne, hp))))))

# a chunk that is not the last, then the rest's stream
def JOIN2(+c: C.CkD, +l2: List<&2, C.CkD>, +ds: Nat, +S0: Arr.D.BT, +A: Nat, +E: Nat, +Nend: Nat, +good: U32, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool, +Q: Nat,
    +f1: List<&2, St.Fb>, +Pd1: List<&2, Bool>, +eb1: {Sp.bbits(BL.sink_onto(D.ck_run(C.rk(c), D.Cf{good, lazy, nice, ch, slow}), [])) == Sp.app(St.enc(f1, 0n), Pd1) : List<&2, Bool>}, +hp1: {Et.pl(False{}, Pd1) == True{} : Bool},
    +hs1: {St.sem(f1, P.pre(ds, S0, A)) == P.pre(ds, S0, E) : List<&2, U32>}, +hw1: {El.wfc(f1, P.pre(ds, S0, A), Q, False{}) == True{} : Bool}, +hne1: {Dc.isnilF(f1) == False{} : Bool},
    +f2: List<&2, St.Fb>, +Pd2: List<&2, Bool>, +eb2: {Sp.bbits(Lk.catb(C.runs(C.rlk(l2), D.Cf{good, lazy, nice, ch, slow}, []), [])) == Sp.app(St.enc(f2, 0n), Pd2) : List<&2, Bool>},
    +hs2: {St.sem(f2, P.pre(ds, S0, E)) == P.pre(ds, S0, Nend) : List<&2, U32>}, +hw2: {El.wfc(f2, P.pre(ds, S0, E), Q, True{}) == True{} : Bool}, +hne2: {Dc.isnilF(f2) == False{} : Bool}, +hp2: {Et.pl(True{}, Pd2) == True{} : Bool})
    -> FR(Con{c, l2}, ds, S0, A, Nend, good, lazy, nice, ch, slow, Q):
  +HA = P.pre(ds, S0, A)
  +zr = Lk.catb(C.runs(C.rlk(l2), D.Cf{good, lazy, nice, ch, slow}, []), [])
  +eb = Equal.trans(List<&2, Bool>, Sp.bbits(BL.sink_onto(D.ck_run(C.rk(c), D.Cf{good, lazy, nice, ch, slow}), zr)), Sp.app(Sp.bbits(BL.sink_onto(D.ck_run(C.rk(c), D.Cf{good, lazy, nice, ch, slow}), [])), Sp.bbits(zr)), Sp.app(St.enc(El.fapp(f1, f2), 0n), Pd2),
    bb.so(c, good, lazy, nice, ch, slow, zr),
    Equal.trans(List<&2, Bool>, Sp.app(Sp.bbits(BL.sink_onto(D.ck_run(C.rk(c), D.Cf{good, lazy, nice, ch, slow}), [])), Sp.bbits(zr)), Sp.app(Sp.bbits(BL.sink_onto(D.ck_run(C.rk(c), D.Cf{good, lazy, nice, ch, slow}), [])), Sp.app(St.enc(f2, 0n), Pd2)), Sp.app(St.enc(El.fapp(f1, f2), 0n), Pd2),
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Sp.app(Sp.bbits(BL.sink_onto(D.ck_run(C.rk(c), D.Cf{good, lazy, nice, ch, slow}), [])), l), Sp.bbits(zr), Sp.app(St.enc(f2, 0n), Pd2), eb2),
      Et.JN(f1, f2, Pd2, BL.sink_onto(D.ck_run(C.rk(c), D.Cf{good, lazy, nice, ch, slow}), []), Pd1, eb1, hp1)))
  +es = Equal.trans(List<&2, U32>, St.sem(El.fapp(f1, f2), HA), St.sem(f2, St.sem(f1, HA)), P.pre(ds, S0, Nend), El.sem.fapp(f1, f2, HA),
    Equal.trans(List<&2, U32>, St.sem(f2, St.sem(f1, HA)), St.sem(f2, P.pre(ds, S0, E)), P.pre(ds, S0, Nend), Equal.cong(List<&2, U32>, List<&2, U32>, z => St.sem(f2, z), St.sem(f1, HA), P.pre(ds, S0, E), hs1), hs2))
  +hy = Equal.trans(Bool, El.wfc(f2, St.sem(f1, HA), Q, True{}), El.wfc(f2, P.pre(ds, S0, E), Q, True{}), True{}, Equal.cong(List<&2, U32>, Bool, z => El.wfc(f2, z, Q, True{}), St.sem(f1, HA), P.pre(ds, S0, E), hs1), hw2)
  (El.fapp(f1, f2), (Pd2, (eb, (es, (El.wfc.app(f1, f2, HA, Q, True{}, hw1, hy, hne2), (El.ne.fapp(f1, f2, hne1), hp2))))))

def JOIN1(+c: C.CkD, +l2: List<&2, C.CkD>, +ds: Nat, +S0: Arr.D.BT, +A: Nat, +E: Nat, +Nend: Nat, +good: U32, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool, +Q: Nat,
    +f1: List<&2, St.Fb>, +Pd1: List<&2, Bool>, +eb1: {Sp.bbits(BL.sink_onto(D.ck_run(C.rk(c), D.Cf{good, lazy, nice, ch, slow}), [])) == Sp.app(St.enc(f1, 0n), Pd1) : List<&2, Bool>}, +hp1: {Et.pl(False{}, Pd1) == True{} : Bool},
    +hs1: {St.sem(f1, P.pre(ds, S0, A)) == P.pre(ds, S0, E) : List<&2, U32>}, +hw1: {El.wfc(f1, P.pre(ds, S0, A), Q, False{}) == True{} : Bool}, +hne1: {Dc.isnilF(f1) == False{} : Bool},
    f: FR(l2, ds, S0, E, Nend, good, lazy, nice, ch, slow, Q)) -> FR(Con{c, l2}, ds, S0, A, Nend, good, lazy, nice, ch, slow, Q):
  match f:
    case (+f2, r1):
      match r1:
        case (+Pd2, r2):
          match r2:
            case (+eb2, r3):
              match r3:
                case (+hs2, r4):
                  match r4:
                    case (+hw2, r5):
                      match r5:
                        case (+hne2, +hp2):
                          JOIN2(c, l2, ds, S0, A, E, Nend, good, lazy, nice, ch, slow, Q, f1, Pd1, eb1, hp1, hs1, hw1, hne1, f2, Pd2, eb2, hs2, hw2, hne2, hp2)

def JOIN(+c: C.CkD, +l2: List<&2, C.CkD>, +ds: Nat, +S0: Arr.D.BT, +A: Nat, +E: Nat, +Nend: Nat, +good: U32, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool, +Q: Nat,
    g: GC(c, ds, S0, A, E, False{}, good, lazy, nice, ch, slow, Q), f: FR(l2, ds, S0, E, Nend, good, lazy, nice, ch, slow, Q)) -> FR(Con{c, l2}, ds, S0, A, Nend, good, lazy, nice, ch, slow, Q):
  match g:
    case (+f1, g1):
      match g1:
        case (+Pd1, g2):
          match g2:
            case (+eb1, g3):
              match g3:
                case (+hp1, g4):
                  match g4:
                    case (+hs1, g5):
                      match g5:
                        case (+hw1, +hne1):
                          JOIN1(c, l2, ds, S0, A, E, Nend, good, lazy, nice, ch, slow, Q, f1, Pd1, eb1, hp1, hs1, hw1, hne1, f)

# Exported: the chunks' Sinks as one stream
def FOLD(r: List<&2, C.CkD>, +c: C.CkD, +ds: Nat, +S0: Arr.D.BT, +A: Nat, +Nend: Nat, +good: U32, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool, +Q: Nat,
    ev: EV(Con{c, r}, ds, S0, A, Nend, good, lazy, nice, ch, slow, Q)) -> FR(Con{c, r}, ds, S0, A, Nend, good, lazy, nice, ch, slow, Q):
  match r:
    case Nil{}:
      match ev:
        case (+E, e1):
          match e1:
            case (cp, +eN):
              FIN1(c, ds, S0, A, E, Nend, good, lazy, nice, ch, slow, Q, eN, CPG(c, ds, S0, A, E, True{}, good, lazy, nice, ch, slow, Q, cp))
    case Con{+c2, +r2}:
      match ev:
        case (+E, e1):
          match e1:
            case (cp, evr):
              JOIN(c, Con{c2, r2}, ds, S0, A, E, Nend, good, lazy, nice, ch, slow, Q, CPG(c, ds, S0, A, E, False{}, good, lazy, nice, ch, slow, Q, cp), FOLD(r2, c2, ds, S0, E, Nend, good, lazy, nice, ch, slow, Q, evr))
