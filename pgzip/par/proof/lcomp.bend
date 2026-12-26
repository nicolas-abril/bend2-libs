# What a drive writes (PAR-PLAN.md 12, task 5): over ljn's JC (a Drive with
# lrz's facts at every node), the bytes written so far Wt (newest first)
# and the drive's bytes from a node got: onto(Wt, []) ++ got is the whole
# output and the end RDone (Whole) or a prefix of it at a failure (Part).
# A step's pieces put out after Wt are the next node's bytes (ODX over
# lob's PCA; their bytes from the node after, RB); the end's FINI says Wt2 is the whole
# output; a cut keeps lpre's suffix (Wt a prefix of the output).
import Base
import ../../../deflate/SPEC.bend as Sp
import ../../../deflate/proof/stream.bend as St
import ../../../deflate/proof/wstep.bend as Ws
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/packed.bend as Pk
import ../chain.bend as C
import ../run.bend as Rn
import ../drive.bend as Dv
import ./lres.bend as Rs
import ./lround.bend as Lr
import ./lplace.bend as Lp
import ./lrz.bend as Lrz
import ./ljn.bend as Ljn
import ./lob.bend as Lob
import ./lpre.bend as Lpre

# Lists
# -----

def ORG(+x: List<&2, U32>, +h: List<&2, U32>) -> {St.onto(x, h) == List.reverse.go(&2, U32, x, h) : List<&2, U32>}:
  match x:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      ORG(t, Con{b, h})

def APN(+x: List<&2, U32>) -> {List.append(&2, U32, x, []) == x : List<&2, U32>}:
  match x:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{b, l}, List.append(&2, U32, t, []), t, APN(t))

def APA(+a: List<&2, U32>, +b: List<&2, U32>, +c: List<&2, U32>) -> {List.append(&2, U32, List.append(&2, U32, a, b), c) == List.append(&2, U32, a, List.append(&2, U32, b, c)) : List<&2, U32>}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{x, l}, List.append(&2, U32, List.append(&2, U32, t, b), c), List.append(&2, U32, t, List.append(&2, U32, b, c)), APA(t, b, c))

# onto onto h is the reverse put before h
def OAP(+x: List<&2, U32>, +h: List<&2, U32>) -> {St.onto(x, h) == List.append(&2, U32, St.onto(x, []), h) : List<&2, U32>}:
  match x:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      +e1 = OAP(t, Con{b, h})
      +e2 = OAP(t, [b])
      +e3 = Equal.cong(List<&2, U32>, List<&2, U32>, l => List.append(&2, U32, l, h), St.onto(t, [b]), List.append(&2, U32, St.onto(t, []), [b]), e2)
      +e4 = APA(St.onto(t, []), [b], h)
      Equal.trans(List<&2, U32>, St.onto(t, Con{b, h}), List.append(&2, U32, St.onto(t, []), Con{b, h}), List.append(&2, U32, St.onto(t, [b]), h), e1,
        Equal.sym(List<&2, U32>, List.append(&2, U32, St.onto(t, [b]), h), List.append(&2, U32, St.onto(t, []), Con{b, h}),
          Equal.trans(List<&2, U32>, List.append(&2, U32, St.onto(t, [b]), h), List.append(&2, U32, List.append(&2, U32, St.onto(t, []), [b]), h), List.append(&2, U32, St.onto(t, []), Con{b, h}), e3, e4)))

def OLA(+D: List<&2, U32>, +W: List<&2, U32>, +h: List<&2, U32>) -> {St.onto(Lk.lapp(D, W), h) == St.onto(W, St.onto(D, h)) : List<&2, U32>}:
  match D:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      OLA(t, W, Con{b, h})

def RR(+x: List<&2, U32>, +h: List<&2, U32>, +k: List<&2, U32>) -> {St.onto(St.onto(x, h), k) == St.onto(h, List.append(&2, U32, x, k)) : List<&2, U32>}:
  match x:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      RR(t, Con{b, h}, k)

# Exported: D ++ Wt the output's reverse: Wt's reverse, then D's, is it
def RT(+Wt: List<&2, U32>, +D: List<&2, U32>, +out: List<&2, U32>, +e: {Lk.lapp(D, Wt) == St.onto(out, []) : List<&2, U32>})
    -> {List.append(&2, U32, St.onto(Wt, []), St.onto(D, [])) == out : List<&2, U32>}:
  +a = Equal.sym(List<&2, U32>, St.onto(Wt, St.onto(D, [])), List.append(&2, U32, St.onto(Wt, []), St.onto(D, [])), OAP(Wt, St.onto(D, [])))
  +b = Equal.sym(List<&2, U32>, St.onto(Lk.lapp(D, Wt), []), St.onto(Wt, St.onto(D, [])), OLA(D, Wt, []))
  +c = Equal.cong(List<&2, U32>, List<&2, U32>, l => St.onto(l, []), Lk.lapp(D, Wt), St.onto(out, []), e)
  +d = Equal.trans(List<&2, U32>, St.onto(St.onto(out, []), []), List.append(&2, U32, out, []), out, RR(out, [], []), APN(out))
  Equal.trans(List<&2, U32>, List.append(&2, U32, St.onto(Wt, []), St.onto(D, [])), St.onto(Wt, St.onto(D, [])), out, a,
    Equal.trans(List<&2, U32>, St.onto(Wt, St.onto(D, [])), St.onto(Lk.lapp(D, Wt), []), out, b,
      Equal.trans(List<&2, U32>, St.onto(Lk.lapp(D, Wt), []), St.onto(St.onto(out, []), []), out, c, d)))

# The pieces' bytes
# -----------------

# one piece more (newest first): its bytes Y go before the rest's D0
def ODK(-a: Array<U32>, +s: U32, +l: U32, -t: List<&1, C.Oc>, -xs: List<&1, C.Oc>, +W: List<&2, U32>, +W0: List<&2, U32>, +Wb: List<&2, U32>, +acc: List<&2, U32>,
    +y: Arr.D.BT, +ey: Nat, +Y: List<&2, U32>, +o0: List<&2, U32>, +ea: {a == Arr.AR.toArr(y) : Array<U32>}, +hob: {Rs.OB(ey, y, Lk.lapp(Y, o0)) == True{} : Bool},
    +hs: {U32.to_nat(s) == Pk.lenn(o0) : Nat}, +hl: {U32.to_nat(l) == Pk.lenn(Y) : Nat}, +eW: {W == Lk.lapp(Y, W0) : List<&2, U32>}, +hY: {Sp.is_bytes(Y) == True{} : Bool},
    +r: Sigma<&2, &2, List<&2, U32>, D => Sigma<&2, &2, {W0 == Lk.lapp(D, Wb) : List<&2, U32>}, _ => {Dv.oc_onto(List.reverse.go(&1, C.Oc, t, Con{C.Oc{a, s, l}, xs}), acc) == Dv.oc_onto(Con{C.Oc{a, s, l}, xs}, Lk.lapp(D, acc)) : List<&2, U32>}>>)
    -> Sigma<&2, &2, List<&2, U32>, D => Sigma<&2, &2, {W == Lk.lapp(D, Wb) : List<&2, U32>}, _ => {Dv.oc_onto(List.reverse.go(&1, C.Oc, Con{C.Oc{a, s, l}, t}, xs), acc) == Dv.oc_onto(xs, Lk.lapp(D, acc)) : List<&2, U32>}>>:
  match r:
    case (+D0, +r1):
      match r1:
        case (+e0, +ih):
          +i1 = Equal.cong(List<&2, U32>, List<&2, U32>, x => Lk.lapp(Y, x), W0, Lk.lapp(D0, Wb), e0)
          +eD = Equal.trans(List<&2, U32>, W, Lk.lapp(Y, W0), Lk.lapp(Lk.lapp(Y, D0), Wb), eW,
            Equal.trans(List<&2, U32>, Lk.lapp(Y, W0), Lk.lapp(Y, Lk.lapp(D0, Wb)), Lk.lapp(Lk.lapp(Y, D0), Wb), i1,
              Equal.sym(List<&2, U32>, Lk.lapp(Lk.lapp(Y, D0), Wb), Lk.lapp(Y, Lk.lapp(D0, Wb)), Lk.lapp.assoc(Y, D0, Wb))))
          +pc = Lob.PCA(a, s, l, Lk.lapp(Y, Lk.lapp(D0, acc)), Lk.lapp(D0, acc), y, ey, Y, o0, ea, hob, hs, hl, {==}, hY)
          +as = Equal.sym(List<&2, U32>, Lk.lapp(Lk.lapp(Y, D0), acc), Lk.lapp(Y, Lk.lapp(D0, acc)), Lk.lapp.assoc(Y, D0, acc))
          +eo : {Dv.oc_onto(List.reverse.go(&1, C.Oc, t, Con{C.Oc{a, s, l}, xs}), acc) == Dv.oc_onto(xs, Lk.lapp(Lk.lapp(Y, D0), acc)) : List<&2, U32>} = (%as : {Dv.oc_onto(List.reverse.go(&1, C.Oc, t, Con{C.Oc{a, s, l}, xs}), acc) == Dv.oc_onto(xs, _) : List<&2, U32>};
                 %pc : {Dv.oc_onto(List.reverse.go(&1, C.Oc, t, Con{C.Oc{a, s, l}, xs}), acc) == Dv.oc_onto(xs, _) : List<&2, U32>};
                 ih)
          (Lk.lapp(Y, D0), (eD, eo))

# Exported: the bytes D OU's pieces put out (newest first): W is D ++ Wb,
# and put out after xs's onto any acc, they go before acc (W bytes)
def ODX(oc: List<&1, C.Oc>, +W: List<&2, U32>, +Wb: List<&2, U32>, -xs: List<&1, C.Oc>, +acc: List<&2, U32>, +ou: Lr.OU(oc, W, Wb), +hw: {Sp.is_bytes(W) == True{} : Bool})
    -> Sigma<&2, &2, List<&2, U32>, D => Sigma<&2, &2, {W == Lk.lapp(D, Wb) : List<&2, U32>}, _ => {Dv.oc_onto(List.reverse.go(&1, C.Oc, oc, xs), acc) == Dv.oc_onto(xs, Lk.lapp(D, acc)) : List<&2, U32>}>>:
  match oc:
    case Nil{}:
      ([], (ou, {==}))
    case Con{o, t}:
      match o:
        case C.Oc{a, +s, +l}:
          match ou:
            case (+y, +u1):
              match u1:
                case (+ey, +u2):
                  match u2:
                    case (+Y, +u3):
                      match u3:
                        case (+o0, +u4):
                          match u4:
                            case (+W0, +u5):
                              match u5:
                                case (+ea, +u6):
                                  match u6:
                                    case (+hob, +u7):
                                      match u7:
                                        case (+hs, +u8):
                                          match u8:
                                            case (+hl, +u9):
                                              match u9:
                                                case (+eW, +ou2):
                                                  +hw2 : {Sp.is_bytes(Lk.lapp(Y, W0)) == True{} : Bool} = (%eW : {Sp.is_bytes(_) == True{} : Bool}; hw)
                                                  ODK(a, s, l, t, xs, W, W0, Wb, acc, y, ey, Y, o0, ea, hob, hs, hl, eW, Lob.IBL(Y, W0, hw2),
                                                    ODX(t, W0, Wb, Con{C.Oc{a, s, l}, xs}, acc, ou2, Lob.IBR(Y, W0, hw2)))

def OCK(-xs: List<&1, C.Oc>, +l: List<&2, Lp.Od>, +hx: {xs == List.reverse(&1, C.Oc, Lp.ocd(l)) : List<&1, C.Oc>}, +W: List<&2, U32>, +Wb: List<&2, U32>,
    +r: Sigma<&2, &2, List<&2, U32>, D => Sigma<&2, &2, {W == Lk.lapp(D, Wb) : List<&2, U32>}, _ => {Dv.oc_onto(List.reverse.go(&1, C.Oc, Lp.ocd(l), []), []) == Dv.oc_onto([], Lk.lapp(D, [])) : List<&2, U32>}>>)
    -> Sigma<&2, &2, List<&2, U32>, D => Sigma<&2, &2, {W == Lk.lapp(D, Wb) : List<&2, U32>}, _ => {Dv.oc_bytes(xs) == St.onto(D, []) : List<&2, U32>}>>:
  match r:
    case (+D, +r1):
      match r1:
        case (+eD, +e1):
          +e2 = Equal.trans(List<&2, U32>, Dv.oc_onto(List.reverse(&1, C.Oc, Lp.ocd(l)), []), Lk.lapp(D, []), D, e1, Lk.lapp.nil(D))
          +e3 = Equal.cong(List<&2, U32>, List<&2, U32>, x => List.reverse(&2, U32, x), Dv.oc_onto(List.reverse(&1, C.Oc, Lp.ocd(l)), []), D, e2)
          +e4 = Equal.trans(List<&2, U32>, List.reverse(&2, U32, Dv.oc_onto(List.reverse(&1, C.Oc, Lp.ocd(l)), [])), List.reverse(&2, U32, D), St.onto(D, []), e3, Equal.sym(List<&2, U32>, St.onto(D, []), List.reverse.go(&2, U32, D, []), ORG(D, [])))
          (D, (eD, (%Equal.sym(List<&1, C.Oc>, xs, List.reverse(&1, C.Oc, Lp.ocd(l)), hx) : {Dv.oc_bytes(_) == St.onto(D, []) : List<&2, U32>}; e4)))

# Exported: a step's pieces (l, xs their reverse) put out W's bytes D
# before Wb, in order: the reverse of D (W bytes)
def OCB(-xs: List<&1, C.Oc>, +l: List<&2, Lp.Od>, +hx: {xs == List.reverse(&1, C.Oc, Lp.ocd(l)) : List<&1, C.Oc>}, +W: List<&2, U32>, +Wb: List<&2, U32>, +ou: Lr.OU(Lp.ocd(l), W, Wb), +hw: {Sp.is_bytes(W) == True{} : Bool})
    -> Sigma<&2, &2, List<&2, U32>, D => Sigma<&2, &2, {W == Lk.lapp(D, Wb) : List<&2, U32>}, _ => {Dv.oc_bytes(xs) == St.onto(D, []) : List<&2, U32>}>>:
  OCK(xs, l, hx, W, Wb, ODX(Lp.ocd(l), W, Wb, [], [], ou, hw))

# The walk
# --------

# a drive's verdict from a node, and the bytes written before it are bytes
type RB<-out: List<&2, U32>, -g: List<&2, U32>, -en: Dv.End, -Wv: List<&2, U32>> is Type:
  RB{r: Dv.Right<out, g, en>, hb: {Sp.is_bytes(Wv) == True{} : Bool}}

# the bytes written after a step (W2OF with Wt erased)
def W2E(-xs: List<&1, C.Oc>, -zz: Rn.Pz, -Wt: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +i: Lrz.NXI(Rn.Nx{xs, zz, Rr.RGo{}}, Wt, z, K, out, e, lim, e32)) -> List<&2, U32>:
  match i:
    case (+l, +i1):
      match i1:
        case (+hx, +i2):
          match i2:
            case (+W2, +i3):
              W2

def W2EQ(-xs: List<&1, C.Oc>, -zz: Rn.Pz, -Wt: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +i: Lrz.NXI(Rn.Nx{xs, zz, Rr.RGo{}}, Wt, z, K, out, e, lim, e32))
    -> {W2E(xs, zz, Wt, z, K, out, e, lim, e32, i) == Ljn.W2OF(xs, zz, Wt, z, K, out, e, lim, e32, i) : List<&2, U32>}:
  match i:
    case (+l, +i1):
      match i1:
        case (+hx, +i2):
          match i2:
            case (+W2, +i3):
              {==}

# a step's algebra: W2 = D ++ Wv, its bytes in order the reverse of D
def STG(+Wv: List<&2, U32>, +W2: List<&2, U32>, +o2: List<&2, U32>, -xs: List<&1, C.Oc>, -got: List<&2, U32>,
    +ho: {got == List.append(&2, U32, Dv.oc_bytes(xs), o2) : List<&2, U32>}, -en: Dv.End, -out: List<&2, U32>, r: Dv.Right<out, List.append(&2, U32, St.onto(W2, []), o2), en>, +hw: {Sp.is_bytes(W2) == True{} : Bool},
    +q: Sigma<&2, &2, List<&2, U32>, D => Sigma<&2, &2, {W2 == Lk.lapp(D, Wv) : List<&2, U32>}, _ => {Dv.oc_bytes(xs) == St.onto(D, []) : List<&2, U32>}>>)
    -> RB<out, List.append(&2, U32, St.onto(Wv, []), got), en, Wv>:
  match q:
    case (+D, +q1):
      match q1:
        case (+e1, +g1):
          +V = St.onto(Wv, [])
          +hwv = Lob.IBR(D, Wv, (%e1 : {Sp.is_bytes(_) == True{} : Bool}; hw))
          +g2 = Equal.trans(List<&2, U32>, St.onto(W2, []), St.onto(Lk.lapp(D, Wv), []), List.append(&2, U32, V, St.onto(D, [])),
            Equal.cong(List<&2, U32>, List<&2, U32>, x => St.onto(x, []), W2, Lk.lapp(D, Wv), e1),
            Equal.trans(List<&2, U32>, St.onto(Lk.lapp(D, Wv), []), St.onto(Wv, St.onto(D, [])), List.append(&2, U32, V, St.onto(D, [])), OLA(D, Wv, []), OAP(Wv, St.onto(D, []))))
          +a1 = Equal.cong(List<&2, U32>, List<&2, U32>, x => List.append(&2, U32, V, List.append(&2, U32, x, o2)), Dv.oc_bytes(xs), St.onto(D, []), g1)
          +a2 = Equal.sym(List<&2, U32>, List.append(&2, U32, List.append(&2, U32, V, St.onto(D, [])), o2), List.append(&2, U32, V, List.append(&2, U32, St.onto(D, []), o2)), APA(V, St.onto(D, []), o2))
          +a3 = Equal.cong(List<&2, U32>, List<&2, U32>, x => List.append(&2, U32, x, o2), List.append(&2, U32, V, St.onto(D, [])), St.onto(W2, []), Equal.sym(List<&2, U32>, St.onto(W2, []), List.append(&2, U32, V, St.onto(D, [])), g2))
          +eq = Equal.trans(List<&2, U32>, List.append(&2, U32, V, List.append(&2, U32, Dv.oc_bytes(xs), o2)), List.append(&2, U32, V, List.append(&2, U32, St.onto(D, []), o2)), List.append(&2, U32, St.onto(W2, []), o2), a1,
            Equal.trans(List<&2, U32>, List.append(&2, U32, V, List.append(&2, U32, St.onto(D, []), o2)), List.append(&2, U32, List.append(&2, U32, V, St.onto(D, [])), o2), List.append(&2, U32, St.onto(W2, []), o2), a2, a3))
          %Equal.sym(List<&2, U32>, got, List.append(&2, U32, Dv.oc_bytes(xs), o2), ho) : RB<out, List.append(&2, U32, V, _), en, Wv>
          %Equal.sym(List<&2, U32>, List.append(&2, U32, V, List.append(&2, U32, Dv.oc_bytes(xs), o2)), List.append(&2, U32, St.onto(W2, []), o2), eq) : RB<out, _, en, Wv>
          RB{r, hwv}

# a step: the verdict after it (rb, over its bytes W2) is the verdict at it
def STF(-xs: List<&1, C.Oc>, -zz: Rn.Pz, -Wt: List<&2, U32>, +Wv: List<&2, U32>, +hv: {Wv == Wt : List<&2, U32>}, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat,
    +i: Lrz.NXI(Rn.Nx{xs, zz, Rr.RGo{}}, Wt, z, K, out, e, lim, e32), +o2: List<&2, U32>, -got: List<&2, U32>, +ho: {got == List.append(&2, U32, Dv.oc_bytes(xs), o2) : List<&2, U32>}, -en: Dv.End,
    rb: RB<out, List.append(&2, U32, St.onto(W2E(xs, zz, Wt, z, K, out, e, lim, e32, i), []), o2), en, W2E(xs, zz, Wt, z, K, out, e, lim, e32, i)>)
    -> RB<out, List.append(&2, U32, St.onto(Wv, []), got), en, Wv>:
  match i:
    case (+l, +i1):
      match i1:
        case (+hx, +i2):
          match i2:
            case (+W2, +i3):
              match i3:
                case (+ou0, +pz):
                  match rb:
                    case RB{r, +hw}:
                      STG(Wv, W2, o2, xs, got, ho, en, out, r, hw, OCB(xs, l, hx, W2, Wv, (%Equal.sym(List<&2, U32>, Wv, Wt, hv) : Lr.OU(Lp.ocd(l), W2, _); ou0), hw))

# the end's algebra
def LSG(+Wv: List<&2, U32>, +Wt2: List<&2, U32>, -xs: List<&1, C.Oc>, -got: List<&2, U32>, +ho: {got == Dv.oc_bytes(xs) : List<&2, U32>}, -en: Dv.End, -st: Rr.Rs, +he: {en == Dv.Stop{st} : Dv.End}, +hd: {st == Rr.RDone{} : Rr.Rs},
    +out: List<&2, U32>, +h2: {Wt2 == St.onto(out, []) : List<&2, U32>}, +hw: {Sp.is_bytes(Wt2) == True{} : Bool},
    +q: Sigma<&2, &2, List<&2, U32>, D => Sigma<&2, &2, {Wt2 == Lk.lapp(D, Wv) : List<&2, U32>}, _ => {Dv.oc_bytes(xs) == St.onto(D, []) : List<&2, U32>}>>)
    -> RB<out, List.append(&2, U32, St.onto(Wv, []), got), en, Wv>:
  match q:
    case (+D, +q1):
      match q1:
        case (+e0, +g1):
          +hwv = Lob.IBR(D, Wv, (%e0 : {Sp.is_bytes(_) == True{} : Bool}; hw))
          +e1 = Equal.trans(List<&2, U32>, Lk.lapp(D, Wv), Wt2, St.onto(out, []), Equal.sym(List<&2, U32>, Wt2, Lk.lapp(D, Wv), e0), h2)
          +a1 = Equal.cong(List<&2, U32>, List<&2, U32>, x => List.append(&2, U32, St.onto(Wv, []), x), Dv.oc_bytes(xs), St.onto(D, []), g1)
          +hgo = Equal.trans(List<&2, U32>, List.append(&2, U32, St.onto(Wv, []), Dv.oc_bytes(xs)), List.append(&2, U32, St.onto(Wv, []), St.onto(D, [])), out, a1, RT(Wv, D, out, e1))
          +he2 = Equal.trans(Dv.End, en, Dv.Stop{st}, Dv.Stop{Rr.RDone{}}, he, Equal.cong(Rr.Rs, Dv.End, x => Dv.Stop{x}, st, Rr.RDone{}, hd))
          %Equal.sym(List<&2, U32>, got, Dv.oc_bytes(xs), ho) : RB<out, List.append(&2, U32, St.onto(Wv, []), _), en, Wv>
          RB{Dv.Whole{hgo, he2}, hwv}

# the end (FINI): all of the output written, RDone
def LSQ(-xs: List<&1, C.Oc>, -zz: Rn.Pz, -st: Rr.Rs, -Wt: List<&2, U32>, +Wv: List<&2, U32>, +hv: {Wv == Wt : List<&2, U32>}, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat,
    +fi: Lrz.FINI(xs, zz, st, Wt, z, K, out, e, lim, e32), -got: List<&2, U32>, +ho: {got == Dv.oc_bytes(xs) : List<&2, U32>}, -en: Dv.End, +he: {en == Dv.Stop{st} : Dv.End}, +hob: {Sp.is_bytes(out) == True{} : Bool})
    -> RB<out, List.append(&2, U32, St.onto(Wv, []), got), en, Wv>:
  match fi:
    case (+hd, +i1):
      match i1:
        case (+l, +i2):
          match i2:
            case (+hx, +i3):
              match i3:
                case (+Wt2, +i4):
                  match i4:
                    case (+ou0, +h2):
                      +hw : {Sp.is_bytes(Wt2) == True{} : Bool} = (%Equal.sym(List<&2, U32>, Wt2, St.onto(out, []), h2) : {Sp.is_bytes(_) == True{} : Bool}; Lpre.IBO(out, [], hob, {==}))
                      LSG(Wv, Wt2, xs, got, ho, en, st, he, hd, out, h2, hw, OCB(xs, l, hx, Wt2, Wv, (%Equal.sym(List<&2, U32>, Wv, Wt, hv) : Lr.OU(Lp.ocd(l), Wt2, _); ou0), hw))

# a cut: the bytes written are a prefix of the output
def CUT(+Wv: List<&2, U32>, +out: List<&2, U32>, +hob: {Sp.is_bytes(out) == True{} : Bool}, -got: List<&2, U32>, +ho: {got == [] : List<&2, U32>}, -en: Dv.End, +he: {en == Dv.Failed{} : Dv.End}, +sw: Ws.SFX(St.onto(out, []), Wv))
    -> RB<out, List.append(&2, U32, St.onto(Wv, []), got), en, Wv>:
  match sw:
    case (+Y, +ey):
      +hr = RT(Wv, Y, out, Equal.sym(List<&2, U32>, St.onto(out, []), Lk.lapp(Y, Wv), ey))
      +hp : {out == List.append(&2, U32, List.append(&2, U32, St.onto(Wv, []), []), St.onto(Y, [])) : List<&2, U32>} = (%Equal.sym(List<&2, U32>, List.append(&2, U32, St.onto(Wv, []), []), St.onto(Wv, []), APN(St.onto(Wv, []))) : {out == List.append(&2, U32, _, St.onto(Y, [])) : List<&2, U32>}; Equal.sym(List<&2, U32>, List.append(&2, U32, St.onto(Wv, []), St.onto(Y, [])), out, hr))
      %Equal.sym(List<&2, U32>, got, [], ho) : RB<out, List.append(&2, U32, St.onto(Wv, []), _), en, Wv>
      RB{Dv.Part{St.onto(Y, []), hp, he}, Lpre.SFB(out, Wv, hob, (Y, ey))}

# Exported: the walk: onto(Wt, []) ++ got is the output (Whole) or a prefix
# of it (Part)
def CW(+z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, -s: Rn.Sp, -got: List<&2, U32>, -en: Dv.End, -Wt: List<&2, U32>,
    j: Ljn.JC<z, s, got, en, Wt, K, out, e, lim, e32, S, C>, +Wv: List<&2, U32>, +hv: {Wv == Wt : List<&2, U32>}, +hob: {Sp.is_bytes(out) == True{} : Bool})
    -> RB<out, List.append(&2, U32, St.onto(Wv, []), got), en, Wv>:
  match j:
    case Ljn.JRead{w, +hs, +iv, +q, +i, d}:
      CW(z, K, out, e, lim, e32, S, C, Dv.ask(Rn.want(w), z), got, en, Wt, d, Wv, hv, hob)
    case Ljn.JStep{xs, p, +hs, +iv, +q, +i, +o2, d, +ho}:
      STF(xs, p, Wt, Wv, hv, z, K, out, e, lim, e32, i, o2, got, ho, en,
        CW(z, K, out, e, lim, e32, S, C, Rn.next(p), o2, en, Ljn.W2OF(xs, p, Wt, z, K, out, e, lim, e32, i), d, W2E(xs, p, Wt, z, K, out, e, lim, e32, i), W2EQ(xs, p, Wt, z, K, out, e, lim, e32, i), hob))
    case Ljn.JLast{xs, p, st, +hs, +iv, +q, +i, +fi, +hg, +ho, +he}:
      LSQ(xs, p, st, Wt, Wv, hv, z, K, out, e, lim, e32, fi, got, ho, en, he, hob)
    case Ljn.JCut{+sv, +ho, +he}:
      CUT(Wv, out, hob, got, ho, en, he, (%Equal.sym(List<&2, U32>, Wv, Wt, hv) : Ws.SFX(St.onto(out, []), _); sv))

def RBR(-out: List<&2, U32>, -g: List<&2, U32>, -en: Dv.End, -Wv: List<&2, U32>, rb: RB<out, g, en, Wv>) -> Dv.Right<out, g, en>:
  match rb:
    case RB{r, +hb}:
      r

# Exported: from the start (no bytes written): the drive is Right
def CB(+z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, -s: Rn.Sp, -got: List<&2, U32>, -en: Dv.End,
    j: Ljn.JC<z, s, got, en, [], K, out, e, lim, e32, S, C>, +hob: {Sp.is_bytes(out) == True{} : Bool}) -> Dv.Right<out, got, en>:
  RBR(out, got, en, [], CW(z, K, out, e, lim, e32, S, C, s, got, en, [], j, [], {==}, hob))
