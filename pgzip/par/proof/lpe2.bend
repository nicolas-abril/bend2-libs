# par_ends (par/LAWS-DRAFT.bend, PAR-PLAN.md 12): on a valid gzip file a
# drive from the decoder's start ends without a failure. The drive is built
# node by node over nd(n), run.bend's n-th answer when every read is answered
# from z (each lemma gets its own copy of the node, recomputed: the runtime
# values are linear). EW recurs on three fuels, left to right: F1 above
# lbt's mu of the batch starts (falls at a batch's last read, lbt's MUS),
# F2 the phase (a step's bytes: positive; a read: whatever), F3 above the
# reads left (a read) or lpe1's chain measure (a step's bytes: lpe1's STCM
# lowers it). At each node INV holds: lbt's PB, the fuels' bounds, MIL
# (lbt2's PWP / PZP), lrq's SPQ, lpe1's SPB. ljn's RDJ / STJ0, ldrv's FEDA
# and lbt2's NEXT give the next node's facts; lpe1's TAGT / ENDQS say what
# a batch's end leads to (a read, or the decoder's end).
import Base
import ../../../deflate/SPEC.bend as Sd
import ../../../gzip-frame/SPEC.bend as G
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../byte-words/lists.bend as BL
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/packed.bend as Pk
import ../../plan.bend as Pl
import ../chain.bend as C
import ../run.bend as Rn
import ../drive.bend as Dv
import ./lrz.bend as Lrz
import ./lrq.bend as Lrq
import ./lbt.bend as Lb
import ./lbt2.bend as Lb2
import ./ldrv.bend as Ldv
import ./ljn.bend as Ljn
import ./lparc.bend as Lparc
import ./lpe1.bend as Lpe1

# The nodes
# ---------

# run.bend's next answer (a read answered from z)
def adv(s: Rn.Sp, +z: List<&2, U32>) -> Rn.Sp:
  match s:
    case Rn.SIn{w}:
      Dv.ask(Rn.want(w), z)
    case Rn.SOut{nx}:
      match nx:
        case Rn.Nx{xs, p, st}:
          match st:
            case Rr.RGo{}:
              Rn.next(p)
            case r:
              Rn.SOut{Rn.Nx{xs, p, r}}

# Exported: run.bend's n-th answer from its start on z
def nd(n: Nat, +z: List<&2, U32>, +tout: U32, +k: U32) -> Rn.Sp:
  match n:
    case 0n:
      Dv.begin(z, tout, k)
    case 1n+(+m):
      adv(nd(m, z, tout, k), z)

# a step's bytes with more of the chain's batch (rest not empty)
def rk(s: Rn.Sp) -> Bool:
  match s:
    case Rn.SIn{w}:
      False{}
    case Rn.SOut{nx}:
      match nx:
        case Rn.Nx{xs, p, st}:
          match p:
            case Rn.Pz{c, rest, b, l, +cf, t16}:
              match rest:
                case Con{x, tl}:
                  True{}
                case Nil{}:
                  False{}

# a step's bytes whose next batch is at or past the input's end
def ek(s: Rn.Sp) -> Bool:
  match s:
    case Rn.SIn{w}:
      False{}
    case Rn.SOut{nx}:
      match nx:
        case Rn.Nx{xs, p, st}:
          match p:
            case Rn.Pz{c, rest, b, l, +cf, t16}:
              match b:
                case Rn.Bt{spec, +bp, p2, xs2, fd, spec2, p3, t}:
                  U32.is_le(Rn.cf_size(cf), bp)

# The invariant
# -------------

# lbt2's facts at a node: a read's (L reads left after it), a going step's
# (F2 positive)
def MIL(s: Rn.Sp, +P: Nat, +P2: Nat, +P3: Nat, +S: Nat, +C: Nat, +F2: Nat, +L: Nat) -> Data:
  match s:
    case Rn.SIn{w}:
      Lb2.PWP(w, P, P2, P3, S, L, C)
    case Rn.SOut{nx}:
      match nx:
        case Rn.Nx{xs, p, st}:
          match st:
            case Rr.RGo{}:
              Sigma<&2, &2, Lb2.PZP(p, P, P2, P3, S), _ => {Nat.is_lt(0n, F2) == True{} : Bool}>
            case r:
              Unit

# Exported: the walk's invariant at a node s (bytes Wt written, starts P,
# P2, P3, fuels F1, F2, F3)
def INV(-s: Rn.Sp, +Wt: List<&2, U32>, +P: Nat, +P2: Nat, +P3: Nat, +F1: Nat, +F2: Nat, +F3: Nat, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat) -> Data:
  Sigma<&2, &2, Lb.PB<P, P2, P3, S, C>, _ => Sigma<&2, &2, {Nat.is_lt(Lb.mu(P, P2, P3, S), F1) == True{} : Bool}, _ =>
  Sigma<&2, &2, Nat, L => Sigma<&2, &2, {Nat.is_lt(L, F3) == True{} : Bool}, _ =>
  Sigma<&2, &2, MIL(s, P, P2, P3, S, C, F2, L), _ => Sigma<&2, &2, Lrq.SPQ(s, z), _ => Lpe1.SPB(s, Wt, z, K, out, e, lim, e32, F3)>>>>>>

# Small facts
# -----------

def LTA(+a: Nat, +x: Nat, +h: {Nat.is_lt(0n, x) == True{} : Bool}) -> {Nat.is_lt(a, Nat.add(a, x)) == True{} : Bool}:
  match a:
    case 0n:
      h
    case 1n+(+q):
      LTA(q, x, h)

# P <= P2 <= P3 < P3 + X
def LTX(+P: Nat, +P2: Nat, +P3: Nat, +X: Nat, +S: Nat, +C: Nat, +pb: Lb.PB<P, P2, P3, S, C>, +h0: {Nat.is_lt(0n, X) == True{} : Bool}) -> {Nat.is_lt(P, Nat.add(P3, X)) == True{} : Bool}:
  match pb:
    case Lb.PB{+h1, +h2, +h3, +h4}:
      Nt.le.lt(P, P3, Nat.add(P3, X), Nt.le.trans(P, P2, P3, Nt.nlt.le(P, P2, h1), Nt.nlt.le(P2, P3, h2)), LTA(P3, X, h0))

# a read is not a step's bytes
def NIN(-T: Type, -w: Rn.Pw, -s0: Rn.Sp, +ev: {Rn.SIn{w} == s0 : Rn.Sp}, +h: {Lpe1.isin(s0) == False{} : Bool}) -> T:
  Nt.clash.ft(T, Equal.sym(Bool, True{}, False{}, (%Equal.sym(Rn.Sp, Rn.SIn{w}, s0, ev) : {Lpe1.isin(_) == False{} : Bool}; h)))

def INO(-T: Type, -nx: Rn.Nx, -s0: Rn.Sp, +ev: {Rn.SOut{nx} == s0 : Rn.Sp}, +h: {Lpe1.isin(s0) == True{} : Bool}) -> T:
  Nt.clash.ft(T, (%Equal.sym(Rn.Sp, Rn.SOut{nx}, s0, ev) : {Lpe1.isin(_) == True{} : Bool}; h))

# a going step's status is RGo
def STQ(-xs: List<&1, C.Oc>, -p: Rn.Pz, -st: Rr.Rs, -s0: Rn.Sp, +ev: {Rn.SOut{Rn.Nx{xs, p, st}} == s0 : Rn.Sp}, +hb: {Lpe1.stat(s0) == Rr.RGo{} : Rr.Rs}) -> {Rn.SOut{Rn.Nx{xs, p, Rr.RGo{}}} == s0 : Rn.Sp}:
  +e1 = Equal.cong(Rn.Sp, Rr.Rs, s => Lpe1.stat(s), s0, Rn.SOut{Rn.Nx{xs, p, st}}, Equal.sym(Rn.Sp, Rn.SOut{Rn.Nx{xs, p, st}}, s0, ev))
  +h2 : {st == Rr.RGo{} : Rr.Rs} = Equal.trans(Rr.Rs, st, Lpe1.stat(s0), Rr.RGo{}, Equal.sym(Rr.Rs, Lpe1.stat(s0), st, e1), hb)
  (%h2 : {Rn.SOut{Rn.Nx{xs, p, _}} == s0 : Rn.Sp}; ev)

# and one that is not going
def STG(-xs: List<&1, C.Oc>, -p: Rn.Pz, -st: Rr.Rs, -s0: Rn.Sp, +ev: {Rn.SOut{Rn.Nx{xs, p, st}} == s0 : Rn.Sp}, +hb: {Dv.going(Lpe1.stat(s0)) == False{} : Bool}) -> {Dv.going(st) == False{} : Bool}:
  +e1 = Equal.cong(Rn.Sp, Rr.Rs, s => Lpe1.stat(s), s0, Rn.SOut{Rn.Nx{xs, p, st}}, Equal.sym(Rn.Sp, Rn.SOut{Rn.Nx{xs, p, st}}, s0, ev))
  Equal.trans(Bool, Dv.going(st), Dv.going(Lpe1.stat(s0)), False{}, Equal.cong(Rr.Rs, Bool, x => Dv.going(x), st, Lpe1.stat(s0), Equal.sym(Rr.Rs, Lpe1.stat(s0), st, e1)), hb)

# The drive's end
# ---------------

# Exported: a node that is not going: the drive ends there
def LASTN(xs: List<&1, C.Oc>, p: Rn.Pz, st: Rr.Rs, +m: Nat, +z: List<&2, U32>, +tout: U32, +k: U32, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: Ljn.GL<z, K, out, e, lim, e32, S, C>, +ev: {Rn.SOut{Rn.Nx{xs, p, st}} == nd(m, z, tout, k) : Rn.Sp}, +hg: {Dv.going(st) == False{} : Bool})
    -> Dv.Ends<z, nd(m, z, tout, k)>:
  +hs = Equal.sym(Rn.Sp, Rn.SOut{Rn.Nx{xs, p, st}}, nd(m, z, tout, k), ev)
  Dv.Ended{Lpe1.projo(nd(m, z, tout, k)), Lpe1.stat(nd(m, z, tout, k)), Dv.Last{xs, p, st, hs, hg,
    Equal.cong(Rn.Sp, List<&2, U32>, s => Lpe1.projo(s), nd(m, z, tout, k), Rn.SOut{Rn.Nx{xs, p, st}}, hs),
    Equal.cong(Rn.Sp, Dv.End, s => Dv.Stop{Lpe1.stat(s)}, nd(m, z, tout, k), Rn.SOut{Rn.Nx{xs, p, st}}, hs)}}

# A read
# ------

def RDA2(-w: Rn.Pw, +n: Nat, +z: List<&2, U32>, +tout: U32, +k: U32, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: Ljn.GL<z, K, out, e, lim, e32, S, C>, +ea: {nd(1n+n, z, tout, k) == Dv.ask(Rn.want(w), z) : Rn.Sp}, +Wt: List<&2, U32>,
    +r: Sigma<&2, &2, Ldv.IX<Dv.ask(Rn.want(w), z), S, C>, _ => Sigma<&2, &2, Lrq.SPQ(Dv.ask(Rn.want(w), z), z), _ => Lrz.SPI(Dv.ask(Rn.want(w), z), Wt, z, K, out, e, lim, e32)>>)
    -> Sigma<&2, &2, Lrq.SPQ(nd(1n+n, z, tout, k), z), _ => Lrz.SPI(nd(1n+n, z, tout, k), Wt, z, K, out, e, lim, e32)>:
  match r:
    case (+ix, +r1):
      match r1:
        case (+q2, +i2):
          ((%Equal.sym(Rn.Sp, nd(1n+n, z, tout, k), Dv.ask(Rn.want(w), z), ea) : Lrq.SPQ(_, z); q2), (%Equal.sym(Rn.Sp, nd(1n+n, z, tout, k), Dv.ask(Rn.want(w), z), ea) : Lrz.SPI(_, Wt, z, K, out, e, lim, e32); i2))

# a read's next lrq / lrz facts (ljn's RDJ)
def RDA(v: Rn.Sp, +n: Nat, +z: List<&2, U32>, +tout: U32, +k: U32, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: Ljn.GL<z, K, out, e, lim, e32, S, C>, +ev: {v == nd(n, z, tout, k) : Rn.Sp}, +hin: {Lpe1.isin(nd(n, z, tout, k)) == True{} : Bool}, +F2: Nat, +Wt: List<&2, U32>, +P: Nat, +P2: Nat, +P3: Nat, +pb: Lb.PB<P, P2, P3, S, C>, +L: Nat,
    +mi: MIL(nd(n, z, tout, k), P, P2, P3, S, C, F2, L), +q: Lrq.SPQ(nd(n, z, tout, k), z), +M: Nat, +i: Lpe1.SPB(nd(n, z, tout, k), Wt, z, K, out, e, lim, e32, M))
    -> Sigma<&2, &2, Lrq.SPQ(nd(1n+n, z, tout, k), z), _ => Lrz.SPI(nd(1n+n, z, tout, k), Wt, z, K, out, e, lim, e32)>:
  match v:
    case Rn.SIn{w}:
      +hs = Equal.sym(Rn.Sp, Rn.SIn{w}, nd(n, z, tout, k), ev)
      RDA2(w, n, z, tout, k, K, out, e, lim, e32, S, C, gl, Equal.cong(Rn.Sp, Rn.Sp, s => adv(s, z), nd(n, z, tout, k), Rn.SIn{w}, hs), Wt,
        Ljn.RDJ(w, z, K, out, e, lim, e32, S, C, gl, Wt, (P, (P2, (P3, (pb, (L, (%hs : MIL(_, P, P2, P3, S, C, F2, L); mi)))))), (%hs : Lrq.SPQ(_, z); q), (%hs : Lpe1.SPB(_, Wt, z, K, out, e, lim, e32, M); i)))
    case Rn.SOut{nx}:
      INO(Sigma<&2, &2, Lrq.SPQ(nd(1n+n, z, tout, k), z), _ => Lrz.SPI(nd(1n+n, z, tout, k), Wt, z, K, out, e, lim, e32)>, nx, nd(n, z, tout, k), ev, hin)

# a read's outcome (ldrv's FEDA)
def FDA(v: Rn.Sp, +n: Nat, +z: List<&2, U32>, +tout: U32, +k: U32, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: Ljn.GL<z, K, out, e, lim, e32, S, C>, +ev: {v == nd(n, z, tout, k) : Rn.Sp}, +hin: {Lpe1.isin(nd(n, z, tout, k)) == True{} : Bool}, +F2: Nat, +P: Nat, +P2: Nat, +P3: Nat, +pb: Lb.PB<P, P2, P3, S, C>, +L: Nat,
    +mi: MIL(nd(n, z, tout, k), P, P2, P3, S, C, F2, L)) -> Lb2.FR(nd(1n+n, z, tout, k), P, P2, P3, S, L, C):
  match v:
    case Rn.SIn{w}:
      match gl:
        case Ljn.GL{+hk, +e15, +h15, +hQ, +pq, +hp, +hp32, +h32e, +he, +hlim, +hz, +Pc, +vv, +cfx, +hv, +hzv, +hLL, +ch, +e31, +h31, +hC, +hW}:
          +hs = Equal.sym(Rn.Sp, Rn.SIn{w}, nd(n, z, tout, k), ev)
          (%Equal.sym(Rn.Sp, nd(1n+n, z, tout, k), Dv.ask(Rn.want(w), z), Equal.cong(Rn.Sp, Rn.Sp, s => adv(s, z), nd(n, z, tout, k), Rn.SIn{w}, hs)) : Lb2.FR(_, P, P2, P3, S, L, C);
            Ldv.FEDA(w, z, P, P2, P3, S, L, C, e32, h32e, pb, hW, (%hs : MIL(_, P, P2, P3, S, C, F2, L); mi)))
    case Rn.SOut{nx}:
      INO(Lb2.FR(nd(1n+n, z, tout, k), P, P2, P3, S, L, C), nx, nd(n, z, tout, k), ev, hin)

def HPW2(-c: C.Cb, -b: Rn.Bt, -st: Pl.PSt, -tot0: U32, +cf: Rn.Cf, -t16: Nat, -spec: Bool, +cs: U32, +q3: U32, -got: List<&1, C.Rg>, +p: U32, -left: Nat, +P: Nat, +P2: Nat, +P3: Nat, +S: Nat, +L: Nat, +C: Nat,
    +h: Lb2.PWP(Rn.Pw{c, b, st, tot0, cf, t16, Rn.Rq{spec, cs, q3, got, p, left}}, P, P2, P3, S, L, C)) -> {Nat.is_lt(P, S) == True{} : Bool}:
  match h:
    case (+hS, +r1):
      match r1:
        case (+hb, +r2):
          match r2:
            case (+hL, +r3):
              match r3:
                case (+hP, +r4):
                  hP

# the batch under way starts below the input's end (lbt2's PWP)
def HPW(v: Rn.Sp, +n: Nat, +z: List<&2, U32>, +tout: U32, +k: U32, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: Ljn.GL<z, K, out, e, lim, e32, S, C>, +ev: {v == nd(n, z, tout, k) : Rn.Sp}, +hin: {Lpe1.isin(nd(n, z, tout, k)) == True{} : Bool}, +F2: Nat, +P: Nat, +P2: Nat, +P3: Nat, +L: Nat,
    +mi: MIL(nd(n, z, tout, k), P, P2, P3, S, C, F2, L)) -> {Nat.is_lt(P, S) == True{} : Bool}:
  match v:
    case Rn.SIn{w}:
      match w:
        case Rn.Pw{c, b, st, tot0, +cf, t16, rq}:
          match rq:
            case Rn.Rq{spec, +cs, +q3, got, +p, left}:
              HPW2(c, b, st, tot0, cf, t16, spec, cs, q3, got, p, left, P, P2, P3, S, L, C,
                (%Equal.sym(Rn.Sp, Rn.SIn{Rn.Pw{c, b, st, tot0, cf, t16, Rn.Rq{spec, cs, q3, got, p, left}}}, nd(n, z, tout, k), ev) : MIL(_, P, P2, P3, S, C, F2, L); mi))
    case Rn.SOut{nx}:
      INO({Nat.is_lt(P, S) == True{} : Bool}, nx, nd(n, z, tout, k), ev, hin)

def LT0(+a: Nat, +b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(0n, b) == True{} : Bool}:
  match b:
    case 0n:
      Nt.lt0.no({Nat.is_lt(0n, 0n) == True{} : Bool}, a, h)
    case 1n+(+q):
      {==}

# A going step's pieces (lpe1's NXB, at a node)
# -------------------------------------------

# the bytes written after it
def W2B(v: Rn.Sp, +Wt: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +M: Nat, +b: Lpe1.SPB(v, Wt, z, K, out, e, lim, e32, M)) -> List<&2, U32>:
  match v:
    case Rn.SIn{w}:
      Wt
    case Rn.SOut{nx}:
      match nx:
        case Rn.Nx{xs, p, st}:
          match st:
            case Rr.RGo{}:
              match b:
                case (+lo, +b1):
                  match b1:
                    case (+hx, +b2):
                      match b2:
                        case (+W2, +b3):
                          W2
            case r:
              Wt

def PZV(v: Rn.Sp, +W2: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +M: Nat) -> Data:
  match v:
    case Rn.SIn{w}:
      Unit
    case Rn.SOut{nx}:
      match nx:
        case Rn.Nx{xs, p, st}:
          match st:
            case Rr.RGo{}:
              Lpe1.PZB(p, W2, z, K, out, e, lim, e32, M)
            case r:
              Unit

def PIV(v: Rn.Sp, +W2: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat) -> Data:
  match v:
    case Rn.SIn{w}:
      Unit
    case Rn.SOut{nx}:
      match nx:
        case Rn.Nx{xs, p, st}:
          match st:
            case Rr.RGo{}:
              Lrz.PZI(p, W2, z, K, out, e, lim, e32)
            case r:
              Unit

# the decoder's facts with the bound
def PZW(v: Rn.Sp, +Wt: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +M: Nat, +b: Lpe1.SPB(v, Wt, z, K, out, e, lim, e32, M)) -> PZV(v, W2B(v, Wt, z, K, out, e, lim, e32, M, b), z, K, out, e, lim, e32, M):
  match v:
    case Rn.SIn{w}:
      Unit{}
    case Rn.SOut{nx}:
      match nx:
        case Rn.Nx{xs, p, st}:
          match st:
            case Rr.RGo{}:
              match b:
                case (+lo, +b1):
                  match b1:
                    case (+hx, +b2):
                      match b2:
                        case (+W2, +b3):
                          match b3:
                            case (+ou, +pz):
                              pz
            case Rr.RFull{}:
              Unit{}
            case Rr.RIn{}:
              Unit{}
            case Rr.RDone{}:
              Unit{}
            case Rr.RBadCrc{}:
              Unit{}
            case Rr.RBadSize{}:
              Unit{}
            case Rr.RBadData{}:
              Unit{}

# and lrz's PZI
def PIW(v: Rn.Sp, +Wt: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +M: Nat, +b: Lpe1.SPB(v, Wt, z, K, out, e, lim, e32, M)) -> PIV(v, W2B(v, Wt, z, K, out, e, lim, e32, M, b), z, K, out, e, lim, e32):
  match v:
    case Rn.SIn{w}:
      Unit{}
    case Rn.SOut{nx}:
      match nx:
        case Rn.Nx{xs, p, st}:
          match p:
            case Rn.Pz{c, rest, bt, l0, +cf, t16}:
              match bt:
                case Rn.Bt{+spec, +p0, +p2, xs2, fd, +spec2, +p3, t}:
                  match st:
                    case Rr.RGo{}:
                      match b:
                        case (+lo, +b1):
                          match b1:
                            case (+hx, +b2):
                              match b2:
                                case (+W2, +b3):
                                  match b3:
                                    case (+ou, +pz):
                                      match pz:
                                        case (+gf, +r2):
                                          match r2:
                                            case (+rq, +hlt):
                                              (gf, rq)
                    case Rr.RFull{}:
                      Unit{}
                    case Rr.RIn{}:
                      Unit{}
                    case Rr.RDone{}:
                      Unit{}
                    case Rr.RBadCrc{}:
                      Unit{}
                    case Rr.RBadSize{}:
                      Unit{}
                    case Rr.RBadData{}:
                      Unit{}

# a fresh bound from lrz's NXI (1 + lpe1's rqm)
def TOBN(-xs1: List<&1, C.Oc>, p1: Rn.Pz, +Wt: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +i: Lrz.NXI(Rn.Nx{xs1, p1, Rr.RGo{}}, Wt, z, K, out, e, lim, e32))
    -> Sigma<&2, &2, Nat, M => Sigma<&2, &2, {Nat.is_lt(0n, M) == True{} : Bool}, _ => Lpe1.NXB(Rn.Nx{xs1, p1, Rr.RGo{}}, Wt, z, K, out, e, lim, e32, M)>>:
  match p1:
    case Rn.Pz{c, rest, bt, l0, +cf, t16}:
      match bt:
        case Rn.Bt{+spec, +p0, +p2, xs2, fd, +spec2, +p3, t}:
          match i:
            case (+lo, +i1):
              match i1:
                case (+hx, +i2):
                  match i2:
                    case (+W2, +i3):
                      match i3:
                        case (+ou, +pz):
                          match pz:
                            case (+gf, +rq):
                              (1n+Lpe1.rqm(c, rest, xs2, t, spec, p0, p2, spec2, p3, cf, W2, z, K, out, e, lim, e32, rq), ({==}, (lo, (hx, (W2, (ou, (gf, (rq, Nt.lt.self(Lpe1.rqm(c, rest, xs2, t, spec, p0, p2, spec2, p3, cf, W2, z, K, out, e, lim, e32, rq))))))))))

# a bound is positive
def NXB0(-xs1: List<&1, C.Oc>, p1: Rn.Pz, +W2: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +M: Nat, +h: Lpe1.NXB(Rn.Nx{xs1, p1, Rr.RGo{}}, W2, z, K, out, e, lim, e32, M)) -> {Nat.is_lt(0n, M) == True{} : Bool}:
  match p1:
    case Rn.Pz{c, rest, bt, l0, +cf, t16}:
      match bt:
        case Rn.Bt{+spec, +p0, +p2, xs2, fd, +spec2, +p3, t}:
          match h:
            case (+lo, +h1):
              match h1:
                case (+hx, +h2):
                  match h2:
                    case (+W3, +h3):
                      match h3:
                        case (+ou, +pz):
                          match pz:
                            case (+gf, +r2):
                              match r2:
                                case (+rq, +hlt):
                                  LT0(Lpe1.rqm(c, rest, xs2, t, spec, p0, p2, spec2, p3, cf, W3, z, K, out, e, lim, e32, rq), M, hlt)

# A going step's next node: its facts
# -----------------------------------

def SPH2(-xs: List<&1, C.Oc>, p: Rn.Pz, +n: Nat, +z: List<&2, U32>, +tout: U32, +k: U32, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: Ljn.GL<z, K, out, e, lim, e32, S, C>, +P: Nat, +P2: Nat, +P3: Nat, +F2: Nat, +L: Nat, +e1: {Rn.next(p) == nd(1n+n, z, tout, k) : Rn.Sp}, +mi2: MIL(Rn.SOut{Rn.Nx{xs, p, Rr.RGo{}}}, P, P2, P3, S, C, F2, L))
    -> Sigma<&2, &2, Lb2.SPP(nd(1n+n, z, tout, k), P, P2, P3, S, C), _ => {Nat.is_lt(0n, F2) == True{} : Bool}>:
  match gl:
    case Ljn.GL{+hk, +e15, +h15, +hQ, +pq, +hp, +hp32, +h32e, +he, +hlim, +hz, +Pc, +vv, +cfx, +hv, +hzv, +hLL, +ch, +e31, +h31, +hC, +hW}:
      match mi2:
        case (+pzp, +h0):
          ((%e1 : Lb2.SPP(_, P, P2, P3, S, C); Lb2.NEXT(p, P, P2, P3, S, C, hC, pzp)), h0)

# lbt2's NEXT (SPP), and the phase positive
def SPH(v: Rn.Sp, +n: Nat, +z: List<&2, U32>, +tout: U32, +k: U32, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: Ljn.GL<z, K, out, e, lim, e32, S, C>, +ev: {v == nd(n, z, tout, k) : Rn.Sp}, +hg: {Dv.going(Lpe1.stat(nd(n, z, tout, k))) == True{} : Bool}, +hin: {Lpe1.isin(nd(n, z, tout, k)) == False{} : Bool}, +P: Nat, +P2: Nat, +P3: Nat, +F2: Nat, +L: Nat, +mi: MIL(nd(n, z, tout, k), P, P2, P3, S, C, F2, L))
    -> Sigma<&2, &2, Lb2.SPP(nd(1n+n, z, tout, k), P, P2, P3, S, C), _ => {Nat.is_lt(0n, F2) == True{} : Bool}>:
  match v:
    case Rn.SIn{w}:
      NIN(Sigma<&2, &2, Lb2.SPP(nd(1n+n, z, tout, k), P, P2, P3, S, C), _ => {Nat.is_lt(0n, F2) == True{} : Bool}>, w, nd(n, z, tout, k), ev, hin)
    case Rn.SOut{nx}:
      match nx:
        case Rn.Nx{xs, p, st}:
          +ev2 = STQ(xs, p, st, nd(n, z, tout, k), ev, Lpe1.GRGO(Lpe1.stat(nd(n, z, tout, k)), hg))
          SPH2(xs, p, n, z, tout, k, K, out, e, lim, e32, S, C, gl, P, P2, P3, F2, L, Equal.cong(Rn.Sp, Rn.Sp, s => adv(s, z), Rn.SOut{Rn.Nx{xs, p, Rr.RGo{}}}, nd(n, z, tout, k), ev2), (%Equal.sym(Rn.Sp, Rn.SOut{Rn.Nx{xs, p, Rr.RGo{}}}, nd(n, z, tout, k), ev2) : MIL(_, P, P2, P3, S, C, F2, L); mi))

def QI3(-p: Rn.Pz, +n: Nat, +z: List<&2, U32>, +tout: U32, +k: U32, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: Ljn.GL<z, K, out, e, lim, e32, S, C>, +W2: List<&2, U32>, +e1: {Rn.next(p) == nd(1n+n, z, tout, k) : Rn.Sp},
    +r: Sigma<&2, &2, Ldv.IX<Rn.next(p), S, C>, _ => Sigma<&2, &2, Lrq.SPQ(Rn.next(p), z), _ => Lrz.SPI(Rn.next(p), W2, z, K, out, e, lim, e32)>>)
    -> Sigma<&2, &2, Lrq.SPQ(nd(1n+n, z, tout, k), z), _ => Lrz.SPI(nd(1n+n, z, tout, k), W2, z, K, out, e, lim, e32)>:
  match r:
    case (+ix, +r1):
      match r1:
        case (+q0, +i0):
          ((%e1 : Lrq.SPQ(_, z); q0), (%e1 : Lrz.SPI(_, W2, z, K, out, e, lim, e32); i0))

def SQI2(-xs: List<&1, C.Oc>, p: Rn.Pz, +n: Nat, +z: List<&2, U32>, +tout: U32, +k: U32, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: Ljn.GL<z, K, out, e, lim, e32, S, C>, +P: Nat, +P2: Nat, +P3: Nat, +pb: Lb.PB<P, P2, P3, S, C>, +F2: Nat, +L: Nat, +W2: List<&2, U32>, +e1: {Rn.next(p) == nd(1n+n, z, tout, k) : Rn.Sp},
    +mi2: MIL(Rn.SOut{Rn.Nx{xs, p, Rr.RGo{}}}, P, P2, P3, S, C, F2, L), +q2: Lrq.PZQ(p, z), +pzi: Lrz.PZI(p, W2, z, K, out, e, lim, e32))
    -> Sigma<&2, &2, Lrq.SPQ(nd(1n+n, z, tout, k), z), _ => Lrz.SPI(nd(1n+n, z, tout, k), W2, z, K, out, e, lim, e32)>:
  match mi2:
    case (+pzp, +h0):
      QI3(p, n, z, tout, k, K, out, e, lim, e32, S, C, gl, W2, e1, Ljn.STJ0(p, z, K, out, e, lim, e32, S, C, gl, W2, P, P2, P3, pb, pzp, q2, pzi))

# ljn's STJ0 (SPQ, SPI at the bytes after the step)
def SQIN(v: Rn.Sp, +n: Nat, +z: List<&2, U32>, +tout: U32, +k: U32, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: Ljn.GL<z, K, out, e, lim, e32, S, C>, +ev: {v == nd(n, z, tout, k) : Rn.Sp}, +hg: {Dv.going(Lpe1.stat(nd(n, z, tout, k))) == True{} : Bool}, +hin: {Lpe1.isin(nd(n, z, tout, k)) == False{} : Bool}, +P: Nat, +P2: Nat, +P3: Nat, +pb: Lb.PB<P, P2, P3, S, C>, +F2: Nat, +L: Nat, +mi: MIL(nd(n, z, tout, k), P, P2, P3, S, C, F2, L),
    +q: Lrq.SPQ(nd(n, z, tout, k), z), +Wt: List<&2, U32>, +M: Nat, +b: Lpe1.SPB(nd(n, z, tout, k), Wt, z, K, out, e, lim, e32, M))
    -> Sigma<&2, &2, Lrq.SPQ(nd(1n+n, z, tout, k), z), _ => Lrz.SPI(nd(1n+n, z, tout, k), W2B(nd(n, z, tout, k), Wt, z, K, out, e, lim, e32, M, b), z, K, out, e, lim, e32)>:
  match v:
    case Rn.SIn{w}:
      NIN(Sigma<&2, &2, Lrq.SPQ(nd(1n+n, z, tout, k), z), _ => Lrz.SPI(nd(1n+n, z, tout, k), W2B(nd(n, z, tout, k), Wt, z, K, out, e, lim, e32, M, b), z, K, out, e, lim, e32)>, w, nd(n, z, tout, k), ev, hin)
    case Rn.SOut{nx}:
      match nx:
        case Rn.Nx{xs, p, st}:
          +ev2 = STQ(xs, p, st, nd(n, z, tout, k), ev, Lpe1.GRGO(Lpe1.stat(nd(n, z, tout, k)), hg))
          SQI2(xs, p, n, z, tout, k, K, out, e, lim, e32, S, C, gl, P, P2, P3, pb, F2, L, W2B(nd(n, z, tout, k), Wt, z, K, out, e, lim, e32, M, b), Equal.cong(Rn.Sp, Rn.Sp, s => adv(s, z), Rn.SOut{Rn.Nx{xs, p, Rr.RGo{}}}, nd(n, z, tout, k), ev2), (%Equal.sym(Rn.Sp, Rn.SOut{Rn.Nx{xs, p, Rr.RGo{}}}, nd(n, z, tout, k), ev2) : MIL(_, P, P2, P3, S, C, F2, L); mi), (%Equal.sym(Rn.Sp, Rn.SOut{Rn.Nx{xs, p, Rr.RGo{}}}, nd(n, z, tout, k), ev2) : Lrq.SPQ(_, z); q),
            (%Equal.sym(Rn.Sp, Rn.SOut{Rn.Nx{xs, p, Rr.RGo{}}}, nd(n, z, tout, k), ev2) : PIV(_, W2B(nd(n, z, tout, k), Wt, z, K, out, e, lim, e32, M, b), z, K, out, e, lim, e32); PIW(nd(n, z, tout, k), Wt, z, K, out, e, lim, e32, M, b)))

def SBN2(-xs: List<&1, C.Oc>, p: Rn.Pz, +n: Nat, +z: List<&2, U32>, +tout: U32, +k: U32, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: Ljn.GL<z, K, out, e, lim, e32, S, C>, +f3: Nat, +W2: List<&2, U32>, +e1: {Rn.next(p) == nd(1n+n, z, tout, k) : Rn.Sp},
    +pzb: Lpe1.PZB(p, W2, z, K, out, e, lim, e32, 1n+f3), +hr2: {rk(Rn.SOut{Rn.Nx{xs, p, Rr.RGo{}}}) == True{} : Bool})
    -> Sigma<&2, &2, {Lpe1.isin(nd(1n+n, z, tout, k)) == False{} : Bool}, _ => Lpe1.SPB(nd(1n+n, z, tout, k), W2, z, K, out, e, lim, e32, f3)>:
  match p:
    case Rn.Pz{c, rest, bt, l0, +cf, +t16}:
      match rest:
        case Con{x, tl}:
          match bt:
            case Rn.Bt{+spec, +p0, +p2, xs2, fd, +spec2, +p3, t}:
              ((%e1 : {Lpe1.isin(_) == False{} : Bool}; {==}),
                (%e1 : Lpe1.SPB(_, W2, z, K, out, e, lim, e32, f3); Lpe1.STCM(c, x, tl, spec, p0, p2, xs2, fd, spec2, p3, t, l0, cf, t16, z, K, out, e, lim, e32, S, C, gl, W2, f3, pzb)))
        case Nil{}:
          Nt.clash.ft(Sigma<&2, &2, {Lpe1.isin(nd(1n+n, z, tout, k)) == False{} : Bool}, _ => Lpe1.SPB(nd(1n+n, z, tout, k), W2, z, K, out, e, lim, e32, f3)>, hr2)

# lpe1's STCM: a step inside its batch lowers the bound, and gives bytes
def SBN(v: Rn.Sp, +n: Nat, +z: List<&2, U32>, +tout: U32, +k: U32, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: Ljn.GL<z, K, out, e, lim, e32, S, C>, +ev: {v == nd(n, z, tout, k) : Rn.Sp}, +hg: {Dv.going(Lpe1.stat(nd(n, z, tout, k))) == True{} : Bool}, +hin: {Lpe1.isin(nd(n, z, tout, k)) == False{} : Bool}, +Wt: List<&2, U32>, +f3: Nat, +b: Lpe1.SPB(nd(n, z, tout, k), Wt, z, K, out, e, lim, e32, 1n+f3), +hr: {rk(nd(n, z, tout, k)) == True{} : Bool})
    -> Sigma<&2, &2, {Lpe1.isin(nd(1n+n, z, tout, k)) == False{} : Bool}, _ => Lpe1.SPB(nd(1n+n, z, tout, k), W2B(nd(n, z, tout, k), Wt, z, K, out, e, lim, e32, 1n+f3, b), z, K, out, e, lim, e32, f3)>:
  match v:
    case Rn.SIn{w}:
      NIN(Sigma<&2, &2, {Lpe1.isin(nd(1n+n, z, tout, k)) == False{} : Bool}, _ => Lpe1.SPB(nd(1n+n, z, tout, k), W2B(nd(n, z, tout, k), Wt, z, K, out, e, lim, e32, 1n+f3, b), z, K, out, e, lim, e32, f3)>, w, nd(n, z, tout, k), ev, hin)
    case Rn.SOut{nx}:
      match nx:
        case Rn.Nx{xs, p, st}:
          +ev2 = STQ(xs, p, st, nd(n, z, tout, k), ev, Lpe1.GRGO(Lpe1.stat(nd(n, z, tout, k)), hg))
          SBN2(xs, p, n, z, tout, k, K, out, e, lim, e32, S, C, gl, f3, W2B(nd(n, z, tout, k), Wt, z, K, out, e, lim, e32, 1n+f3, b), Equal.cong(Rn.Sp, Rn.Sp, s => adv(s, z), Rn.SOut{Rn.Nx{xs, p, Rr.RGo{}}}, nd(n, z, tout, k), ev2),
            (%Equal.sym(Rn.Sp, Rn.SOut{Rn.Nx{xs, p, Rr.RGo{}}}, nd(n, z, tout, k), ev2) : PZV(_, W2B(nd(n, z, tout, k), Wt, z, K, out, e, lim, e32, 1n+f3, b), z, K, out, e, lim, e32, 1n+f3); PZW(nd(n, z, tout, k), Wt, z, K, out, e, lim, e32, 1n+f3, b)), (%Equal.sym(Rn.Sp, Rn.SOut{Rn.Nx{xs, p, Rr.RGo{}}}, nd(n, z, tout, k), ev2) : {rk(_) == True{} : Bool}; hr))

def TG2(-xs: List<&1, C.Oc>, p: Rn.Pz, +n: Nat, +z: List<&2, U32>, +tout: U32, +k: U32, +e1: {Rn.next(p) == nd(1n+n, z, tout, k) : Rn.Sp},
    +hr2: {rk(Rn.SOut{Rn.Nx{xs, p, Rr.RGo{}}}) == False{} : Bool}, +he2: {ek(Rn.SOut{Rn.Nx{xs, p, Rr.RGo{}}}) == False{} : Bool}) -> {Lpe1.isin(nd(1n+n, z, tout, k)) == True{} : Bool}:
  match p:
    case Rn.Pz{c, rest, bt, +l0, +cf, +t16}:
      match rest:
        case Con{x, tl}:
          Arr.C1.Bool.clash.tf({Lpe1.isin(nd(1n+n, z, tout, k)) == True{} : Bool}, hr2)
        case Nil{}:
          match bt:
            case Rn.Bt{+spec, +p0, +p2, xs2, +fd, +spec2, +p3, t}:
              (%e1 : {Lpe1.isin(_) == True{} : Bool}; Lpe1.TAGT(c, spec, p0, p2, xs2, fd, spec2, p3, t, l0, cf, t16, he2))

# a batch's end with the next batch below the input's end: a read (lpe1's TAGT)
def TAGTN(v: Rn.Sp, +n: Nat, +z: List<&2, U32>, +tout: U32, +k: U32, +ev: {v == nd(n, z, tout, k) : Rn.Sp}, +hg: {Dv.going(Lpe1.stat(nd(n, z, tout, k))) == True{} : Bool}, +hin: {Lpe1.isin(nd(n, z, tout, k)) == False{} : Bool}, +hr: {rk(nd(n, z, tout, k)) == False{} : Bool}, +he: {ek(nd(n, z, tout, k)) == False{} : Bool})
    -> {Lpe1.isin(nd(1n+n, z, tout, k)) == True{} : Bool}:
  match v:
    case Rn.SIn{w}:
      NIN({Lpe1.isin(nd(1n+n, z, tout, k)) == True{} : Bool}, w, nd(n, z, tout, k), ev, hin)
    case Rn.SOut{nx}:
      match nx:
        case Rn.Nx{xs, p, st}:
          +ev2 = STQ(xs, p, st, nd(n, z, tout, k), ev, Lpe1.GRGO(Lpe1.stat(nd(n, z, tout, k)), hg))
          TG2(xs, p, n, z, tout, k, Equal.cong(Rn.Sp, Rn.Sp, s => adv(s, z), Rn.SOut{Rn.Nx{xs, p, Rr.RGo{}}}, nd(n, z, tout, k), ev2), (%Equal.sym(Rn.Sp, Rn.SOut{Rn.Nx{xs, p, Rr.RGo{}}}, nd(n, z, tout, k), ev2) : {rk(_) == False{} : Bool}; hr), (%Equal.sym(Rn.Sp, Rn.SOut{Rn.Nx{xs, p, Rr.RGo{}}}, nd(n, z, tout, k), ev2) : {ek(_) == False{} : Bool}; he))

def EN2(-xs: List<&1, C.Oc>, +n: Nat, +z: List<&2, U32>, +tout: U32, +k: U32, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: Ljn.GL<z, K, out, e, lim, e32, S, C>, p: Rn.Pz, +W2: List<&2, U32>, +e1: {Rn.next(p) == nd(1n+n, z, tout, k) : Rn.Sp},
    +hr2: {rk(Rn.SOut{Rn.Nx{xs, p, Rr.RGo{}}}) == False{} : Bool}, +he2: {ek(Rn.SOut{Rn.Nx{xs, p, Rr.RGo{}}}) == True{} : Bool}, +pzi: Lrz.PZI(p, W2, z, K, out, e, lim, e32)) -> {Dv.going(Lpe1.stat(nd(1n+n, z, tout, k))) == False{} : Bool}:
  match gl:
    case Ljn.GL{+hk, +e15, +h15, +hQ, +pq, +hp, +hp32, +h32e, +he, +hlim, +hz, +Pc, +vv, +cfx, +hv, +hzv, +hLL, +ch, +e31, +h31, +hC, +hW}:
      match p:
        case Rn.Pz{c, rest, bt, +l0, +cf, +t16}:
          match rest:
            case Con{x, tl}:
              Arr.C1.Bool.clash.tf({Dv.going(Lpe1.stat(nd(1n+n, z, tout, k))) == False{} : Bool}, hr2)
            case Nil{}:
              match bt:
                case Rn.Bt{+spec, +p0, +p2, xs2, +fd, +spec2, +p3, t}:
                  (%e1 : {Dv.going(Lpe1.stat(_)) == False{} : Bool}; Lpe1.ENDQS(c, spec, p0, p2, xs2, fd, spec2, p3, t, l0, cf, t16, W2, z, K, out, e, lim, e32, hk, e31, h31, he2, pzi))

# a batch's end at or past the input's end: the decoder ends (lpe1's ENDQS)
def ENDN(v: Rn.Sp, +n: Nat, +z: List<&2, U32>, +tout: U32, +k: U32, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: Ljn.GL<z, K, out, e, lim, e32, S, C>, +ev: {v == nd(n, z, tout, k) : Rn.Sp}, +hg: {Dv.going(Lpe1.stat(nd(n, z, tout, k))) == True{} : Bool}, +hin: {Lpe1.isin(nd(n, z, tout, k)) == False{} : Bool}, +hr: {rk(nd(n, z, tout, k)) == False{} : Bool}, +he: {ek(nd(n, z, tout, k)) == True{} : Bool},
    +Wt: List<&2, U32>, +M: Nat, +b: Lpe1.SPB(nd(n, z, tout, k), Wt, z, K, out, e, lim, e32, M)) -> {Dv.going(Lpe1.stat(nd(1n+n, z, tout, k))) == False{} : Bool}:
  match v:
    case Rn.SIn{w}:
      NIN({Dv.going(Lpe1.stat(nd(1n+n, z, tout, k))) == False{} : Bool}, w, nd(n, z, tout, k), ev, hin)
    case Rn.SOut{nx}:
      match nx:
        case Rn.Nx{xs, p, st}:
          +ev2 = STQ(xs, p, st, nd(n, z, tout, k), ev, Lpe1.GRGO(Lpe1.stat(nd(n, z, tout, k)), hg))
          EN2(xs, n, z, tout, k, K, out, e, lim, e32, S, C, gl, p, W2B(nd(n, z, tout, k), Wt, z, K, out, e, lim, e32, M, b), Equal.cong(Rn.Sp, Rn.Sp, s => adv(s, z), Rn.SOut{Rn.Nx{xs, p, Rr.RGo{}}}, nd(n, z, tout, k), ev2), (%Equal.sym(Rn.Sp, Rn.SOut{Rn.Nx{xs, p, Rr.RGo{}}}, nd(n, z, tout, k), ev2) : {rk(_) == False{} : Bool}; hr), (%Equal.sym(Rn.Sp, Rn.SOut{Rn.Nx{xs, p, Rr.RGo{}}}, nd(n, z, tout, k), ev2) : {ek(_) == True{} : Bool}; he),
            (%Equal.sym(Rn.Sp, Rn.SOut{Rn.Nx{xs, p, Rr.RGo{}}}, nd(n, z, tout, k), ev2) : PIV(_, W2B(nd(n, z, tout, k), Wt, z, K, out, e, lim, e32, M, b), z, K, out, e, lim, e32); PIW(nd(n, z, tout, k), Wt, z, K, out, e, lim, e32, M, b)))

# The walk
# --------

def WRAPR(w: Rn.Pw, +n: Nat, +z: List<&2, U32>, +tout: U32, +k: U32, +hs: {nd(n, z, tout, k) == Rn.SIn{w} : Rn.Sp}, r: Dv.Ends<z, nd(1n+n, z, tout, k)>) -> Dv.Ends<z, nd(n, z, tout, k)>:
  match r:
    case Dv.Ended{+o, st2, d}:
      Dv.Ended{o, st2, Dv.Read{w, hs, (%Equal.cong(Rn.Sp, Rn.Sp, s => adv(s, z), nd(n, z, tout, k), Rn.SIn{w}, hs) : Dv.Drive<z, _, o, Dv.Stop{st2}>; d)}}

def WRAPS(xs: List<&1, C.Oc>, p: Rn.Pz, +n: Nat, +z: List<&2, U32>, +tout: U32, +k: U32, +ev2: {Rn.SOut{Rn.Nx{xs, p, Rr.RGo{}}} == nd(n, z, tout, k) : Rn.Sp}, r: Dv.Ends<z, nd(1n+n, z, tout, k)>) -> Dv.Ends<z, nd(n, z, tout, k)>:
  match r:
    case Dv.Ended{+o2, st2, d}:
      +hs = Equal.sym(Rn.Sp, Rn.SOut{Rn.Nx{xs, p, Rr.RGo{}}}, nd(n, z, tout, k), ev2)
      Dv.Ended{List.append(&2, U32, Lpe1.projo(nd(n, z, tout, k)), o2), st2, Dv.Step{xs, p, hs, o2, (%Equal.cong(Rn.Sp, Rn.Sp, s => adv(s, z), nd(n, z, tout, k), Rn.SOut{Rn.Nx{xs, p, Rr.RGo{}}}, hs) : Dv.Drive<z, _, o2, Dv.Stop{st2}>; d),
        Equal.cong(Rn.Sp, List<&2, U32>, s => List.append(&2, U32, Lpe1.projo(s), o2), nd(n, z, tout, k), Rn.SOut{Rn.Nx{xs, p, Rr.RGo{}}}, hs)}}

# a read's next read: F3 falls (lbt2's FR: L = 1 + L2)
def RCLI(-w1: Rn.Pw, +n: Nat, +z: List<&2, U32>, +tout: U32, +k: U32, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: Ljn.GL<z, K, out, e, lim, e32, S, C>, +ev1: {Rn.SIn{w1} == nd(1n+n, z, tout, k) : Rn.Sp}, +f1: Nat, +F2: Nat, +f3: Nat, +Wt: List<&2, U32>, +P: Nat, +P2: Nat, +P3: Nat, +pb: Lb.PB<P, P2, P3, S, C>,
    +hmu: {Nat.is_lt(Lb.mu(P, P2, P3, S), 1n+f1) == True{} : Bool}, +L: Nat, +hL: {Nat.is_lt(L, 1n+f3) == True{} : Bool},
    +q1: Lrq.SPQ(nd(1n+n, z, tout, k), z), +i1: Lrz.SPI(nd(1n+n, z, tout, k), Wt, z, K, out, e, lim, e32), +fr1: Lb2.FR(Rn.SIn{w1}, P, P2, P3, S, L, C), kR: @iv: INV(nd(1n+n, z, tout, k), Wt, P, P2, P3, 1n+f1, F2, f3, z, K, out, e, lim, e32, S, C) -> Dv.Ends<z, nd(1n+n, z, tout, k)>) -> Dv.Ends<z, nd(1n+n, z, tout, k)>:
  match fr1:
    case (+L2, +r1):
      match r1:
        case (+eL, +pwp):
          +hL2 : {Nat.is_lt(L2, f3) == True{} : Bool} = (%eL : {Nat.is_lt(_, 1n+f3) == True{} : Bool}; hL)
          +hs1 = Equal.sym(Rn.Sp, Rn.SIn{w1}, nd(1n+n, z, tout, k), ev1)
          +iv1 : INV(Rn.SIn{w1}, Wt, P, P2, P3, 1n+f1, F2, f3, z, K, out, e, lim, e32, S, C) = (pb, (hmu, (L2, (hL2, (pwp, ((%hs1 : Lrq.SPQ(_, z); q1), (%hs1 : Lrz.SPI(_, Wt, z, K, out, e, lim, e32); i1)))))))
          kR((%ev1 : INV(_, Wt, P, P2, P3, 1n+f1, F2, f3, z, K, out, e, lim, e32, S, C); iv1))

# a batch's last read: its bytes, the starts moved on, F1 falls (lbt's MUS)
def RCLB2(-xs1: List<&1, C.Oc>, -p1: Rn.Pz, +n: Nat, +z: List<&2, U32>, +tout: U32, +k: U32, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: Ljn.GL<z, K, out, e, lim, e32, S, C>, +ev1g: {Rn.SOut{Rn.Nx{xs1, p1, Rr.RGo{}}} == nd(1n+n, z, tout, k) : Rn.Sp}, +f1: Nat, +Wt: List<&2, U32>, +P: Nat, +P2: Nat, +P3: Nat, +pb: Lb.PB<P, P2, P3, S, C>,
    +hmu: {Nat.is_lt(Lb.mu(P, P2, P3, S), 1n+f1) == True{} : Bool}, +hP: {Nat.is_lt(P, S) == True{} : Bool}, +q1: Lrq.SPQ(nd(1n+n, z, tout, k), z), +X: Nat,
    +nxp: Lb2.NXP(Rn.Nx{xs1, p1, Rr.RGo{}}, P2, P3, Nat.add(P3, X), S), +h0X: {Nat.is_lt(0n, X) == True{} : Bool}, +hXc: {Nat.is_lt(X, 1n+Nat.add(S, C)) == True{} : Bool},
    +tb: Sigma<&2, &2, Nat, M => Sigma<&2, &2, {Nat.is_lt(0n, M) == True{} : Bool}, _ => Lpe1.NXB(Rn.Nx{xs1, p1, Rr.RGo{}}, Wt, z, K, out, e, lim, e32, M)>>, kB: @Q1: Nat -> @Q2: Nat -> @Q3: Nat -> @G2: Nat -> @G3: Nat -> @iv: INV(nd(1n+n, z, tout, k), Wt, Q1, Q2, Q3, f1, G2, G3, z, K, out, e, lim, e32, S, C) -> Dv.Ends<z, nd(1n+n, z, tout, k)>) -> Dv.Ends<z, nd(1n+n, z, tout, k)>:
  match tb:
    case (+M, +t1):
      match t1:
        case (+hM, +nxb):
          +pb2 = Lb.PBS(P, P2, P3, Nat.add(P3, X), S, C, pb, X, {==}, hXc)
          +hmu2 = Nt.LTLE(Lb.mu(P2, P3, Nat.add(P3, X), S), Lb.mu(P, P2, P3, S), f1, Lb.MUS(P, P2, P3, Nat.add(P3, X), S, hP, LTX(P, P2, P3, X, S, C, pb, h0X)), hmu)
          +iv1 : INV(Rn.SOut{Rn.Nx{xs1, p1, Rr.RGo{}}}, Wt, P2, P3, Nat.add(P3, X), f1, 1n, M, z, K, out, e, lim, e32, S, C) = (pb2, (hmu2, (0n, (hM, ((nxp, {==}), ((%Equal.sym(Rn.Sp, Rn.SOut{Rn.Nx{xs1, p1, Rr.RGo{}}}, nd(1n+n, z, tout, k), ev1g) : Lrq.SPQ(_, z); q1), nxb))))))
          kB(P2, P3, Nat.add(P3, X), 1n, M, (%ev1g : INV(_, Wt, P2, P3, Nat.add(P3, X), f1, 1n, M, z, K, out, e, lim, e32, S, C); iv1))

def RCLB(-xs1: List<&1, C.Oc>, p1: Rn.Pz, +n: Nat, +z: List<&2, U32>, +tout: U32, +k: U32, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: Ljn.GL<z, K, out, e, lim, e32, S, C>, +ev1g: {Rn.SOut{Rn.Nx{xs1, p1, Rr.RGo{}}} == nd(1n+n, z, tout, k) : Rn.Sp}, +f1: Nat, +Wt: List<&2, U32>, +P: Nat, +P2: Nat, +P3: Nat, +pb: Lb.PB<P, P2, P3, S, C>,
    +hmu: {Nat.is_lt(Lb.mu(P, P2, P3, S), 1n+f1) == True{} : Bool}, +hP: {Nat.is_lt(P, S) == True{} : Bool}, +L: Nat,
    +ri: Sigma<&2, &2, Lrq.SPQ(nd(1n+n, z, tout, k), z), _ => Lrz.SPI(nd(1n+n, z, tout, k), Wt, z, K, out, e, lim, e32)>, +fr1: Lb2.FR(Rn.SOut{Rn.Nx{xs1, p1, Rr.RGo{}}}, P, P2, P3, S, L, C), kB: @Q1: Nat -> @Q2: Nat -> @Q3: Nat -> @G2: Nat -> @G3: Nat -> @iv: INV(nd(1n+n, z, tout, k), Wt, Q1, Q2, Q3, f1, G2, G3, z, K, out, e, lim, e32, S, C) -> Dv.Ends<z, nd(1n+n, z, tout, k)>) -> Dv.Ends<z, nd(1n+n, z, tout, k)>:
  match ri:
    case (+q1, +i1):
      match fr1:
        case (+X, +r1):
          match r1:
            case (+eL0, +r2):
              match r2:
                case (+nxp, +r3):
                  match r3:
                    case (+h0X, +hXc):
                      RCLB2(xs1, p1, n, z, tout, k, K, out, e, lim, e32, S, C, gl, ev1g, f1, Wt, P, P2, P3, pb, hmu, hP, q1, X, nxp, h0X, hXc,
                        TOBN(xs1, p1, Wt, z, K, out, e, lim, e32, (%Equal.sym(Rn.Sp, Rn.SOut{Rn.Nx{xs1, p1, Rr.RGo{}}}, nd(1n+n, z, tout, k), ev1g) : Lrz.SPI(_, Wt, z, K, out, e, lim, e32); i1)), kB)

def RCLO(+n: Nat, +z: List<&2, U32>, +tout: U32, +k: U32, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: Ljn.GL<z, K, out, e, lim, e32, S, C>, g: Bool, +hgb: {Dv.going(Lpe1.stat(nd(1n+n, z, tout, k))) == g : Bool}, xs1: List<&1, C.Oc>, p1: Rn.Pz, st1: Rr.Rs, +ev1: {Rn.SOut{Rn.Nx{xs1, p1, st1}} == nd(1n+n, z, tout, k) : Rn.Sp},
    +f1: Nat, +Wt: List<&2, U32>, +P: Nat, +P2: Nat, +P3: Nat, +pb: Lb.PB<P, P2, P3, S, C>, +hmu: {Nat.is_lt(Lb.mu(P, P2, P3, S), 1n+f1) == True{} : Bool}, +hP: {Nat.is_lt(P, S) == True{} : Bool}, +L: Nat,
    +ri: Sigma<&2, &2, Lrq.SPQ(nd(1n+n, z, tout, k), z), _ => Lrz.SPI(nd(1n+n, z, tout, k), Wt, z, K, out, e, lim, e32)>, +fr: Lb2.FR(nd(1n+n, z, tout, k), P, P2, P3, S, L, C), kB: @Q1: Nat -> @Q2: Nat -> @Q3: Nat -> @G2: Nat -> @G3: Nat -> @iv: INV(nd(1n+n, z, tout, k), Wt, Q1, Q2, Q3, f1, G2, G3, z, K, out, e, lim, e32, S, C) -> Dv.Ends<z, nd(1n+n, z, tout, k)>) -> Dv.Ends<z, nd(1n+n, z, tout, k)>:
  match g:
    case False{}:
      LASTN(xs1, p1, st1, 1n+n, z, tout, k, K, out, e, lim, e32, S, C, gl, ev1, STG(xs1, p1, st1, nd(1n+n, z, tout, k), ev1, hgb))
    case True{}:
      +ev1g = STQ(xs1, p1, st1, nd(1n+n, z, tout, k), ev1, Lpe1.GRGO(Lpe1.stat(nd(1n+n, z, tout, k)), hgb))
      RCLB(xs1, p1, n, z, tout, k, K, out, e, lim, e32, S, C, gl, ev1g, f1, Wt, P, P2, P3, pb, hmu, hP, L, ri, (%Equal.sym(Rn.Sp, Rn.SOut{Rn.Nx{xs1, p1, Rr.RGo{}}}, nd(1n+n, z, tout, k), ev1g) : Lb2.FR(_, P, P2, P3, S, L, C); fr), kB)

def RCL(v1: Rn.Sp, +n: Nat, +z: List<&2, U32>, +tout: U32, +k: U32, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: Ljn.GL<z, K, out, e, lim, e32, S, C>, +ev1: {v1 == nd(1n+n, z, tout, k) : Rn.Sp}, +f1: Nat, +F2: Nat, +f3: Nat, +Wt: List<&2, U32>, +P: Nat, +P2: Nat, +P3: Nat, +pb: Lb.PB<P, P2, P3, S, C>,
    +hmu: {Nat.is_lt(Lb.mu(P, P2, P3, S), 1n+f1) == True{} : Bool}, +L: Nat, +hL: {Nat.is_lt(L, 1n+f3) == True{} : Bool}, +hP: {Nat.is_lt(P, S) == True{} : Bool},
    +ri: Sigma<&2, &2, Lrq.SPQ(nd(1n+n, z, tout, k), z), _ => Lrz.SPI(nd(1n+n, z, tout, k), Wt, z, K, out, e, lim, e32)>, +fr: Lb2.FR(nd(1n+n, z, tout, k), P, P2, P3, S, L, C), kR: @iv: INV(nd(1n+n, z, tout, k), Wt, P, P2, P3, 1n+f1, F2, f3, z, K, out, e, lim, e32, S, C) -> Dv.Ends<z, nd(1n+n, z, tout, k)>, kB: @Q1: Nat -> @Q2: Nat -> @Q3: Nat -> @G2: Nat -> @G3: Nat -> @iv: INV(nd(1n+n, z, tout, k), Wt, Q1, Q2, Q3, f1, G2, G3, z, K, out, e, lim, e32, S, C) -> Dv.Ends<z, nd(1n+n, z, tout, k)>) -> Dv.Ends<z, nd(1n+n, z, tout, k)>:
  match v1:
    case Rn.SIn{w1}:
      match ri:
        case (+q1, +i1):
          RCLI(w1, n, z, tout, k, K, out, e, lim, e32, S, C, gl, ev1, f1, F2, f3, Wt, P, P2, P3, pb, hmu, L, hL, q1, i1, (%Equal.sym(Rn.Sp, Rn.SIn{w1}, nd(1n+n, z, tout, k), ev1) : Lb2.FR(_, P, P2, P3, S, L, C); fr), kR)
    case Rn.SOut{nx1}:
      match nx1:
        case Rn.Nx{xs1, p1, st1}:
          RCLO(n, z, tout, k, K, out, e, lim, e32, S, C, gl, Dv.going(Lpe1.stat(nd(1n+n, z, tout, k))), {==}, xs1, p1, st1, ev1, f1, Wt, P, P2, P3, pb, hmu, hP, L, ri, fr, kB)

# a read: ljn's RDJ, ldrv's FEDA, then the next node
def RNODE(+n: Nat, +z: List<&2, U32>, +tout: U32, +k: U32, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: Ljn.GL<z, K, out, e, lim, e32, S, C>, +f1: Nat, +F2: Nat, +f3: Nat, +Wt: List<&2, U32>, +P: Nat, +P2: Nat, +P3: Nat, +hin: {Lpe1.isin(nd(n, z, tout, k)) == True{} : Bool}, +pb: Lb.PB<P, P2, P3, S, C>,
    +hmu: {Nat.is_lt(Lb.mu(P, P2, P3, S), 1n+f1) == True{} : Bool}, +L: Nat, +hL: {Nat.is_lt(L, 1n+f3) == True{} : Bool}, +mi: MIL(nd(n, z, tout, k), P, P2, P3, S, C, F2, L),
    +q: Lrq.SPQ(nd(n, z, tout, k), z), +b: Lpe1.SPB(nd(n, z, tout, k), Wt, z, K, out, e, lim, e32, 1n+f3), kR: @iv: INV(nd(1n+n, z, tout, k), Wt, P, P2, P3, 1n+f1, F2, f3, z, K, out, e, lim, e32, S, C) -> Dv.Ends<z, nd(1n+n, z, tout, k)>, kB: @Q1: Nat -> @Q2: Nat -> @Q3: Nat -> @G2: Nat -> @G3: Nat -> @iv: INV(nd(1n+n, z, tout, k), Wt, Q1, Q2, Q3, f1, G2, G3, z, K, out, e, lim, e32, S, C) -> Dv.Ends<z, nd(1n+n, z, tout, k)>) -> Dv.Ends<z, nd(1n+n, z, tout, k)>:
  RCL(nd(1n+n, z, tout, k), n, z, tout, k, K, out, e, lim, e32, S, C, gl, {==}, f1, F2, f3, Wt, P, P2, P3, pb, hmu, L, hL, HPW(nd(n, z, tout, k), n, z, tout, k, K, out, e, lim, e32, S, C, gl, {==}, hin, F2, P, P2, P3, L, mi),
    RDA(nd(n, z, tout, k), n, z, tout, k, K, out, e, lim, e32, S, C, gl, {==}, hin, F2, Wt, P, P2, P3, pb, L, mi, q, 1n+f3, b), FDA(nd(n, z, tout, k), n, z, tout, k, K, out, e, lim, e32, S, C, gl, {==}, hin, F2, P, P2, P3, pb, L, mi), kR, kB)

# a step inside a batch: its next is bytes (going: F3 falls, lpe1's STCM)
def INB4(-xs1: List<&1, C.Oc>, p1: Rn.Pz, +n: Nat, +z: List<&2, U32>, +tout: U32, +k: U32, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: Ljn.GL<z, K, out, e, lim, e32, S, C>, +ev1g: {Rn.SOut{Rn.Nx{xs1, p1, Rr.RGo{}}} == nd(1n+n, z, tout, k) : Rn.Sp}, +f1: Nat, +F2: Nat, +f3: Nat, +P: Nat, +P2: Nat, +P3: Nat, +pb: Lb.PB<P, P2, P3, S, C>,
    +hmu: {Nat.is_lt(Lb.mu(P, P2, P3, S), 1n+f1) == True{} : Bool}, +W2: List<&2, U32>, +sp: Sigma<&2, &2, Lb2.SPP(nd(1n+n, z, tout, k), P, P2, P3, S, C), _ => {Nat.is_lt(0n, F2) == True{} : Bool}>,
    +sq: Sigma<&2, &2, Lrq.SPQ(nd(1n+n, z, tout, k), z), _ => Lrz.SPI(nd(1n+n, z, tout, k), W2, z, K, out, e, lim, e32)>, +sb: Sigma<&2, &2, {Lpe1.isin(nd(1n+n, z, tout, k)) == False{} : Bool}, _ => Lpe1.SPB(nd(1n+n, z, tout, k), W2, z, K, out, e, lim, e32, f3)>, kS: @W2: List<&2, U32> -> @iv: INV(nd(1n+n, z, tout, k), W2, P, P2, P3, 1n+f1, F2, f3, z, K, out, e, lim, e32, S, C) -> Dv.Ends<z, nd(1n+n, z, tout, k)>) -> Dv.Ends<z, nd(1n+n, z, tout, k)>:
  match sp:
    case (+spp, +h0):
      match sq:
        case (+spq, +spi):
          match sb:
            case (+hni, +spb):
              +hs1 = Equal.sym(Rn.Sp, Rn.SOut{Rn.Nx{xs1, p1, Rr.RGo{}}}, nd(1n+n, z, tout, k), ev1g)
              +spb1 : Lpe1.NXB(Rn.Nx{xs1, p1, Rr.RGo{}}, W2, z, K, out, e, lim, e32, f3) = (%hs1 : Lpe1.SPB(_, W2, z, K, out, e, lim, e32, f3); spb)
              +iv1 : INV(Rn.SOut{Rn.Nx{xs1, p1, Rr.RGo{}}}, W2, P, P2, P3, 1n+f1, F2, f3, z, K, out, e, lim, e32, S, C) = (pb, (hmu, (0n, (NXB0(xs1, p1, W2, z, K, out, e, lim, e32, f3, spb1), (((%hs1 : Lb2.SPP(_, P, P2, P3, S, C); spp), h0), ((%hs1 : Lrq.SPQ(_, z); spq), spb1))))))
              kS(W2, (%ev1g : INV(_, W2, P, P2, P3, 1n+f1, F2, f3, z, K, out, e, lim, e32, S, C); iv1))

def INB3(+n: Nat, +z: List<&2, U32>, +tout: U32, +k: U32, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: Ljn.GL<z, K, out, e, lim, e32, S, C>, g: Bool, +hgb: {Dv.going(Lpe1.stat(nd(1n+n, z, tout, k))) == g : Bool}, xs1: List<&1, C.Oc>, p1: Rn.Pz, st1: Rr.Rs, +ev1: {Rn.SOut{Rn.Nx{xs1, p1, st1}} == nd(1n+n, z, tout, k) : Rn.Sp},
    +f1: Nat, +F2: Nat, +f3: Nat, +P: Nat, +P2: Nat, +P3: Nat, +pb: Lb.PB<P, P2, P3, S, C>, +hmu: {Nat.is_lt(Lb.mu(P, P2, P3, S), 1n+f1) == True{} : Bool}, +W2: List<&2, U32>,
    +sp: Sigma<&2, &2, Lb2.SPP(nd(1n+n, z, tout, k), P, P2, P3, S, C), _ => {Nat.is_lt(0n, F2) == True{} : Bool}>,
    +sq: Sigma<&2, &2, Lrq.SPQ(nd(1n+n, z, tout, k), z), _ => Lrz.SPI(nd(1n+n, z, tout, k), W2, z, K, out, e, lim, e32)>, +sb: Sigma<&2, &2, {Lpe1.isin(nd(1n+n, z, tout, k)) == False{} : Bool}, _ => Lpe1.SPB(nd(1n+n, z, tout, k), W2, z, K, out, e, lim, e32, f3)>, kS: @W2: List<&2, U32> -> @iv: INV(nd(1n+n, z, tout, k), W2, P, P2, P3, 1n+f1, F2, f3, z, K, out, e, lim, e32, S, C) -> Dv.Ends<z, nd(1n+n, z, tout, k)>) -> Dv.Ends<z, nd(1n+n, z, tout, k)>:
  match g:
    case False{}:
      LASTN(xs1, p1, st1, 1n+n, z, tout, k, K, out, e, lim, e32, S, C, gl, ev1, STG(xs1, p1, st1, nd(1n+n, z, tout, k), ev1, hgb))
    case True{}:
      INB4(xs1, p1, n, z, tout, k, K, out, e, lim, e32, S, C, gl, STQ(xs1, p1, st1, nd(1n+n, z, tout, k), ev1, Lpe1.GRGO(Lpe1.stat(nd(1n+n, z, tout, k)), hgb)), f1, F2, f3, P, P2, P3, pb, hmu, W2, sp, sq, sb, kS)

def INB2(v1: Rn.Sp, +n: Nat, +z: List<&2, U32>, +tout: U32, +k: U32, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: Ljn.GL<z, K, out, e, lim, e32, S, C>, +ev1: {v1 == nd(1n+n, z, tout, k) : Rn.Sp}, +f1: Nat, +F2: Nat, +f3: Nat, +P: Nat, +P2: Nat, +P3: Nat, +pb: Lb.PB<P, P2, P3, S, C>,
    +hmu: {Nat.is_lt(Lb.mu(P, P2, P3, S), 1n+f1) == True{} : Bool}, +W2: List<&2, U32>, +sp: Sigma<&2, &2, Lb2.SPP(nd(1n+n, z, tout, k), P, P2, P3, S, C), _ => {Nat.is_lt(0n, F2) == True{} : Bool}>,
    +sq: Sigma<&2, &2, Lrq.SPQ(nd(1n+n, z, tout, k), z), _ => Lrz.SPI(nd(1n+n, z, tout, k), W2, z, K, out, e, lim, e32)>, +sb: Sigma<&2, &2, {Lpe1.isin(nd(1n+n, z, tout, k)) == False{} : Bool}, _ => Lpe1.SPB(nd(1n+n, z, tout, k), W2, z, K, out, e, lim, e32, f3)>, kS: @W2: List<&2, U32> -> @iv: INV(nd(1n+n, z, tout, k), W2, P, P2, P3, 1n+f1, F2, f3, z, K, out, e, lim, e32, S, C) -> Dv.Ends<z, nd(1n+n, z, tout, k)>) -> Dv.Ends<z, nd(1n+n, z, tout, k)>:
  match v1:
    case Rn.SIn{w1}:
      match sb:
        case (+hni, +spb):
          NIN(Dv.Ends<z, nd(1n+n, z, tout, k)>, w1, nd(1n+n, z, tout, k), ev1, hni)
    case Rn.SOut{nx1}:
      match nx1:
        case Rn.Nx{xs1, p1, st1}:
          INB3(n, z, tout, k, K, out, e, lim, e32, S, C, gl, Dv.going(Lpe1.stat(nd(1n+n, z, tout, k))), {==}, xs1, p1, st1, ev1, f1, F2, f3, P, P2, P3, pb, hmu, W2, sp, sq, sb, kS)

def INB(+n: Nat, +z: List<&2, U32>, +tout: U32, +k: U32, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: Ljn.GL<z, K, out, e, lim, e32, S, C>, +f1: Nat, +F2: Nat, +f3: Nat, +Wt: List<&2, U32>, +P: Nat, +P2: Nat, +P3: Nat, +hg: {Dv.going(Lpe1.stat(nd(n, z, tout, k))) == True{} : Bool}, +hin: {Lpe1.isin(nd(n, z, tout, k)) == False{} : Bool}, +pb: Lb.PB<P, P2, P3, S, C>, +hmu: {Nat.is_lt(Lb.mu(P, P2, P3, S), 1n+f1) == True{} : Bool}, +L: Nat, +mi: MIL(nd(n, z, tout, k), P, P2, P3, S, C, F2, L), +q: Lrq.SPQ(nd(n, z, tout, k), z), +b: Lpe1.SPB(nd(n, z, tout, k), Wt, z, K, out, e, lim, e32, 1n+f3), +hr: {rk(nd(n, z, tout, k)) == True{} : Bool}, kS: @W2: List<&2, U32> -> @iv: INV(nd(1n+n, z, tout, k), W2, P, P2, P3, 1n+f1, F2, f3, z, K, out, e, lim, e32, S, C) -> Dv.Ends<z, nd(1n+n, z, tout, k)>) -> Dv.Ends<z, nd(1n+n, z, tout, k)>:
  INB2(nd(1n+n, z, tout, k), n, z, tout, k, K, out, e, lim, e32, S, C, gl, {==}, f1, F2, f3, P, P2, P3, pb, hmu, W2B(nd(n, z, tout, k), Wt, z, K, out, e, lim, e32, 1n+f3, b),
    SPH(nd(n, z, tout, k), n, z, tout, k, K, out, e, lim, e32, S, C, gl, {==}, hg, hin, P, P2, P3, F2, L, mi),
    SQIN(nd(n, z, tout, k), n, z, tout, k, K, out, e, lim, e32, S, C, gl, {==}, hg, hin, P, P2, P3, pb, F2, L, mi, q, Wt, 1n+f3, b),
    SBN(nd(n, z, tout, k), n, z, tout, k, K, out, e, lim, e32, S, C, gl, {==}, hg, hin, Wt, f3, b, hr), kS)

# a batch's end with the next batch to read: a read (F2 falls)
def TRN3(-w1: Rn.Pw, +n: Nat, +z: List<&2, U32>, +tout: U32, +k: U32, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: Ljn.GL<z, K, out, e, lim, e32, S, C>, +ev1: {Rn.SIn{w1} == nd(1n+n, z, tout, k) : Rn.Sp}, +f1: Nat, +F2: Nat, +P: Nat, +P2: Nat, +P3: Nat, +pb: Lb.PB<P, P2, P3, S, C>,
    +hmu: {Nat.is_lt(Lb.mu(P, P2, P3, S), 1n+f1) == True{} : Bool}, +W2: List<&2, U32>, +h0: {Nat.is_lt(0n, F2) == True{} : Bool},
    +spp1: Sigma<&2, &2, Nat, L => Lb2.PWP(w1, P, P2, P3, S, L, C)>, +spq: Lrq.SPQ(nd(1n+n, z, tout, k), z), +spi: Lrz.SPI(nd(1n+n, z, tout, k), W2, z, K, out, e, lim, e32), kT: @W2: List<&2, U32> -> @G3: Nat -> @h0: {Nat.is_lt(0n, F2) == True{} : Bool} -> @iv: INV(nd(1n+n, z, tout, k), W2, P, P2, P3, 1n+f1, Nt.prd(F2), G3, z, K, out, e, lim, e32, S, C) -> Dv.Ends<z, nd(1n+n, z, tout, k)>) -> Dv.Ends<z, nd(1n+n, z, tout, k)>:
  match spp1:
    case (+L1, +pwp):
      +hs1 = Equal.sym(Rn.Sp, Rn.SIn{w1}, nd(1n+n, z, tout, k), ev1)
      +iv1 : INV(Rn.SIn{w1}, W2, P, P2, P3, 1n+f1, Nt.prd(F2), 1n+L1, z, K, out, e, lim, e32, S, C) = (pb, (hmu, (L1, (Nt.lt.self(L1), (pwp, ((%hs1 : Lrq.SPQ(_, z); spq), (%hs1 : Lrz.SPI(_, W2, z, K, out, e, lim, e32); spi)))))))
      kT(W2, 1n+L1, h0, (%ev1 : INV(_, W2, P, P2, P3, 1n+f1, Nt.prd(F2), 1n+L1, z, K, out, e, lim, e32, S, C); iv1))

def TRN2(v1: Rn.Sp, +n: Nat, +z: List<&2, U32>, +tout: U32, +k: U32, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: Ljn.GL<z, K, out, e, lim, e32, S, C>, +ev1: {v1 == nd(1n+n, z, tout, k) : Rn.Sp}, +f1: Nat, +F2: Nat, +P: Nat, +P2: Nat, +P3: Nat, +pb: Lb.PB<P, P2, P3, S, C>,
    +hmu: {Nat.is_lt(Lb.mu(P, P2, P3, S), 1n+f1) == True{} : Bool}, +W2: List<&2, U32>, +sp: Sigma<&2, &2, Lb2.SPP(nd(1n+n, z, tout, k), P, P2, P3, S, C), _ => {Nat.is_lt(0n, F2) == True{} : Bool}>,
    +sq: Sigma<&2, &2, Lrq.SPQ(nd(1n+n, z, tout, k), z), _ => Lrz.SPI(nd(1n+n, z, tout, k), W2, z, K, out, e, lim, e32)>, +tg: {Lpe1.isin(nd(1n+n, z, tout, k)) == True{} : Bool}, kT: @W2: List<&2, U32> -> @G3: Nat -> @h0: {Nat.is_lt(0n, F2) == True{} : Bool} -> @iv: INV(nd(1n+n, z, tout, k), W2, P, P2, P3, 1n+f1, Nt.prd(F2), G3, z, K, out, e, lim, e32, S, C) -> Dv.Ends<z, nd(1n+n, z, tout, k)>) -> Dv.Ends<z, nd(1n+n, z, tout, k)>:
  match v1:
    case Rn.SIn{w1}:
      match sp:
        case (+spp, +h0):
          match sq:
            case (+spq, +spi):
              TRN3(w1, n, z, tout, k, K, out, e, lim, e32, S, C, gl, ev1, f1, F2, P, P2, P3, pb, hmu, W2, h0, (%Equal.sym(Rn.Sp, Rn.SIn{w1}, nd(1n+n, z, tout, k), ev1) : Lb2.SPP(_, P, P2, P3, S, C); spp), spq, spi, kT)
    case Rn.SOut{nx1}:
      INO(Dv.Ends<z, nd(1n+n, z, tout, k)>, nx1, nd(1n+n, z, tout, k), ev1, tg)

def TRN(+n: Nat, +z: List<&2, U32>, +tout: U32, +k: U32, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: Ljn.GL<z, K, out, e, lim, e32, S, C>, +f1: Nat, +F2: Nat, +f3: Nat, +Wt: List<&2, U32>, +P: Nat, +P2: Nat, +P3: Nat, +hg: {Dv.going(Lpe1.stat(nd(n, z, tout, k))) == True{} : Bool}, +hin: {Lpe1.isin(nd(n, z, tout, k)) == False{} : Bool}, +pb: Lb.PB<P, P2, P3, S, C>, +hmu: {Nat.is_lt(Lb.mu(P, P2, P3, S), 1n+f1) == True{} : Bool}, +L: Nat, +mi: MIL(nd(n, z, tout, k), P, P2, P3, S, C, F2, L), +q: Lrq.SPQ(nd(n, z, tout, k), z), +b: Lpe1.SPB(nd(n, z, tout, k), Wt, z, K, out, e, lim, e32, 1n+f3), +hr: {rk(nd(n, z, tout, k)) == False{} : Bool}, +he: {ek(nd(n, z, tout, k)) == False{} : Bool}, kT: @W2: List<&2, U32> -> @G3: Nat -> @h0: {Nat.is_lt(0n, F2) == True{} : Bool} -> @iv: INV(nd(1n+n, z, tout, k), W2, P, P2, P3, 1n+f1, Nt.prd(F2), G3, z, K, out, e, lim, e32, S, C) -> Dv.Ends<z, nd(1n+n, z, tout, k)>) -> Dv.Ends<z, nd(1n+n, z, tout, k)>:
  TRN2(nd(1n+n, z, tout, k), n, z, tout, k, K, out, e, lim, e32, S, C, gl, {==}, f1, F2, P, P2, P3, pb, hmu, W2B(nd(n, z, tout, k), Wt, z, K, out, e, lim, e32, 1n+f3, b),
    SPH(nd(n, z, tout, k), n, z, tout, k, K, out, e, lim, e32, S, C, gl, {==}, hg, hin, P, P2, P3, F2, L, mi),
    SQIN(nd(n, z, tout, k), n, z, tout, k, K, out, e, lim, e32, S, C, gl, {==}, hg, hin, P, P2, P3, pb, F2, L, mi, q, Wt, 1n+f3, b),
    TAGTN(nd(n, z, tout, k), n, z, tout, k, {==}, hg, hin, hr, he), kT)

# a batch's end at or past the input's end: the drive's end
def ENDB2(v1: Rn.Sp, +n: Nat, +z: List<&2, U32>, +tout: U32, +k: U32, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: Ljn.GL<z, K, out, e, lim, e32, S, C>, +ev1: {v1 == nd(1n+n, z, tout, k) : Rn.Sp}, +hgf: {Dv.going(Lpe1.stat(nd(1n+n, z, tout, k))) == False{} : Bool}) -> Dv.Ends<z, nd(1n+n, z, tout, k)>:
  match v1:
    case Rn.SIn{w1}:
      Arr.C1.Bool.clash.tf(Dv.Ends<z, nd(1n+n, z, tout, k)>, (%Equal.sym(Rn.Sp, Rn.SIn{w1}, nd(1n+n, z, tout, k), ev1) : {Dv.going(Lpe1.stat(_)) == False{} : Bool}; hgf))
    case Rn.SOut{nx1}:
      match nx1:
        case Rn.Nx{xs1, p1, st1}:
          LASTN(xs1, p1, st1, 1n+n, z, tout, k, K, out, e, lim, e32, S, C, gl, ev1, STG(xs1, p1, st1, nd(1n+n, z, tout, k), ev1, hgf))

def ENDB(+n: Nat, +z: List<&2, U32>, +tout: U32, +k: U32, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: Ljn.GL<z, K, out, e, lim, e32, S, C>, +f1: Nat, +F2: Nat, +f3: Nat, +Wt: List<&2, U32>, +P: Nat, +P2: Nat, +P3: Nat, +hg: {Dv.going(Lpe1.stat(nd(n, z, tout, k))) == True{} : Bool}, +hin: {Lpe1.isin(nd(n, z, tout, k)) == False{} : Bool}, +pb: Lb.PB<P, P2, P3, S, C>, +hmu: {Nat.is_lt(Lb.mu(P, P2, P3, S), 1n+f1) == True{} : Bool}, +L: Nat, +mi: MIL(nd(n, z, tout, k), P, P2, P3, S, C, F2, L), +q: Lrq.SPQ(nd(n, z, tout, k), z), +b: Lpe1.SPB(nd(n, z, tout, k), Wt, z, K, out, e, lim, e32, 1n+f3), +hr: {rk(nd(n, z, tout, k)) == False{} : Bool}, +he: {ek(nd(n, z, tout, k)) == True{} : Bool}) -> Dv.Ends<z, nd(1n+n, z, tout, k)>:
  ENDB2(nd(1n+n, z, tout, k), n, z, tout, k, K, out, e, lim, e32, S, C, gl, {==}, ENDN(nd(n, z, tout, k), n, z, tout, k, K, out, e, lim, e32, S, C, gl, {==}, hg, hin, hr, he, Wt, 1n+f3, b))

def SEK(+n: Nat, +z: List<&2, U32>, +tout: U32, +k: U32, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: Ljn.GL<z, K, out, e, lim, e32, S, C>, x: Bool, +he: {ek(nd(n, z, tout, k)) == x : Bool}, +f1: Nat, +F2: Nat, +f3: Nat, +Wt: List<&2, U32>, +P: Nat, +P2: Nat, +P3: Nat, +hg: {Dv.going(Lpe1.stat(nd(n, z, tout, k))) == True{} : Bool}, +hin: {Lpe1.isin(nd(n, z, tout, k)) == False{} : Bool}, +pb: Lb.PB<P, P2, P3, S, C>, +hmu: {Nat.is_lt(Lb.mu(P, P2, P3, S), 1n+f1) == True{} : Bool}, +L: Nat, +mi: MIL(nd(n, z, tout, k), P, P2, P3, S, C, F2, L), +q: Lrq.SPQ(nd(n, z, tout, k), z), +b: Lpe1.SPB(nd(n, z, tout, k), Wt, z, K, out, e, lim, e32, 1n+f3), +hr: {rk(nd(n, z, tout, k)) == False{} : Bool}, kT: @W2: List<&2, U32> -> @G3: Nat -> @h0: {Nat.is_lt(0n, F2) == True{} : Bool} -> @iv: INV(nd(1n+n, z, tout, k), W2, P, P2, P3, 1n+f1, Nt.prd(F2), G3, z, K, out, e, lim, e32, S, C) -> Dv.Ends<z, nd(1n+n, z, tout, k)>) -> Dv.Ends<z, nd(1n+n, z, tout, k)>:
  match x:
    case True{}:
      ENDB(n, z, tout, k, K, out, e, lim, e32, S, C, gl, f1, F2, f3, Wt, P, P2, P3, hg, hin, pb, hmu, L, mi, q, b, hr, he)
    case False{}:
      TRN(n, z, tout, k, K, out, e, lim, e32, S, C, gl, f1, F2, f3, Wt, P, P2, P3, hg, hin, pb, hmu, L, mi, q, b, hr, he, kT)

def SRK(+n: Nat, +z: List<&2, U32>, +tout: U32, +k: U32, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: Ljn.GL<z, K, out, e, lim, e32, S, C>, r: Bool, +hr: {rk(nd(n, z, tout, k)) == r : Bool}, +f1: Nat, +F2: Nat, +f3: Nat, +Wt: List<&2, U32>, +P: Nat, +P2: Nat, +P3: Nat, +hg: {Dv.going(Lpe1.stat(nd(n, z, tout, k))) == True{} : Bool}, +hin: {Lpe1.isin(nd(n, z, tout, k)) == False{} : Bool}, +pb: Lb.PB<P, P2, P3, S, C>, +hmu: {Nat.is_lt(Lb.mu(P, P2, P3, S), 1n+f1) == True{} : Bool}, +L: Nat, +mi: MIL(nd(n, z, tout, k), P, P2, P3, S, C, F2, L), +q: Lrq.SPQ(nd(n, z, tout, k), z), +b: Lpe1.SPB(nd(n, z, tout, k), Wt, z, K, out, e, lim, e32, 1n+f3), kS: @W2: List<&2, U32> -> @iv: INV(nd(1n+n, z, tout, k), W2, P, P2, P3, 1n+f1, F2, f3, z, K, out, e, lim, e32, S, C) -> Dv.Ends<z, nd(1n+n, z, tout, k)>, kT: @W2: List<&2, U32> -> @G3: Nat -> @h0: {Nat.is_lt(0n, F2) == True{} : Bool} -> @iv: INV(nd(1n+n, z, tout, k), W2, P, P2, P3, 1n+f1, Nt.prd(F2), G3, z, K, out, e, lim, e32, S, C) -> Dv.Ends<z, nd(1n+n, z, tout, k)>) -> Dv.Ends<z, nd(1n+n, z, tout, k)>:
  match r:
    case True{}:
      INB(n, z, tout, k, K, out, e, lim, e32, S, C, gl, f1, F2, f3, Wt, P, P2, P3, hg, hin, pb, hmu, L, mi, q, b, hr, kS)
    case False{}:
      SEK(n, z, tout, k, K, out, e, lim, e32, S, C, gl, ek(nd(n, z, tout, k)), {==}, f1, F2, f3, Wt, P, P2, P3, hg, hin, pb, hmu, L, mi, q, b, hr, kT)

def NODEO(+n: Nat, +z: List<&2, U32>, +tout: U32, +k: U32, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: Ljn.GL<z, K, out, e, lim, e32, S, C>, g: Bool, +hgb: {Dv.going(Lpe1.stat(nd(n, z, tout, k))) == g : Bool}, xs: List<&1, C.Oc>, p: Rn.Pz, st: Rr.Rs, +ev: {Rn.SOut{Rn.Nx{xs, p, st}} == nd(n, z, tout, k) : Rn.Sp},
    +f1: Nat, +F2: Nat, +f3: Nat, +Wt: List<&2, U32>, +P: Nat, +P2: Nat, +P3: Nat, +iv: INV(nd(n, z, tout, k), Wt, P, P2, P3, 1n+f1, F2, 1n+f3, z, K, out, e, lim, e32, S, C), kS: @W2: List<&2, U32> -> @iv: INV(nd(1n+n, z, tout, k), W2, P, P2, P3, 1n+f1, F2, f3, z, K, out, e, lim, e32, S, C) -> Dv.Ends<z, nd(1n+n, z, tout, k)>, kT: @W2: List<&2, U32> -> @G3: Nat -> @h0: {Nat.is_lt(0n, F2) == True{} : Bool} -> @iv: INV(nd(1n+n, z, tout, k), W2, P, P2, P3, 1n+f1, Nt.prd(F2), G3, z, K, out, e, lim, e32, S, C) -> Dv.Ends<z, nd(1n+n, z, tout, k)>) -> Dv.Ends<z, nd(n, z, tout, k)>:
  match g:
    case False{}:
      LASTN(xs, p, st, n, z, tout, k, K, out, e, lim, e32, S, C, gl, ev, STG(xs, p, st, nd(n, z, tout, k), ev, hgb))
    case True{}:
      match iv:
        case (+pb, +i1):
          match i1:
            case (+hmu, +i2):
              match i2:
                case (+L, +i3):
                  match i3:
                    case (+hL, +i4):
                      match i4:
                        case (+mi, +i5):
                          match i5:
                            case (+q, +b):
                              +ev2 = STQ(xs, p, st, nd(n, z, tout, k), ev, Lpe1.GRGO(Lpe1.stat(nd(n, z, tout, k)), hgb))
                              +hin = Equal.sym(Bool, False{}, Lpe1.isin(nd(n, z, tout, k)), Equal.cong(Rn.Sp, Bool, s => Lpe1.isin(s), Rn.SOut{Rn.Nx{xs, p, st}}, nd(n, z, tout, k), ev))
                              WRAPS(xs, p, n, z, tout, k, ev2, SRK(n, z, tout, k, K, out, e, lim, e32, S, C, gl, rk(nd(n, z, tout, k)), {==}, f1, F2, f3, Wt, P, P2, P3, hgb, hin, pb, hmu, L, mi, q, b, kS, kT))

# Exported: the drive's node n, from INV (the next node by the continuations)
def NODE(v: Rn.Sp, +n: Nat, +z: List<&2, U32>, +tout: U32, +k: U32, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: Ljn.GL<z, K, out, e, lim, e32, S, C>, +ev: {v == nd(n, z, tout, k) : Rn.Sp}, +f1: Nat, +F2: Nat, +f3: Nat, +Wt: List<&2, U32>, +P: Nat, +P2: Nat, +P3: Nat, +iv: INV(nd(n, z, tout, k), Wt, P, P2, P3, 1n+f1, F2, 1n+f3, z, K, out, e, lim, e32, S, C),
    kR: @iv: INV(nd(1n+n, z, tout, k), Wt, P, P2, P3, 1n+f1, F2, f3, z, K, out, e, lim, e32, S, C) -> Dv.Ends<z, nd(1n+n, z, tout, k)>, kB: @Q1: Nat -> @Q2: Nat -> @Q3: Nat -> @G2: Nat -> @G3: Nat -> @iv: INV(nd(1n+n, z, tout, k), Wt, Q1, Q2, Q3, f1, G2, G3, z, K, out, e, lim, e32, S, C) -> Dv.Ends<z, nd(1n+n, z, tout, k)>, kS: @W2: List<&2, U32> -> @iv: INV(nd(1n+n, z, tout, k), W2, P, P2, P3, 1n+f1, F2, f3, z, K, out, e, lim, e32, S, C) -> Dv.Ends<z, nd(1n+n, z, tout, k)>, kT: @W2: List<&2, U32> -> @G3: Nat -> @h0: {Nat.is_lt(0n, F2) == True{} : Bool} -> @iv: INV(nd(1n+n, z, tout, k), W2, P, P2, P3, 1n+f1, Nt.prd(F2), G3, z, K, out, e, lim, e32, S, C) -> Dv.Ends<z, nd(1n+n, z, tout, k)>) -> Dv.Ends<z, nd(n, z, tout, k)>:
  match v:
    case Rn.SIn{w}:
      match iv:
        case (+pb, +i1):
          match i1:
            case (+hmu, +i2):
              match i2:
                case (+L, +i3):
                  match i3:
                    case (+hL, +i4):
                      match i4:
                        case (+mi, +i5):
                          match i5:
                            case (+q, +b):
                              +hs = Equal.sym(Rn.Sp, Rn.SIn{w}, nd(n, z, tout, k), ev)
                              +hin = Equal.sym(Bool, True{}, Lpe1.isin(nd(n, z, tout, k)), Equal.cong(Rn.Sp, Bool, s => Lpe1.isin(s), Rn.SIn{w}, nd(n, z, tout, k), ev))
                              WRAPR(w, n, z, tout, k, hs, RNODE(n, z, tout, k, K, out, e, lim, e32, S, C, gl, f1, F2, f3, Wt, P, P2, P3, hin, pb, hmu, L, hL, mi, q, b, kR, kB))
    case Rn.SOut{nx}:
      match nx:
        case Rn.Nx{xs, p, st}:
          NODEO(n, z, tout, k, K, out, e, lim, e32, S, C, gl, Dv.going(Lpe1.stat(nd(n, z, tout, k))), {==}, xs, p, st, ev, f1, F2, f3, Wt, P, P2, P3, iv, kS, kT)

# Exported: the walk: F1, F2, F3 fall left to right at every node
def EW(+F1: Nat, +F2: Nat, +F3: Nat, +n: Nat, +z: List<&2, U32>, +tout: U32, +k: U32, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: Ljn.GL<z, K, out, e, lim, e32, S, C>, +Wt: List<&2, U32>, +P: Nat, +P2: Nat, +P3: Nat, +iv: INV(nd(n, z, tout, k), Wt, P, P2, P3, F1, F2, F3, z, K, out, e, lim, e32, S, C)) -> Dv.Ends<z, nd(n, z, tout, k)>:
  match F1:
    case 0n:
      match iv:
        case (+pb, +i1):
          match i1:
            case (+hmu, +i2):
              Nt.lt0.no(Dv.Ends<z, nd(n, z, tout, k)>, Lb.mu(P, P2, P3, S), hmu)
    case 1n+(+f1):
      match F2:
        case 0n:
          match F3:
            case 0n:
              match iv:
                case (+pb, +i1):
                  match i1:
                    case (+hmu, +i2):
                      match i2:
                        case (+L, +i3):
                          match i3:
                            case (+hL, +i4):
                              Nt.lt0.no(Dv.Ends<z, nd(n, z, tout, k)>, L, hL)
            case 1n+(+f3):
              NODE(nd(n, z, tout, k), n, z, tout, k, K, out, e, lim, e32, S, C, gl, {==}, f1, 0n, f3, Wt, P, P2, P3, iv,
                iv2 => EW(1n+f1, 0n, f3, 1n+n, z, tout, k, K, out, e, lim, e32, S, C, gl, Wt, P, P2, P3, iv2),
                Q1 => Q2 => Q3 => G2 => G3 => iv2 => EW(f1, G2, G3, 1n+n, z, tout, k, K, out, e, lim, e32, S, C, gl, Wt, Q1, Q2, Q3, iv2),
                W2 => iv2 => EW(1n+f1, 0n, f3, 1n+n, z, tout, k, K, out, e, lim, e32, S, C, gl, W2, P, P2, P3, iv2),
                W2 => G3 => h0 => iv2 => Nt.lt0.no(Dv.Ends<z, nd(1n+n, z, tout, k)>, 0n, h0))
        case 1n+(+f2):
          match F3:
            case 0n:
              match iv:
                case (+pb, +i1):
                  match i1:
                    case (+hmu, +i2):
                      match i2:
                        case (+L, +i3):
                          match i3:
                            case (+hL, +i4):
                              Nt.lt0.no(Dv.Ends<z, nd(n, z, tout, k)>, L, hL)
            case 1n+(+f3):
              NODE(nd(n, z, tout, k), n, z, tout, k, K, out, e, lim, e32, S, C, gl, {==}, f1, 1n+f2, f3, Wt, P, P2, P3, iv,
                iv2 => EW(1n+f1, 1n+f2, f3, 1n+n, z, tout, k, K, out, e, lim, e32, S, C, gl, Wt, P, P2, P3, iv2),
                Q1 => Q2 => Q3 => G2 => G3 => iv2 => EW(f1, G2, G3, 1n+n, z, tout, k, K, out, e, lim, e32, S, C, gl, Wt, Q1, Q2, Q3, iv2),
                W2 => iv2 => EW(1n+f1, 1n+f2, f3, 1n+n, z, tout, k, K, out, e, lim, e32, S, C, gl, W2, P, P2, P3, iv2),
                W2 => G3 => h0 => iv2 => EW(1n+f1, f2, G3, 1n+n, z, tout, k, K, out, e, lim, e32, S, C, gl, W2, P, P2, P3, iv2))

# The start
# ---------

def CL1C(-xs0: List<&1, C.Oc>, -p0: Rn.Pz, +z: List<&2, U32>, +tout: U32, +k: U32, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: Ljn.GL<z, K, out, e, lim, e32, S, C>, +ev0g: {Rn.SOut{Rn.Nx{xs0, p0, Rr.RGo{}}} == nd(0n, z, tout, k) : Rn.Sp}, +nxp: Lb2.NXP(Rn.Nx{xs0, p0, Rr.RGo{}}, 0n, 0n, 0n, S), +spq: Lrq.SPQ(nd(0n, z, tout, k), z),
    +tb: Sigma<&2, &2, Nat, M => Sigma<&2, &2, {Nat.is_lt(0n, M) == True{} : Bool}, _ => Lpe1.NXB(Rn.Nx{xs0, p0, Rr.RGo{}}, [], z, K, out, e, lim, e32, M)>>) -> Dv.Ends<z, nd(0n, z, tout, k)>:
  match tb:
    case (+M, +t1):
      match t1:
        case (+hM, +nxb):
          +iv0 : INV(Rn.SOut{Rn.Nx{xs0, p0, Rr.RGo{}}}, [], 0n, 0n, 0n, 1n+Lb.mu(0n, 0n, 0n, S), 1n, M, z, K, out, e, lim, e32, S, C) = (Lb.PB0(S, C), (Nt.lt.self(Lb.mu(0n, 0n, 0n, S)), (0n, (hM, ((nxp, {==}), ((%Equal.sym(Rn.Sp, Rn.SOut{Rn.Nx{xs0, p0, Rr.RGo{}}}, nd(0n, z, tout, k), ev0g) : Lrq.SPQ(_, z); spq), nxb))))))
          EW(1n+Lb.mu(0n, 0n, 0n, S), 1n, M, 0n, z, tout, k, K, out, e, lim, e32, S, C, gl, [], 0n, 0n, 0n, (%ev0g : INV(_, [], 0n, 0n, 0n, 1n+Lb.mu(0n, 0n, 0n, S), 1n, M, z, K, out, e, lim, e32, S, C); iv0))

def CL1B(-xs0: List<&1, C.Oc>, p0: Rn.Pz, +z: List<&2, U32>, +tout: U32, +k: U32, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: Ljn.GL<z, K, out, e, lim, e32, S, C>, +ev0g: {Rn.SOut{Rn.Nx{xs0, p0, Rr.RGo{}}} == nd(0n, z, tout, k) : Rn.Sp}, +nxp: Lb2.NXP(Rn.Nx{xs0, p0, Rr.RGo{}}, 0n, 0n, 0n, S),
    +r: Sigma<&2, &2, Ldv.IX<nd(0n, z, tout, k), S, C>, _ => Sigma<&2, &2, Lrq.SPQ(nd(0n, z, tout, k), z), _ => Lrz.SPI(nd(0n, z, tout, k), [], z, K, out, e, lim, e32)>>) -> Dv.Ends<z, nd(0n, z, tout, k)>:
  match r:
    case (+ix, +r1):
      match r1:
        case (+spq, +spi):
          CL1C(xs0, p0, z, tout, k, K, out, e, lim, e32, S, C, gl, ev0g, nxp, spq, TOBN(xs0, p0, [], z, K, out, e, lim, e32, (%Equal.sym(Rn.Sp, Rn.SOut{Rn.Nx{xs0, p0, Rr.RGo{}}}, nd(0n, z, tout, k), ev0g) : Lrz.SPI(_, [], z, K, out, e, lim, e32); spi)))

def CL1O(+z: List<&2, U32>, +tout: U32, +k: U32, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: Ljn.GL<z, K, out, e, lim, e32, S, C>, g: Bool, +hgb: {Dv.going(Lpe1.stat(nd(0n, z, tout, k))) == g : Bool}, xs0: List<&1, C.Oc>, p0: Rn.Pz, st0: Rr.Rs, +ev0: {Rn.SOut{Rn.Nx{xs0, p0, st0}} == nd(0n, z, tout, k) : Rn.Sp},
    +spp: Lb2.SPP(nd(0n, z, tout, k), 0n, 0n, 0n, S, C), +r: Sigma<&2, &2, Ldv.IX<nd(0n, z, tout, k), S, C>, _ => Sigma<&2, &2, Lrq.SPQ(nd(0n, z, tout, k), z), _ => Lrz.SPI(nd(0n, z, tout, k), [], z, K, out, e, lim, e32)>>) -> Dv.Ends<z, nd(0n, z, tout, k)>:
  match g:
    case False{}:
      LASTN(xs0, p0, st0, 0n, z, tout, k, K, out, e, lim, e32, S, C, gl, ev0, STG(xs0, p0, st0, nd(0n, z, tout, k), ev0, hgb))
    case True{}:
      +ev0g = STQ(xs0, p0, st0, nd(0n, z, tout, k), ev0, Lpe1.GRGO(Lpe1.stat(nd(0n, z, tout, k)), hgb))
      CL1B(xs0, p0, z, tout, k, K, out, e, lim, e32, S, C, gl, ev0g, (%Equal.sym(Rn.Sp, Rn.SOut{Rn.Nx{xs0, p0, Rr.RGo{}}}, nd(0n, z, tout, k), ev0g) : Lb2.SPP(_, 0n, 0n, 0n, S, C); spp), r)

def CL1I(-w0: Rn.Pw, +z: List<&2, U32>, +tout: U32, +k: U32, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: Ljn.GL<z, K, out, e, lim, e32, S, C>, +ev0: {Rn.SIn{w0} == nd(0n, z, tout, k) : Rn.Sp}, +spp0: Sigma<&2, &2, Nat, L => Lb2.PWP(w0, 0n, 0n, 0n, S, L, C)>,
    +r: Sigma<&2, &2, Ldv.IX<nd(0n, z, tout, k), S, C>, _ => Sigma<&2, &2, Lrq.SPQ(nd(0n, z, tout, k), z), _ => Lrz.SPI(nd(0n, z, tout, k), [], z, K, out, e, lim, e32)>>) -> Dv.Ends<z, nd(0n, z, tout, k)>:
  match spp0:
    case (+L0, +pwp):
      match r:
        case (+ix, +r1):
          match r1:
            case (+spq, +spi):
              +hs0 = Equal.sym(Rn.Sp, Rn.SIn{w0}, nd(0n, z, tout, k), ev0)
              +iv0 : INV(Rn.SIn{w0}, [], 0n, 0n, 0n, 1n+Lb.mu(0n, 0n, 0n, S), 1n, 1n+L0, z, K, out, e, lim, e32, S, C) = (Lb.PB0(S, C), (Nt.lt.self(Lb.mu(0n, 0n, 0n, S)), (L0, (Nt.lt.self(L0), (pwp, ((%hs0 : Lrq.SPQ(_, z); spq), (%hs0 : Lrz.SPI(_, [], z, K, out, e, lim, e32); spi)))))))
              EW(1n+Lb.mu(0n, 0n, 0n, S), 1n, 1n+L0, 0n, z, tout, k, K, out, e, lim, e32, S, C, gl, [], 0n, 0n, 0n, (%ev0 : INV(_, [], 0n, 0n, 0n, 1n+Lb.mu(0n, 0n, 0n, S), 1n, 1n+L0, z, K, out, e, lim, e32, S, C); iv0))

def CL1(v0: Rn.Sp, +z: List<&2, U32>, +tout: U32, +k: U32, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: Ljn.GL<z, K, out, e, lim, e32, S, C>, +ev0: {v0 == nd(0n, z, tout, k) : Rn.Sp}, +spp: Lb2.SPP(nd(0n, z, tout, k), 0n, 0n, 0n, S, C),
    +r: Sigma<&2, &2, Ldv.IX<nd(0n, z, tout, k), S, C>, _ => Sigma<&2, &2, Lrq.SPQ(nd(0n, z, tout, k), z), _ => Lrz.SPI(nd(0n, z, tout, k), [], z, K, out, e, lim, e32)>>) -> Dv.Ends<z, nd(0n, z, tout, k)>:
  match v0:
    case Rn.SIn{w0}:
      CL1I(w0, z, tout, k, K, out, e, lim, e32, S, C, gl, ev0, (%Equal.sym(Rn.Sp, Rn.SIn{w0}, nd(0n, z, tout, k), ev0) : Lb2.SPP(_, 0n, 0n, 0n, S, C); spp), r)
    case Rn.SOut{nx0}:
      match nx0:
        case Rn.Nx{xs0, p0, st0}:
          CL1O(z, tout, k, K, out, e, lim, e32, S, C, gl, Dv.going(Lpe1.stat(nd(0n, z, tout, k))), {==}, xs0, p0, st0, ev0, spp, r)

def HCOF(+z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: Ljn.GL<z, K, out, e, lim, e32, S, C>) -> {C == U32.to_nat(524288) : Nat}:
  match gl:
    case Ljn.GL{+hk, +e15, +h15, +hQ, +pq, +hp, +hp32, +h32e, +he, +hlim, +hz, +Pc, +vv, +cfx, +hv, +hzv, +hLL, +ch, +e31, +h31, +hC, +hW}:
      hC

# the decoder's start: lbt2's NEXT, ljn's STJ0 from no bytes written
def CL0(+z: List<&2, U32>, +tout: U32, +k: U32, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +C: Nat,
    +gl: Ljn.GL<z, K, out, e, lim, e32, U32.to_nat(BL.len(z)), C>, +hzI: Lrz.PZI(Rn.start(BL.len(z), tout, k), [], z, K, out, e, lim, e32)) -> Dv.Ends<z, nd(0n, z, tout, k)>:
  CL1(nd(0n, z, tout, k), z, tout, k, K, out, e, lim, e32, U32.to_nat(BL.len(z)), C, gl, {==},
    Lb2.NEXT(Rn.start(BL.len(z), tout, k), 0n, 0n, 0n, U32.to_nat(BL.len(z)), C, HCOF(z, K, out, e, lim, e32, U32.to_nat(BL.len(z)), C, gl), Lb2.START(BL.len(z), tout, k)),
    Ljn.STJ0(Rn.start(BL.len(z), tout, k), z, K, out, e, lim, e32, U32.to_nat(BL.len(z)), C, gl, [], 0n, 0n, 0n, Lb.PB0(U32.to_nat(BL.len(z)), C),
      Lb2.START(BL.len(z), tout, k), Lrq.STARTQ(BL.len(z), tout, k, z), hzI))

# Exported: par_ends
def PENDS(+z: List<&2, U32>, +out: List<&2, U32>, +v: G.Gzip<z, out>, +isb: {Sd.is_bytes(z) == True{} : Bool}, +okz: {BL.large(z) == True{} : Bool}, +ok: {BL.large(out) == True{} : Bool},
    +hz: {Nat.is_lt(Nat.mul(8n, Pk.lenn(z)), Arr.AR.P2(32n)) == True{} : Bool}, +tout: U32, +k: U32) -> Dv.Ends<z, Dv.begin(z, tout, k)>:
  CL0(z, tout, k, R4.KOk{}, out, Rn.depth(), Rn.lim(), 32n, U32.to_nat(524288), Lparc.GL0(z, out, v, hz), (Lparc.GF0(z, out, v, hz, k), Lrz.QA{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}}))

def main() -> Unit:
  Unit{}
