# The Drive induction, step by step (PAR-PLAN.md 11, a skeleton for step
# 12; no law). The drive relation is the DRAFT of branch xpb34-drive
# (par/drive.bend, not approved): its pieces slice, ask, oc_bytes and going
# are copied here, nothing else uses them. NEXT and FED (pending, not
# proved) are the hypotheses: a function hypothesis cannot be a + parameter
# (a function type is not Data) and a linear one is used once, so they come
# as their instances along the drive: DO is a drive whose every read
# carries FED's instance at its view (fd) and every going step NEXT's at its
# place (nx); once NEXT and FED are lemmas, a recursion over Drive builds DO.
# DWALK walks DO from the invariant IV (lbt's PB of the batch starts P, P2,
# P3 and lbt2's SPP at the decoder's answer) and gives DC: the drive with IV
# at every read and step, so every step's bytes come from a place with PZP.
# DSTART: the drive from run.bend's first answer, given NEXT's instance at
# the start (lbt2's START gives its PZP at P = P2 = P3 = 0).
import Base
import ../../../gzip-frame/reader.bend as Rr
import ../../../deflate/wdrive.bend as Wd
import ../chain.bend as C
import ../run.bend as Rn
import ./lbt.bend as Lb
import ./lbt2.bend as Lb2

# The drive's pieces (draft, as in xpb34-drive's par/drive.bend)
# ------------------

# z's n bytes from byte p, in a view as the loop reads them
def slice(+z: List<&2, U32>, +p: U32, +n: U32) -> Array<U32>:
  Wd.put_bytes(List.take(&2, U32, List.drop(&2, U32, z, U32.to_nat(p)), U32.to_nat(n)), Rn.view(), 0)

# a read answered with z's bytes
def ask(r: Rn.Pw & U32 & U32, +z: List<&2, U32>) -> Rn.Sp:
  (w, p, n) = r
  Rn.fed(w, slice(z, p, n))

def gb_acc(g: Wd.Gb) -> List<&2, U32>:
  match g:
    case Wd.Gb{a, acc}:
      acc

def oc_onto(xs: List<&1, C.Oc>, acc: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      acc
    case Con{C.Oc{a, +s, +n}, t}:
      oc_onto(t, gb_acc(Wd.get_bytes(U32.to_nat(n), Wd.Gb{a, acc}, s)))

# the bytes a step puts out, in order
def oc_bytes(xs: List<&1, C.Oc>) -> List<&2, U32>:
  List.reverse(&2, U32, oc_onto(xs, []))

def going(st: Rr.Rs) -> Bool:
  match st:
    case Rr.RGo{}:
      True{}
    case r:
      False{}

# how a drive ends: the decoder's last status (not RGo), or the driver failed
type End is Type:
  Stop{st: Rr.Rs}
  Failed{}

# The invariant
# -------------

# Exported: at the decoder's answer s, the batch starts P, P2, P3 in order
# (lbt's PB) and lbt2's SPP (S: the input's size, C: a region's most bytes)
def IV(s: Rn.Sp, +S: Nat, +C: Nat) -> Data:
  Sigma<&2, &2, Nat, P => Sigma<&2, &2, Nat, P2 => Sigma<&2, &2, Nat, P3 => Sigma<&2, &2, Lb.PB<P, P2, P3, S, C>, _ => Lb2.SPP(s, P, P2, P3, S, C)>>>>

# IV, or a read's outcome (lbt2's FR) from PB not yet turned into it (its
# answer's kind shows at the drive's next node)
type IX<-s: Rn.Sp, -S: Nat, -C: Nat> is Data:
  IA{iv: IV(s, S, C)}
  IB{P: Nat, P2: Nat, P3: Nat, L: Nat, pb: Lb.PB<P, P2, P3, S, C>, r: Lb2.FR(s, P, P2, P3, S, L, C)}

# Exported: a drive over z from s (draft Drive) with FED's instance at each
# read (fd) and NEXT's at each going step (nx)
type DO<-z: List<&2, U32>, -s: Rn.Sp, -out: List<&2, U32>, -e: End, -S: Nat, -C: Nat> is Type:
  ORead{w: Rn.Pw, hs: {s == Rn.SIn{w} : Rn.Sp},
    fd: @+P: Nat -> @+P2: Nat -> @+P3: Nat -> @+L: Nat -> @+pb: Lb.PB<P, P2, P3, S, C> -> @+h: Lb2.PWP(w, P, P2, P3, S, L, C) -> Lb2.FR(ask(Rn.want(w), z), P, P2, P3, S, L, C),
    d: DO<z, ask(Rn.want(w), z), out, e, S, C>}
  OStep{xs: List<&1, C.Oc>, p: Rn.Pz, hs: {s == Rn.SOut{Rn.Nx{xs, p, Rr.RGo{}}} : Rn.Sp},
    nx: @+P: Nat -> @+P2: Nat -> @+P3: Nat -> @+pb: Lb.PB<P, P2, P3, S, C> -> @+h: Lb2.PZP(p, P, P2, P3, S) -> Lb2.SPP(Rn.next(p), P, P2, P3, S, C),
    o2: List<&2, U32>, d: DO<z, Rn.next(p), o2, e, S, C>, ho: {out == List.append(&2, U32, oc_bytes(xs), o2) : List<&2, U32>}}
  OLast{xs: List<&1, C.Oc>, p: Rn.Pz, st: Rr.Rs, hs: {s == Rn.SOut{Rn.Nx{xs, p, st}} : Rn.Sp}, hg: {going(st) == False{} : Bool}, ho: {out == oc_bytes(xs) : List<&2, U32>}, he: {e == Stop{st} : End}}
  OCut{ho: {out == [] : List<&2, U32>}, he: {e == Failed{} : End}}

# Exported: the drive with IV at every node
type DC<-z: List<&2, U32>, -s: Rn.Sp, -out: List<&2, U32>, -e: End, -S: Nat, -C: Nat> is Type:
  CRead{w: Rn.Pw, hs: {s == Rn.SIn{w} : Rn.Sp}, iv: IV(Rn.SIn{w}, S, C), d: DC<z, ask(Rn.want(w), z), out, e, S, C>}
  CStep{xs: List<&1, C.Oc>, p: Rn.Pz, hs: {s == Rn.SOut{Rn.Nx{xs, p, Rr.RGo{}}} : Rn.Sp}, iv: IV(Rn.SOut{Rn.Nx{xs, p, Rr.RGo{}}}, S, C),
    o2: List<&2, U32>, d: DC<z, Rn.next(p), o2, e, S, C>, ho: {out == List.append(&2, U32, oc_bytes(xs), o2) : List<&2, U32>}}
  CLast{xs: List<&1, C.Oc>, p: Rn.Pz, st: Rr.Rs, hs: {s == Rn.SOut{Rn.Nx{xs, p, st}} : Rn.Sp}, iv: IV(Rn.SOut{Rn.Nx{xs, p, st}}, S, C), hg: {going(st) == False{} : Bool}, ho: {out == oc_bytes(xs) : List<&2, U32>}, he: {e == Stop{st} : End}}
  CCut{ho: {out == [] : List<&2, U32>}, he: {e == Failed{} : End}}

# The steps
# ---------

# IX at a read: IV (a read's outcome with reads left keeps the starts)
def IXI(-w: Rn.Pw, +S: Nat, +C: Nat, +ix: IX<Rn.SIn{w}, S, C>) -> IV(Rn.SIn{w}, S, C):
  match ix:
    case IA{+iv}:
      iv
    case IB{+P, +P2, +P3, +L, +pb, +r}:
      match r:
        case (+L2, +r1):
          match r1:
            case (+eL, +h):
              (P, (P2, (P3, (pb, (L2, h)))))

# IX at a step's bytes: IV (a batch's last read moves the starts on by X,
# lbt's PBS)
def IXO(-xs: List<&1, C.Oc>, -p: Rn.Pz, -st: Rr.Rs, +S: Nat, +C: Nat, +ix: IX<Rn.SOut{Rn.Nx{xs, p, st}}, S, C>) -> IV(Rn.SOut{Rn.Nx{xs, p, st}}, S, C):
  match ix:
    case IA{+iv}:
      iv
    case IB{+P, +P2, +P3, +L, +pb, +r}:
      match r:
        case (+X, +r1):
          match r1:
            case (+eL, +r2):
              match r2:
                case (+hz, +r3):
                  match r3:
                    case (+h0, +hX):
                      (P2, (P3, (Nat.add(P3, X), (Lb.PBS(P, P2, P3, Nat.add(P3, X), S, C, pb, X, {==}, hX), hz))))

# a read: FED's instance at its view
def RDX(-z: List<&2, U32>, -w: Rn.Pw, +S: Nat, +C: Nat,
    fd: @+P: Nat -> @+P2: Nat -> @+P3: Nat -> @+L: Nat -> @+pb: Lb.PB<P, P2, P3, S, C> -> @+h: Lb2.PWP(w, P, P2, P3, S, L, C) -> Lb2.FR(ask(Rn.want(w), z), P, P2, P3, S, L, C),
    +iv: IV(Rn.SIn{w}, S, C)) -> IX<ask(Rn.want(w), z), S, C>:
  match iv:
    case (+P, +i1):
      match i1:
        case (+P2, +i2):
          match i2:
            case (+P3, +i3):
              match i3:
                case (+pb, +i4):
                  match i4:
                    case (+L, +h):
                      IB{P, P2, P3, L, pb, fd(P, P2, P3, L, pb, h)}

# a going step: NEXT's instance at its place
def STX(-xs: List<&1, C.Oc>, -p: Rn.Pz, +S: Nat, +C: Nat,
    nx: @+P: Nat -> @+P2: Nat -> @+P3: Nat -> @+pb: Lb.PB<P, P2, P3, S, C> -> @+h: Lb2.PZP(p, P, P2, P3, S) -> Lb2.SPP(Rn.next(p), P, P2, P3, S, C),
    +iv: IV(Rn.SOut{Rn.Nx{xs, p, Rr.RGo{}}}, S, C)) -> IX<Rn.next(p), S, C>:
  match iv:
    case (+P, +i1):
      match i1:
        case (+P2, +i2):
          match i2:
            case (+P3, +i3):
              match i3:
                case (+pb, +hz):
                  IA{(P, (P2, (P3, (pb, nx(P, P2, P3, pb, hz)))))}

# Exported: the walk, node by node
def DWALK(-z: List<&2, U32>, -s: Rn.Sp, -out: List<&2, U32>, -e: End, +S: Nat, +C: Nat, d: DO<z, s, out, e, S, C>, +ix: IX<s, S, C>) -> DC<z, s, out, e, S, C>:
  match d:
    case ORead{w, +hs, fd, d2}:
      CRead{w, hs, IXI(w, S, C, (%hs : IX<_, S, C>; ix)), DWALK(z, ask(Rn.want(w), z), out, e, S, C, d2, RDX(z, w, S, C, fd, IXI(w, S, C, (%hs : IX<_, S, C>; ix))))}
    case OStep{xs, p, +hs, nx, +o2, d2, +ho}:
      CStep{xs, p, hs, IXO(xs, p, Rr.RGo{}, S, C, (%hs : IX<_, S, C>; ix)), o2, DWALK(z, Rn.next(p), o2, e, S, C, d2, STX(xs, p, S, C, nx, IXO(xs, p, Rr.RGo{}, S, C, (%hs : IX<_, S, C>; ix)))), ho}
    case OLast{xs, p, st, +hs, +hg, +ho, +he}:
      CLast{xs, p, st, hs, IXO(xs, p, st, S, C, (%hs : IX<_, S, C>; ix)), hg, ho, he}
    case OCut{+ho, +he}:
      CCut{ho, he}

# Exported: from run.bend's first answer (the input's size m: S), given
# NEXT's instance at the start (h0; lbt2's START is its PZP)
def DSTART(-z: List<&2, U32>, +m: U32, +tout: U32, +k: U32, -out: List<&2, U32>, -e: End, +C: Nat, d: DO<z, Rn.next(Rn.start(m, tout, k)), out, e, U32.to_nat(m), C>,
    +h0: Lb2.SPP(Rn.next(Rn.start(m, tout, k)), 0n, 0n, 0n, U32.to_nat(m), C)) -> DC<z, Rn.next(Rn.start(m, tout, k)), out, e, U32.to_nat(m), C>:
  DWALK(z, Rn.next(Rn.start(m, tout, k)), out, e, U32.to_nat(m), C, d, IA{(0n, (0n, (0n, (Lb.PB0(U32.to_nat(m), C), h0))))})
