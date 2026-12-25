# The Drive induction, step by step (PAR-PLAN.md 11, for step 12; no
# law). The drive relation is par/drive.bend (owner-approved draft of
# branch xpb34-drive, verbatim). DWALK walks a Drive from the invariant IV
# (lbt's PB of the batch starts P, P2, P3 and lbt2's SPP at the decoder's
# answer), turning each read by lbt2's FED (FEDA: at the view the drive
# reads) and each going step by lbt2's NEXT, and gives DC: the drive with
# IV at every read and step, so every step's bytes come from a place with
# PZP. DSTART: the drive from Dv.begin (run.bend's first answer, NEXT over
# lbt2's START). The input's bound hW (4 S + 3 C < 2^32 + 1) is FED's.
import Base
import ../../../gzip-frame/reader.bend as Rr
import ../../../deflate/deflate.bend as D
import ../../../byte-words/lists.bend as BL
import ../../../proof-kit/array.bend as Arr
import ../chain.bend as C
import ../run.bend as Rn
import ../drive.bend as Dv
import ./lbt.bend as Lb
import ./lbt2.bend as Lb2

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

# Exported: the drive with IV at every node
type DC<-z: List<&2, U32>, -s: Rn.Sp, -out: List<&2, U32>, -e: Dv.End, -S: Nat, -C: Nat> is Type:
  CRead{-w: Rn.Pw, hs: {s == Rn.SIn{w} : Rn.Sp}, iv: IV(Rn.SIn{w}, S, C), d: DC<z, Dv.ask(Rn.want(w), z), out, e, S, C>}
  CStep{xs: List<&1, C.Oc>, -p: Rn.Pz, hs: {s == Rn.SOut{Rn.Nx{xs, p, Rr.RGo{}}} : Rn.Sp}, iv: IV(Rn.SOut{Rn.Nx{xs, p, Rr.RGo{}}}, S, C),
    o2: List<&2, U32>, d: DC<z, Rn.next(p), o2, e, S, C>, ho: {out == List.append(&2, U32, Dv.oc_bytes(xs), o2) : List<&2, U32>}}
  CLast{xs: List<&1, C.Oc>, -p: Rn.Pz, -st: Rr.Rs, hs: {s == Rn.SOut{Rn.Nx{xs, p, st}} : Rn.Sp}, iv: IV(Rn.SOut{Rn.Nx{xs, p, st}}, S, C), hg: {Dv.going(st) == False{} : Bool}, ho: {out == Dv.oc_bytes(xs) : List<&2, U32>}, he: {e == Dv.Stop{st} : Dv.End}}
  CCut{ho: {out == [] : List<&2, U32>}, he: {e == Dv.Failed{} : Dv.End}}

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

# a read the drive answers: lbt2's FED at the view it reads
def FEDA(w: Rn.Pw, +z: List<&2, U32>, +P: Nat, +P2: Nat, +P3: Nat, +S: Nat, +L: Nat, +C: Nat, +e32: Nat, +h32e: {e32 == 32n : Nat}, +pb: Lb.PB<P, P2, P3, S, C>,
    +hW: {Nat.is_lt(Nat.add(S, Nat.add(Nat.add(S, C), Nat.add(Nat.add(S, C), Nat.add(S, C)))), 1n+Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}, +h: Lb2.PWP(w, P, P2, P3, S, L, C)) -> Lb2.FR(Dv.ask(Rn.want(w), z), P, P2, P3, S, L, C):
  match w:
    case Rn.Pw{c, b, st, tot0, +cf, t16, rq}:
      match rq:
        case Rn.Rq{spec, +cs, p3, got, +p, left}:
          Lb2.FED(Rn.Pw{c, b, st, tot0, cf, t16, Rn.Rq{spec, cs, p3, got, p, left}}, Dv.slice(z, D.pick(U32.is_eq(Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), 0), 0, p), Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p)), P, P2, P3, S, L, C, e32, h32e, pb, hW, h)

# a read: IV turned by FEDA
def RDX(w: Rn.Pw, +z: List<&2, U32>, +S: Nat, +C: Nat, +e32: Nat, +h32e: {e32 == 32n : Nat}, +hW: {Nat.is_lt(Nat.add(S, Nat.add(Nat.add(S, C), Nat.add(Nat.add(S, C), Nat.add(S, C)))), 1n+Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +iv: IV(Rn.SIn{w}, S, C)) -> IX<Dv.ask(Rn.want(w), z), S, C>:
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
                      IB{P, P2, P3, L, pb, FEDA(w, z, P, P2, P3, S, L, C, e32, h32e, pb, hW, h)}

# a going step: IV turned by NEXT
def STX(-xs: List<&1, C.Oc>, p: Rn.Pz, +S: Nat, +C: Nat, +hC: {C == U32.to_nat(524288) : Nat},
    +iv: IV(Rn.SOut{Rn.Nx{xs, p, Rr.RGo{}}}, S, C)) -> IX<Rn.next(p), S, C>:
  match iv:
    case (+P, +i1):
      match i1:
        case (+P2, +i2):
          match i2:
            case (+P3, +i3):
              match i3:
                case (+pb, +hz):
                  IA{(P, (P2, (P3, (pb, Lb2.NEXT(p, P, P2, P3, S, C, hC, hz)))))}

# Exported: the walk, node by node
def DWALK(+z: List<&2, U32>, -s: Rn.Sp, -out: List<&2, U32>, -e: Dv.End, +S: Nat, +C: Nat, +hC: {C == U32.to_nat(524288) : Nat}, +e32: Nat, +h32e: {e32 == 32n : Nat}, +hW: {Nat.is_lt(Nat.add(S, Nat.add(Nat.add(S, C), Nat.add(Nat.add(S, C), Nat.add(S, C)))), 1n+Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    d: Dv.Drive<z, s, out, e>, +ix: IX<s, S, C>) -> DC<z, s, out, e, S, C>:
  match d:
    case Dv.Read{w, +hs, d2}:
      CRead{w, hs, IXI(w, S, C, (%hs : IX<_, S, C>; ix)), DWALK(z, Dv.ask(Rn.want(w), z), out, e, S, C, hC, e32, h32e, hW, d2, RDX(w, z, S, C, e32, h32e, hW, IXI(w, S, C, (%hs : IX<_, S, C>; ix))))}
    case Dv.Step{xs, p, +hs, +o2, d2, +ho}:
      CStep{xs, p, hs, IXO(xs, p, Rr.RGo{}, S, C, (%hs : IX<_, S, C>; ix)), o2, DWALK(z, Rn.next(p), o2, e, S, C, hC, e32, h32e, hW, d2, STX(xs, p, S, C, hC, IXO(xs, p, Rr.RGo{}, S, C, (%hs : IX<_, S, C>; ix)))), ho}
    case Dv.Last{xs, p, st, +hs, +hg, +ho, +he}:
      CLast{xs, p, st, hs, IXO(xs, p, st, S, C, (%hs : IX<_, S, C>; ix)), hg, ho, he}
    case Dv.Cut{+ho, +he}:
      CCut{ho, he}

# Exported: from the decoder's start on z (Dv.begin; S = |z| as U32)
def DSTART(+z: List<&2, U32>, +tout: U32, +k: U32, -out: List<&2, U32>, -e: Dv.End, +C: Nat, +hC: {C == U32.to_nat(524288) : Nat}, +e32: Nat, +h32e: {e32 == 32n : Nat},
    +hW: {Nat.is_lt(Nat.add(U32.to_nat(BL.len(z)), Nat.add(Nat.add(U32.to_nat(BL.len(z)), C), Nat.add(Nat.add(U32.to_nat(BL.len(z)), C), Nat.add(U32.to_nat(BL.len(z)), C)))), 1n+Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    d: Dv.Drive<z, Dv.begin(z, tout, k), out, e>) -> DC<z, Dv.begin(z, tout, k), out, e, U32.to_nat(BL.len(z)), C>:
  DWALK(z, Dv.begin(z, tout, k), out, e, U32.to_nat(BL.len(z)), C, hC, e32, h32e, hW, d,
    IA{(0n, (0n, (0n, (Lb.PB0(U32.to_nat(BL.len(z)), C), Lb2.NEXT(Rn.start(BL.len(z), tout, k), 0n, 0n, 0n, U32.to_nat(BL.len(z)), C, hC, Lb2.START(BL.len(z), tout, k))))))})
