# A member's output so far (laws source_complete / source_rejected;
# gralha-deflate's PROOF-PLAN.md, "Streaming"). While a member decodes,
# the output window os over the history G (lapp(os, G), newest first) is
# the member's output so far D on top of the history H0 before the member
# (St.onto(D, H0)); a run's new bytes Y (os2 = Y ++ os) make it D ++ rev Y
# (MD). At the member's end the model says lapp(os, G) == St.onto(o, H0)
# (o the member's output): then D == o (ONTC, onto cancels).
import Base
import ../../deflate/proof/stream.bend as St
import ../../deflate/proof/cs5.bend as C5
import ../../deflate/proof/enhist.bend as Eh
import ../../deflate/proof/wdv.bend as Wdv
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt

# onto of a reversed list
def OR(Y: List<&2, U32>, +acc: List<&2, U32>, +X: List<&2, U32>) -> {St.onto(Lk.rev_onto(Y, acc), X) == St.onto(acc, Lk.lapp(Y, X)) : List<&2, U32>}:
  match Y:
    case Nil{}:
      {==}
    case Con{h, t}:
      OR(t, Con{h, acc}, X)

def ORY(+Y: List<&2, U32>, +X: List<&2, U32>) -> {St.onto(Lk.rev_onto(Y, []), X) == Lk.lapp(Y, X) : List<&2, U32>}:
  OR(Y, [], X)

# Exported: a run's bytes Y go on the member's output so far
def MD(+os: List<&2, U32>, +G: List<&2, U32>, +D: List<&2, U32>, +H0: List<&2, U32>, +hD: {Lk.lapp(os, G) == St.onto(D, H0) : List<&2, U32>}, +Y: List<&2, U32>, +os2: List<&2, U32>, +e2: {os2 == Lk.lapp(Y, os) : List<&2, U32>})
    -> {Lk.lapp(os2, G) == St.onto(List.append(&2, U32, D, Lk.rev_onto(Y, [])), H0) : List<&2, U32>}:
  +RY = Lk.rev_onto(Y, [])
  Equal.trans(List<&2, U32>, Lk.lapp(os2, G), Lk.lapp(Lk.lapp(Y, os), G), St.onto(List.append(&2, U32, D, RY), H0), Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.lapp(l, G), os2, Lk.lapp(Y, os), e2),
    Equal.trans(List<&2, U32>, Lk.lapp(Lk.lapp(Y, os), G), Lk.lapp(Y, Lk.lapp(os, G)), St.onto(List.append(&2, U32, D, RY), H0), Lk.lapp.assoc(Y, os, G),
      Equal.trans(List<&2, U32>, Lk.lapp(Y, Lk.lapp(os, G)), Lk.lapp(Y, St.onto(D, H0)), St.onto(List.append(&2, U32, D, RY), H0), Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.lapp(Y, l), Lk.lapp(os, G), St.onto(D, H0), hD),
        Equal.trans(List<&2, U32>, Lk.lapp(Y, St.onto(D, H0)), St.onto(RY, St.onto(D, H0)), St.onto(List.append(&2, U32, D, RY), H0), Equal.sym(List<&2, U32>, St.onto(RY, St.onto(D, H0)), Lk.lapp(Y, St.onto(D, H0)), ORY(Y, St.onto(D, H0))),
          Equal.sym(List<&2, U32>, St.onto(List.append(&2, U32, D, RY), H0), St.onto(RY, St.onto(D, H0)), C5.onto.app(D, RY, H0))))))

# onto twice is the identity
def OO(A: List<&2, U32>, +acc: List<&2, U32>, +X: List<&2, U32>) -> {St.onto(St.onto(A, acc), X) == St.onto(acc, Lk.lapp(A, X)) : List<&2, U32>}:
  match A:
    case Nil{}:
      {==}
    case Con{a, t}:
      OO(t, Con{a, acc}, X)

def REV2(+A: List<&2, U32>) -> {St.onto(St.onto(A, []), []) == A : List<&2, U32>}:
  Equal.trans(List<&2, U32>, St.onto(St.onto(A, []), []), Lk.lapp(A, []), A, OO(A, [], []), Lk.lapp.nil(A))

# the predecessor
def pr(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

# + cancels on the left
def ADDL(H: Nat, +X: Nat, +Y: Nat, +e: {Nat.add(H, X) == Nat.add(H, Y) : Nat}) -> {X == Y : Nat}:
  match H:
    case 0n:
      e
    case 1n+h:
      ADDL(h, X, Y, Equal.cong(Nat, Nat, n => pr(n), 1n+Nat.add(h, X), 1n+Nat.add(h, Y), e))

def hd0(l: List<&2, U32>) -> U32:
  match l:
    case Nil{}:
      0
    case Con{h, t}:
      h

def tl0(l: List<&2, U32>) -> List<&2, U32>:
  match l:
    case Nil{}:
      []
    case Con{h, t}:
      t

# lapp cancels on the right, for equal lengths
def LCAN(X: List<&2, U32>, Y: List<&2, U32>, +H: List<&2, U32>, +hl: {Pk.lenn(X) == Pk.lenn(Y) : Nat}, +e: {Lk.lapp(X, H) == Lk.lapp(Y, H) : List<&2, U32>}) -> {X == Y : List<&2, U32>}:
  match X:
    case Nil{}:
      match Y:
        case Nil{}:
          {==}
        case Con{b, t}:
          Nt.clash0({[] == Con{b, t} : List<&2, U32>}, Pk.lenn(t), hl)
    case Con{a, s}:
      match Y:
        case Nil{}:
          Nt.clash0({Con{a, s} == [] : List<&2, U32>}, Pk.lenn(s), Equal.sym(Nat, 1n+Pk.lenn(s), 0n, hl))
        case Con{b, t}:
          +eh = Equal.cong(List<&2, U32>, U32, l => hd0(l), Con{a, Lk.lapp(s, H)}, Con{b, Lk.lapp(t, H)}, e)
          +et = Equal.cong(List<&2, U32>, List<&2, U32>, l => tl0(l), Con{a, Lk.lapp(s, H)}, Con{b, Lk.lapp(t, H)}, e)
          +el = Equal.cong(Nat, Nat, n => pr(n), 1n+Pk.lenn(s), 1n+Pk.lenn(t), hl)
          Equal.trans(List<&2, U32>, Con{a, s}, Con{b, s}, Con{b, t}, Equal.cong(U32, List<&2, U32>, x => Con{x, s}, a, b, eh),
            Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{b, l}, s, t, LCAN(s, t, H, el, et)))

# Exported: onto cancels
def ONTC(+A: List<&2, U32>, +B: List<&2, U32>, +H: List<&2, U32>, +e: {St.onto(A, H) == St.onto(B, H) : List<&2, U32>}) -> {A == B : List<&2, U32>}:
  +RA = St.onto(A, [])
  +RB = St.onto(B, [])
  +eA = Eh.onto.ext(A, [], H)
  +eB = Eh.onto.ext(B, [], H)
  +eL = Equal.trans(List<&2, U32>, Lk.lapp(RA, H), St.onto(A, H), Lk.lapp(RB, H), Equal.sym(List<&2, U32>, St.onto(A, H), Lk.lapp(RA, H), eA), Equal.trans(List<&2, U32>, St.onto(A, H), St.onto(B, H), Lk.lapp(RB, H), e, eB))
  +eN = Equal.trans(Nat, Nat.add(Pk.lenn(RA), Pk.lenn(H)), Pk.lenn(Lk.lapp(RA, H)), Nat.add(Pk.lenn(RB), Pk.lenn(H)), Equal.sym(Nat, Pk.lenn(Lk.lapp(RA, H)), Nat.add(Pk.lenn(RA), Pk.lenn(H)), Wdv.LL(RA, H)),
    Equal.trans(Nat, Pk.lenn(Lk.lapp(RA, H)), Pk.lenn(Lk.lapp(RB, H)), Nat.add(Pk.lenn(RB), Pk.lenn(H)), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), Lk.lapp(RA, H), Lk.lapp(RB, H), eL), Wdv.LL(RB, H)))
  +eC = Equal.trans(Nat, Nat.add(Pk.lenn(H), Pk.lenn(RA)), Nat.add(Pk.lenn(RA), Pk.lenn(H)), Nat.add(Pk.lenn(H), Pk.lenn(RB)), Arr.C4.Nat.add_comm(Pk.lenn(H), Pk.lenn(RA)),
    Equal.trans(Nat, Nat.add(Pk.lenn(RA), Pk.lenn(H)), Nat.add(Pk.lenn(RB), Pk.lenn(H)), Nat.add(Pk.lenn(H), Pk.lenn(RB)), eN, Arr.C4.Nat.add_comm(Pk.lenn(RB), Pk.lenn(H))))
  +eR = LCAN(RA, RB, H, ADDL(Pk.lenn(H), Pk.lenn(RA), Pk.lenn(RB), eC), eL)
  Equal.trans(List<&2, U32>, A, St.onto(RA, []), B, Equal.sym(List<&2, U32>, St.onto(RA, []), A, REV2(A)),
    Equal.trans(List<&2, U32>, St.onto(RA, []), St.onto(RB, []), B, Equal.cong(List<&2, U32>, List<&2, U32>, l => St.onto(l, []), RA, RB, eR), REV2(B)))
