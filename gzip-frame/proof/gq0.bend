# The weak end-of-input fact (law source_rejected_any; the plan is in
# gralha-deflate's PROOF-PLAN.md, "Streaming", and the job's
# gzsched-state.md). A caller that does not know the file's size has eof
# False at the input's end until a read comes back short, so the reader's
# invariant takes only "eof -> the window reaches the end" (weak):
# Bool.or(Bool.not(eof), Nat.is_eq(I + N, |z|)) == True. WK: the strong
# fact (eof iff the end, a caller that knows the size) gives it; WT: with
# eof True it is the end; WF: before the end eof is False.
import Base
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr

# Exported: strong -> weak
def WK(+z: List<&2, U32>, +I: Nat, +N: Nat, eof: Bool, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == eof : Bool})
    -> {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}:
  match eof:
    case True{}:
      hE
    case False{}:
      {==}

# Exported: weak at eof is the end
def WT(+z: List<&2, U32>, +I: Nat, +N: Nat, +hE: {Bool.or(Bool.not(True{}), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool})
    -> {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == True{} : Bool}:
  hE

def WF.c(c: Bool, eof: Bool, +hc: {c == False{} : Bool}, +hE: {Bool.or(Bool.not(eof), c) == True{} : Bool}) -> {eof == False{} : Bool}:
  match c:
    case True{}:
      Arr.C1.Bool.clash.tf({eof == False{} : Bool}, hc)
    case False{}:
      match eof:
        case True{}:
          Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, hE)
        case False{}:
          {==}

# Exported: weak before the end: eof False
def WF(+z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +hne: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == False{} : Bool}, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool})
    -> {eof == False{} : Bool}:
  WF.c(Nat.is_eq(Nat.add(I, N), Pk.lenn(z)), eof, hne, hE)
