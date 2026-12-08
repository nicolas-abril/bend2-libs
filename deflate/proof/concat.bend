# The spec's byte lists of Sinks: sink_onto puts a Sink's bytes in front of
# acc, and sinks_bytes of a list of Sinks is their bytes one after another.
# Representation independent: only how unpack_go threads its list. See
# PROOF-PLAN.md.
import Base
import ../roundtrip.bend as R
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL

def lapp(+xs: List<&2, U32>, +ys: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      ys
    case Con{+h, +t}:
      Con{h, lapp(t, ys)}

def lapp.assoc(+xs: List<&2, U32>, +ys: List<&2, U32>, +zs: List<&2, U32>) -> {lapp(lapp(xs, ys), zs) == lapp(xs, lapp(ys, zs)) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{h, l}, lapp(lapp(t, ys), zs), lapp(t, lapp(ys, zs)), lapp.assoc(t, ys, zs))

def lapp.nil(+xs: List<&2, U32>) -> {lapp(xs, []) == xs : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{h, l}, lapp(t, []), t, lapp.nil(t))

# the state's list with acc after it
def apps(r: Array<U32> & List<&2, U32>, +acc: List<&2, U32>) -> Array<U32> & List<&2, U32>:
  match r:
    case (a, l):
      (a, lapp(l, acc))

# unpack_go never looks at its list: acc rides along at the end
def UG5(n: Nat, r: Array<U32> & U32, +l: List<&2, U32>, +acc: List<&2, U32>, +j: U32) -> {BL.unpack_go(n, BL.unpack_put(r, lapp(l, acc)), j) == apps(BL.unpack_go(n, BL.unpack_put(r, l), j), acc) : Array<U32> & List<&2, U32>}:
  match n, r:
    case 0n, (a, +b):
      {==}
    case 1n+p, (a, +b):
      UG5(p, Words.byte_at(a, j), Con{b, l}, acc, (j - 1 : U32))

# the same for the list unpack_go ends with
def UGL(n: Nat, r: Array<U32> & U32, +l: List<&2, U32>, -acc: List<&2, U32>, +j: U32) -> {BL.unpack_list(BL.unpack_go(n, BL.unpack_put(r, lapp(l, acc)), j)) == lapp(BL.unpack_list(BL.unpack_go(n, BL.unpack_put(r, l), j)), acc) : List<&2, U32>}:
  match n, r:
    case 0n, (a, +b):
      {==}
    case 1n+p, (a, +b):
      UGL(p, Words.byte_at(a, j), Con{b, l}, acc, (j - 1 : U32))

def UO2(k: Nat, a: Array<U32>, +l: List<&2, U32>, -acc: List<&2, U32>, +j: U32) -> {BL.unpack_list(BL.unpack_go(k, (a, lapp(l, acc)), j)) == lapp(BL.unpack_list(BL.unpack_go(k, (a, l), j)), acc) : List<&2, U32>}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      UGL(p, Words.byte_at(a, j), l, acc, (j - 1 : U32))

# a Sink's bytes go in front of whatever list it is given
def so.split2(ob: Words.Sink, +Y: List<&2, U32>, -acc: List<&2, U32>) -> {BL.sink_onto(ob, lapp(Y, acc)) == lapp(BL.sink_onto(ob, Y), acc) : List<&2, U32>}:
  match ob:
    case Words.Sink{a, cap, +pos}:
      UO2(U32.to_nat(pos), a, Y, acc, (pos - 1 : U32))

# the Sinks' bytes one after another, in front of acc
def catb(l: List<&1, Words.Sink>, +acc: List<&2, U32>) -> List<&2, U32>:
  match l:
    case Nil{}:
      acc
    case Con{h, t}:
      BL.sink_onto(h, catb(t, acc))

def SO(l: List<&1, Words.Sink>, -r: List<&1, Words.Sink>, +acc: List<&2, U32>) -> {BL.sinks_onto(List.reverse.go(&1, Words.Sink, l, r), acc) == BL.sinks_onto(r, catb(l, acc)) : List<&2, U32>}:
  match l:
    case Nil{}:
      {==}
    case Con{h, t}:
      SO(t, Con{h, r}, acc)

# sinks_bytes is the concatenation
def sb.cat(l: List<&1, Words.Sink>) -> {BL.sinks_bytes(l) == catb(l, []) : List<&2, U32>}:
  SO(l, [], [])
