# The sizes of SPEC derivations, the measures the lemmas recurse on: the
# symbols of a Codes derivation, the non-final blocks of a Blocks one
import Base
import ../../deflate/SPEC.bend as S

# sizes, the measure of the recursions
def csz(-ll: List<&2, U32>, -dl: List<&2, U32>, -out: List<&2, U32>, -bits: List<&2, Bool>, -out2: List<&2, U32>, -rest: List<&2, Bool>, kd: S.Codes<ll, dl, out, bits, out2, rest>) -> Nat:
  match kd:
    case S.Stop{+s, +ho}:
      0n
    case S.Lit{+x, +b1, +s, +hx, +k}:
      1n+csz(ll, dl, List.append(&2, U32, out, [x]), b1, out2, rest, k)
    case S.Ref{+c, +b1, +s, +e, +b2, +eb, +hc, +dc, +b3, +ds, +hd, +f, +b4, +fb, +hr, +k}:
      1n+csz(ll, dl, S.copy(U32.to_nat(S.length(c, e)), out, U32.to_nat(S.distance(dc, f))), b4, out2, rest, k)

def bsz(-out: List<&2, U32>, -bits: List<&2, Bool>, -out2: List<&2, U32>, -rest: List<&2, Bool>, kd: S.Blocks<out, bits, out2, rest>) -> Nat:
  match kd:
    case S.Last{+b1, +f, +blk}:
      0n
    case S.More{+b1, +f, +mid, +b2, +blk, +k}:
      1n+bsz(mid, b2, out2, rest, k)
