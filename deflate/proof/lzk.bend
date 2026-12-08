# L6, the chunk theorem: blocks of valid tokens, each starting where the
# previous one ends, decode the chunk from the first block's start to the
# last one's end. See PROOF-PLAN.md (LZ77 layer).
import Base
import ../../proof-kit/array.bend as Arr
import ./lzp.bend as P
import ./lzs.bend as S
import ./tables.bend as Tb
import ./stream.bend as St

# the blocks' token lists (each most recent first), the oldest block first
# where the blocks end, from B
def bkend(bs: List<&2, List<&2, P.TkM>>, +B: Nat) -> Nat:
  match bs:
    case Nil{}:
      B
    case Con{+ks, +r}:
      bkend(r, S.kend(B, ks))

# every block valid from where the previous one ends
def bkv(bs: List<&2, List<&2, P.TkM>>, +d: Nat, +t: Arr.D.BT, +B: Nat) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{+ks, +r}:
      Bool.and(S.kv(d, t, B, ks), bkv(r, d, t, S.kend(B, ks)))

# the stream tokens of all blocks, in order
def ctsl(bs: List<&2, List<&2, P.TkM>>) -> List<&2, St.Tk>:
  match bs:
    case Nil{}:
      []
    case Con{ks, r}:
      S.tsl(ks, ctsl(r))

# the blocks one after the other, each decoded as stream.bend decodes a
# block's tokens
def bfold(bs: List<&2, List<&2, P.TkM>>, +h: List<&2, U32>) -> List<&2, U32>:
  match bs:
    case Nil{}:
      h
    case Con{ks, r}:
      bfold(r, St.tsem(S.tsl(ks, []), h))

# the concatenated tokens decode the chunk from B to the blocks' end
def CHK(bs: List<&2, List<&2, P.TkM>>, +d: Nat, +t: Arr.D.BT, +B: Nat, +hD: {Tb.chk(Tb.KD{}, U32.to_nat(32768), 1) == True{} : Bool}, +hv: {bkv(bs, d, t, B) == True{} : Bool})
    -> {St.tsem(ctsl(bs), P.pre(d, t, B)) == P.pre(d, t, bkend(bs, B)) : List<&2, U32>}:
  match bs:
    case Nil{}:
      {==}
    case Con{+ks, +r}:
      +h1 = Arr.BP.and.l(S.kv(d, t, B, ks), bkv(r, d, t, S.kend(B, ks)), hv)
      +h2 = Arr.BP.and.r(S.kv(d, t, B, ks), bkv(r, d, t, S.kend(B, ks)), hv)
      Equal.trans(List<&2, U32>, St.tsem(S.tsl(ks, ctsl(r)), P.pre(d, t, B)), St.tsem(ctsl(r), S.msem(ks, P.pre(d, t, B))), P.pre(d, t, bkend(r, S.kend(B, ks))),
        S.TSL(ks, d, t, B, hD, h1, ctsl(r), P.pre(d, t, B)),
        Equal.trans(List<&2, U32>, St.tsem(ctsl(r), S.msem(ks, P.pre(d, t, B))), St.tsem(ctsl(r), P.pre(d, t, S.kend(B, ks))), P.pre(d, t, bkend(r, S.kend(B, ks))),
          Equal.cong(List<&2, U32>, List<&2, U32>, x => St.tsem(ctsl(r), x), S.msem(ks, P.pre(d, t, B)), P.pre(d, t, S.kend(B, ks)), S.KVS(ks, d, t, B, h1)),
          CHK(r, d, t, S.kend(B, ks), hD, h2)))

# block by block: the same
def CHKB(bs: List<&2, List<&2, P.TkM>>, +d: Nat, +t: Arr.D.BT, +B: Nat, +hD: {Tb.chk(Tb.KD{}, U32.to_nat(32768), 1) == True{} : Bool}, +hv: {bkv(bs, d, t, B) == True{} : Bool})
    -> {bfold(bs, P.pre(d, t, B)) == P.pre(d, t, bkend(bs, B)) : List<&2, U32>}:
  match bs:
    case Nil{}:
      {==}
    case Con{+ks, +r}:
      +h1 = Arr.BP.and.l(S.kv(d, t, B, ks), bkv(r, d, t, S.kend(B, ks)), hv)
      +h2 = Arr.BP.and.r(S.kv(d, t, B, ks), bkv(r, d, t, S.kend(B, ks)), hv)
      Equal.trans(List<&2, U32>, bfold(r, St.tsem(S.tsl(ks, []), P.pre(d, t, B))), bfold(r, P.pre(d, t, S.kend(B, ks))), P.pre(d, t, bkend(r, S.kend(B, ks))),
        Equal.cong(List<&2, U32>, List<&2, U32>, x => bfold(r, x), St.tsem(S.tsl(ks, []), P.pre(d, t, B)), P.pre(d, t, S.kend(B, ks)), S.TSEM(ks, d, t, B, hD, h1)),
        CHKB(r, d, t, S.kend(B, ks), hD, h2))
