# Blocks split at every non-final block boundary (PAR-PLAN.md, lemma 1):
# a Blocks derivation is a run of non-final blocks to any of its block
# boundaries, then a Blocks derivation from there (split); a run then
# blocks are blocks (join); two runs one after the other are a run (app).
import Base
import ../../deflate/SPEC.bend as S
import ../specx.bend as X
import ../../proof-kit/array.bend as Arr

def lt.self(+n: Nat) -> {Nat.is_lt(n, 1n+n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      lt.self(p)

def lt0.no(-T: Type, +x: Nat, h: {Nat.is_lt(x, 0n) == True{} : Bool}) -> T:
  match x:
    case 0n:
      Arr.C1.Bool.clash.ft(T, h)
    case 1n+(+p):
      Arr.C1.Bool.clash.ft(T, h)

# a run, then blocks
def join(fu: Nat, +out: List<&2, U32>, +bits: List<&2, Bool>, +mid: List<&2, U32>, +b2: List<&2, Bool>, +out2: List<&2, U32>, +rest: List<&2, Bool>, +r: X.Run<out, bits, mid, b2>, +hf: {Nat.is_lt(X.rlen(out, bits, mid, b2, r), fu) == True{} : Bool}, +k: S.Blocks<mid, b2, out2, rest>) -> S.Blocks<out, bits, out2, rest>:
  match fu r:
    case 0n r:
      lt0.no(S.Blocks<out, bits, out2, rest>, X.rlen(out, bits, mid, b2, r), hf)
    case 1n+(+u) X.RNil{+ho, +hb}:
      +e1 = Equal.sym(List<&2, U32>, out, mid, ho)
      +e2 = Equal.sym(List<&2, Bool>, bits, b2, hb)
      %e1 : S.Blocks<_, bits, out2, rest>
      %e2 : S.Blocks<mid, _, out2, rest>
      k
    case 1n+(+u) X.RCon{+b1, +f, +m1, +bb, +blk, +k1}:
      S.More{b1, f, m1, bb, blk, join(u, m1, bb, mid, b2, out2, rest, k1, hf, k)}

def join0(+out: List<&2, U32>, +bits: List<&2, Bool>, +mid: List<&2, U32>, +b2: List<&2, Bool>, +out2: List<&2, U32>, +rest: List<&2, Bool>, +r: X.Run<out, bits, mid, b2>, +k: S.Blocks<mid, b2, out2, rest>) -> S.Blocks<out, bits, out2, rest>:
  join(1n+X.rlen(out, bits, mid, b2, r), out, bits, mid, b2, out2, rest, r, lt.self(X.rlen(out, bits, mid, b2, r)), k)

# a run, then a run
def app(fu: Nat, +out: List<&2, U32>, +bits: List<&2, Bool>, +mid: List<&2, U32>, +b2: List<&2, Bool>, +out2: List<&2, U32>, +rest: List<&2, Bool>, +r: X.Run<out, bits, mid, b2>, +hf: {Nat.is_lt(X.rlen(out, bits, mid, b2, r), fu) == True{} : Bool}, +k: X.Run<mid, b2, out2, rest>) -> X.Run<out, bits, out2, rest>:
  match fu r:
    case 0n r:
      lt0.no(X.Run<out, bits, out2, rest>, X.rlen(out, bits, mid, b2, r), hf)
    case 1n+(+u) X.RNil{+ho, +hb}:
      +e1 = Equal.sym(List<&2, U32>, out, mid, ho)
      +e2 = Equal.sym(List<&2, Bool>, bits, b2, hb)
      %e1 : X.Run<_, bits, out2, rest>
      %e2 : X.Run<mid, _, out2, rest>
      k
    case 1n+(+u) X.RCon{+b1, +f, +m1, +bb, +blk, +k1}:
      X.RCon{b1, f, m1, bb, blk, app(u, m1, bb, mid, b2, out2, rest, k1, hf, k)}

def app0(+out: List<&2, U32>, +bits: List<&2, Bool>, +mid: List<&2, U32>, +b2: List<&2, Bool>, +out2: List<&2, U32>, +rest: List<&2, Bool>, +r: X.Run<out, bits, mid, b2>, +k: X.Run<mid, b2, out2, rest>) -> X.Run<out, bits, out2, rest>:
  app(1n+X.rlen(out, bits, mid, b2, r), out, bits, mid, b2, out2, rest, r, lt.self(X.rlen(out, bits, mid, b2, r)), k)

def split.cons(+p: Nat, +out: List<&2, U32>, +bits: List<&2, Bool>, +out2: List<&2, U32>, +rest: List<&2, Bool>, +b1: List<&2, Bool>, +f: S.Bits<1n, bits, 0, b1>, +mid: List<&2, U32>, +b2: List<&2, Bool>, +blk: S.Block<out, b1, mid, b2>, s: X.Split<mid, b2, out2, rest, p>) -> X.Split<out, bits, out2, rest, 1n+p>:
  match s:
    case X.Split{+m2, +bb, +r, +hr, +k2}:
      X.Split{m2, bb, X.RCon{b1, f, mid, b2, blk, r}, Equal.cong(Nat, Nat, z => 1n+z, X.rlen(mid, b2, m2, bb, r), p, hr), k2}

# blocks, cut after their first n blocks (n at most the non-final ones)
def split(n: Nat, +out: List<&2, U32>, +bits: List<&2, Bool>, +out2: List<&2, U32>, +rest: List<&2, Bool>, +v: S.Blocks<out, bits, out2, rest>, +hn: {Nat.is_le(n, X.more(out, bits, out2, rest, v)) == True{} : Bool}) -> X.Split<out, bits, out2, rest, n>:
  match n v:
    case 0n v:
      X.Split{out, bits, X.RNil{{==}, {==}}, {==}, v}
    case 1n+(+p) S.Last{+b1, +f, +blk}:
      Arr.C1.Bool.clash.ft(X.Split<out, bits, out2, rest, 1n+p>, hn)
    case 1n+(+p) S.More{+b1, +f, +mid, +b2, +blk, +k}:
      split.cons(p, out, bits, out2, rest, b1, f, mid, b2, blk, split(p, mid, b2, out2, rest, k, hn))
