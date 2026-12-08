# SPEC.bend's output is bytes (PROOF-PLAN.md, "SPEC.bend and the model"):
# a literal is below 256, a stored block's bytes are bytes, and a copy
# repeats what is already written; so a stream written after bytes is
# bytes, and BL.bytes leaves it as it is.
import Base
import ../SPEC.bend as Sp
import ./stream.bend as St
import ./cs6.bend as C6
import ./cs11.bend as C11
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

def isb.app(+xs: List<&2, U32>, +ys: List<&2, U32>, +hx: {Sp.is_bytes(xs) == True{} : Bool}, +hy: {Sp.is_bytes(ys) == True{} : Bool}) -> {Sp.is_bytes(List.append(&2, U32, xs, ys)) == True{} : Bool}:
  match xs:
    case Nil{}:
      hy
    case Con{+x, +t}:
      Arr.BP.and.mk(U32.is_lt(x, 256), Sp.is_bytes(List.append(&2, U32, t, ys)), Arr.BP.and.l(U32.is_lt(x, 256), Sp.is_bytes(t), hx), isb.app(t, ys, Arr.BP.and.r(U32.is_lt(x, 256), Sp.is_bytes(t), hx), hy))

def isb.one(+x: U32, +h: {U32.is_lt(x, 256) == True{} : Bool}) -> {Sp.is_bytes([x]) == True{} : Bool}:
  Arr.BP.and.mk(U32.is_lt(x, 256), True{}, h, {==})

def isb.at(+xs: List<&2, U32>, +i: Nat, +h: {Sp.is_bytes(xs) == True{} : Bool}) -> {U32.is_lt(Sp.at(xs, i), 256) == True{} : Bool}:
  match xs i:
    case Nil{} _:
      {==}
    case Con{+x, +t} 0n:
      Arr.BP.and.l(U32.is_lt(x, 256), Sp.is_bytes(t), h)
    case Con{+x, +t} 1n+(+p):
      isb.at(t, p, Arr.BP.and.r(U32.is_lt(x, 256), Sp.is_bytes(t), h))

def isb.copy(l: Nat, +out: List<&2, U32>, +d: Nat, +h: {Sp.is_bytes(out) == True{} : Bool}) -> {Sp.is_bytes(Sp.copy(l, out, d)) == True{} : Bool}:
  match l:
    case 0n:
      h
    case 1n+(+k):
      +a = Sp.at(out, Nat.sub(List.length(&2, U32, out), d))
      isb.copy(k, List.append(&2, U32, out, [a]), d, isb.app(out, [a], h, isb.one(a, isb.at(out, Nat.sub(List.length(&2, U32, out), d), h))))

def isb.eq(+a: List<&2, U32>, +b: List<&2, U32>, +e: {a == b : List<&2, U32>}, +h: {Sp.is_bytes(b) == True{} : Bool}) -> {Sp.is_bytes(a) == True{} : Bool}:
  Equal.trans(Bool, Sp.is_bytes(a), Sp.is_bytes(b), True{}, Equal.cong(List<&2, U32>, Bool, l => Sp.is_bytes(l), a, b, e), h)

def codes.ib(fu: Nat, +ll: List<&2, U32>, +dl: List<&2, U32>, +out: List<&2, U32>, +bits: List<&2, Bool>, +out2: List<&2, U32>, +rest: List<&2, Bool>, +kd: Sp.Codes<ll, dl, out, bits, out2, rest>, +hf: {Nat.is_lt(C6.csz(ll, dl, out, bits, out2, rest, kd), fu) == True{} : Bool}, +hb: {Sp.is_bytes(out) == True{} : Bool}) -> {Sp.is_bytes(out2) == True{} : Bool}:
  match fu kd:
    case 0n kd:
      Nt.nolt0({Sp.is_bytes(out2) == True{} : Bool}, C6.csz(ll, dl, out, bits, out2, rest, kd), hf)
    case 1n+(+u) Sp.Stop{+s, +ho}:
      isb.eq(out2, out, Equal.sym(List<&2, U32>, out, out2, ho), hb)
    case 1n+(+u) Sp.Lit{+x, +b1, +s, +hx, +k}:
      codes.ib(u, ll, dl, List.append(&2, U32, out, [x]), b1, out2, rest, k, hf, isb.app(out, [x], hb, isb.one(x, hx)))
    case 1n+(+u) Sp.Ref{+c, +b1, +s, +e, +b2, +eb, +hc, +dc, +b3, +ds, +hd, +f, +b4, +fb, +hr, +k}:
      codes.ib(u, ll, dl, Sp.copy(U32.to_nat(Sp.length(c, e)), out, U32.to_nat(Sp.distance(dc, f))), b4, out2, rest, k, hf, isb.copy(U32.to_nat(Sp.length(c, e)), out, U32.to_nat(Sp.distance(dc, f)), hb))

def codes.ib0(+ll: List<&2, U32>, +dl: List<&2, U32>, +out: List<&2, U32>, +bits: List<&2, Bool>, +out2: List<&2, U32>, +rest: List<&2, Bool>, +kd: Sp.Codes<ll, dl, out, bits, out2, rest>, +hb: {Sp.is_bytes(out) == True{} : Bool}) -> {Sp.is_bytes(out2) == True{} : Bool}:
  codes.ib(1n+C6.csz(ll, dl, out, bits, out2, rest, kd), ll, dl, out, bits, out2, rest, kd, Nt.lt.self(C6.csz(ll, dl, out, bits, out2, rest, kd)), hb)

def block.ib(+out: List<&2, U32>, +bits: List<&2, Bool>, +out2: List<&2, U32>, +rest: List<&2, Bool>, +blk: Sp.Block<out, bits, out2, rest>, +hb: {Sp.is_bytes(out) == True{} : Bool}) -> {Sp.is_bytes(out2) == True{} : Bool}:
  match blk:
    case Sp.Stored{+b1, +t, +pad, +b2, +hp, +hpl, +ha, +len, +b3, +l, +nlen, +b4, +nl, +hn, +ys, +hyb, +hyl, +hy, +ho}:
      isb.eq(out2, List.append(&2, U32, out, ys), ho, isb.app(out, ys, hb, hyb))
    case Sp.Fixed{+b1, +t, +k}:
      codes.ib0(Sp.FIXED_LL(), Sp.FIXED_DL(), out, b1, out2, rest, k, hb)
    case Sp.Dynamic{+b1, +t, +hlit, +b2, +h1, +hr, +hdist, +b3, +h2, +hclen, +b4, +h3, +cs, +b5, +h4, +hk, +ls, +b6, +h5, +hn, +hl, +hd, +k}:
      +N = U32.to_nat((hlit + 257 : U32))
      codes.ib0(List.take(&2, U32, ls, N), List.drop(&2, U32, ls, N), out, b6, out2, rest, k, hb)

def blocks.ib(fu: Nat, +out: List<&2, U32>, +bits: List<&2, Bool>, +out2: List<&2, U32>, +rest: List<&2, Bool>, +kd: Sp.Blocks<out, bits, out2, rest>, +hf: {Nat.is_lt(C11.bsz(out, bits, out2, rest, kd), fu) == True{} : Bool}, +hb: {Sp.is_bytes(out) == True{} : Bool}) -> {Sp.is_bytes(out2) == True{} : Bool}:
  match fu kd:
    case 0n kd:
      Nt.nolt0({Sp.is_bytes(out2) == True{} : Bool}, C11.bsz(out, bits, out2, rest, kd), hf)
    case 1n+(+u) Sp.Last{+b1, +f, +blk}:
      block.ib(out, b1, out2, rest, blk, hb)
    case 1n+(+u) Sp.More{+b1, +f, +mid, +b2, +blk, +k}:
      blocks.ib(u, mid, b2, out2, rest, k, hf, block.ib(out, b1, mid, b2, blk, hb))

# bytes are left as they are
def bytes.id(+xs: List<&2, U32>, +h: {Sp.is_bytes(xs) == True{} : Bool}) -> {BL.bytes(xs) == xs : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +e1 = Nt.M255(x, Arr.BP.and.l(U32.is_lt(x, 256), Sp.is_bytes(t), h))
      +e2 = bytes.id(t, Arr.BP.and.r(U32.is_lt(x, 256), Sp.is_bytes(t), h))
      Equal.trans(List<&2, U32>, Con{BL.byte(x), BL.bytes(t)}, Con{x, BL.bytes(t)}, Con{x, t}, Equal.cong(U32, List<&2, U32>, z => Con{z, BL.bytes(t)}, BL.byte(x), x, e1), Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{x, z}, BL.bytes(t), t, e2))
