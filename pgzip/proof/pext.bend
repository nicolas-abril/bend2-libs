# Prefix extension (PAR-PLAN.md, lemma 2, forward): SPEC checks a distance
# only against the output so far and copy reads only its last d elements,
# so a derivation after the output o is one after h ++ o, for any h, with
# h before its output too. And a derivation only appends to its output
# (grow).
import Base
import ../../deflate/SPEC.bend as S
import ../specx.bend as X
import ./lst.bend as Ls
import ./sz.bend as Z
import ./run.bend as Rn

# casts along an equation of the output before
def cast.codes(+ll: List<&2, U32>, +dl: List<&2, U32>, +a: List<&2, U32>, +b: List<&2, U32>, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +e: {b == a : List<&2, U32>}, +k: S.Codes<ll, dl, b, bits, o2, rest>) -> S.Codes<ll, dl, a, bits, o2, rest>:
  %e : S.Codes<ll, dl, _, bits, o2, rest>
  k

# d <= |o| gives d <= |h ++ o|
def le.pre(+d: Nat, +h: List<&2, U32>, +o: List<&2, U32>, +hr: {Nat.is_le(d, List.length(&2, U32, o)) == True{} : Bool}) -> {Nat.is_le(d, List.length(&2, U32, List.append(&2, U32, h, o))) == True{} : Bool}:
  +e = Equal.sym(Nat, List.length(&2, U32, List.append(&2, U32, h, o)), Nat.add(List.length(&2, U32, h), List.length(&2, U32, o)), Ls.len.app(h, o))
  %e : {Nat.is_le(d, _) == True{} : Bool}
  Ls.le.trans(d, List.length(&2, U32, o), Nat.add(List.length(&2, U32, h), List.length(&2, U32, o)), hr, Ls.le.addl(List.length(&2, U32, h), List.length(&2, U32, o)))

# Prefix extension
# ----------------

def codes.ext(fu: Nat, +h: List<&2, U32>, +ll: List<&2, U32>, +dl: List<&2, U32>, +o: List<&2, U32>, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +kd: S.Codes<ll, dl, o, bits, o2, rest>, +hf: {Nat.is_lt(Z.csz(ll, dl, o, bits, o2, rest, kd), fu) == True{} : Bool}) -> S.Codes<ll, dl, List.append(&2, U32, h, o), bits, List.append(&2, U32, h, o2), rest>:
  match fu kd:
    case 0n kd:
      Rn.lt0.no(S.Codes<ll, dl, List.append(&2, U32, h, o), bits, List.append(&2, U32, h, o2), rest>, Z.csz(ll, dl, o, bits, o2, rest, kd), hf)
    case 1n+(+u) S.Stop{+s, +ho}:
      S.Stop{s, Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, h, z), o, o2, ho)}
    case 1n+(+u) S.Lit{+x, +b1, +s, +hx, +k}:
      +ox = List.append(&2, U32, o, [x])
      S.Lit{x, b1, s, hx, cast.codes(ll, dl, List.append(&2, U32, List.append(&2, U32, h, o), [x]), List.append(&2, U32, h, ox), b1, List.append(&2, U32, h, o2), rest, Equal.sym(List<&2, U32>, List.append(&2, U32, List.append(&2, U32, h, o), [x]), List.append(&2, U32, h, ox), Ls.app.assoc(h, o, [x])), codes.ext(u, h, ll, dl, ox, b1, o2, rest, k, hf))}
    case 1n+(+u) S.Ref{+c, +b1, +s, +e, +b2, +eb, +hc, +dc, +b3, +ds, +hd, +f, +b4, +fb, +hr, +k}:
      +L = U32.to_nat(S.length(c, e))
      +D = U32.to_nat(S.distance(dc, f))
      +oc = S.copy(L, o, D)
      S.Ref{c, b1, s, e, b2, eb, hc, dc, b3, ds, hd, f, b4, fb, le.pre(D, h, o, hr), cast.codes(ll, dl, S.copy(L, List.append(&2, U32, h, o), D), List.append(&2, U32, h, oc), b4, List.append(&2, U32, h, o2), rest, Equal.sym(List<&2, U32>, S.copy(L, List.append(&2, U32, h, o), D), List.append(&2, U32, h, oc), Ls.copy.ext(L, h, o, D, hr)), codes.ext(u, h, ll, dl, oc, b4, o2, rest, k, hf))}

def codes.ext0(+h: List<&2, U32>, +ll: List<&2, U32>, +dl: List<&2, U32>, +o: List<&2, U32>, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +kd: S.Codes<ll, dl, o, bits, o2, rest>) -> S.Codes<ll, dl, List.append(&2, U32, h, o), bits, List.append(&2, U32, h, o2), rest>:
  codes.ext(1n+Z.csz(ll, dl, o, bits, o2, rest, kd), h, ll, dl, o, bits, o2, rest, kd, Rn.lt.self(Z.csz(ll, dl, o, bits, o2, rest, kd)))

def block.ext(+h: List<&2, U32>, +o: List<&2, U32>, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +blk: S.Block<o, bits, o2, rest>) -> S.Block<List.append(&2, U32, h, o), bits, List.append(&2, U32, h, o2), rest>:
  match blk:
    case S.Stored{+b1, +t, +pad, +b2, +hp, +hpl, +ha, +len, +b3, +l, +nlen, +b4, +nl, +hn, +ys, +hyb, +hyl, +hy, +ho}:
      +eo = Equal.trans(List<&2, U32>, List.append(&2, U32, h, o2), List.append(&2, U32, h, List.append(&2, U32, o, ys)), List.append(&2, U32, List.append(&2, U32, h, o), ys),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, h, z), o2, List.append(&2, U32, o, ys), ho),
        Equal.sym(List<&2, U32>, List.append(&2, U32, List.append(&2, U32, h, o), ys), List.append(&2, U32, h, List.append(&2, U32, o, ys)), Ls.app.assoc(h, o, ys)))
      S.Stored{b1, t, pad, b2, hp, hpl, ha, len, b3, l, nlen, b4, nl, hn, ys, hyb, hyl, hy, eo}
    case S.Fixed{+b1, +t, +k}:
      S.Fixed{b1, t, codes.ext0(h, S.FIXED_LL(), S.FIXED_DL(), o, b1, o2, rest, k)}
    case S.Dynamic{+b1, +t, +hlit, +b2, +h1, +hr, +hdist, +b3, +h2, +hclen, +b4, +h3, +cs, +b5, +h4, +hk, +ls, +b6, +h5, +hn, +hl, +hd, +k}:
      +N = U32.to_nat((hlit + 257 : U32))
      S.Dynamic{b1, t, hlit, b2, h1, hr, hdist, b3, h2, hclen, b4, h3, cs, b5, h4, hk, ls, b6, h5, hn, hl, hd, codes.ext0(h, List.take(&2, U32, ls, N), List.drop(&2, U32, ls, N), o, b6, o2, rest, k)}

def blocks.ext(fu: Nat, +h: List<&2, U32>, +o: List<&2, U32>, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +kd: S.Blocks<o, bits, o2, rest>, +hf: {Nat.is_lt(Z.bsz(o, bits, o2, rest, kd), fu) == True{} : Bool}) -> S.Blocks<List.append(&2, U32, h, o), bits, List.append(&2, U32, h, o2), rest>:
  match fu kd:
    case 0n kd:
      Rn.lt0.no(S.Blocks<List.append(&2, U32, h, o), bits, List.append(&2, U32, h, o2), rest>, Z.bsz(o, bits, o2, rest, kd), hf)
    case 1n+(+u) S.Last{+b1, +f, +blk}:
      S.Last{b1, f, block.ext(h, o, b1, o2, rest, blk)}
    case 1n+(+u) S.More{+b1, +f, +mid, +b2, +blk, +k}:
      S.More{b1, f, List.append(&2, U32, h, mid), b2, block.ext(h, o, b1, mid, b2, blk), blocks.ext(u, h, mid, b2, o2, rest, k, hf)}

def blocks.ext0(+h: List<&2, U32>, +o: List<&2, U32>, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +kd: S.Blocks<o, bits, o2, rest>) -> S.Blocks<List.append(&2, U32, h, o), bits, List.append(&2, U32, h, o2), rest>:
  blocks.ext(1n+Z.bsz(o, bits, o2, rest, kd), h, o, bits, o2, rest, kd, Rn.lt.self(Z.bsz(o, bits, o2, rest, kd)))

def run.ext(fu: Nat, +h: List<&2, U32>, +o: List<&2, U32>, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +r: X.Run<o, bits, o2, rest>, +hf: {Nat.is_lt(X.rlen(o, bits, o2, rest, r), fu) == True{} : Bool}) -> X.Run<List.append(&2, U32, h, o), bits, List.append(&2, U32, h, o2), rest>:
  match fu r:
    case 0n r:
      Rn.lt0.no(X.Run<List.append(&2, U32, h, o), bits, List.append(&2, U32, h, o2), rest>, X.rlen(o, bits, o2, rest, r), hf)
    case 1n+(+u) X.RNil{+ho, +hb}:
      X.RNil{Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, h, z), o, o2, ho), hb}
    case 1n+(+u) X.RCon{+b1, +f, +mid, +b2, +blk, +k}:
      X.RCon{b1, f, List.append(&2, U32, h, mid), b2, block.ext(h, o, b1, mid, b2, blk), run.ext(u, h, mid, b2, o2, rest, k, hf)}

def run.ext0(+h: List<&2, U32>, +o: List<&2, U32>, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +r: X.Run<o, bits, o2, rest>) -> X.Run<List.append(&2, U32, h, o), bits, List.append(&2, U32, h, o2), rest>:
  run.ext(1n+X.rlen(o, bits, o2, rest, r), h, o, bits, o2, rest, r, Rn.lt.self(X.rlen(o, bits, o2, rest, r)))

# Output only grows
# -----------------

def grow.snoc(+o: List<&2, U32>, +x: U32, +o2: List<&2, U32>, g: X.Grow<List.append(&2, U32, o, [x]), o2>) -> X.Grow<o, o2>:
  match g:
    case X.Grow{+y, +e}:
      X.Grow{Con{x, y}, Equal.trans(List<&2, U32>, o2, List.append(&2, U32, List.append(&2, U32, o, [x]), y), List.append(&2, U32, o, Con{x, y}), e, Ls.app.assoc(o, [x], y))}

def grow.app(+o: List<&2, U32>, +t: List<&2, U32>, +o1: List<&2, U32>, +e1: {o1 == List.append(&2, U32, o, t) : List<&2, U32>}, +o2: List<&2, U32>, g: X.Grow<o1, o2>) -> X.Grow<o, o2>:
  match g:
    case X.Grow{+y, +e}:
      X.Grow{List.append(&2, U32, t, y), Equal.trans(List<&2, U32>, o2, List.append(&2, U32, o1, y), List.append(&2, U32, o, List.append(&2, U32, t, y)), e,
        Equal.trans(List<&2, U32>, List.append(&2, U32, o1, y), List.append(&2, U32, List.append(&2, U32, o, t), y), List.append(&2, U32, o, List.append(&2, U32, t, y)),
          Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, y), o1, List.append(&2, U32, o, t), e1),
          Ls.app.assoc(o, t, y)))}

def grow.refl(+o: List<&2, U32>, +o2: List<&2, U32>, +e: {o2 == o : List<&2, U32>}) -> X.Grow<o, o2>:
  X.Grow{[], Equal.trans(List<&2, U32>, o2, o, List.append(&2, U32, o, []), e, Equal.sym(List<&2, U32>, List.append(&2, U32, o, []), o, Ls.app.nil(o)))}

def codes.grow(fu: Nat, +ll: List<&2, U32>, +dl: List<&2, U32>, +o: List<&2, U32>, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +kd: S.Codes<ll, dl, o, bits, o2, rest>, +hf: {Nat.is_lt(Z.csz(ll, dl, o, bits, o2, rest, kd), fu) == True{} : Bool}) -> X.Grow<o, o2>:
  match fu kd:
    case 0n kd:
      Rn.lt0.no(X.Grow<o, o2>, Z.csz(ll, dl, o, bits, o2, rest, kd), hf)
    case 1n+(+u) S.Stop{+s, +ho}:
      grow.refl(o, o2, Equal.sym(List<&2, U32>, o, o2, ho))
    case 1n+(+u) S.Lit{+x, +b1, +s, +hx, +k}:
      grow.snoc(o, x, o2, codes.grow(u, ll, dl, List.append(&2, U32, o, [x]), b1, o2, rest, k, hf))
    case 1n+(+u) S.Ref{+c, +b1, +s, +e, +b2, +eb, +hc, +dc, +b3, +ds, +hd, +f, +b4, +fb, +hr, +k}:
      +L = U32.to_nat(S.length(c, e))
      +D = U32.to_nat(S.distance(dc, f))
      grow.app(o, Ls.copy.tail(L, o, D), S.copy(L, o, D), Ls.copy.app(L, o, D), o2, codes.grow(u, ll, dl, S.copy(L, o, D), b4, o2, rest, k, hf))

def codes.grow0(+ll: List<&2, U32>, +dl: List<&2, U32>, +o: List<&2, U32>, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +kd: S.Codes<ll, dl, o, bits, o2, rest>) -> X.Grow<o, o2>:
  codes.grow(1n+Z.csz(ll, dl, o, bits, o2, rest, kd), ll, dl, o, bits, o2, rest, kd, Rn.lt.self(Z.csz(ll, dl, o, bits, o2, rest, kd)))

def block.grow(+o: List<&2, U32>, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +blk: S.Block<o, bits, o2, rest>) -> X.Grow<o, o2>:
  match blk:
    case S.Stored{+b1, +t, +pad, +b2, +hp, +hpl, +ha, +len, +b3, +l, +nlen, +b4, +nl, +hn, +ys, +hyb, +hyl, +hy, +ho}:
      X.Grow{ys, ho}
    case S.Fixed{+b1, +t, +k}:
      codes.grow0(S.FIXED_LL(), S.FIXED_DL(), o, b1, o2, rest, k)
    case S.Dynamic{+b1, +t, +hlit, +b2, +h1, +hr, +hdist, +b3, +h2, +hclen, +b4, +h3, +cs, +b5, +h4, +hk, +ls, +b6, +h5, +hn, +hl, +hd, +k}:
      +N = U32.to_nat((hlit + 257 : U32))
      codes.grow0(List.take(&2, U32, ls, N), List.drop(&2, U32, ls, N), o, b6, o2, rest, k)

def grow.trans(+a: List<&2, U32>, +b: List<&2, U32>, +c: List<&2, U32>, g1: X.Grow<a, b>, g2: X.Grow<b, c>) -> X.Grow<a, c>:
  match g1:
    case X.Grow{+y, +e}:
      grow.app(a, y, b, e, c, g2)

def blocks.grow(fu: Nat, +o: List<&2, U32>, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +kd: S.Blocks<o, bits, o2, rest>, +hf: {Nat.is_lt(Z.bsz(o, bits, o2, rest, kd), fu) == True{} : Bool}) -> X.Grow<o, o2>:
  match fu kd:
    case 0n kd:
      Rn.lt0.no(X.Grow<o, o2>, Z.bsz(o, bits, o2, rest, kd), hf)
    case 1n+(+u) S.Last{+b1, +f, +blk}:
      block.grow(o, b1, o2, rest, blk)
    case 1n+(+u) S.More{+b1, +f, +mid, +b2, +blk, +k}:
      grow.trans(o, mid, o2, block.grow(o, b1, mid, b2, blk), blocks.grow(u, mid, b2, o2, rest, k, hf))

def blocks.grow0(+o: List<&2, U32>, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +kd: S.Blocks<o, bits, o2, rest>) -> X.Grow<o, o2>:
  blocks.grow(1n+Z.bsz(o, bits, o2, rest, kd), o, bits, o2, rest, kd, Rn.lt.self(Z.bsz(o, bits, o2, rest, kd)))

def run.grow(fu: Nat, +o: List<&2, U32>, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +r: X.Run<o, bits, o2, rest>, +hf: {Nat.is_lt(X.rlen(o, bits, o2, rest, r), fu) == True{} : Bool}) -> X.Grow<o, o2>:
  match fu r:
    case 0n r:
      Rn.lt0.no(X.Grow<o, o2>, X.rlen(o, bits, o2, rest, r), hf)
    case 1n+(+u) X.RNil{+ho, +hb}:
      grow.refl(o, o2, Equal.sym(List<&2, U32>, o, o2, ho))
    case 1n+(+u) X.RCon{+b1, +f, +mid, +b2, +blk, +k}:
      grow.trans(o, mid, o2, block.grow(o, b1, mid, b2, blk), run.grow(u, mid, b2, o2, rest, k, hf))

def run.grow0(+o: List<&2, U32>, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +r: X.Run<o, bits, o2, rest>) -> X.Grow<o, o2>:
  run.grow(1n+X.rlen(o, bits, o2, rest, r), o, bits, o2, rest, r, Rn.lt.self(X.rlen(o, bits, o2, rest, r)))
