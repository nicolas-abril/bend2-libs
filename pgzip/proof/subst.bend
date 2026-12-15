# History replacement (PAR-PLAN.md, lemma 3): SPEC never looks at the
# values of the output so far. A literal checks only its own symbol, a
# stored block only its own bytes, and a copy moves elements without
# reading them, so copy commutes with any substitution that fixes bytes
# (copy.nat). Here the substitution is rmap(w): marker 256 + k stands for
# w[k], bytes for themselves.
# - mk (markers to window): a derivation after m is one after rmap(w, m),
#   its output rmap(w, m2);
# - sb (window to markers): a derivation after o = rmap(w, m) is one after
#   m, whose output stands for the original one. Its output is computed
#   from the derivation (cout, blout, bout, rout), so no lemma has to
#   take a result apart.
import Base
import ../../deflate/SPEC.bend as S
import ../specx.bend as X
import ./lst.bend as Ls
import ./sz.bend as Z
import ./run.bend as Rn
import ./pext.bend as Pe
import ../../proof-kit/array.bend as Arr

# Lists
# -----

def rmap.app(+w: List<&2, U32>, +a: List<&2, U32>, +b: List<&2, U32>) -> {X.rmap(w, List.append(&2, U32, a, b)) == List.append(&2, U32, X.rmap(w, a), X.rmap(w, b)) : List<&2, U32>}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{X.res(w, x), z}, X.rmap(w, List.append(&2, U32, t, b)), List.append(&2, U32, X.rmap(w, t), X.rmap(w, b)), rmap.app(w, t, b))

def rmap.len(+w: List<&2, U32>, +a: List<&2, U32>) -> {List.length(&2, U32, X.rmap(w, a)) == List.length(&2, U32, a) : Nat}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, X.rmap(w, t)), List.length(&2, U32, t), rmap.len(w, t))

def rmap.at(+w: List<&2, U32>, +a: List<&2, U32>, +i: Nat) -> {S.at(X.rmap(w, a), i) == X.res(w, S.at(a, i)) : U32}:
  match a i:
    case Nil{} i:
      {==}
    case Con{+x, +t} 0n:
      {==}
    case Con{+x, +t} 1n+(+p):
      rmap.at(w, t, p)

def res.byte(+w: List<&2, U32>, +x: U32, +hx: {U32.is_lt(x, 256) == True{} : Bool}) -> {X.res(w, x) == x : U32}:
  +e = Equal.sym(Bool, U32.is_lt(x, 256), True{}, hx)
  %e : {X.res.if(w, x, _) == x : U32}
  {==}

def rmap.bytes(+w: List<&2, U32>, +ys: List<&2, U32>, +h: {S.is_bytes(ys) == True{} : Bool}) -> {X.rmap(w, ys) == ys : List<&2, U32>}:
  match ys:
    case Nil{}:
      {==}
    case Con{+y, +t}:
      +h1 = Arr.BP.and.l(U32.is_lt(y, 256), S.is_bytes(t), h)
      +h2 = Arr.BP.and.r(U32.is_lt(y, 256), S.is_bytes(t), h)
      Equal.trans(List<&2, U32>, Con{X.res(w, y), X.rmap(w, t)}, Con{y, X.rmap(w, t)}, Con{y, t},
        Equal.cong(U32, List<&2, U32>, z => Con{z, X.rmap(w, t)}, X.res(w, y), y, res.byte(w, y, h1)),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{y, z}, X.rmap(w, t), t, rmap.bytes(w, t, h2)))

# rmap(w, m ++ [x]) = rmap(w, m) ++ [x] for a byte x
def rmap.snoc(+w: List<&2, U32>, +m: List<&2, U32>, +x: U32, +hx: {U32.is_lt(x, 256) == True{} : Bool}) -> {X.rmap(w, List.append(&2, U32, m, [x])) == List.append(&2, U32, X.rmap(w, m), [x]) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, X.rmap(w, List.append(&2, U32, m, [x])), List.append(&2, U32, X.rmap(w, m), [X.res(w, x)]), List.append(&2, U32, X.rmap(w, m), [x]),
    rmap.app(w, m, [x]),
    Equal.cong(U32, List<&2, U32>, z => List.append(&2, U32, X.rmap(w, m), [z]), X.res(w, x), x, res.byte(w, x, hx)))

# copy commutes with rmap
def copy.nat(l: Nat, +w: List<&2, U32>, +o: List<&2, U32>, +d: Nat) -> {X.rmap(w, S.copy(l, o, d)) == S.copy(l, X.rmap(w, o), d) : List<&2, U32>}:
  match l:
    case 0n:
      {==}
    case 1n+(+k):
      +a = S.at(o, Nat.sub(List.length(&2, U32, o), d))
      +r = X.rmap(w, o)
      +ea = Equal.trans(U32, S.at(r, Nat.sub(List.length(&2, U32, r), d)), S.at(r, Nat.sub(List.length(&2, U32, o), d)), X.res(w, a),
        Equal.cong(Nat, U32, z => S.at(r, Nat.sub(z, d)), List.length(&2, U32, r), List.length(&2, U32, o), rmap.len(w, o)),
        rmap.at(w, o, Nat.sub(List.length(&2, U32, o), d)))
      Equal.trans(List<&2, U32>, X.rmap(w, S.copy(k, List.append(&2, U32, o, [a]), d)), S.copy(k, X.rmap(w, List.append(&2, U32, o, [a])), d), S.copy(k, List.append(&2, U32, r, [S.at(r, Nat.sub(List.length(&2, U32, r), d))]), d),
        copy.nat(k, w, List.append(&2, U32, o, [a]), d),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => S.copy(k, z, d), X.rmap(w, List.append(&2, U32, o, [a])), List.append(&2, U32, r, [S.at(r, Nat.sub(List.length(&2, U32, r), d))]),
          Equal.trans(List<&2, U32>, X.rmap(w, List.append(&2, U32, o, [a])), List.append(&2, U32, r, [X.res(w, a)]), List.append(&2, U32, r, [S.at(r, Nat.sub(List.length(&2, U32, r), d))]),
            rmap.app(w, o, [a]),
            Equal.cong(U32, List<&2, U32>, z => List.append(&2, U32, r, [z]), X.res(w, a), S.at(r, Nat.sub(List.length(&2, U32, r), d)), Equal.sym(U32, S.at(r, Nat.sub(List.length(&2, U32, r), d)), X.res(w, a), ea)))))

def le.eq(+d: Nat, +a: Nat, +b: Nat, +e: {a == b : Nat}, +h: {Nat.is_le(d, a) == True{} : Bool}) -> {Nat.is_le(d, b) == True{} : Bool}:
  %e : {Nat.is_le(d, _) == True{} : Bool}
  h

# Markers to window
# -----------------

def codes.mk(fu: Nat, +w: List<&2, U32>, +ll: List<&2, U32>, +dl: List<&2, U32>, +m: List<&2, U32>, +bits: List<&2, Bool>, +m2: List<&2, U32>, +rest: List<&2, Bool>, +kd: S.Codes<ll, dl, m, bits, m2, rest>, +hf: {Nat.is_lt(Z.csz(ll, dl, m, bits, m2, rest, kd), fu) == True{} : Bool}) -> S.Codes<ll, dl, X.rmap(w, m), bits, X.rmap(w, m2), rest>:
  match fu kd:
    case 0n kd:
      Rn.lt0.no(S.Codes<ll, dl, X.rmap(w, m), bits, X.rmap(w, m2), rest>, Z.csz(ll, dl, m, bits, m2, rest, kd), hf)
    case 1n+(+u) S.Stop{+s, +ho}:
      S.Stop{s, Equal.cong(List<&2, U32>, List<&2, U32>, z => X.rmap(w, z), m, m2, ho)}
    case 1n+(+u) S.Lit{+x, +b1, +s, +hx, +k}:
      +mx = List.append(&2, U32, m, [x])
      S.Lit{x, b1, s, hx, Pe.cast.codes(ll, dl, List.append(&2, U32, X.rmap(w, m), [x]), X.rmap(w, mx), b1, X.rmap(w, m2), rest, rmap.snoc(w, m, x, hx), codes.mk(u, w, ll, dl, mx, b1, m2, rest, k, hf))}
    case 1n+(+u) S.Ref{+c, +b1, +s, +e, +b2, +eb, +hc, +dc, +b3, +ds, +hd, +f, +b4, +fb, +hr, +k}:
      +L = U32.to_nat(S.length(c, e))
      +D = U32.to_nat(S.distance(dc, f))
      +mc = S.copy(L, m, D)
      S.Ref{c, b1, s, e, b2, eb, hc, dc, b3, ds, hd, f, b4, fb, le.eq(D, List.length(&2, U32, m), List.length(&2, U32, X.rmap(w, m)), Equal.sym(Nat, List.length(&2, U32, X.rmap(w, m)), List.length(&2, U32, m), rmap.len(w, m)), hr), Pe.cast.codes(ll, dl, S.copy(L, X.rmap(w, m), D), X.rmap(w, mc), b4, X.rmap(w, m2), rest, copy.nat(L, w, m, D), codes.mk(u, w, ll, dl, mc, b4, m2, rest, k, hf))}

def codes.mk0(+w: List<&2, U32>, +ll: List<&2, U32>, +dl: List<&2, U32>, +m: List<&2, U32>, +bits: List<&2, Bool>, +m2: List<&2, U32>, +rest: List<&2, Bool>, +kd: S.Codes<ll, dl, m, bits, m2, rest>) -> S.Codes<ll, dl, X.rmap(w, m), bits, X.rmap(w, m2), rest>:
  codes.mk(1n+Z.csz(ll, dl, m, bits, m2, rest, kd), w, ll, dl, m, bits, m2, rest, kd, Rn.lt.self(Z.csz(ll, dl, m, bits, m2, rest, kd)))

def block.mk(+w: List<&2, U32>, +m: List<&2, U32>, +bits: List<&2, Bool>, +m2: List<&2, U32>, +rest: List<&2, Bool>, +blk: S.Block<m, bits, m2, rest>) -> S.Block<X.rmap(w, m), bits, X.rmap(w, m2), rest>:
  match blk:
    case S.Stored{+b1, +t, +pad, +b2, +hp, +hpl, +ha, +len, +b3, +l, +nlen, +b4, +nl, +hn, +ys, +hyb, +hyl, +hy, +ho}:
      +eo = Equal.trans(List<&2, U32>, X.rmap(w, m2), X.rmap(w, List.append(&2, U32, m, ys)), List.append(&2, U32, X.rmap(w, m), ys),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => X.rmap(w, z), m2, List.append(&2, U32, m, ys), ho),
        Equal.trans(List<&2, U32>, X.rmap(w, List.append(&2, U32, m, ys)), List.append(&2, U32, X.rmap(w, m), X.rmap(w, ys)), List.append(&2, U32, X.rmap(w, m), ys),
          rmap.app(w, m, ys),
          Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, X.rmap(w, m), z), X.rmap(w, ys), ys, rmap.bytes(w, ys, hyb))))
      S.Stored{b1, t, pad, b2, hp, hpl, ha, len, b3, l, nlen, b4, nl, hn, ys, hyb, hyl, hy, eo}
    case S.Fixed{+b1, +t, +k}:
      S.Fixed{b1, t, codes.mk0(w, S.FIXED_LL(), S.FIXED_DL(), m, b1, m2, rest, k)}
    case S.Dynamic{+b1, +t, +hlit, +b2, +h1, +hr, +hdist, +b3, +h2, +hclen, +b4, +h3, +cs, +b5, +h4, +hk, +ls, +b6, +h5, +hn, +hl, +hd, +k}:
      +N = U32.to_nat((hlit + 257 : U32))
      S.Dynamic{b1, t, hlit, b2, h1, hr, hdist, b3, h2, hclen, b4, h3, cs, b5, h4, hk, ls, b6, h5, hn, hl, hd, codes.mk0(w, List.take(&2, U32, ls, N), List.drop(&2, U32, ls, N), m, b6, m2, rest, k)}

def blocks.mk(fu: Nat, +w: List<&2, U32>, +m: List<&2, U32>, +bits: List<&2, Bool>, +m2: List<&2, U32>, +rest: List<&2, Bool>, +kd: S.Blocks<m, bits, m2, rest>, +hf: {Nat.is_lt(Z.bsz(m, bits, m2, rest, kd), fu) == True{} : Bool}) -> S.Blocks<X.rmap(w, m), bits, X.rmap(w, m2), rest>:
  match fu kd:
    case 0n kd:
      Rn.lt0.no(S.Blocks<X.rmap(w, m), bits, X.rmap(w, m2), rest>, Z.bsz(m, bits, m2, rest, kd), hf)
    case 1n+(+u) S.Last{+b1, +f, +blk}:
      S.Last{b1, f, block.mk(w, m, b1, m2, rest, blk)}
    case 1n+(+u) S.More{+b1, +f, +mid, +b2, +blk, +k}:
      S.More{b1, f, X.rmap(w, mid), b2, block.mk(w, m, b1, mid, b2, blk), blocks.mk(u, w, mid, b2, m2, rest, k, hf)}

def blocks.mk0(+w: List<&2, U32>, +m: List<&2, U32>, +bits: List<&2, Bool>, +m2: List<&2, U32>, +rest: List<&2, Bool>, +kd: S.Blocks<m, bits, m2, rest>) -> S.Blocks<X.rmap(w, m), bits, X.rmap(w, m2), rest>:
  blocks.mk(1n+Z.bsz(m, bits, m2, rest, kd), w, m, bits, m2, rest, kd, Rn.lt.self(Z.bsz(m, bits, m2, rest, kd)))

def run.mk(fu: Nat, +w: List<&2, U32>, +m: List<&2, U32>, +bits: List<&2, Bool>, +m2: List<&2, U32>, +rest: List<&2, Bool>, +r: X.Run<m, bits, m2, rest>, +hf: {Nat.is_lt(X.rlen(m, bits, m2, rest, r), fu) == True{} : Bool}) -> X.Run<X.rmap(w, m), bits, X.rmap(w, m2), rest>:
  match fu r:
    case 0n r:
      Rn.lt0.no(X.Run<X.rmap(w, m), bits, X.rmap(w, m2), rest>, X.rlen(m, bits, m2, rest, r), hf)
    case 1n+(+u) X.RNil{+ho, +hb}:
      X.RNil{Equal.cong(List<&2, U32>, List<&2, U32>, z => X.rmap(w, z), m, m2, ho), hb}
    case 1n+(+u) X.RCon{+b1, +f, +mid, +b2, +blk, +k}:
      X.RCon{b1, f, X.rmap(w, mid), b2, block.mk(w, m, b1, mid, b2, blk), run.mk(u, w, mid, b2, m2, rest, k, hf)}

def run.mk0(+w: List<&2, U32>, +m: List<&2, U32>, +bits: List<&2, Bool>, +m2: List<&2, U32>, +rest: List<&2, Bool>, +r: X.Run<m, bits, m2, rest>) -> X.Run<X.rmap(w, m), bits, X.rmap(w, m2), rest>:
  run.mk(1n+X.rlen(m, bits, m2, rest, r), w, m, bits, m2, rest, r, Rn.lt.self(X.rlen(m, bits, m2, rest, r)))

# Window to markers
# -----------------
# the output after m that a derivation after o makes, element for element

def cout(-ll: List<&2, U32>, -dl: List<&2, U32>, -o: List<&2, U32>, -bits: List<&2, Bool>, -o2: List<&2, U32>, -rest: List<&2, Bool>, kd: S.Codes<ll, dl, o, bits, o2, rest>, +m: List<&2, U32>) -> List<&2, U32>:
  match kd:
    case S.Stop{+s, +ho}:
      m
    case S.Lit{+x, +b1, +s, +hx, +k}:
      cout(ll, dl, List.append(&2, U32, o, [x]), b1, o2, rest, k, List.append(&2, U32, m, [x]))
    case S.Ref{+c, +b1, +s, +e, +b2, +eb, +hc, +dc, +b3, +ds, +hd, +f, +b4, +fb, +hr, +k}:
      cout(ll, dl, S.copy(U32.to_nat(S.length(c, e)), o, U32.to_nat(S.distance(dc, f))), b4, o2, rest, k, S.copy(U32.to_nat(S.length(c, e)), m, U32.to_nat(S.distance(dc, f))))

def blout(-o: List<&2, U32>, -bits: List<&2, Bool>, -o2: List<&2, U32>, -rest: List<&2, Bool>, blk: S.Block<o, bits, o2, rest>, +m: List<&2, U32>) -> List<&2, U32>:
  match blk:
    case S.Stored{+b1, +t, +pad, +b2, +hp, +hpl, +ha, +len, +b3, +l, +nlen, +b4, +nl, +hn, +ys, +hyb, +hyl, +hy, +ho}:
      List.append(&2, U32, m, ys)
    case S.Fixed{+b1, +t, +k}:
      cout(S.FIXED_LL(), S.FIXED_DL(), o, b1, o2, rest, k, m)
    case S.Dynamic{+b1, +t, +hlit, +b2, +h1, +hr, +hdist, +b3, +h2, +hclen, +b4, +h3, +cs, +b5, +h4, +hk, +ls, +b6, +h5, +hn, +hl, +hd, +k}:
      cout(List.take(&2, U32, ls, U32.to_nat((hlit + 257 : U32))), List.drop(&2, U32, ls, U32.to_nat((hlit + 257 : U32))), o, b6, o2, rest, k, m)

def bout(-o: List<&2, U32>, -bits: List<&2, Bool>, -o2: List<&2, U32>, -rest: List<&2, Bool>, kd: S.Blocks<o, bits, o2, rest>, +m: List<&2, U32>) -> List<&2, U32>:
  match kd:
    case S.Last{+b1, +f, +blk}:
      blout(o, b1, o2, rest, blk, m)
    case S.More{+b1, +f, +mid, +b2, +blk, +k}:
      bout(mid, b2, o2, rest, k, blout(o, b1, mid, b2, blk, m))

def rout(-o: List<&2, U32>, -bits: List<&2, Bool>, -o2: List<&2, U32>, -rest: List<&2, Bool>, r: X.Run<o, bits, o2, rest>, +m: List<&2, U32>) -> List<&2, U32>:
  match r:
    case X.RNil{+ho, +hb}:
      m
    case X.RCon{+b1, +f, +mid, +b2, +blk, +k}:
      rout(mid, b2, o2, rest, k, blout(o, b1, mid, b2, blk, m))

# rmap(w, m) == o gives rmap(w, m ++ [x]) == o ++ [x] and the same for a copy
def eo.snoc(+w: List<&2, U32>, +m: List<&2, U32>, +o: List<&2, U32>, +eo: {X.rmap(w, m) == o : List<&2, U32>}, +x: U32, +hx: {U32.is_lt(x, 256) == True{} : Bool}) -> {X.rmap(w, List.append(&2, U32, m, [x])) == List.append(&2, U32, o, [x]) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, X.rmap(w, List.append(&2, U32, m, [x])), List.append(&2, U32, X.rmap(w, m), [x]), List.append(&2, U32, o, [x]), rmap.snoc(w, m, x, hx), Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, [x]), X.rmap(w, m), o, eo))

def eo.copy(+w: List<&2, U32>, +m: List<&2, U32>, +o: List<&2, U32>, +eo: {X.rmap(w, m) == o : List<&2, U32>}, +L: Nat, +D: Nat) -> {X.rmap(w, S.copy(L, m, D)) == S.copy(L, o, D) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, X.rmap(w, S.copy(L, m, D)), S.copy(L, X.rmap(w, m), D), S.copy(L, o, D), copy.nat(L, w, m, D), Equal.cong(List<&2, U32>, List<&2, U32>, z => S.copy(L, z, D), X.rmap(w, m), o, eo))

def eo.len(+w: List<&2, U32>, +m: List<&2, U32>, +o: List<&2, U32>, +eo: {X.rmap(w, m) == o : List<&2, U32>}) -> {List.length(&2, U32, o) == List.length(&2, U32, m) : Nat}:
  Equal.trans(Nat, List.length(&2, U32, o), List.length(&2, U32, X.rmap(w, m)), List.length(&2, U32, m), Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, z), o, X.rmap(w, m), Equal.sym(List<&2, U32>, X.rmap(w, m), o, eo)), rmap.len(w, m))

def codes.sbk(fu: Nat, +w: List<&2, U32>, +ll: List<&2, U32>, +dl: List<&2, U32>, +m: List<&2, U32>, +o: List<&2, U32>, +eo: {X.rmap(w, m) == o : List<&2, U32>}, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +kd: S.Codes<ll, dl, o, bits, o2, rest>, +hf: {Nat.is_lt(Z.csz(ll, dl, o, bits, o2, rest, kd), fu) == True{} : Bool}) -> S.Codes<ll, dl, m, bits, cout(ll, dl, o, bits, o2, rest, kd, m), rest>:
  match fu kd:
    case 0n kd:
      Rn.lt0.no(S.Codes<ll, dl, m, bits, cout(ll, dl, o, bits, o2, rest, kd, m), rest>, Z.csz(ll, dl, o, bits, o2, rest, kd), hf)
    case 1n+(+u) S.Stop{+s, +ho}:
      S.Stop{s, {==}}
    case 1n+(+u) S.Lit{+x, +b1, +s, +hx, +k}:
      S.Lit{x, b1, s, hx, codes.sbk(u, w, ll, dl, List.append(&2, U32, m, [x]), List.append(&2, U32, o, [x]), eo.snoc(w, m, o, eo, x, hx), b1, o2, rest, k, hf)}
    case 1n+(+u) S.Ref{+c, +b1, +s, +e, +b2, +eb, +hc, +dc, +b3, +ds, +hd, +f, +b4, +fb, +hr, +k}:
      +L = U32.to_nat(S.length(c, e))
      +D = U32.to_nat(S.distance(dc, f))
      S.Ref{c, b1, s, e, b2, eb, hc, dc, b3, ds, hd, f, b4, fb, le.eq(D, List.length(&2, U32, o), List.length(&2, U32, m), eo.len(w, m, o, eo), hr), codes.sbk(u, w, ll, dl, S.copy(L, m, D), S.copy(L, o, D), eo.copy(w, m, o, eo, L, D), b4, o2, rest, k, hf)}

def codes.sbe(fu: Nat, +w: List<&2, U32>, +ll: List<&2, U32>, +dl: List<&2, U32>, +m: List<&2, U32>, +o: List<&2, U32>, +eo: {X.rmap(w, m) == o : List<&2, U32>}, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +kd: S.Codes<ll, dl, o, bits, o2, rest>, +hf: {Nat.is_lt(Z.csz(ll, dl, o, bits, o2, rest, kd), fu) == True{} : Bool}) -> {X.rmap(w, cout(ll, dl, o, bits, o2, rest, kd, m)) == o2 : List<&2, U32>}:
  match fu kd:
    case 0n kd:
      Rn.lt0.no({X.rmap(w, cout(ll, dl, o, bits, o2, rest, kd, m)) == o2 : List<&2, U32>}, Z.csz(ll, dl, o, bits, o2, rest, kd), hf)
    case 1n+(+u) S.Stop{+s, +ho}:
      Equal.trans(List<&2, U32>, X.rmap(w, m), o, o2, eo, ho)
    case 1n+(+u) S.Lit{+x, +b1, +s, +hx, +k}:
      codes.sbe(u, w, ll, dl, List.append(&2, U32, m, [x]), List.append(&2, U32, o, [x]), eo.snoc(w, m, o, eo, x, hx), b1, o2, rest, k, hf)
    case 1n+(+u) S.Ref{+c, +b1, +s, +e, +b2, +eb, +hc, +dc, +b3, +ds, +hd, +f, +b4, +fb, +hr, +k}:
      +L = U32.to_nat(S.length(c, e))
      +D = U32.to_nat(S.distance(dc, f))
      codes.sbe(u, w, ll, dl, S.copy(L, m, D), S.copy(L, o, D), eo.copy(w, m, o, eo, L, D), b4, o2, rest, k, hf)

def block.sbk(+w: List<&2, U32>, +m: List<&2, U32>, +o: List<&2, U32>, +eo: {X.rmap(w, m) == o : List<&2, U32>}, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +blk: S.Block<o, bits, o2, rest>) -> S.Block<m, bits, blout(o, bits, o2, rest, blk, m), rest>:
  match blk:
    case S.Stored{+b1, +t, +pad, +b2, +hp, +hpl, +ha, +len, +b3, +l, +nlen, +b4, +nl, +hn, +ys, +hyb, +hyl, +hy, +ho}:
      S.Stored{b1, t, pad, b2, hp, hpl, ha, len, b3, l, nlen, b4, nl, hn, ys, hyb, hyl, hy, {==}}
    case S.Fixed{+b1, +t, +k}:
      S.Fixed{b1, t, codes.sbk(1n+Z.csz(S.FIXED_LL(), S.FIXED_DL(), o, b1, o2, rest, k), w, S.FIXED_LL(), S.FIXED_DL(), m, o, eo, b1, o2, rest, k, Rn.lt.self(Z.csz(S.FIXED_LL(), S.FIXED_DL(), o, b1, o2, rest, k)))}
    case S.Dynamic{+b1, +t, +hlit, +b2, +h1, +hr, +hdist, +b3, +h2, +hclen, +b4, +h3, +cs, +b5, +h4, +hk, +ls, +b6, +h5, +hn, +hl, +hd, +k}:
      +N = U32.to_nat((hlit + 257 : U32))
      +LL = List.take(&2, U32, ls, N)
      +DL = List.drop(&2, U32, ls, N)
      S.Dynamic{b1, t, hlit, b2, h1, hr, hdist, b3, h2, hclen, b4, h3, cs, b5, h4, hk, ls, b6, h5, hn, hl, hd, codes.sbk(1n+Z.csz(LL, DL, o, b6, o2, rest, k), w, LL, DL, m, o, eo, b6, o2, rest, k, Rn.lt.self(Z.csz(LL, DL, o, b6, o2, rest, k)))}

def block.sbe(+w: List<&2, U32>, +m: List<&2, U32>, +o: List<&2, U32>, +eo: {X.rmap(w, m) == o : List<&2, U32>}, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +blk: S.Block<o, bits, o2, rest>) -> {X.rmap(w, blout(o, bits, o2, rest, blk, m)) == o2 : List<&2, U32>}:
  match blk:
    case S.Stored{+b1, +t, +pad, +b2, +hp, +hpl, +ha, +len, +b3, +l, +nlen, +b4, +nl, +hn, +ys, +hyb, +hyl, +hy, +ho}:
      Equal.trans(List<&2, U32>, X.rmap(w, List.append(&2, U32, m, ys)), List.append(&2, U32, X.rmap(w, m), X.rmap(w, ys)), o2,
        rmap.app(w, m, ys),
        Equal.trans(List<&2, U32>, List.append(&2, U32, X.rmap(w, m), X.rmap(w, ys)), List.append(&2, U32, o, ys), o2,
          Equal.trans(List<&2, U32>, List.append(&2, U32, X.rmap(w, m), X.rmap(w, ys)), List.append(&2, U32, o, X.rmap(w, ys)), List.append(&2, U32, o, ys),
            Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, X.rmap(w, ys)), X.rmap(w, m), o, eo),
            Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, o, z), X.rmap(w, ys), ys, rmap.bytes(w, ys, hyb))),
          Equal.sym(List<&2, U32>, o2, List.append(&2, U32, o, ys), ho)))
    case S.Fixed{+b1, +t, +k}:
      codes.sbe(1n+Z.csz(S.FIXED_LL(), S.FIXED_DL(), o, b1, o2, rest, k), w, S.FIXED_LL(), S.FIXED_DL(), m, o, eo, b1, o2, rest, k, Rn.lt.self(Z.csz(S.FIXED_LL(), S.FIXED_DL(), o, b1, o2, rest, k)))
    case S.Dynamic{+b1, +t, +hlit, +b2, +h1, +hr, +hdist, +b3, +h2, +hclen, +b4, +h3, +cs, +b5, +h4, +hk, +ls, +b6, +h5, +hn, +hl, +hd, +k}:
      +N = U32.to_nat((hlit + 257 : U32))
      +LL = List.take(&2, U32, ls, N)
      +DL = List.drop(&2, U32, ls, N)
      codes.sbe(1n+Z.csz(LL, DL, o, b6, o2, rest, k), w, LL, DL, m, o, eo, b6, o2, rest, k, Rn.lt.self(Z.csz(LL, DL, o, b6, o2, rest, k)))

def blocks.sbk(fu: Nat, +w: List<&2, U32>, +m: List<&2, U32>, +o: List<&2, U32>, +eo: {X.rmap(w, m) == o : List<&2, U32>}, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +kd: S.Blocks<o, bits, o2, rest>, +hf: {Nat.is_lt(Z.bsz(o, bits, o2, rest, kd), fu) == True{} : Bool}) -> S.Blocks<m, bits, bout(o, bits, o2, rest, kd, m), rest>:
  match fu kd:
    case 0n kd:
      Rn.lt0.no(S.Blocks<m, bits, bout(o, bits, o2, rest, kd, m), rest>, Z.bsz(o, bits, o2, rest, kd), hf)
    case 1n+(+u) S.Last{+b1, +f, +blk}:
      S.Last{b1, f, block.sbk(w, m, o, eo, b1, o2, rest, blk)}
    case 1n+(+u) S.More{+b1, +f, +mid, +b2, +blk, +k}:
      +m1 = blout(o, b1, mid, b2, blk, m)
      S.More{b1, f, m1, b2, block.sbk(w, m, o, eo, b1, mid, b2, blk), blocks.sbk(u, w, m1, mid, block.sbe(w, m, o, eo, b1, mid, b2, blk), b2, o2, rest, k, hf)}

def blocks.sbe(fu: Nat, +w: List<&2, U32>, +m: List<&2, U32>, +o: List<&2, U32>, +eo: {X.rmap(w, m) == o : List<&2, U32>}, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +kd: S.Blocks<o, bits, o2, rest>, +hf: {Nat.is_lt(Z.bsz(o, bits, o2, rest, kd), fu) == True{} : Bool}) -> {X.rmap(w, bout(o, bits, o2, rest, kd, m)) == o2 : List<&2, U32>}:
  match fu kd:
    case 0n kd:
      Rn.lt0.no({X.rmap(w, bout(o, bits, o2, rest, kd, m)) == o2 : List<&2, U32>}, Z.bsz(o, bits, o2, rest, kd), hf)
    case 1n+(+u) S.Last{+b1, +f, +blk}:
      block.sbe(w, m, o, eo, b1, o2, rest, blk)
    case 1n+(+u) S.More{+b1, +f, +mid, +b2, +blk, +k}:
      blocks.sbe(u, w, blout(o, b1, mid, b2, blk, m), mid, block.sbe(w, m, o, eo, b1, mid, b2, blk), b2, o2, rest, k, hf)

def run.sbk(fu: Nat, +w: List<&2, U32>, +m: List<&2, U32>, +o: List<&2, U32>, +eo: {X.rmap(w, m) == o : List<&2, U32>}, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +r: X.Run<o, bits, o2, rest>, +hf: {Nat.is_lt(X.rlen(o, bits, o2, rest, r), fu) == True{} : Bool}) -> X.Run<m, bits, rout(o, bits, o2, rest, r, m), rest>:
  match fu r:
    case 0n r:
      Rn.lt0.no(X.Run<m, bits, rout(o, bits, o2, rest, r, m), rest>, X.rlen(o, bits, o2, rest, r), hf)
    case 1n+(+u) X.RNil{+ho, +hb}:
      X.RNil{{==}, hb}
    case 1n+(+u) X.RCon{+b1, +f, +mid, +b2, +blk, +k}:
      +m1 = blout(o, b1, mid, b2, blk, m)
      X.RCon{b1, f, m1, b2, block.sbk(w, m, o, eo, b1, mid, b2, blk), run.sbk(u, w, m1, mid, block.sbe(w, m, o, eo, b1, mid, b2, blk), b2, o2, rest, k, hf)}

def run.sbe(fu: Nat, +w: List<&2, U32>, +m: List<&2, U32>, +o: List<&2, U32>, +eo: {X.rmap(w, m) == o : List<&2, U32>}, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +r: X.Run<o, bits, o2, rest>, +hf: {Nat.is_lt(X.rlen(o, bits, o2, rest, r), fu) == True{} : Bool}) -> {X.rmap(w, rout(o, bits, o2, rest, r, m)) == o2 : List<&2, U32>}:
  match fu r:
    case 0n r:
      Rn.lt0.no({X.rmap(w, rout(o, bits, o2, rest, r, m)) == o2 : List<&2, U32>}, X.rlen(o, bits, o2, rest, r), hf)
    case 1n+(+u) X.RNil{+ho, +hb}:
      Equal.trans(List<&2, U32>, X.rmap(w, m), o, o2, eo, ho)
    case 1n+(+u) X.RCon{+b1, +f, +mid, +b2, +blk, +k}:
      run.sbe(u, w, blout(o, b1, mid, b2, blk, m), mid, block.sbe(w, m, o, eo, b1, mid, b2, blk), b2, o2, rest, k, hf)

def blocks.sb(+w: List<&2, U32>, +m: List<&2, U32>, +o: List<&2, U32>, +eo: {X.rmap(w, m) == o : List<&2, U32>}, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +kd: S.Blocks<o, bits, o2, rest>) -> X.SubB<w, m, bits, o2, rest>:
  X.SubB{bout(o, bits, o2, rest, kd, m), blocks.sbk(1n+Z.bsz(o, bits, o2, rest, kd), w, m, o, eo, bits, o2, rest, kd, Rn.lt.self(Z.bsz(o, bits, o2, rest, kd))), blocks.sbe(1n+Z.bsz(o, bits, o2, rest, kd), w, m, o, eo, bits, o2, rest, kd, Rn.lt.self(Z.bsz(o, bits, o2, rest, kd)))}

def run.sb(+w: List<&2, U32>, +m: List<&2, U32>, +o: List<&2, U32>, +eo: {X.rmap(w, m) == o : List<&2, U32>}, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +r: X.Run<o, bits, o2, rest>) -> X.SubR<w, m, bits, o2, rest>:
  X.SubR{rout(o, bits, o2, rest, r, m), run.sbk(1n+X.rlen(o, bits, o2, rest, r), w, m, o, eo, bits, o2, rest, r, Rn.lt.self(X.rlen(o, bits, o2, rest, r))), run.sbe(1n+X.rlen(o, bits, o2, rest, r), w, m, o, eo, bits, o2, rest, r, Rn.lt.self(X.rlen(o, bits, o2, rest, r)))}
