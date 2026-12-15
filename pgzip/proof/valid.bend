# What a derivation writes comes from what it was given (PAR-PLAN.md,
# lemmas 4 and 7): literals and stored bytes are bytes, and a copy repeats
# elements already there. So
# - ok: after a history of bytes and valid markers (ok(lo, _): a byte or
#   a marker at or past lo), the output is bytes and valid markers too:
#   a decode after a short window never meets an invalid marker when the
#   real decode is valid;
# - ib: after bytes (a member's empty history), the output is bytes.
# And marks: the markers of a window stand for the window (rmap).
import Base
import ../../deflate/SPEC.bend as S
import ../specx.bend as X
import ./lst.bend as Ls
import ./sz.bend as Z
import ./run.bend as Rn
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

# Valid markers
# -------------

def ok.byte(+lo: U32, +x: U32, +hx: {U32.is_lt(x, 256) == True{} : Bool}) -> {X.ok(lo, x) == True{} : Bool}:
  +e = Equal.sym(Bool, U32.is_lt(x, 256), True{}, hx)
  %e : {Bool.or(_, U32.is_le(lo, x)) == True{} : Bool}
  {==}

def allok.app(+lo: U32, +a: List<&2, U32>, +b: List<&2, U32>, +ha: {X.allok(lo, a) == True{} : Bool}, +hb: {X.allok(lo, b) == True{} : Bool}) -> {X.allok(lo, List.append(&2, U32, a, b)) == True{} : Bool}:
  match a:
    case Nil{}:
      hb
    case Con{+x, +t}:
      Arr.BP.and.mk(X.ok(lo, x), X.allok(lo, List.append(&2, U32, t, b)), Arr.BP.and.l(X.ok(lo, x), X.allok(lo, t), ha), allok.app(lo, t, b, Arr.BP.and.r(X.ok(lo, x), X.allok(lo, t), ha), hb))

def allok.r(+lo: U32, +a: List<&2, U32>, +b: List<&2, U32>, +h: {X.allok(lo, List.append(&2, U32, a, b)) == True{} : Bool}) -> {X.allok(lo, b) == True{} : Bool}:
  match a:
    case Nil{}:
      h
    case Con{+x, +t}:
      allok.r(lo, t, b, Arr.BP.and.r(X.ok(lo, x), X.allok(lo, List.append(&2, U32, t, b)), h))

def allok.at(+lo: U32, +a: List<&2, U32>, +i: Nat, +ha: {X.allok(lo, a) == True{} : Bool}) -> {X.ok(lo, S.at(a, i)) == True{} : Bool}:
  match a i:
    case Nil{} i:
      {==}
    case Con{+x, +t} 0n:
      Arr.BP.and.l(X.ok(lo, x), X.allok(lo, t), ha)
    case Con{+x, +t} 1n+(+p):
      allok.at(lo, t, p, Arr.BP.and.r(X.ok(lo, x), X.allok(lo, t), ha))

def allok.one(+lo: U32, +x: U32, +h: {X.ok(lo, x) == True{} : Bool}) -> {X.allok(lo, [x]) == True{} : Bool}:
  Arr.BP.and.mk(X.ok(lo, x), True{}, h, {==})

def allok.copy(l: Nat, +lo: U32, +o: List<&2, U32>, +d: Nat, +ha: {X.allok(lo, o) == True{} : Bool}) -> {X.allok(lo, S.copy(l, o, d)) == True{} : Bool}:
  match l:
    case 0n:
      ha
    case 1n+(+k):
      +a = S.at(o, Nat.sub(List.length(&2, U32, o), d))
      allok.copy(k, lo, List.append(&2, U32, o, [a]), d, allok.app(lo, o, [a], ha, allok.one(lo, a, allok.at(lo, o, Nat.sub(List.length(&2, U32, o), d), ha))))

def allok.bytes(+lo: U32, +ys: List<&2, U32>, +h: {S.is_bytes(ys) == True{} : Bool}) -> {X.allok(lo, ys) == True{} : Bool}:
  match ys:
    case Nil{}:
      {==}
    case Con{+y, +t}:
      Arr.BP.and.mk(X.ok(lo, y), X.allok(lo, t), ok.byte(lo, y, Arr.BP.and.l(U32.is_lt(y, 256), S.is_bytes(t), h)), allok.bytes(lo, t, Arr.BP.and.r(U32.is_lt(y, 256), S.is_bytes(t), h)))

def allok.eq(+lo: U32, +a: List<&2, U32>, +b: List<&2, U32>, +e: {b == a : List<&2, U32>}, +h: {X.allok(lo, b) == True{} : Bool}) -> {X.allok(lo, a) == True{} : Bool}:
  %e : {X.allok(lo, _) == True{} : Bool}
  h

def codes.ok(fu: Nat, +lo: U32, +ll: List<&2, U32>, +dl: List<&2, U32>, +o: List<&2, U32>, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +kd: S.Codes<ll, dl, o, bits, o2, rest>, +ha: {X.allok(lo, o) == True{} : Bool}, +hf: {Nat.is_lt(Z.csz(ll, dl, o, bits, o2, rest, kd), fu) == True{} : Bool}) -> {X.allok(lo, o2) == True{} : Bool}:
  match fu kd:
    case 0n kd:
      Rn.lt0.no({X.allok(lo, o2) == True{} : Bool}, Z.csz(ll, dl, o, bits, o2, rest, kd), hf)
    case 1n+(+u) S.Stop{+s, +ho}:
      allok.eq(lo, o2, o, ho, ha)
    case 1n+(+u) S.Lit{+x, +b1, +s, +hx, +k}:
      codes.ok(u, lo, ll, dl, List.append(&2, U32, o, [x]), b1, o2, rest, k, allok.app(lo, o, [x], ha, allok.one(lo, x, ok.byte(lo, x, hx))), hf)
    case 1n+(+u) S.Ref{+c, +b1, +s, +e, +b2, +eb, +hc, +dc, +b3, +ds, +hd, +f, +b4, +fb, +hr, +k}:
      +L = U32.to_nat(S.length(c, e))
      +D = U32.to_nat(S.distance(dc, f))
      codes.ok(u, lo, ll, dl, S.copy(L, o, D), b4, o2, rest, k, allok.copy(L, lo, o, D, ha), hf)

def block.ok(+lo: U32, +o: List<&2, U32>, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +blk: S.Block<o, bits, o2, rest>, +ha: {X.allok(lo, o) == True{} : Bool}) -> {X.allok(lo, o2) == True{} : Bool}:
  match blk:
    case S.Stored{+b1, +t, +pad, +b2, +hp, +hpl, +ha2, +len, +b3, +l, +nlen, +b4, +nl, +hn, +ys, +hyb, +hyl, +hy, +ho}:
      allok.eq(lo, o2, List.append(&2, U32, o, ys), Equal.sym(List<&2, U32>, o2, List.append(&2, U32, o, ys), ho), allok.app(lo, o, ys, ha, allok.bytes(lo, ys, hyb)))
    case S.Fixed{+b1, +t, +k}:
      codes.ok(1n+Z.csz(S.FIXED_LL(), S.FIXED_DL(), o, b1, o2, rest, k), lo, S.FIXED_LL(), S.FIXED_DL(), o, b1, o2, rest, k, ha, Rn.lt.self(Z.csz(S.FIXED_LL(), S.FIXED_DL(), o, b1, o2, rest, k)))
    case S.Dynamic{+b1, +t, +hlit, +b2, +h1, +hr, +hdist, +b3, +h2, +hclen, +b4, +h3, +cs, +b5, +h4, +hk, +ls, +b6, +h5, +hn, +hl, +hd, +k}:
      +N = U32.to_nat((hlit + 257 : U32))
      +LL = List.take(&2, U32, ls, N)
      +DL = List.drop(&2, U32, ls, N)
      codes.ok(1n+Z.csz(LL, DL, o, b6, o2, rest, k), lo, LL, DL, o, b6, o2, rest, k, ha, Rn.lt.self(Z.csz(LL, DL, o, b6, o2, rest, k)))

def blocks.ok(fu: Nat, +lo: U32, +o: List<&2, U32>, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +kd: S.Blocks<o, bits, o2, rest>, +ha: {X.allok(lo, o) == True{} : Bool}, +hf: {Nat.is_lt(Z.bsz(o, bits, o2, rest, kd), fu) == True{} : Bool}) -> {X.allok(lo, o2) == True{} : Bool}:
  match fu kd:
    case 0n kd:
      Rn.lt0.no({X.allok(lo, o2) == True{} : Bool}, Z.bsz(o, bits, o2, rest, kd), hf)
    case 1n+(+u) S.Last{+b1, +f, +blk}:
      block.ok(lo, o, b1, o2, rest, blk, ha)
    case 1n+(+u) S.More{+b1, +f, +mid, +b2, +blk, +k}:
      blocks.ok(u, lo, mid, b2, o2, rest, k, block.ok(lo, o, b1, mid, b2, blk, ha), hf)

def run.ok(fu: Nat, +lo: U32, +o: List<&2, U32>, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +r: X.Run<o, bits, o2, rest>, +ha: {X.allok(lo, o) == True{} : Bool}, +hf: {Nat.is_lt(X.rlen(o, bits, o2, rest, r), fu) == True{} : Bool}) -> {X.allok(lo, o2) == True{} : Bool}:
  match fu r:
    case 0n r:
      Rn.lt0.no({X.allok(lo, o2) == True{} : Bool}, X.rlen(o, bits, o2, rest, r), hf)
    case 1n+(+u) X.RNil{+ho, +hb}:
      allok.eq(lo, o2, o, ho, ha)
    case 1n+(+u) X.RCon{+b1, +f, +mid, +b2, +blk, +k}:
      run.ok(u, lo, mid, b2, o2, rest, k, block.ok(lo, o, b1, mid, b2, blk, ha), hf)

# Bytes
# -----

def isb.app(+xs: List<&2, U32>, +ys: List<&2, U32>, +hx: {S.is_bytes(xs) == True{} : Bool}, +hy: {S.is_bytes(ys) == True{} : Bool}) -> {S.is_bytes(List.append(&2, U32, xs, ys)) == True{} : Bool}:
  match xs:
    case Nil{}:
      hy
    case Con{+x, +t}:
      Arr.BP.and.mk(U32.is_lt(x, 256), S.is_bytes(List.append(&2, U32, t, ys)), Arr.BP.and.l(U32.is_lt(x, 256), S.is_bytes(t), hx), isb.app(t, ys, Arr.BP.and.r(U32.is_lt(x, 256), S.is_bytes(t), hx), hy))

def isb.at(+xs: List<&2, U32>, +i: Nat, +h: {S.is_bytes(xs) == True{} : Bool}) -> {U32.is_lt(S.at(xs, i), 256) == True{} : Bool}:
  match xs i:
    case Nil{} _:
      {==}
    case Con{+x, +t} 0n:
      Arr.BP.and.l(U32.is_lt(x, 256), S.is_bytes(t), h)
    case Con{+x, +t} 1n+(+p):
      isb.at(t, p, Arr.BP.and.r(U32.is_lt(x, 256), S.is_bytes(t), h))

def isb.one(+x: U32, +h: {U32.is_lt(x, 256) == True{} : Bool}) -> {S.is_bytes([x]) == True{} : Bool}:
  Arr.BP.and.mk(U32.is_lt(x, 256), True{}, h, {==})

def isb.copy(l: Nat, +o: List<&2, U32>, +d: Nat, +h: {S.is_bytes(o) == True{} : Bool}) -> {S.is_bytes(S.copy(l, o, d)) == True{} : Bool}:
  match l:
    case 0n:
      h
    case 1n+(+k):
      +a = S.at(o, Nat.sub(List.length(&2, U32, o), d))
      isb.copy(k, List.append(&2, U32, o, [a]), d, isb.app(o, [a], h, isb.one(a, isb.at(o, Nat.sub(List.length(&2, U32, o), d), h))))

def isb.eq(+a: List<&2, U32>, +b: List<&2, U32>, +e: {b == a : List<&2, U32>}, +h: {S.is_bytes(b) == True{} : Bool}) -> {S.is_bytes(a) == True{} : Bool}:
  %e : {S.is_bytes(_) == True{} : Bool}
  h

def codes.ib(fu: Nat, +ll: List<&2, U32>, +dl: List<&2, U32>, +o: List<&2, U32>, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +kd: S.Codes<ll, dl, o, bits, o2, rest>, +hb: {S.is_bytes(o) == True{} : Bool}, +hf: {Nat.is_lt(Z.csz(ll, dl, o, bits, o2, rest, kd), fu) == True{} : Bool}) -> {S.is_bytes(o2) == True{} : Bool}:
  match fu kd:
    case 0n kd:
      Rn.lt0.no({S.is_bytes(o2) == True{} : Bool}, Z.csz(ll, dl, o, bits, o2, rest, kd), hf)
    case 1n+(+u) S.Stop{+s, +ho}:
      isb.eq(o2, o, ho, hb)
    case 1n+(+u) S.Lit{+x, +b1, +s, +hx, +k}:
      codes.ib(u, ll, dl, List.append(&2, U32, o, [x]), b1, o2, rest, k, isb.app(o, [x], hb, isb.one(x, hx)), hf)
    case 1n+(+u) S.Ref{+c, +b1, +s, +e, +b2, +eb, +hc, +dc, +b3, +ds, +hd, +f, +b4, +fb, +hr, +k}:
      +L = U32.to_nat(S.length(c, e))
      +D = U32.to_nat(S.distance(dc, f))
      codes.ib(u, ll, dl, S.copy(L, o, D), b4, o2, rest, k, isb.copy(L, o, D, hb), hf)

def block.ib(+o: List<&2, U32>, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +blk: S.Block<o, bits, o2, rest>, +hb: {S.is_bytes(o) == True{} : Bool}) -> {S.is_bytes(o2) == True{} : Bool}:
  match blk:
    case S.Stored{+b1, +t, +pad, +b2, +hp, +hpl, +ha, +len, +b3, +l, +nlen, +b4, +nl, +hn, +ys, +hyb, +hyl, +hy, +ho}:
      isb.eq(o2, List.append(&2, U32, o, ys), Equal.sym(List<&2, U32>, o2, List.append(&2, U32, o, ys), ho), isb.app(o, ys, hb, hyb))
    case S.Fixed{+b1, +t, +k}:
      codes.ib(1n+Z.csz(S.FIXED_LL(), S.FIXED_DL(), o, b1, o2, rest, k), S.FIXED_LL(), S.FIXED_DL(), o, b1, o2, rest, k, hb, Rn.lt.self(Z.csz(S.FIXED_LL(), S.FIXED_DL(), o, b1, o2, rest, k)))
    case S.Dynamic{+b1, +t, +hlit, +b2, +h1, +hr, +hdist, +b3, +h2, +hclen, +b4, +h3, +cs, +b5, +h4, +hk, +ls, +b6, +h5, +hn, +hl, +hd, +k}:
      +N = U32.to_nat((hlit + 257 : U32))
      +LL = List.take(&2, U32, ls, N)
      +DL = List.drop(&2, U32, ls, N)
      codes.ib(1n+Z.csz(LL, DL, o, b6, o2, rest, k), LL, DL, o, b6, o2, rest, k, hb, Rn.lt.self(Z.csz(LL, DL, o, b6, o2, rest, k)))

def blocks.ib(fu: Nat, +o: List<&2, U32>, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +kd: S.Blocks<o, bits, o2, rest>, +hb: {S.is_bytes(o) == True{} : Bool}, +hf: {Nat.is_lt(Z.bsz(o, bits, o2, rest, kd), fu) == True{} : Bool}) -> {S.is_bytes(o2) == True{} : Bool}:
  match fu kd:
    case 0n kd:
      Rn.lt0.no({S.is_bytes(o2) == True{} : Bool}, Z.bsz(o, bits, o2, rest, kd), hf)
    case 1n+(+u) S.Last{+b1, +f, +blk}:
      block.ib(o, b1, o2, rest, blk, hb)
    case 1n+(+u) S.More{+b1, +f, +mid, +b2, +blk, +k}:
      blocks.ib(u, mid, b2, o2, rest, k, block.ib(o, b1, mid, b2, blk, hb), hf)

def run.ib(fu: Nat, +o: List<&2, U32>, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +r: X.Run<o, bits, o2, rest>, +hb: {S.is_bytes(o) == True{} : Bool}, +hf: {Nat.is_lt(X.rlen(o, bits, o2, rest, r), fu) == True{} : Bool}) -> {S.is_bytes(o2) == True{} : Bool}:
  match fu r:
    case 0n r:
      Rn.lt0.no({S.is_bytes(o2) == True{} : Bool}, X.rlen(o, bits, o2, rest, r), hf)
    case 1n+(+u) X.RNil{+ho, +hb2}:
      isb.eq(o2, o, ho, hb)
    case 1n+(+u) X.RCon{+b1, +f, +mid, +b2, +blk, +k}:
      run.ib(u, mid, b2, o2, rest, k, block.ib(o, b1, mid, b2, blk, hb), hf)

# Markers stand for the window
# ----------------------------

def drop.len(+w: List<&2, U32>) -> {List.drop(&2, U32, w, List.length(&2, U32, w)) == [] : List<&2, U32>}:
  match w:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      drop.len(t)

def drop0(+w: List<&2, U32>) -> {List.drop(&2, U32, w, 0n) == w : List<&2, U32>}:
  match w:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      {==}

def drop.at(+w: List<&2, U32>, +i: Nat, +h: {Nat.is_lt(i, List.length(&2, U32, w)) == True{} : Bool}) -> {List.drop(&2, U32, w, i) == Con{S.at(w, i), List.drop(&2, U32, w, 1n+i)} : List<&2, U32>}:
  match w i:
    case Nil{} i:
      Rn.lt0.no({List.drop(&2, U32, [], i) == Con{S.at([], i), List.drop(&2, U32, [], 1n+i)} : List<&2, U32>}, i, h)
    case Con{+x, +t} 0n:
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{x, z}, t, List.drop(&2, U32, t, 0n), Equal.sym(List<&2, U32>, List.drop(&2, U32, t, 0n), t, drop0(t)))
    case Con{+x, +t} 1n+(+p):
      drop.at(t, p, h)

# the marker c = 256 + i is not a byte, and stands for w[i]
def res.mark(+w: List<&2, U32>, +c: U32, +i: Nat, +ec: {U32.to_nat(c) == Nat.add(256n, i) : Nat}) -> {X.res(w, c) == S.at(w, i) : U32}:
  +e1 = Equal.trans(Bool, U32.is_lt(c, 256), Nat.is_lt(U32.to_nat(c), 256n), False{},
    Arr.AR.u32.lt(c, 256),
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(c), 256n), Nat.is_lt(Nat.add(256n, i), 256n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 256n), U32.to_nat(c), Nat.add(256n, i), ec), Arr.V.Lt.no0(i)))
  +e2 = Equal.sym(Bool, U32.is_lt(c, 256), False{}, e1)
  %e2 : {X.res.if(w, c, _) == S.at(w, i) : U32}
  +e3 = Equal.trans(Nat, Nat.sub(U32.to_nat(c), 256n), Nat.sub(Nat.add(256n, i), 256n), i, Equal.cong(Nat, Nat, z => Nat.sub(z, 256n), U32.to_nat(c), Nat.add(256n, i), ec), Ls.sub0(i))
  Equal.cong(Nat, U32, z => S.at(w, z), Nat.sub(U32.to_nat(c), 256n), i, e3)

def mk.go(n: Nat, +w: List<&2, U32>, +c: U32, +i: Nat, +ec: {U32.to_nat(c) == Nat.add(256n, i) : Nat}, +hb: {Nat.is_le(Nat.add(i, n), 32768n) == True{} : Bool}, +hw: {List.length(&2, U32, w) == Nat.add(i, n) : Nat}) -> {X.rmap(w, X.marks_go(n, c)) == List.drop(&2, U32, w, i) : List<&2, U32>}:
  match n:
    case 0n:
      +e = Equal.trans(Nat, List.length(&2, U32, w), Nat.add(i, 0n), i, hw, Arr.C4.Nat.add_zero(i))
      %e : {[] == List.drop(&2, U32, w, _) : List<&2, U32>}
      Equal.sym(List<&2, U32>, List.drop(&2, U32, w, List.length(&2, U32, w)), [], drop.len(w))
    case 1n+(+k):
      +ei = Ls.add.succ(i, k)
      +hb1 = Equal.trans(Bool, Nat.is_le(Nat.add(1n+i, k), 32768n), Nat.is_le(Nat.add(i, 1n+k), 32768n), True{}, Equal.cong(Nat, Bool, z => Nat.is_le(z, 32768n), Nat.add(1n+i, k), Nat.add(i, 1n+k), Equal.sym(Nat, Nat.add(i, 1n+k), 1n+Nat.add(i, k), ei)), hb)
      +hw1 = Equal.trans(Nat, List.length(&2, U32, w), Nat.add(i, 1n+k), Nat.add(1n+i, k), hw, ei)
      +hi = Equal.trans(Bool, Nat.is_lt(i, List.length(&2, U32, w)), Nat.is_lt(i, Nat.add(1n+i, k)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(i, z), List.length(&2, U32, w), Nat.add(1n+i, k), hw1), Ls.lt.addk(i, k))
      +hU = Arr.BP.lt.trans(1n+Nat.add(256n, i), 33026n, Arr.C4.Nat.up(32n, 1n), Ls.lt.add256(i, k, hb1), {==})
      +ec1 = Equal.trans(Nat, U32.to_nat((c + 1 : U32)), 1n+Nat.add(256n, i), Nat.add(256n, 1n+i), Nt.succ.gen(c, Nat.add(256n, i), ec, hU), Equal.sym(Nat, Nat.add(256n, 1n+i), 1n+Nat.add(256n, i), Ls.add.succ(256n, i)))
      Equal.trans(List<&2, U32>, Con{X.res(w, c), X.rmap(w, X.marks_go(k, (c + 1 : U32)))}, Con{S.at(w, i), List.drop(&2, U32, w, 1n+i)}, List.drop(&2, U32, w, i),
        Equal.trans(List<&2, U32>, Con{X.res(w, c), X.rmap(w, X.marks_go(k, (c + 1 : U32)))}, Con{S.at(w, i), X.rmap(w, X.marks_go(k, (c + 1 : U32)))}, Con{S.at(w, i), List.drop(&2, U32, w, 1n+i)},
          Equal.cong(U32, List<&2, U32>, z => Con{z, X.rmap(w, X.marks_go(k, (c + 1 : U32)))}, X.res(w, c), S.at(w, i), res.mark(w, c, i, ec)),
          Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{S.at(w, i), z}, X.rmap(w, X.marks_go(k, (c + 1 : U32))), List.drop(&2, U32, w, 1n+i), mk.go(k, w, (c + 1 : U32), 1n+i, ec1, hb1, hw1))),
        Equal.sym(List<&2, U32>, List.drop(&2, U32, w, i), Con{S.at(w, i), List.drop(&2, U32, w, 1n+i)}, drop.at(w, i, hi)))

# a window of n <= 32768 bytes: its markers stand for it
def marks.res(+w: List<&2, U32>, +n: Nat, +hn: {List.length(&2, U32, w) == n : Nat}, +hb: {Nat.is_le(n, 32768n) == True{} : Bool}) -> {X.rmap(w, X.marks(n)) == w : List<&2, U32>}:
  Equal.trans(List<&2, U32>, X.rmap(w, X.marks(n)), List.drop(&2, U32, w, 0n), w, mk.go(n, w, 256, 0n, {==}, hb, hn), drop0(w))
