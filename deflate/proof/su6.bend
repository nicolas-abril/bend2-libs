# The expansion bound (soundness plan S0, xsd 3): a DEFLATE stream of n
# bytes inflates to at most 1032 n bytes, and with what follows it,
# |out| + 1032 |tail| <= 1032 |bytes|. Each codeword is at least one bit;
# a literal writes one byte for one codeword, a copy at most 258 bytes for
# two (its length and distance codes), a stored block a byte for 8 bits:
# a block's bits, at 129 bytes a bit, pay for what it writes.
import Base
import ../SPEC.bend as Sp
import ./spec.bend as S
import ./cs1.bend as C1
import ./cs4.bend as C4
import ./cs6.bend as C6
import ./wbud.bend as Wb
import ./stream.bend as St
import ./su1.bend as U
import ./su2.bend as U2
import ./su4.bend as U4
import ./su5.bend as U5
import ../deflate.bend as D
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk

# a <= b, written a < 1 + b
def LE(+a: Nat, +b: Nat) -> Data:
  {Nat.is_lt(a, 1n+b) == True{} : Bool}

def M(+n: Nat) -> Nat:
  Nat.mul(n, 129n)

def bl(+b: List<&2, Bool>) -> Nat:
  List.length(&2, Bool, b)

def ol(+o: List<&2, U32>) -> Nat:
  List.length(&2, U32, o)

# Nat facts
# ---------

def le.refl(+a: Nat) -> LE(a, a):
  Nt.le.refl(a)

def le.trans(+a: Nat, +b: Nat, +c: Nat, +h1: LE(a, b), +h2: LE(b, c)) -> LE(a, c):
  Nt.le.trans(a, b, c, h1, h2)

def le.addl(+a: Nat, +x: Nat, +y: Nat, +h: LE(x, y)) -> LE(Nat.add(a, x), Nat.add(a, y)):
  match a:
    case 0n:
      h
    case 1n+(+p):
      le.addl(p, x, y, h)

def le.add2(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +h1: LE(a, b), +h2: LE(c, d)) -> LE(Nat.add(a, c), Nat.add(b, d)):
  Nt.lt.add2(a, 1n+b, c, d, h1, h2)

def mul.mono(+x: Nat, +y: Nat, +K: Nat, +h: LE(x, y)) -> LE(Nat.mul(x, K), Nat.mul(y, K)):
  match x y:
    case 0n y:
      {==}
    case 1n+(+p) 0n:
      Nt.nolt0(LE(Nat.mul(1n+p, K), 0n), p, h)
    case 1n+(+p) 1n+(+q):
      le.addl(K, Nat.mul(p, K), Nat.mul(q, K), mul.mono(p, q, K, h))

def mul.dist(+a: Nat, +b: Nat, +K: Nat) -> {Nat.mul(Nat.add(a, b), K) == Nat.add(Nat.mul(a, K), Nat.mul(b, K)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Nat, Nat.add(K, Nat.mul(Nat.add(p, b), K)), Nat.add(K, Nat.add(Nat.mul(p, K), Nat.mul(b, K))), Nat.add(Nat.add(K, Nat.mul(p, K)), Nat.mul(b, K)),
        Equal.cong(Nat, Nat, z => Nat.add(K, z), Nat.mul(Nat.add(p, b), K), Nat.add(Nat.mul(p, K), Nat.mul(b, K)), mul.dist(p, b, K)),
        Equal.sym(Nat, Nat.add(Nat.add(K, Nat.mul(p, K)), Nat.mul(b, K)), Nat.add(K, Nat.add(Nat.mul(p, K), Nat.mul(b, K))), Arr.C4.Nat.add_assoc(K, Nat.mul(p, K), Nat.mul(b, K))))

def le.mul(+n: Nat) -> LE(n, Nat.mul(n, 1032n)):
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      le.trans(p, Nat.mul(p, 1032n), Nat.add(1031n, Nat.mul(p, 1032n)), le.mul(p), Nt.le.addl(1031n, Nat.mul(p, 1032n)))

# x is k more than y
def le.of.add(+x: Nat, +y: Nat, +k: Nat, +e: {y == Nat.add(k, x) : Nat}) -> LE(x, y):
  Nt.le.rwr(y, Nat.add(k, x), x, e, Nt.le.addl(k, x))

def lt.le(+a: Nat, +b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) -> LE(a, b):
  Nt.lt.le1(a, b, h)

def le.is(+a: Nat, +b: Nat, +h: LE(a, b)) -> {Nat.is_le(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+(+q):
      {==}
    case 1n+(+p) 0n:
      Nt.nolt0({Nat.is_le(1n+p, 0n) == True{} : Bool}, p, h)
    case 1n+(+p) 1n+(+q):
      le.is(p, q, h)

def lenn.eq(+xs: List<&2, U32>) -> {Pk.lenn(xs) == List.length(&2, U32, xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(t), List.length(&2, U32, t), lenn.eq(t))

# Bits read
# ---------

def msb.len(+c: U32, +n: Nat) -> {List.length(&2, Bool, Sp.msb(c, n)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+k):
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Bool, Sp.msb(c, k)), k, msb.len(c, k))

def mdef(+m: Maybe<&2, List<&2, Bool>>) -> List<&2, Bool>:
  Maybe.default(&2, List<&2, Bool>, m, [True{}])

def cl.nil(+lens: List<&2, U32>, +n: Nat, +l: U32, z: Bool, +ez: {U32.is_zero(l) == z : Bool}, +h: {Sp.codeword.len(lens, n, l, z) == Some{[]} : Maybe<&2, List<&2, Bool>>}) -> Empty:
  match z:
    case True{}:
      U.con.nil(Bool, Empty, True{}, [], Equal.cong(Maybe<&2, List<&2, Bool>>, List<&2, Bool>, m => mdef(m), None{}, Some{[]}, h))
    case False{}:
      +em = Equal.cong(Maybe<&2, List<&2, Bool>>, List<&2, Bool>, m => mdef(m), Some{Sp.msb(Sp.code_of(lens, n, l), U32.to_nat(l))}, Some{[]}, h)
      +el = Equal.trans(Nat, U32.to_nat(l), List.length(&2, Bool, Sp.msb(Sp.code_of(lens, n, l), U32.to_nat(l))), 0n, Equal.sym(Nat, List.length(&2, Bool, Sp.msb(Sp.code_of(lens, n, l), U32.to_nat(l))), U32.to_nat(l), msb.len(Sp.code_of(lens, n, l), U32.to_nat(l))),
        Equal.cong(List<&2, Bool>, Nat, w => List.length(&2, Bool, w), Sp.msb(Sp.code_of(lens, n, l), U32.to_nat(l)), [], em))
      +e0 = Nt.uinj(l, 0, el)
      Arr.C1.Bool.clash.ft(Empty, Equal.trans(Bool, False{}, U32.is_zero(l), True{}, Equal.sym(Bool, U32.is_zero(l), False{}, ez), Equal.cong(U32, Bool, w => U32.is_zero(w), l, 0, e0)))

def cg.nil(+lens: List<&2, U32>, +n: Nat, +m: Maybe<&2, U32>, +h: {Sp.codeword.get(lens, n, m) == Some{[]} : Maybe<&2, List<&2, Bool>>}) -> Empty:
  match m:
    case None{}:
      U.con.nil(Bool, Empty, True{}, [], Equal.cong(Maybe<&2, List<&2, Bool>>, List<&2, Bool>, w => mdef(w), None{}, Some{[]}, h))
    case Some{+l}:
      cl.nil(lens, n, l, U32.is_zero(l), {==}, h)

def cw.cons(+lens: List<&2, U32>, +s: U32, +cw: List<&2, Bool>, +hc: {Sp.codeword(lens, s) == Some{cw} : Maybe<&2, List<&2, Bool>>}, +r: List<&2, Bool>) -> {Nat.is_lt(bl(r), Nat.add(bl(cw), bl(r))) == True{} : Bool}:
  match cw:
    case Nil{}:
      Empty.absurd({Nat.is_lt(bl(r), bl(r)) == True{} : Bool}, cg.nil(lens, U32.to_nat(s), List.get(&2, U32, lens, U32.to_nat(s)), hc))
    case Con{+h, +t}:
      Nt.le.addl(bl(t), bl(r))

# a codeword is at least one bit
def sym.lt(+lens: List<&2, U32>, +b: List<&2, Bool>, +s: U32, +r: List<&2, Bool>, +y: Sp.Sym<lens, b, s, r>) -> {Nat.is_lt(bl(r), bl(b)) == True{} : Bool}:
  match y:
    case Sp.Sym{+cw, +hc, +hb}:
      +e = Equal.trans(Nat, bl(b), bl(List.append(&2, Bool, cw, r)), Nat.add(bl(cw), bl(r)), Equal.cong(List<&2, Bool>, Nat, w => bl(w), b, List.append(&2, Bool, cw, r), hb), U.len.app(Bool, cw, r))
      Nt.lt.sub2(bl(r), bl(b), Nat.add(bl(cw), bl(r)), e, cw.cons(lens, s, cw, hc, r))

def sym.le(+lens: List<&2, U32>, +b: List<&2, Bool>, +s: U32, +r: List<&2, Bool>, +y: Sp.Sym<lens, b, s, r>) -> LE(bl(r), bl(b)):
  lt.le(bl(r), bl(b), sym.lt(lens, b, s, r, y))

def bits.le(+n: Nat, +b: List<&2, Bool>, +v: U32, +r: List<&2, Bool>, +f: Sp.Bits<n, b, v, r>) -> LE(bl(r), bl(b)):
  le.of.add(bl(r), bl(b), n, U.bits.len(n, b, v, r, f))

def eq.le(+b: List<&2, Bool>, +r: List<&2, Bool>, +e: {b == r : List<&2, Bool>}) -> LE(bl(r), bl(b)):
  Nt.le.rwr(bl(b), bl(r), bl(r), Equal.cong(List<&2, Bool>, Nat, w => bl(w), b, r, e), le.refl(bl(r)))

def fields.le(fu: Nat, +w: Nat, +k: Nat, +b: List<&2, Bool>, +vs: List<&2, U32>, +r: List<&2, Bool>, +kd: Sp.Fields<w, k, b, vs, r>, +hf: {Nat.is_lt(U.fsz(w, k, b, vs, r, kd), fu) == True{} : Bool}) -> LE(bl(r), bl(b)):
  match fu kd:
    case 0n kd:
      Nt.nolt0(LE(bl(r), bl(b)), U.fsz(w, k, b, vs, r, kd), hf)
    case 1n+(+fp) Sp.FNil{+hk, +hv, +hb}:
      eq.le(b, r, hb)
    case 1n+(+fp) Sp.FCon{+v, +c, +f, +j, +hk, +ws, +hv, +q}:
      le.trans(bl(r), bl(c), bl(b), fields.le(fp, w, j, c, ws, r, q, hf), bits.le(w, b, v, c, f))

def lens.le(fu: Nat, +cl: List<&2, U32>, +p: Maybe<&2, U32>, +b: List<&2, Bool>, +ls: List<&2, U32>, +r: List<&2, Bool>, +kd: Sp.Lens<cl, p, b, ls, r>, +hf: {Nat.is_lt(U2.lens.lsz(cl, p, b, ls, r, kd), fu) == True{} : Bool}) -> LE(bl(r), bl(b)):
  match fu kd:
    case 0n kd:
      Nt.nolt0(LE(bl(r), bl(b)), U2.lens.lsz(cl, p, b, ls, r, kd), hf)
    case 1n+(+fp) Sp.LNil{+hl, +hb}:
      eq.le(b, r, hb)
    case 1n+(+fp) Sp.LOne{+c, +b1, +s, +hc, +ls1, +hl, +k}:
      le.trans(bl(r), bl(b1), bl(b), lens.le(fp, cl, Some{c}, b1, ls1, r, k, hf), sym.le(cl, b, c, b1, s))
    case 1n+(+fp) Sp.LCopy{+q, +hp, +b1, +s, +e, +b2, +eb, +ls1, +hl, +k}:
      le.trans(bl(r), bl(b2), bl(b), lens.le(fp, cl, Some{q}, b2, ls1, r, k, hf), le.trans(bl(b2), bl(b1), bl(b), bits.le(2n, b1, e, b2, eb), sym.le(cl, b, 16, b1, s)))
    case 1n+(+fp) Sp.LZero{+b1, +s, +e, +b2, +eb, +ls1, +hl, +k}:
      le.trans(bl(r), bl(b2), bl(b), lens.le(fp, cl, Some{0}, b2, ls1, r, k, hf), le.trans(bl(b2), bl(b1), bl(b), bits.le(3n, b1, e, b2, eb), sym.le(cl, b, 17, b1, s)))
    case 1n+(+fp) Sp.LZeros{+b1, +s, +e, +b2, +eb, +ls1, +hl, +k}:
      le.trans(bl(r), bl(b2), bl(b), lens.le(fp, cl, Some{0}, b2, ls1, r, k, hf), le.trans(bl(b2), bl(b1), bl(b), bits.le(7n, b1, e, b2, eb), sym.le(cl, b, 18, b1, s)))

# Output written
# --------------

# what a block writes, at 129 bytes a bit: |out2| + 129 |rest| <= |out| + 129 |bits|
def CI(+o: List<&2, U32>, +b: List<&2, Bool>, +p: List<&2, U32>, +r: List<&2, Bool>) -> Data:
  LE(Nat.add(ol(p), M(bl(r))), Nat.add(ol(o), M(bl(b))))

def cp.len(+l: Nat, +o: List<&2, U32>, +d: Nat) -> {ol(Sp.copy(l, o, d)) == Nat.add(ol(o), l) : Nat}:
  match l:
    case 0n:
      Equal.sym(Nat, Nat.add(ol(o), 0n), ol(o), Arr.C4.Nat.add_zero(ol(o)))
    case 1n+(+k):
      +x = Sp.at(o, Nat.sub(List.length(&2, U32, o), d))
      Equal.trans(Nat, ol(Sp.copy(k, List.append(&2, U32, o, [x]), d)), Nat.add(ol(List.append(&2, U32, o, [x])), k), Nat.add(ol(o), 1n+k), cp.len(k, List.append(&2, U32, o, [x]), d),
        Equal.trans(Nat, Nat.add(ol(List.append(&2, U32, o, [x])), k), Nat.add(Nat.add(ol(o), 1n), k), Nat.add(ol(o), 1n+k),
          Equal.cong(Nat, Nat, z => Nat.add(z, k), ol(List.append(&2, U32, o, [x])), Nat.add(ol(o), 1n), U.len.app(U32, o, [x])),
          Arr.C4.Nat.add_assoc(ol(o), 1n, k)))

# a copy is at most 258 bytes
def len.le(+c: U32, +e: U32, +hc: {Sp.len_code_ok(c, e) == True{} : Bool}, +b1: List<&2, Bool>, +b2: List<&2, Bool>, +eb: Sp.Bits<Sp.len_extra(c), b1, e, b2>) -> LE(U32.to_nat(Sp.length(c, e)), 258n):
  +lc = (c - 257 : U32)
  +h29 = C4.lc.lt(c, e, hc)
  +XL = U32.to_nat(D.len_extra(lc))
  +exl = C4.lx.eq(c, e, hc)
  +h32l = Nt.lt.rw(Sp.len_extra(c), XL, 32n, exl, Arr.BP.lt.trans(XL, 6n, 32n, C4.LEb(lc, h29), {==}))
  +helt = C1.B.lt(Sp.len_extra(c), b1, e, b2, h32l, eb)
  +hx = Equal.trans(Bool, Nat.is_lt(U32.to_nat(e), S.p2(XL)), Nat.is_lt(U32.to_nat(e), S.p2(Sp.len_extra(c))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(e), S.p2(z)), XL, Sp.len_extra(c), Equal.sym(Nat, Sp.len_extra(c), XL, exl)), helt)
  Nt.lt.rw(U32.to_nat(Sp.length(c, e)), St.tlen(lc, e), 259n, C4.len.eq(c, e, hc, helt), Wb.tlen.le(lc, e, h29, hx))

# out ++ [x], then bits b1 one codeword shorter than b
def lit.step(+o: List<&2, U32>, +x: U32, +b1: List<&2, Bool>, +b: List<&2, Bool>, +h: {Nat.is_lt(bl(b1), bl(b)) == True{} : Bool}) -> LE(Nat.add(ol(List.append(&2, U32, o, [x])), M(bl(b1))), Nat.add(ol(o), M(bl(b)))):
  +A = M(bl(b1))
  +e = Equal.trans(Nat, Nat.add(ol(List.append(&2, U32, o, [x])), A), Nat.add(Nat.add(ol(o), 1n), A), Nat.add(ol(o), 1n+A),
    Equal.cong(Nat, Nat, z => Nat.add(z, A), ol(List.append(&2, U32, o, [x])), Nat.add(ol(o), 1n), U.len.app(U32, o, [x])), Arr.C4.Nat.add_assoc(ol(o), 1n, A))
  +h2 = le.trans(1n+A, M(1n+bl(b1)), M(bl(b)), Nt.le.addl(128n, A), mul.mono(1n+bl(b1), bl(b), 129n, h))
  Nt.le.rw(Nat.add(ol(List.append(&2, U32, o, [x])), A), Nat.add(ol(o), 1n+A), Nat.add(ol(o), M(bl(b))), e, le.addl(ol(o), 1n+A, M(bl(b)), h2))

def ref.step(+o: List<&2, U32>, +L: Nat, +d: Nat, +hL: LE(L, 258n), +b4: List<&2, Bool>, +b: List<&2, Bool>, +h: {Nat.is_lt(1n+bl(b4), bl(b)) == True{} : Bool}) -> LE(Nat.add(ol(Sp.copy(L, o, d)), M(bl(b4))), Nat.add(ol(o), M(bl(b)))):
  +A = M(bl(b4))
  +e = Equal.trans(Nat, Nat.add(ol(Sp.copy(L, o, d)), A), Nat.add(Nat.add(ol(o), L), A), Nat.add(ol(o), Nat.add(L, A)),
    Equal.cong(Nat, Nat, z => Nat.add(z, A), ol(Sp.copy(L, o, d)), Nat.add(ol(o), L), cp.len(L, o, d)), Arr.C4.Nat.add_assoc(ol(o), L, A))
  +h2 = le.trans(Nat.add(L, A), Nat.add(258n, A), M(bl(b)), le.add2(L, 258n, A, A, hL, le.refl(A)), mul.mono(2n+bl(b4), bl(b), 129n, h))
  Nt.le.rw(Nat.add(ol(Sp.copy(L, o, d)), A), Nat.add(ol(o), Nat.add(L, A)), Nat.add(ol(o), M(bl(b))), e, le.addl(ol(o), Nat.add(L, A), M(bl(b)), h2))

# fewer bits after the same output
def ci.bits(+o: List<&2, U32>, +b1: List<&2, Bool>, +b: List<&2, Bool>, +p: List<&2, U32>, +r: List<&2, Bool>, +h: CI(o, b1, p, r), +hb: LE(bl(b1), bl(b))) -> CI(o, b, p, r):
  le.trans(Nat.add(ol(p), M(bl(r))), Nat.add(ol(o), M(bl(b1))), Nat.add(ol(o), M(bl(b))), h, le.addl(ol(o), M(bl(b1)), M(bl(b)), mul.mono(bl(b1), bl(b), 129n, hb)))

def codes.sz(fu: Nat, +ll: List<&2, U32>, +dl: List<&2, U32>, +o: List<&2, U32>, +b: List<&2, Bool>, +p: List<&2, U32>, +r: List<&2, Bool>, +kd: Sp.Codes<ll, dl, o, b, p, r>, +hf: {Nat.is_lt(C6.csz(ll, dl, o, b, p, r, kd), fu) == True{} : Bool}) -> CI(o, b, p, r):
  match fu kd:
    case 0n kd:
      Nt.nolt0(CI(o, b, p, r), C6.csz(ll, dl, o, b, p, r, kd), hf)
    case 1n+(+fp) Sp.Stop{+s, +ho}:
      +h = le.addl(ol(p), M(bl(r)), M(bl(b)), mul.mono(bl(r), bl(b), 129n, sym.le(ll, b, 256, r, s)))
      Nt.le.rwr(Nat.add(ol(o), M(bl(b))), Nat.add(ol(p), M(bl(b))), Nat.add(ol(p), M(bl(r))), Equal.cong(List<&2, U32>, Nat, z => Nat.add(ol(z), M(bl(b))), o, p, ho), h)
    case 1n+(+fp) Sp.Lit{+x, +b1, +s, +hx, +k}:
      le.trans(Nat.add(ol(p), M(bl(r))), Nat.add(ol(List.append(&2, U32, o, [x])), M(bl(b1))), Nat.add(ol(o), M(bl(b))), codes.sz(fp, ll, dl, List.append(&2, U32, o, [x]), b1, p, r, k, hf), lit.step(o, x, b1, b, sym.lt(ll, b, x, b1, s)))
    case 1n+(+fp) Sp.Ref{+c, +b1, +s, +e, +b2, +eb, +hc, +dc, +b3, +ds, +hd, +f, +b4, +fb, +hr, +k}:
      +L = U32.to_nat(Sp.length(c, e))
      +d = U32.to_nat(Sp.distance(dc, f))
      +h43 = bits.le(Sp.dist_extra(dc), b3, f, b4, fb)
      +h32 = sym.lt(dl, b2, dc, b3, ds)
      +h21 = bits.le(Sp.len_extra(c), b1, e, b2, eb)
      +h1 = sym.lt(ll, b, c, b1, s)
      +h42 = Nt.le.lt(bl(b4), bl(b3), bl(b2), h43, h32)
      +h2b = Nt.le.lt(bl(b2), bl(b1), bl(b), h21, h1)
      +h4b = Nt.le.lt(1n+bl(b4), bl(b2), bl(b), h42, h2b)
      le.trans(Nat.add(ol(p), M(bl(r))), Nat.add(ol(Sp.copy(L, o, d)), M(bl(b4))), Nat.add(ol(o), M(bl(b))), codes.sz(fp, ll, dl, Sp.copy(L, o, d), b4, p, r, k, hf), ref.step(o, L, d, len.le(c, e, hc, b1, b2, eb), b4, b, h4b))

def bo.mul(+ys: List<&2, U32>) -> {M(bl(Sp.bits_of(ys))) == Nat.mul(ol(ys), 1032n) : Nat}:
  match ys:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.trans(Nat, M(bl(Sp.bits_of(Con{h, t}))), M(Nat.add(8n, bl(Sp.bits_of(t)))), Nat.mul(ol(Con{h, t}), 1032n), Equal.cong(Nat, Nat, z => M(z), bl(Sp.bits_of(Con{h, t})), Nat.add(8n, bl(Sp.bits_of(t))), U4.bo.cons(h, t)),
        Equal.cong(Nat, Nat, z => Nat.add(1032n, z), M(bl(Sp.bits_of(t))), Nat.mul(ol(t), 1032n), bo.mul(t)))

def stored.sz(+o: List<&2, U32>, +b: List<&2, Bool>, +p: List<&2, U32>, +r: List<&2, Bool>, +b1: List<&2, Bool>, +t: Sp.Bits<2n, b, 0, b1>, +pad: List<&2, Bool>, +b2: List<&2, Bool>, +hp: {b1 == List.append(&2, Bool, pad, b2) : List<&2, Bool>},
    +len: U32, +b3: List<&2, Bool>, +l: Sp.Bits<16n, b2, len, b3>, +nlen: U32, +b4: List<&2, Bool>, +nl: Sp.Bits<16n, b3, nlen, b4>, +ys: List<&2, U32>, +hy: {b4 == List.append(&2, Bool, Sp.bits_of(ys), r) : List<&2, Bool>}, +ho: {p == List.append(&2, U32, o, ys) : List<&2, U32>}) -> CI(o, b, p, r):
  +h4b = le.trans(bl(b4), bl(b3), bl(b), bits.le(16n, b3, nlen, b4, nl), le.trans(bl(b3), bl(b2), bl(b), bits.le(16n, b2, len, b3, l),
    le.trans(bl(b2), bl(b1), bl(b), le.of.add(bl(b2), bl(b1), bl(pad), Equal.trans(Nat, bl(b1), bl(List.append(&2, Bool, pad, b2)), Nat.add(bl(pad), bl(b2)), Equal.cong(List<&2, Bool>, Nat, w => bl(w), b1, List.append(&2, Bool, pad, b2), hp), U.len.app(Bool, pad, b2))), bits.le(2n, b, 0, b1, t))))
  +Y = ol(ys)
  +R = M(bl(r))
  +eB = Equal.trans(Nat, M(bl(b4)), M(Nat.add(bl(Sp.bits_of(ys)), bl(r))), Nat.add(Nat.mul(Y, 1032n), R), Equal.cong(Nat, Nat, z => M(z), bl(b4), Nat.add(bl(Sp.bits_of(ys)), bl(r)), Equal.trans(Nat, bl(b4), bl(List.append(&2, Bool, Sp.bits_of(ys), r)), Nat.add(bl(Sp.bits_of(ys)), bl(r)), Equal.cong(List<&2, Bool>, Nat, w => bl(w), b4, List.append(&2, Bool, Sp.bits_of(ys), r), hy), U.len.app(Bool, Sp.bits_of(ys), r))),
    Equal.trans(Nat, M(Nat.add(bl(Sp.bits_of(ys)), bl(r))), Nat.add(M(bl(Sp.bits_of(ys))), R), Nat.add(Nat.mul(Y, 1032n), R), mul.dist(bl(Sp.bits_of(ys)), bl(r), 129n), Equal.cong(Nat, Nat, z => Nat.add(z, R), M(bl(Sp.bits_of(ys))), Nat.mul(Y, 1032n), bo.mul(ys))))
  +hA = Nt.le.rwr(M(bl(b4)), Nat.add(Nat.mul(Y, 1032n), R), Nat.add(Y, R), eB, le.add2(Y, Nat.mul(Y, 1032n), R, R, le.mul(Y), le.refl(R)))
  +hB = le.trans(Nat.add(Y, R), M(bl(b4)), M(bl(b)), hA, mul.mono(bl(b4), bl(b), 129n, h4b))
  +e = Equal.trans(Nat, Nat.add(ol(p), R), Nat.add(Nat.add(ol(o), Y), R), Nat.add(ol(o), Nat.add(Y, R)),
    Equal.cong(Nat, Nat, z => Nat.add(z, R), ol(p), Nat.add(ol(o), Y), Equal.trans(Nat, ol(p), ol(List.append(&2, U32, o, ys)), Nat.add(ol(o), Y), Equal.cong(List<&2, U32>, Nat, w => ol(w), p, List.append(&2, U32, o, ys), ho), U.len.app(U32, o, ys))),
    Arr.C4.Nat.add_assoc(ol(o), Y, R))
  Nt.le.rw(Nat.add(ol(p), R), Nat.add(ol(o), Nat.add(Y, R)), Nat.add(ol(o), M(bl(b))), e, le.addl(ol(o), Nat.add(Y, R), M(bl(b)), hB))

def block.sz(+o: List<&2, U32>, +b: List<&2, Bool>, +p: List<&2, U32>, +r: List<&2, Bool>, +kd: Sp.Block<o, b, p, r>) -> CI(o, b, p, r):
  match kd:
    case Sp.Stored{+b1, +t, +pad, +b2, +hp, +hpl, +ha, +len, +b3, +l, +nlen, +b4, +nl, +hn, +ys, +hyb, +hyl, +hy, +ho}:
      stored.sz(o, b, p, r, b1, t, pad, b2, hp, len, b3, l, nlen, b4, nl, ys, hy, ho)
    case Sp.Fixed{+b1, +t, +k}:
      ci.bits(o, b1, b, p, r, codes.sz(1n+C6.csz(Sp.FIXED_LL(), Sp.FIXED_DL(), o, b1, p, r, k), Sp.FIXED_LL(), Sp.FIXED_DL(), o, b1, p, r, k, Nt.lt.self2(C6.csz(Sp.FIXED_LL(), Sp.FIXED_DL(), o, b1, p, r, k))), bits.le(2n, b, 1, b1, t))
    case Sp.Dynamic{+b1, +t, +hlit, +b2, +h1, +hr, +hdist, +b3, +h2, +hclen, +b4, +h3, +cs, +b5, +h4, +hk, +ls, +b6, +h5, +hn, +hl, +hd, +k}:
      +LL = List.take(&2, U32, ls, U32.to_nat((hlit + 257 : U32)))
      +DL = List.drop(&2, U32, ls, U32.to_nat((hlit + 257 : U32)))
      +K = U32.to_nat((hclen + 4 : U32))
      +CL = Sp.cl_lengths(cs)
      +h6 = le.trans(bl(b6), bl(b5), bl(b), lens.le(1n+U2.lens.lsz(CL, None{}, b5, ls, b6, h5), CL, None{}, b5, ls, b6, h5, Nt.lt.self2(U2.lens.lsz(CL, None{}, b5, ls, b6, h5))),
        le.trans(bl(b5), bl(b4), bl(b), fields.le(1n+U.fsz(3n, K, b4, cs, b5, h4), 3n, K, b4, cs, b5, h4, Nt.lt.self2(U.fsz(3n, K, b4, cs, b5, h4))),
          le.trans(bl(b4), bl(b3), bl(b), bits.le(4n, b3, hclen, b4, h3), le.trans(bl(b3), bl(b2), bl(b), bits.le(5n, b2, hdist, b3, h2), le.trans(bl(b2), bl(b1), bl(b), bits.le(5n, b1, hlit, b2, h1), bits.le(2n, b, 2, b1, t))))))
      ci.bits(o, b6, b, p, r, codes.sz(1n+C6.csz(LL, DL, o, b6, p, r, k), LL, DL, o, b6, p, r, k, Nt.lt.self2(C6.csz(LL, DL, o, b6, p, r, k))), h6)

def blocks.sz(fu: Nat, +o: List<&2, U32>, +b: List<&2, Bool>, +p: List<&2, U32>, +r: List<&2, Bool>, +kd: Sp.Blocks<o, b, p, r>, +hf: {Nat.is_lt(U4.bsz(o, b, p, r, kd), fu) == True{} : Bool}) -> CI(o, b, p, r):
  match fu kd:
    case 0n kd:
      Nt.nolt0(CI(o, b, p, r), U4.bsz(o, b, p, r, kd), hf)
    case 1n+(+fp) Sp.Last{+b1, +f, +blk}:
      ci.bits(o, b1, b, p, r, block.sz(o, b1, p, r, blk), bits.le(1n, b, 1, b1, f))
    case 1n+(+fp) Sp.More{+b1, +f, +mid, +b2, +blk, +k}:
      le.trans(Nat.add(ol(p), M(bl(r))), Nat.add(ol(mid), M(bl(b2))), Nat.add(ol(o), M(bl(b))), blocks.sz(fp, mid, b2, p, r, k, hf), ci.bits(o, b1, b, mid, b2, block.sz(o, b1, mid, b2, blk), bits.le(1n, b, 0, b1, f)))

# the stream: |out| + 1032 |tail| <= 1032 |bytes|
def inflate.sz(+z: List<&2, U32>, +out: List<&2, U32>, +tail: List<&2, U32>, +v: Sp.Inflate<z, out, tail>) -> LE(Nat.add(ol(out), Nat.mul(ol(tail), 1032n)), Nat.mul(ol(z), 1032n)):
  match v:
    case Sp.Inflate{+n, +hb, +pad, +bk, +hp, +ht}:
      +T = List.take(&2, U32, z, n)
      +Dr = List.drop(&2, U32, z, n)
      +h1 = blocks.sz(1n+U4.bsz([], Sp.bits_of(T), out, pad, bk), [], Sp.bits_of(T), out, pad, bk, Nt.lt.self2(U4.bsz([], Sp.bits_of(T), out, pad, bk)))
      +h2 = Nt.le.rwr(Nat.mul(ol(T), 1032n), M(bl(Sp.bits_of(T))), Nat.add(ol(out), M(bl(pad))), Equal.sym(Nat, M(bl(Sp.bits_of(T))), Nat.mul(ol(T), 1032n), bo.mul(T)), h1)
      +h3 = le.trans(ol(out), Nat.add(ol(out), M(bl(pad))), Nat.mul(ol(T), 1032n), Nt.le.addr(ol(out), M(bl(pad))), h2)
      +h4 = le.add2(ol(out), Nat.mul(ol(T), 1032n), Nat.mul(ol(tail), 1032n), Nat.mul(ol(Dr), 1032n), h3, Nt.le.rwr(Nat.mul(ol(Dr), 1032n), Nat.mul(ol(tail), 1032n), Nat.mul(ol(tail), 1032n), Equal.cong(List<&2, U32>, Nat, w => Nat.mul(ol(w), 1032n), Dr, tail, Equal.sym(List<&2, U32>, tail, Dr, ht)), le.refl(Nat.mul(ol(tail), 1032n))))
      +ez = Equal.trans(Nat, Nat.mul(ol(z), 1032n), Nat.mul(Nat.add(ol(T), ol(Dr)), 1032n), Nat.add(Nat.mul(ol(T), 1032n), Nat.mul(ol(Dr), 1032n)),
        Equal.cong(Nat, Nat, w => Nat.mul(w, 1032n), ol(z), Nat.add(ol(T), ol(Dr)), Equal.trans(Nat, ol(z), ol(List.append(&2, U32, T, Dr)), Nat.add(ol(T), ol(Dr)), Equal.cong(List<&2, U32>, Nat, w => ol(w), z, List.append(&2, U32, T, Dr), Equal.sym(List<&2, U32>, List.append(&2, U32, T, Dr), z, U5.td(z, n))), U.len.app(U32, T, Dr))),
        mul.dist(ol(T), ol(Dr), 1032n))
      Nt.le.rwr(Nat.mul(ol(z), 1032n), Nat.add(Nat.mul(ol(T), 1032n), Nat.mul(ol(Dr), 1032n)), Nat.add(ol(out), Nat.mul(ol(tail), 1032n)), ez, h4)

# ... in the law's terms
def inflate.size(+z: List<&2, U32>, +out: List<&2, U32>, +tail: List<&2, U32>, +v: Sp.Inflate<z, out, tail>) -> {Nat.is_le(Pk.lenn(out), Nat.add(Nat.mul(Pk.lenn(z), 1032n), 258n)) == True{} : Bool}:
  +h = le.trans(ol(out), Nat.add(ol(out), Nat.mul(ol(tail), 1032n)), Nat.add(Nat.mul(ol(z), 1032n), 258n), Nt.le.addr(ol(out), Nat.mul(ol(tail), 1032n)),
    le.trans(Nat.add(ol(out), Nat.mul(ol(tail), 1032n)), Nat.mul(ol(z), 1032n), Nat.add(Nat.mul(ol(z), 1032n), 258n), inflate.sz(z, out, tail, v), Nt.le.addr(Nat.mul(ol(z), 1032n), 258n)))
  %Equal.sym(Nat, Pk.lenn(out), ol(out), lenn.eq(out)) : {Nat.is_le(_, Nat.add(Nat.mul(Pk.lenn(z), 1032n), 258n)) == True{} : Bool}
  %Equal.sym(Nat, Pk.lenn(z), ol(z), lenn.eq(z)) : {Nat.is_le(ol(out), Nat.add(Nat.mul(_, 1032n), 258n)) == True{} : Bool}
  le.is(ol(out), Nat.add(Nat.mul(ol(z), 1032n), 258n), h)
