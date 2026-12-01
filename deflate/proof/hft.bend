# Huffman layer, the decoder's nine-bit fast table: hf_loop and hfast_fill
# modelled on Data trees, and the entry at one index read off the code.
import Base
import ./spec.bend as S
import ./array.bend as Arr
import ./hmath.bend as H
import ./hbits.bend as B
import ./hcnt.bend as K
import ./henc.bend as E
import ./hdec.bend as W
import ./htab.bend as T
import ./hfast.bend as HF
import ./packed.bend as Pk
import ../deflate.bend as D

# Low bits of Nats
# ----------------

def vcon(+b: Bool, +t: List<&2, Bool>) -> {S.val(Con{b, t}) == B.bup(b, S.val(t)) : Nat}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

# a value below 2^L is its own low L bits
def VL(+L: Nat, +a: Nat, +h: {Nat.is_lt(a, S.p2(L)) == True{} : Bool}) -> {S.val(B.lsb(L, a)) == a : Nat}:
  match L:
    case 0n:
      W.lt1.z(a, h)
    case 1n+(+q):
      +ih = VL(q, B.half(a), B.half.lt(a, S.p2(q), h))
      Equal.trans(Nat, S.val(Con{B.odd(a), B.lsb(q, B.half(a))}), B.bup(B.odd(a), S.val(B.lsb(q, B.half(a)))), a,
        vcon(B.odd(a), B.lsb(q, B.half(a))),
        Equal.trans(Nat, B.bup(B.odd(a), S.val(B.lsb(q, B.half(a)))), B.bup(B.odd(a), B.half(a)), a,
          Equal.cong(Nat, Nat, z => B.bup(B.odd(a), z), S.val(B.lsb(q, B.half(a))), B.half(a), ih),
          W.bup.half(a)))

# adding a multiple of 2^L keeps the low L bits
def LU(+L: Nat, +t: Nat, +r: Nat) -> {B.lsb(L, Nat.add(W.U(L, t), r)) == B.lsb(L, r) : List<&2, Bool>}:
  match L:
    case 0n:
      {==}
    case 1n+(+q):
      +Y = W.U(q, t)
      +ih = LU(q, t, B.half(r))
      Equal.trans(List<&2, Bool>, Con{B.odd(Nat.add(Nat.double(Y), r)), B.lsb(q, B.half(Nat.add(Nat.double(Y), r)))}, Con{B.odd(r), B.lsb(q, Nat.add(Y, B.half(r)))}, Con{B.odd(r), B.lsb(q, B.half(r))},
        Equal.trans(List<&2, Bool>, Con{B.odd(Nat.add(Nat.double(Y), r)), B.lsb(q, B.half(Nat.add(Nat.double(Y), r)))}, Con{B.odd(r), B.lsb(q, B.half(Nat.add(Nat.double(Y), r)))}, Con{B.odd(r), B.lsb(q, Nat.add(Y, B.half(r)))},
          Equal.cong(Bool, List<&2, Bool>, b => Con{b, B.lsb(q, B.half(Nat.add(Nat.double(Y), r)))}, B.odd(Nat.add(Nat.double(Y), r)), B.odd(r), B.odd.add(Y, r)),
          Equal.cong(Nat, List<&2, Bool>, z => Con{B.odd(r), B.lsb(q, z)}, B.half(Nat.add(Nat.double(Y), r)), Nat.add(Y, B.half(r)), B.half.add(Y, r))),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, z => Con{B.odd(r), z}, B.lsb(q, Nat.add(Y, B.half(r))), B.lsb(q, B.half(r)), ih))

# x is 2^L (x >> L) plus its low L bits
def DEC(+L: Nat, +x: Nat) -> {x == Nat.add(W.U(L, W.hj(L, x)), S.val(B.lsb(L, x))) : Nat}:
  match L:
    case 0n:
      Equal.sym(Nat, Nat.add(x, 0n), x, Arr.C4.Nat.add_zero(x))
    case 1n+(+q):
      +hx = B.half(x)
      +V = S.val(B.lsb(q, hx))
      +b = B.odd(x)
      +Uq = W.U(q, W.hj(q, hx))
      +ih = DEC(q, hx)
      Equal.trans(Nat, x, B.bup(b, hx), Nat.add(Nat.double(W.U(q, B.half(W.hj(q, x)))), S.val(Con{b, B.lsb(q, hx)})),
        Equal.sym(Nat, B.bup(b, hx), x, W.bup.half(x)),
        Equal.trans(Nat, B.bup(b, hx), B.bup(b, Nat.add(Uq, V)), Nat.add(Nat.double(W.U(q, B.half(W.hj(q, x)))), S.val(Con{b, B.lsb(q, hx)})),
          Equal.cong(Nat, Nat, z => B.bup(b, z), hx, Nat.add(Uq, V), ih),
          Equal.trans(Nat, B.bup(b, Nat.add(Uq, V)), Nat.add(Nat.double(Uq), B.bup(b, V)), Nat.add(Nat.double(W.U(q, B.half(W.hj(q, x)))), S.val(Con{b, B.lsb(q, hx)})),
            W.bupadd(b, Uq, V),
            Equal.trans(Nat, Nat.add(Nat.double(Uq), B.bup(b, V)), Nat.add(Nat.double(W.U(q, B.half(W.hj(q, x)))), B.bup(b, V)), Nat.add(Nat.double(W.U(q, B.half(W.hj(q, x)))), S.val(Con{b, B.lsb(q, hx)})),
              Equal.cong(Nat, Nat, z => Nat.add(Nat.double(W.U(q, z)), B.bup(b, V)), W.hj(q, hx), B.half(W.hj(q, x)), W.hj.half(q, x)),
              Equal.cong(Nat, Nat, z => Nat.add(Nat.double(W.U(q, B.half(W.hj(q, x)))), z), B.bup(b, V), S.val(Con{b, B.lsb(q, hx)}), Equal.sym(Nat, S.val(Con{b, B.lsb(q, hx)}), B.bup(b, V), vcon(b, B.lsb(q, hx))))))))

# x below 2^(L + k): x >> L is below 2^k
def HJB(+L: Nat, +k: Nat, +x: Nat, +h: {Nat.is_lt(x, S.p2(Nat.add(L, k))) == True{} : Bool}) -> {Nat.is_lt(W.hj(L, x), S.p2(k)) == True{} : Bool}:
  match L:
    case 0n:
      h
    case 1n+(+q):
      +ih = HJB(q, k, B.half(x), B.half.lt(x, S.p2(Nat.add(q, k)), h))
      Equal.trans(Bool, Nat.is_lt(B.half(W.hj(q, x)), S.p2(k)), Nat.is_lt(W.hj(q, B.half(x)), S.p2(k)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(z, S.p2(k)), B.half(W.hj(q, x)), W.hj(q, B.half(x)), Equal.sym(Nat, W.hj(q, B.half(x)), B.half(W.hj(q, x)), W.hj.half(q, x))), ih)

def hbup(+b: Bool, +a: Nat) -> {B.half(B.bup(b, a)) == a : Nat}:
  match b:
    case False{}:
      B.half.dbl(a)
    case True{}:
      B.half.dbl1(a)

def obup(+b: Bool, +a: Nat) -> {B.odd(B.bup(b, a)) == b : Bool}:
  match b:
    case False{}:
      B.odd.dbl(a)
    case True{}:
      B.odd.dbl1(a)

# the low L bits of x are the code rv(L, x), most significant first
def LMR(+L: Nat, +x: Nat) -> {B.lsb(L, x) == S.msb(L, W.rv(L, x)) : List<&2, Bool>}:
  match L:
    case 0n:
      {==}
    case 1n+(+p):
      +b = B.odd(W.hj(p, x))
      +R = W.rv(p, x)
      +c = B.bup(b, R)
      +hc = B.bup.lt(b, R, S.p2(p), W.rv.lt(p, x))
      +ms = B.msb.snoc(p, c, hc, Nat.is_lt(c, S.p2(p)), {==})
      +e1 = Equal.trans(List<&2, Bool>, B.lsb(1n+p, x), B.lsb(Nat.add(p, 1n), x), S.app(B.lsb(p, x), [b]),
        Equal.cong(Nat, List<&2, Bool>, z => B.lsb(z, x), 1n+p, Nat.add(p, 1n), Equal.sym(Nat, Nat.add(p, 1n), 1n+p, Arr.BP.add.one(p))),
        W.lsb.split(p, 1n, x))
      +e2 = Equal.cong(List<&2, Bool>, List<&2, Bool>, z => S.app(z, [b]), B.lsb(p, x), S.msb(p, R), LMR(p, x))
      +e3 = Equal.trans(List<&2, Bool>, S.app(S.msb(p, R), [b]), S.app(S.msb(p, B.half(c)), [b]), S.app(S.msb(p, B.half(c)), [B.odd(c)]),
        Equal.cong(Nat, List<&2, Bool>, z => S.app(S.msb(p, z), [b]), R, B.half(c), Equal.sym(Nat, B.half(c), R, hbup(b, R))),
        Equal.cong(Bool, List<&2, Bool>, z => S.app(S.msb(p, B.half(c)), [z]), b, B.odd(c), Equal.sym(Bool, B.odd(c), b, obup(b, R))))
      Equal.trans(List<&2, Bool>, B.lsb(1n+p, x), S.app(B.lsb(p, x), [b]), S.msb(1n+p, c), e1,
        Equal.trans(List<&2, Bool>, S.app(B.lsb(p, x), [b]), S.app(S.msb(p, R), [b]), S.msb(1n+p, c), e2,
          Equal.trans(List<&2, Bool>, S.app(S.msb(p, R), [b]), S.app(S.msb(p, B.half(c)), [B.odd(c)]), S.msb(1n+p, c), e3,
            Equal.sym(List<&2, Bool>, S.msb(1n+p, c), S.app(S.msb(p, B.half(c)), [B.odd(c)]), ms))))

# equal-length fronts of equal lists are equal
def ai1(+xs: List<&2, Bool>, +ys: List<&2, Bool>, +as: List<&2, Bool>, +bs: List<&2, Bool>, +hl: {S.blen(xs) == S.blen(ys) : Nat}, +e: {S.app(xs, as) == S.app(ys, bs) : List<&2, Bool>}) -> {xs == ys : List<&2, Bool>}:
  match xs ys:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+y, +yt}:
      Arr.C1.Bool.clash.tf({[] == Con{y, yt} : List<&2, Bool>}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 0n, 1n+S.blen(yt), hl))
    case Con{+x, +xt} Nil{}:
      Arr.C1.Bool.clash.ft({Con{x, xt} == [] : List<&2, Bool>}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 1n+S.blen(xt), 0n, hl))
    case Con{+x, +xt} Con{+y, +yt}:
      +eh = Equal.cong(List<&2, Bool>, Bool, z => W.hdb(z), Con{x, S.app(xt, as)}, Con{y, S.app(yt, bs)}, e)
      +et = ai1(xt, yt, as, bs, Equal.cong(Nat, Nat, z => W.prd(z), 1n+S.blen(xt), 1n+S.blen(yt), hl), Equal.cong(List<&2, Bool>, List<&2, Bool>, z => W.tlb(z), Con{x, S.app(xt, as)}, Con{y, S.app(yt, bs)}, e))
      Equal.trans(List<&2, Bool>, Con{x, xt}, Con{y, xt}, Con{y, yt}, Equal.cong(Bool, List<&2, Bool>, z => Con{z, xt}, x, y, eh), Equal.cong(List<&2, Bool>, List<&2, Bool>, z => Con{y, z}, xt, yt, et))

# equal low L + k bits: equal low L bits
def PRE(+L: Nat, +k: Nat, +x: Nat, +y: Nat, +h: {B.lsb(Nat.add(L, k), x) == B.lsb(Nat.add(L, k), y) : List<&2, Bool>}) -> {B.lsb(L, x) == B.lsb(L, y) : List<&2, Bool>}:
  +e = Equal.trans(List<&2, Bool>, S.app(B.lsb(L, x), B.lsb(k, W.hj(L, x))), B.lsb(Nat.add(L, k), x), S.app(B.lsb(L, y), B.lsb(k, W.hj(L, y))),
    Equal.sym(List<&2, Bool>, B.lsb(Nat.add(L, k), x), S.app(B.lsb(L, x), B.lsb(k, W.hj(L, x))), W.lsb.split(L, k, x)),
    Equal.trans(List<&2, Bool>, B.lsb(Nat.add(L, k), x), B.lsb(Nat.add(L, k), y), S.app(B.lsb(L, y), B.lsb(k, W.hj(L, y))), h, W.lsb.split(L, k, y)))
  ai1(B.lsb(L, x), B.lsb(L, y), B.lsb(k, W.hj(L, x)), B.lsb(k, W.hj(L, y)), Equal.trans(Nat, S.blen(B.lsb(L, x)), L, S.blen(B.lsb(L, y)), W.blen.lsb(L, x), Equal.sym(Nat, S.blen(B.lsb(L, y)), L, W.blen.lsb(L, y))), e)

# reversing n bits onto a below 2^j stays below 2^(n + j)
def RVNB(+n: Nat, +c: Nat, +a: Nat, +j: Nat, +ha: {Nat.is_lt(a, S.p2(j)) == True{} : Bool}) -> {Nat.is_lt(B.rvn(n, c, a), S.p2(Nat.add(n, j))) == True{} : Bool}:
  match n:
    case 0n:
      ha
    case 1n+(+p):
      +ih = RVNB(p, B.half(c), B.bup(B.odd(c), a), 1n+j, B.bup.lt(B.odd(c), a, S.p2(j), ha))
      Equal.trans(Bool, Nat.is_lt(B.rvn(p, B.half(c), B.bup(B.odd(c), a)), S.p2(1n+Nat.add(p, j))), Nat.is_lt(B.rvn(p, B.half(c), B.bup(B.odd(c), a)), S.p2(Nat.add(p, 1n+j))), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(B.rvn(p, B.half(c), B.bup(B.odd(c), a)), S.p2(z)), 1n+Nat.add(p, j), Nat.add(p, 1n+j), Equal.sym(Nat, Nat.add(p, 1n+j), 1n+Nat.add(p, j), Arr.C4.Nat.add_succ(p, j))), ih)

# hrev's result is below 2^L
def REVB(+L: Nat, +c: U32, +hL: {Nat.is_lt(L, 32n) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(D.hrev(L, c, 0)), S.p2(L)) == True{} : Bool}:
  +hrj = Equal.trans(Bool, Nat.is_lt(Nat.add(L, 0n), 32n), Nat.is_lt(L, 32n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 32n), Nat.add(L, 0n), L, Arr.C4.Nat.add_zero(L)), hL)
  +e = B.hrev.ok(L, 0n, c, 0, {==}, hrj)
  +b = RVNB(L, U32.to_nat(c), U32.to_nat(0), 0n, {==})
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(D.hrev(L, c, 0)), S.p2(L)), Nat.is_lt(B.rvn(L, U32.to_nat(c), U32.to_nat(0)), S.p2(Nat.add(L, 0n))), True{},
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(D.hrev(L, c, 0)), S.p2(L)), Nat.is_lt(B.rvn(L, U32.to_nat(c), U32.to_nat(0)), S.p2(L)), Nat.is_lt(B.rvn(L, U32.to_nat(c), U32.to_nat(0)), S.p2(Nat.add(L, 0n))),
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, S.p2(L)), U32.to_nat(D.hrev(L, c, 0)), B.rvn(L, U32.to_nat(c), U32.to_nat(0)), e),
      Equal.cong(Nat, Bool, z => Nat.is_lt(B.rvn(L, U32.to_nat(c), U32.to_nat(0)), S.p2(z)), L, Nat.add(L, 0n), Equal.sym(Nat, Nat.add(L, 0n), L, Arr.C4.Nat.add_zero(L)))),
    b)
