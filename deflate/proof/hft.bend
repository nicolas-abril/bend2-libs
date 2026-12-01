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

# Small Nat and Bool facts
# ------------------------

def dd(+M: Nat) -> {Nat.double(M) == Nat.add(M, M) : Nat}:
  match M:
    case 0n:
      {==}
    case 1n+(+m):
      Equal.trans(Nat, 2n+Nat.double(m), 2n+Nat.add(m, m), 1n+Nat.add(m, 1n+m),
        Equal.cong(Nat, Nat, z => 2n+z, Nat.double(m), Nat.add(m, m), dd(m)),
        Equal.cong(Nat, Nat, z => 1n+z, 1n+Nat.add(m, m), Nat.add(m, 1n+m), Equal.sym(Nat, Nat.add(m, 1n+m), 1n+Nat.add(m, m), Arr.C4.Nat.add_succ(m, m))))

# a < M and b <= M: a + b < 2M
def add2(+a: Nat, +b: Nat, +M: Nat, +ha: {Nat.is_lt(a, M) == True{} : Bool}, +hb: {Nat.is_lt(M, b) == False{} : Bool}) -> {Nat.is_lt(Nat.add(a, b), Nat.double(M)) == True{} : Bool}:
  +l1 = Equal.trans(Bool, Nat.is_lt(Nat.add(a, b), Nat.add(M, b)), Nat.is_lt(Nat.add(b, a), Nat.add(b, M)), True{},
    Equal.trans(Bool, Nat.is_lt(Nat.add(a, b), Nat.add(M, b)), Nat.is_lt(Nat.add(b, a), Nat.add(M, b)), Nat.is_lt(Nat.add(b, a), Nat.add(b, M)),
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.add(M, b)), Nat.add(a, b), Nat.add(b, a), Arr.C4.Nat.add_comm(a, b)),
      Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(b, a), z), Nat.add(M, b), Nat.add(b, M), Arr.C4.Nat.add_comm(M, b))),
    Equal.trans(Bool, Nat.is_lt(Nat.add(b, a), Nat.add(b, M)), Nat.is_lt(a, M), True{}, Arr.V.Lt.sh(b, a, M), ha))
  +l2 = Equal.trans(Bool, Nat.is_lt(Nat.add(M, M), Nat.add(M, b)), Nat.is_lt(M, b), False{}, Arr.V.Lt.sh(M, M, b), hb)
  +l3 = H.lt.le.trans(Nat.add(a, b), Nat.add(M, b), Nat.add(M, M), l1, l2)
  Equal.trans(Bool, Nat.is_lt(Nat.add(a, b), Nat.double(M)), Nat.is_lt(Nat.add(a, b), Nat.add(M, M)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(a, b), z), Nat.double(M), Nat.add(M, M), dd(M)), l3)

# 2^k R + r < 2^k W when r < 2^k and R < W
def PLT(+k: Nat, +R: Nat, +r: Nat, +W: Nat, +hr: {Nat.is_lt(r, W.U(k, 1n)) == True{} : Bool}, +hRW: {Nat.is_lt(R, W) == True{} : Bool}) -> {Nat.is_lt(Nat.add(W.U(k, R), r), W.U(k, W)) == True{} : Bool}:
  +l1 = Equal.trans(Bool, Nat.is_lt(Nat.add(W.U(k, R), r), Nat.add(W.U(k, R), W.U(k, 1n))), Nat.is_lt(r, W.U(k, 1n)), True{}, Arr.V.Lt.sh(W.U(k, R), r, W.U(k, 1n)), hr)
  +l2 = Equal.trans(Bool, Nat.is_lt(Nat.add(W.U(k, R), r), W.U(k, 1n+R)), Nat.is_lt(Nat.add(W.U(k, R), r), Nat.add(W.U(k, R), W.U(k, 1n))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(W.U(k, R), r), z), W.U(k, 1n+R), Nat.add(W.U(k, R), W.U(k, 1n)), W.ulin(k, R)), l1)
  +l3 = W.up.le(k, 1n+R, W, H.lt.le(R, W, hRW))
  H.lt.le.trans(Nat.add(W.U(k, R), r), W.U(k, 1n+R), W.U(k, W), l2, l3)

# up a (up b x) = up (a + b) x
def upa(+a: Nat, +b: Nat, +x: Nat) -> {Arr.C4.Nat.up(a, Arr.C4.Nat.up(b, x)) == Arr.C4.Nat.up(Nat.add(a, b), x) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => Nat.double(z), Arr.C4.Nat.up(p, Arr.C4.Nat.up(b, x)), Arr.C4.Nat.up(Nat.add(p, b), x), upa(p, b, x))

def orT(+x: Bool) -> {Bool.or(x, True{}) == True{} : Bool}:
  match x:
    case False{}:
      {==}
    case True{}:
      {==}

def pp(+e: Bool, +h: Bool, +v: U32, +X: U32) -> {Bool.pick(U32, h, v, Bool.pick(U32, e, v, X)) == Bool.pick(U32, Bool.or(e, h), v, X) : U32}:
  match e h:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

# reading after a put
def putr(b: Bool, +F: Arr.D.BT, +a: Nat, +i: Nat, +v: U32, +hF: {Arr.AR.perf(9n, F) == True{} : Bool}, +ha: {Nat.is_lt(a, Arr.AR.P2(9n)) == True{} : Bool}, +hi: {Nat.is_lt(i, Arr.AR.P2(9n)) == True{} : Bool}, +eb: {Nat.is_eq(a, i) == b : Bool}) -> {Arr.AR.A.at(9n, Arr.AR.A.put(9n, F, a, v), i) == Bool.pick(U32, b, v, Arr.AR.A.at(9n, F, i)) : U32}:
  match b:
    case True{}:
      +e = K.eqt(a, i, eb)
      Equal.trans(U32, Arr.AR.A.at(9n, Arr.AR.A.put(9n, F, a, v), i), Arr.AR.A.at(9n, Arr.AR.A.put(9n, F, a, v), a), v,
        Equal.cong(Nat, U32, z => Arr.AR.A.at(9n, Arr.AR.A.put(9n, F, a, v), z), i, a, Equal.sym(Nat, a, i, e)),
        Arr.AR.at.put.same(9n, F, a, v, hF))
    case False{}:
      Arr.AR.at.put.other(9n, F, a, i, v, hF, ha, hi, Equal.trans(Bool, Nat.is_eq(i, a), Nat.is_eq(a, i), False{}, K.eq.comm(i, a), eb))

# hfast_fill
# ----------
# k puts of v at 2^L j + r, 2^L (j + 1) + r, ...

def ffill(+k: Nat, +F: Arr.D.BT, +r: Nat, +L: Nat, +j: Nat, +v: U32) -> Arr.D.BT:
  match k:
    case 0n:
      F
    case 1n+(+p):
      ffill(p, Arr.AR.A.put(9n, F, Nat.add(W.U(L, j), r), v), r, L, 1n+j, v)

def ffill.perf(+k: Nat, +F: Arr.D.BT, +r: Nat, +L: Nat, +j: Nat, +v: U32, +hF: {Arr.AR.perf(9n, F) == True{} : Bool}) -> {Arr.AR.perf(9n, ffill(k, F, r, L, j, v)) == True{} : Bool}:
  match k:
    case 0n:
      hF
    case 1n+(+p):
      ffill.perf(p, Arr.AR.A.put(9n, F, Nat.add(W.U(L, j), r), v), r, L, 1n+j, v, Arr.AR.perf.put(9n, F, Nat.add(W.U(L, j), r), v, hF))

# whether one of the k puts lands on idx
def hitf(+k: Nat, +r: Nat, +L: Nat, +j: Nat, +idx: Nat) -> Bool:
  match k:
    case 0n:
      False{}
    case 1n+(+p):
      Bool.or(Nat.is_eq(Nat.add(W.U(L, j), r), idx), hitf(p, r, L, 1n+j, idx))

# j + 1 + p <= Q: j < Q and j + 1 + p' ... stepping
def jq(+j: Nat, +p: Nat, +Q: Nat, +h: {Nat.is_lt(Nat.add(j, 1n+p), 1n+Q) == True{} : Bool}) -> {Nat.is_lt(j, Q) == True{} : Bool}:
  Arr.V.Lt.mono(j, p, Q, Equal.trans(Bool, Nat.is_lt(1n+Nat.add(j, p), 1n+Q), Nat.is_lt(Nat.add(j, 1n+p), 1n+Q), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Q), 1n+Nat.add(j, p), Nat.add(j, 1n+p), Equal.sym(Nat, Nat.add(j, 1n+p), 1n+Nat.add(j, p), Arr.C4.Nat.add_succ(j, p))), h))

def jstep(+j: Nat, +p: Nat, +Q: Nat, +h: {Nat.is_lt(Nat.add(j, 1n+p), 1n+Q) == True{} : Bool}) -> {Nat.is_lt(Nat.add(1n+j, p), 1n+Q) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(1n+Nat.add(j, p), 1n+Q), Nat.is_lt(Nat.add(j, 1n+p), 1n+Q), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Q), 1n+Nat.add(j, p), Nat.add(j, 1n+p), Equal.sym(Nat, Nat.add(j, 1n+p), 1n+Nat.add(j, p), Arr.C4.Nat.add_succ(j, p))), h)

# the position of put j is below 2^9
def posb(+r: Nat, +L: Nat, +j: Nat, +Q: Nat, +hr: {Nat.is_lt(r, W.U(L, 1n)) == True{} : Bool}, +hj: {Nat.is_lt(j, Q) == True{} : Bool}, +hQ: {W.U(L, Q) == Arr.AR.P2(9n) : Nat}) -> {Nat.is_lt(Nat.add(W.U(L, j), r), Arr.AR.P2(9n)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Nat.add(W.U(L, j), r), Arr.AR.P2(9n)), Nat.is_lt(Nat.add(W.U(L, j), r), W.U(L, Q)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(W.U(L, j), r), z), Arr.AR.P2(9n), W.U(L, Q), Equal.sym(Nat, W.U(L, Q), Arr.AR.P2(9n), hQ)),
    PLT(L, j, r, Q, hr, hj))

# the entry at idx after the puts
def FR(+k: Nat, +F: Arr.D.BT, +hF: {Arr.AR.perf(9n, F) == True{} : Bool}, +r: Nat, +L: Nat, +j: Nat, +v: U32, +idx: Nat, +hidx: {Nat.is_lt(idx, Arr.AR.P2(9n)) == True{} : Bool}, +hr: {Nat.is_lt(r, W.U(L, 1n)) == True{} : Bool}, +Q: Nat, +hjk: {Nat.is_lt(Nat.add(j, k), 1n+Q) == True{} : Bool}, +hQ: {W.U(L, Q) == Arr.AR.P2(9n) : Nat}) -> {Arr.AR.A.at(9n, ffill(k, F, r, L, j, v), idx) == Bool.pick(U32, hitf(k, r, L, j, idx), v, Arr.AR.A.at(9n, F, idx)) : U32}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +a = Nat.add(W.U(L, j), r)
      +F2 = Arr.AR.A.put(9n, F, a, v)
      +ha = posb(r, L, j, Q, hr, jq(j, p, Q, hjk), hQ)
      +ih = FR(p, F2, Arr.AR.perf.put(9n, F, a, v, hF), r, L, 1n+j, v, idx, hidx, hr, Q, jstep(j, p, Q, hjk), hQ)
      +e = Nat.is_eq(a, idx)
      +h = hitf(p, r, L, 1n+j, idx)
      Equal.trans(U32, Arr.AR.A.at(9n, ffill(p, F2, r, L, 1n+j, v), idx), Bool.pick(U32, h, v, Arr.AR.A.at(9n, F2, idx)), Bool.pick(U32, Bool.or(e, h), v, Arr.AR.A.at(9n, F, idx)), ih,
        Equal.trans(U32, Bool.pick(U32, h, v, Arr.AR.A.at(9n, F2, idx)), Bool.pick(U32, h, v, Bool.pick(U32, e, v, Arr.AR.A.at(9n, F, idx))), Bool.pick(U32, Bool.or(e, h), v, Arr.AR.A.at(9n, F, idx)),
          Equal.cong(U32, U32, z => Bool.pick(U32, h, v, z), Arr.AR.A.at(9n, F2, idx), Bool.pick(U32, e, v, Arr.AR.A.at(9n, F, idx)), putr(e, F, a, idx, v, hF, ha, hidx, {==})),
          pp(e, h, v, Arr.AR.A.at(9n, F, idx))))

# a put that lands on idx: idx has r's low L bits
def ha.b(b: Bool, +p: Nat, +r: Nat, +L: Nat, +j: Nat, +idx: Nat, +eb: {Nat.is_eq(Nat.add(W.U(L, j), r), idx) == b : Bool}, +hh: {Bool.or(b, hitf(p, r, L, 1n+j, idx)) == True{} : Bool}, ih: {hitf(p, r, L, 1n+j, idx) == True{} : Bool} -> {B.lsb(L, idx) == B.lsb(L, r) : List<&2, Bool>}) -> {B.lsb(L, idx) == B.lsb(L, r) : List<&2, Bool>}:
  match b:
    case True{}:
      +e = K.eqt(Nat.add(W.U(L, j), r), idx, eb)
      Equal.trans(List<&2, Bool>, B.lsb(L, idx), B.lsb(L, Nat.add(W.U(L, j), r)), B.lsb(L, r), Equal.cong(Nat, List<&2, Bool>, z => B.lsb(L, z), idx, Nat.add(W.U(L, j), r), Equal.sym(Nat, Nat.add(W.U(L, j), r), idx, e)), LU(L, j, r))
    case False{}:
      ih(hh)

def HA(+k: Nat, +r: Nat, +L: Nat, +j: Nat, +idx: Nat, +hh: {hitf(k, r, L, j, idx) == True{} : Bool}) -> {B.lsb(L, idx) == B.lsb(L, r) : List<&2, Bool>}:
  match k:
    case 0n:
      Arr.C1.Bool.clash.ft({B.lsb(L, idx) == B.lsb(L, r) : List<&2, Bool>}, hh)
    case 1n+(+p):
      ha.b(Nat.is_eq(Nat.add(W.U(L, j), r), idx), p, r, L, j, idx, {==}, hh, h2 => HA(p, r, L, 1n+j, idx, h2))

# the put t < k lands on idx = 2^L (j + t) + r
def HBt(+k: Nat, +r: Nat, +L: Nat, +j: Nat, +idx: Nat, +t: Nat, +ht: {Nat.is_lt(t, k) == True{} : Bool}, +he: {idx == Nat.add(W.U(L, Nat.add(j, t)), r) : Nat}) -> {hitf(k, r, L, j, idx) == True{} : Bool}:
  match k t:
    case 0n t:
      Arr.C1.Bool.clash.ft({hitf(0n, r, L, j, idx) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(t, 0n), True{}, Equal.sym(Bool, Nat.is_lt(t, 0n), False{}, Arr.V.Lt.no0(t)), ht))
    case 1n+(+p) 0n:
      +e1 = Equal.trans(Nat, Nat.add(W.U(L, j), r), Nat.add(W.U(L, Nat.add(j, 0n)), r), idx,
        Equal.cong(Nat, Nat, z => Nat.add(W.U(L, z), r), j, Nat.add(j, 0n), Equal.sym(Nat, Nat.add(j, 0n), j, Arr.C4.Nat.add_zero(j))),
        Equal.sym(Nat, idx, Nat.add(W.U(L, Nat.add(j, 0n)), r), he))
      Equal.cong(Bool, Bool, z => Bool.or(z, hitf(p, r, L, 1n+j, idx)), Nat.is_eq(Nat.add(W.U(L, j), r), idx), True{}, T.toEq(Nat.add(W.U(L, j), r), idx, e1))
    case 1n+(+p) 1n+(+q):
      +he2 = Equal.trans(Nat, idx, Nat.add(W.U(L, Nat.add(j, 1n+q)), r), Nat.add(W.U(L, 1n+Nat.add(j, q)), r), he,
        Equal.cong(Nat, Nat, z => Nat.add(W.U(L, z), r), Nat.add(j, 1n+q), 1n+Nat.add(j, q), Arr.C4.Nat.add_succ(j, q)))
      +ih = HBt(p, r, L, 1n+j, idx, q, ht, he2)
      Equal.trans(Bool, Bool.or(Nat.is_eq(Nat.add(W.U(L, j), r), idx), hitf(p, r, L, 1n+j, idx)), Bool.or(Nat.is_eq(Nat.add(W.U(L, j), r), idx), True{}), True{},
        Equal.cong(Bool, Bool, z => Bool.or(Nat.is_eq(Nat.add(W.U(L, j), r), idx), z), hitf(p, r, L, 1n+j, idx), True{}, ih),
        orT(Nat.is_eq(Nat.add(W.U(L, j), r), idx)))

# the code: hfast_fill is ffill
def FF(+k: Nat, +F: Arr.D.BT, +hF: {Arr.AR.perf(9n, F) == True{} : Bool}, +r: Nat, +L: Nat, +j: Nat, +v: U32, +aU: U32, +ha: {U32.to_nat(aU) == Nat.add(W.U(L, j), r) : Nat}, +sU: U32, +hs: {U32.to_nat(sU) == W.U(L, 1n) : Nat}, +hr: {Nat.is_lt(r, W.U(L, 1n)) == True{} : Bool}, +Q: Nat, +hjk: {Nat.is_lt(Nat.add(j, k), 1n+Q) == True{} : Bool}, +hQ: {W.U(L, Q) == Arr.AR.P2(9n) : Nat}) -> {D.hfast_fill(k, Arr.AR.toArr(F), aU, sU, v) == Arr.AR.toArr(ffill(k, F, r, L, j, v)) : Array<U32>}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +a = Nat.add(W.U(L, j), r)
      +F2 = Arr.AR.A.put(9n, F, a, v)
      +hjQ = jq(j, p, Q, hjk)
      +hpa = posb(r, L, j, Q, hr, hjQ, hQ)
      +haU = Equal.trans(Bool, Nat.is_lt(U32.to_nat(aU), Arr.AR.P2(9n)), Nat.is_lt(a, Arr.AR.P2(9n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(9n)), U32.to_nat(aU), a, ha), hpa)
      +s1 = Arr.AR.set.ok(9n, Arr.AR.toArr(F), F, {==}, hF, {==}, aU, v, haU)
      +s2 = Equal.cong(Nat, Array<U32>, z => Arr.AR.toArr(Arr.AR.A.put(9n, F, z, v)), U32.to_nat(aU), a, ha)
      +hS = W.up.le(L, 1n, Q, H.lt.le(0n, Q, Arr.BP.le.lt.trans(0n, j, Q, Arr.V.Lt.no0(j), hjQ)))
      +hS9 = Equal.trans(Bool, Nat.is_lt(Arr.AR.P2(9n), W.U(L, 1n)), Nat.is_lt(W.U(L, Q), W.U(L, 1n)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, W.U(L, 1n)), Arr.AR.P2(9n), W.U(L, Q), Equal.sym(Nat, W.U(L, Q), Arr.AR.P2(9n), hQ)), hS)
      +x10 = add2(a, W.U(L, 1n), Arr.AR.P2(9n), hpa, hS9)
      +ex = Equal.trans(Nat, Nat.add(U32.to_nat(aU), U32.to_nat(sU)), Nat.add(a, U32.to_nat(sU)), Nat.add(a, W.U(L, 1n)),
        Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(sU)), U32.to_nat(aU), a, ha),
        Equal.cong(Nat, Nat, z => Nat.add(a, z), U32.to_nat(sU), W.U(L, 1n), hs))
      +hov = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(aU), U32.to_nat(sU)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(Nat.add(a, W.U(L, 1n)), Arr.C4.Nat.up(32n, 1n)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(U32.to_nat(aU), U32.to_nat(sU)), Nat.add(a, W.U(L, 1n)), ex),
        W.b32(10n, {==}, Nat.add(a, W.U(L, 1n)), Nat.add(a, W.U(L, 1n)), H.lt.irr(Nat.add(a, W.U(L, 1n))), x10))
      +e3 = Equal.trans(Nat, Nat.add(a, W.U(L, 1n)), Nat.add(W.U(L, j), Nat.add(r, W.U(L, 1n))), Nat.add(W.U(L, 1n+j), r),
        Arr.C4.Nat.add_assoc(W.U(L, j), r, W.U(L, 1n)),
        Equal.trans(Nat, Nat.add(W.U(L, j), Nat.add(r, W.U(L, 1n))), Nat.add(W.U(L, j), Nat.add(W.U(L, 1n), r)), Nat.add(W.U(L, 1n+j), r),
          Equal.cong(Nat, Nat, z => Nat.add(W.U(L, j), z), Nat.add(r, W.U(L, 1n)), Nat.add(W.U(L, 1n), r), Arr.C4.Nat.add_comm(r, W.U(L, 1n))),
          Equal.trans(Nat, Nat.add(W.U(L, j), Nat.add(W.U(L, 1n), r)), Nat.add(Nat.add(W.U(L, j), W.U(L, 1n)), r), Nat.add(W.U(L, 1n+j), r),
            Equal.sym(Nat, Nat.add(Nat.add(W.U(L, j), W.U(L, 1n)), r), Nat.add(W.U(L, j), Nat.add(W.U(L, 1n), r)), Arr.C4.Nat.add_assoc(W.U(L, j), W.U(L, 1n), r)),
            Equal.cong(Nat, Nat, z => Nat.add(z, r), Nat.add(W.U(L, j), W.U(L, 1n)), W.U(L, 1n+j), Equal.sym(Nat, W.U(L, 1n+j), Nat.add(W.U(L, j), W.U(L, 1n)), W.ulin(L, j))))))
      +ha2 = Equal.trans(Nat, U32.to_nat((aU + sU : U32)), Nat.add(U32.to_nat(aU), U32.to_nat(sU)), Nat.add(W.U(L, 1n+j), r), Arr.BP.U.add(aU, sU, hov), Equal.trans(Nat, Nat.add(U32.to_nat(aU), U32.to_nat(sU)), Nat.add(a, W.U(L, 1n)), Nat.add(W.U(L, 1n+j), r), ex, e3))
      +ih = FF(p, F2, Arr.AR.perf.put(9n, F, a, v, hF), r, L, 1n+j, v, (aU + sU : U32), ha2, sU, hs, hr, Q, jstep(j, p, Q, hjk), hQ)
      Equal.trans(Array<U32>, D.hfast_fill(p, Array.set(U32, Arr.AR.toArr(F), aU, v), (aU + sU : U32), sU, v), D.hfast_fill(p, Arr.AR.toArr(F2), (aU + sU : U32), sU, v), Arr.AR.toArr(ffill(p, F2, r, L, 1n+j, v)),
        Equal.cong(Array<U32>, Array<U32>, x => D.hfast_fill(p, x, (aU + sU : U32), sU, v), Array.set(U32, Arr.AR.toArr(F), aU, v), Arr.AR.toArr(F2), Equal.trans(Array<U32>, Array.set(U32, Arr.AR.toArr(F), aU, v), Arr.AR.toArr(Arr.AR.A.put(9n, F, U32.to_nat(aU), v)), Arr.AR.toArr(F2), s1, s2)),
        ih)

# Which puts reach an index
# -------------------------
# the puts of a length-L code c (L <= 9) at hrev(c) + 2^L t, t < 2^(9 - L),
# reach idx exactly when the low L bits of idx (and so of X, which shares
# idx's low nine bits) read c

def ER(+L: Nat, +h32: {Nat.is_lt(L, 32n) == True{} : Bool}, +cU: U32, +C: Nat, +hC: {U32.to_nat(cU) == C : Nat}, +hCL: {Nat.is_lt(C, S.p2(L)) == True{} : Bool}) -> {B.lsb(L, U32.to_nat(D.hrev(L, cU, 0))) == S.msb(L, C) : List<&2, Bool>}:
  +hcL = Equal.trans(Bool, Nat.is_lt(U32.to_nat(cU), S.p2(L)), Nat.is_lt(C, S.p2(L)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, S.p2(L)), U32.to_nat(cU), C, hC), hCL)
  Equal.trans(List<&2, Bool>, B.lsb(L, U32.to_nat(D.hrev(L, cU, 0))), S.bitsn(L, D.hrev(L, cU, 0)), S.msb(L, C),
    Equal.sym(List<&2, Bool>, S.bitsn(L, D.hrev(L, cU, 0)), B.lsb(L, U32.to_nat(D.hrev(L, cU, 0))), B.bitsn.lsb(L, D.hrev(L, cU, 0))),
    Equal.trans(List<&2, Bool>, S.bitsn(L, D.hrev(L, cU, 0)), S.msb(L, U32.to_nat(cU)), S.msb(L, C), B.hrev.bits(L, cU, hcL, h32),
      Equal.cong(Nat, List<&2, Bool>, z => S.msb(L, z), U32.to_nat(cU), C, hC)))

def l32(+L: Nat, +hL: {Nat.is_lt(L, 10n) == True{} : Bool}) -> {Nat.is_lt(L, 32n) == True{} : Bool}:
  Arr.BP.lt.trans(L, 10n, 32n, hL, {==})

def e9(+L: Nat, +hL: {Nat.is_lt(L, 10n) == True{} : Bool}) -> {Nat.add(L, Nat.sub(9n, L)) == 9n : Nat}:
  T.add.sub(L, 9n, Arr.BP.lt.succ.flip(L, 9n, hL))

def heT(+L: Nat, +hL: {Nat.is_lt(L, 10n) == True{} : Bool}, +cU: U32, +C: Nat, +hC: {U32.to_nat(cU) == C : Nat}, +hCL: {Nat.is_lt(C, S.p2(L)) == True{} : Bool}, +idx: Nat, +hidx: {Nat.is_lt(idx, Arr.AR.P2(9n)) == True{} : Bool}, +X: Nat, +hX: {B.lsb(9n, idx) == B.lsb(9n, X) : List<&2, Bool>}, +e: {W.rv(L, X) == C : Nat}) -> {hitf(Arr.AR.P2(Nat.sub(9n, L)), U32.to_nat(D.hrev(L, cU, 0)), L, 0n, idx) == True{} : Bool}:
  +r = U32.to_nat(D.hrev(L, cU, 0))
  +M = Nat.sub(9n, L)
  +q9 = e9(L, hL)
  +er = ER(L, l32(L, hL), cU, C, hC, hCL)
  +hx9 = Equal.trans(List<&2, Bool>, B.lsb(Nat.add(L, M), idx), B.lsb(9n, idx), B.lsb(Nat.add(L, M), X),
    Equal.cong(Nat, List<&2, Bool>, z => B.lsb(z, idx), Nat.add(L, M), 9n, q9),
    Equal.trans(List<&2, Bool>, B.lsb(9n, idx), B.lsb(9n, X), B.lsb(Nat.add(L, M), X), hX, Equal.cong(Nat, List<&2, Bool>, z => B.lsb(z, X), 9n, Nat.add(L, M), Equal.sym(Nat, Nat.add(L, M), 9n, q9))))
  +pl = PRE(L, M, idx, X, hx9)
  +eI = Equal.trans(List<&2, Bool>, B.lsb(L, idx), B.lsb(L, X), B.lsb(L, r), pl,
    Equal.trans(List<&2, Bool>, B.lsb(L, X), S.msb(L, W.rv(L, X)), B.lsb(L, r), LMR(L, X),
      Equal.trans(List<&2, Bool>, S.msb(L, W.rv(L, X)), S.msb(L, C), B.lsb(L, r), Equal.cong(Nat, List<&2, Bool>, z => S.msb(L, z), W.rv(L, X), C, e), Equal.sym(List<&2, Bool>, B.lsb(L, r), S.msb(L, C), er))))
  +ev = Equal.trans(Nat, S.val(B.lsb(L, idx)), S.val(B.lsb(L, r)), r, Equal.cong(List<&2, Bool>, Nat, z => S.val(z), B.lsb(L, idx), B.lsb(L, r), eI), VL(L, r, REVB(L, cU, l32(L, hL))))
  +t = W.hj(L, idx)
  +he = Equal.trans(Nat, idx, Nat.add(W.U(L, t), S.val(B.lsb(L, idx))), Nat.add(W.U(L, t), r), DEC(L, idx), Equal.cong(Nat, Nat, z => Nat.add(W.U(L, t), z), S.val(B.lsb(L, idx)), r, ev))
  +hi2 = Equal.trans(Bool, Nat.is_lt(idx, S.p2(Nat.add(L, M))), Nat.is_lt(idx, S.p2(9n)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(idx, S.p2(z)), Nat.add(L, M), 9n, q9),
    Equal.trans(Bool, Nat.is_lt(idx, S.p2(9n)), Nat.is_lt(idx, Arr.AR.P2(9n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(idx, z), S.p2(9n), Arr.AR.P2(9n), B.p2.P2(9n)), hidx))
  +ht = Equal.trans(Bool, Nat.is_lt(t, Arr.AR.P2(M)), Nat.is_lt(t, S.p2(M)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(t, z), Arr.AR.P2(M), S.p2(M), Equal.sym(Nat, S.p2(M), Arr.AR.P2(M), B.p2.P2(M))), HJB(L, M, idx, hi2))
  HBt(Arr.AR.P2(M), r, L, 0n, idx, t, ht, he)

def heF(c: Bool, +L: Nat, +hL: {Nat.is_lt(L, 10n) == True{} : Bool}, +cU: U32, +C: Nat, +hC: {U32.to_nat(cU) == C : Nat}, +hCL: {Nat.is_lt(C, S.p2(L)) == True{} : Bool}, +idx: Nat, +X: Nat, +hX: {B.lsb(9n, idx) == B.lsb(9n, X) : List<&2, Bool>}, +ne: {Nat.is_eq(W.rv(L, X), C) == False{} : Bool}, +ec: {hitf(Arr.AR.P2(Nat.sub(9n, L)), U32.to_nat(D.hrev(L, cU, 0)), L, 0n, idx) == c : Bool}) -> {hitf(Arr.AR.P2(Nat.sub(9n, L)), U32.to_nat(D.hrev(L, cU, 0)), L, 0n, idx) == False{} : Bool}:
  match c:
    case False{}:
      ec
    case True{}:
      +r = U32.to_nat(D.hrev(L, cU, 0))
      +M = Nat.sub(9n, L)
      +q9 = e9(L, hL)
      +eM = Equal.trans(List<&2, Bool>, B.lsb(L, idx), B.lsb(L, r), S.msb(L, C), HA(Arr.AR.P2(M), r, L, 0n, idx, ec), ER(L, l32(L, hL), cU, C, hC, hCL))
      +R = B.lsb(M, W.hj(L, idx))
      +es = Equal.trans(List<&2, Bool>, B.lsb(Nat.add(L, M), X), B.lsb(9n, X), S.app(S.msb(L, C), R),
        Equal.cong(Nat, List<&2, Bool>, z => B.lsb(z, X), Nat.add(L, M), 9n, q9),
        Equal.trans(List<&2, Bool>, B.lsb(9n, X), B.lsb(9n, idx), S.app(S.msb(L, C), R), Equal.sym(List<&2, Bool>, B.lsb(9n, idx), B.lsb(9n, X), hX),
          Equal.trans(List<&2, Bool>, B.lsb(9n, idx), B.lsb(Nat.add(L, M), idx), S.app(S.msb(L, C), R), Equal.cong(Nat, List<&2, Bool>, z => B.lsb(z, idx), 9n, Nat.add(L, M), Equal.sym(Nat, Nat.add(L, M), 9n, q9)),
            Equal.trans(List<&2, Bool>, B.lsb(Nat.add(L, M), idx), S.app(B.lsb(L, idx), R), S.app(S.msb(L, C), R), W.lsb.split(L, M, idx),
              Equal.cong(List<&2, Bool>, List<&2, Bool>, z => S.app(z, R), B.lsb(L, idx), S.msb(L, C), eM)))))
      +ev = W.RVL(L, M, X, C, R, hCL, es)
      Arr.C1.Bool.clash.tf({hitf(Arr.AR.P2(M), r, L, 0n, idx) == False{} : Bool}, Equal.trans(Bool, True{}, Nat.is_eq(W.rv(L, X), C), False{}, Equal.sym(Bool, Nat.is_eq(W.rv(L, X), C), True{}, T.toEq(W.rv(L, X), C, ev)), ne))

def heb(b: Bool, +L: Nat, +hL: {Nat.is_lt(L, 10n) == True{} : Bool}, +cU: U32, +C: Nat, +hC: {U32.to_nat(cU) == C : Nat}, +hCL: {Nat.is_lt(C, S.p2(L)) == True{} : Bool}, +idx: Nat, +hidx: {Nat.is_lt(idx, Arr.AR.P2(9n)) == True{} : Bool}, +X: Nat, +hX: {B.lsb(9n, idx) == B.lsb(9n, X) : List<&2, Bool>}, +eb: {Nat.is_eq(W.rv(L, X), C) == b : Bool}) -> {hitf(Arr.AR.P2(Nat.sub(9n, L)), U32.to_nat(D.hrev(L, cU, 0)), L, 0n, idx) == b : Bool}:
  match b:
    case True{}:
      heT(L, hL, cU, C, hC, hCL, idx, hidx, X, hX, K.eqt(W.rv(L, X), C, eb))
    case False{}:
      heF(hitf(Arr.AR.P2(Nat.sub(9n, L)), U32.to_nat(D.hrev(L, cU, 0)), L, 0n, idx), L, hL, cU, C, hC, hCL, idx, X, hX, eb, {==})

def HE(+L: Nat, +hL: {Nat.is_lt(L, 10n) == True{} : Bool}, +cU: U32, +C: Nat, +hC: {U32.to_nat(cU) == C : Nat}, +hCL: {Nat.is_lt(C, S.p2(L)) == True{} : Bool}, +idx: Nat, +hidx: {Nat.is_lt(idx, Arr.AR.P2(9n)) == True{} : Bool}, +X: Nat, +hX: {B.lsb(9n, idx) == B.lsb(9n, X) : List<&2, Bool>}) -> {hitf(Arr.AR.P2(Nat.sub(9n, L)), U32.to_nat(D.hrev(L, cU, 0)), L, 0n, idx) == Nat.is_eq(W.rv(L, X), C) : Bool}:
  heb(Nat.is_eq(W.rv(L, X), C), L, hL, cU, C, hC, hCL, idx, hidx, X, hX, {==})
