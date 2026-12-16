# Huffman layer, the decoder's fast table of a kind kd (D.Tk, root
# Rt(kd) bits): hf_loop and hfast_fill
# modelled on Data trees, and the entry at one index read off the code.
import Base
import ./spec.bend as S
import ../../proof-kit/array.bend as Arr
import ./hmath.bend as H
import ./hbits.bend as B
import ./hcnt.bend as K
import ./henc.bend as E
import ./hdec.bend as W
import ./htab.bend as T
import ./hfast.bend as HF
import ../../proof-kit/packed.bend as Pk
import ../deflate.bend as D
import ../../proof-kit/nat.bend as Nt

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
      +et = ai1(xt, yt, as, bs, Equal.cong(Nat, Nat, z => Nt.prd(z), 1n+S.blen(xt), 1n+S.blen(yt), hl), Equal.cong(List<&2, Bool>, List<&2, Bool>, z => W.tlb(z), Con{x, S.app(xt, as)}, Con{y, S.app(yt, bs)}, e))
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

# Table kinds
# -----------
# the root of kind kd's table, as a Nat, and its bounds
def Rt(+kd: D.Tk) -> Nat:
  U32.to_nat(D.tk_root(kd))

def rt15(+kd: D.Tk) -> {Nat.is_lt(Rt(kd), 15n) == True{} : Bool}:
  match kd:
    case D.KP{}:
      {==}
    case D.KL{}:
      {==}
    case D.KF{}:
      {==}
    case D.KD{}:
      {==}

def rt16(+kd: D.Tk) -> {Nat.is_lt(1n+Rt(kd), 16n) == True{} : Bool}:
  match kd:
    case D.KP{}:
      {==}
    case D.KL{}:
      {==}
    case D.KF{}:
      {==}
    case D.KD{}:
      {==}

def rt16s(+kd: D.Tk) -> {Nat.is_lt(2n+Rt(kd), 16n) == True{} : Bool}:
  match kd:
    case D.KP{}:
      {==}
    case D.KL{}:
      {==}
    case D.KF{}:
      {==}
    case D.KD{}:
      {==}

def rt16w(+kd: D.Tk) -> {Nat.is_lt(Rt(kd), 16n) == True{} : Bool}:
  match kd:
    case D.KP{}:
      {==}
    case D.KL{}:
      {==}
    case D.KF{}:
      {==}
    case D.KD{}:
      {==}

def rt32(+kd: D.Tk) -> {Nat.is_lt(Rt(kd), 32n) == True{} : Bool}:
  match kd:
    case D.KP{}:
      {==}
    case D.KL{}:
      {==}
    case D.KF{}:
      {==}
    case D.KD{}:
      {==}

def rt32s(+kd: D.Tk) -> {Nat.is_lt(1n+Rt(kd), 32n) == True{} : Bool}:
  match kd:
    case D.KP{}:
      {==}
    case D.KL{}:
      {==}
    case D.KF{}:
      {==}
    case D.KD{}:
      {==}

# the array of 2^d entries v
def Ct.two(+t: Arr.D.BT) -> Arr.D.BT:
  Arr.BTN{t, t}

def Ct(+d: Nat, +v: U32) -> Arr.D.BT:
  match d:
    case 0n:
      Arr.BTL{v}
    case 1n+e:
      Ct.two(Ct(e, v))

def Ct.new(+d: Nat, +v: U32) -> {Array.new(U32, d, v) == Arr.AR.toArr(Ct(d, v)) : Array<U32>}:
  match d:
    case 0n:
      {==}
    case 1n+p:
      %Ct.new(p, v) : {ANode{Array.new(U32, p, v), Array.new(U32, p, v)} == ANode{_, _} : Array<U32>}
      {==}

def Ct.perf(+d: Nat, +v: U32) -> {Arr.AR.perf(d, Ct(d, v)) == True{} : Bool}:
  match d:
    case 0n:
      {==}
    case 1n+e:
      Equal.cong(Bool, Bool, z => Bool.and(z, z), Arr.AR.perf(e, Ct(e, v)), True{}, Ct.perf(e, v))

def Ct.at(+d: Nat, +v: U32, +k: Nat) -> {Arr.AR.A.at(d, Ct(d, v), k) == v : U32}:
  match d:
    case 0n:
      {==}
    case 1n+e:
      +c = Nat.is_lt(k, Arr.AR.P2(e))
      +k2 = Nat.sub(k, Arr.AR.P2(e))
      +e1 = Equal.cong(U32, U32, z => Bool.pick(U32, c, z, Arr.AR.A.at(e, Ct(e, v), k2)), Arr.AR.A.at(e, Ct(e, v), k), v, Ct.at(e, v, k))
      +e2 = Equal.cong(U32, U32, z => Bool.pick(U32, c, v, z), Arr.AR.A.at(e, Ct(e, v), k2), v, Ct.at(e, v, k2))
      Equal.trans(U32, Bool.pick(U32, c, Arr.AR.A.at(e, Ct(e, v), k), Arr.AR.A.at(e, Ct(e, v), k2)), Bool.pick(U32, c, v, Arr.AR.A.at(e, Ct(e, v), k2)), v, e1,
        Equal.trans(U32, Bool.pick(U32, c, v, Arr.AR.A.at(e, Ct(e, v), k2)), Bool.pick(U32, c, v, v), v, e2, Pk.pick.same(c, v)))

# reading after a put
def putr(+kd: D.Tk, b: Bool, +F: Arr.D.BT, +a: Nat, +i: Nat, +v: U32, +hF: {Arr.AR.perf(Rt(kd), F) == True{} : Bool}, +ha: {Nat.is_lt(a, Arr.AR.P2(Rt(kd))) == True{} : Bool}, +hi: {Nat.is_lt(i, Arr.AR.P2(Rt(kd))) == True{} : Bool}, +eb: {Nat.is_eq(a, i) == b : Bool}) -> {Arr.AR.A.at(Rt(kd), Arr.AR.A.put(Rt(kd), F, a, v), i) == Bool.pick(U32, b, v, Arr.AR.A.at(Rt(kd), F, i)) : U32}:
  match b:
    case True{}:
      +e = K.eqt(a, i, eb)
      Equal.trans(U32, Arr.AR.A.at(Rt(kd), Arr.AR.A.put(Rt(kd), F, a, v), i), Arr.AR.A.at(Rt(kd), Arr.AR.A.put(Rt(kd), F, a, v), a), v,
        Equal.cong(Nat, U32, z => Arr.AR.A.at(Rt(kd), Arr.AR.A.put(Rt(kd), F, a, v), z), i, a, Equal.sym(Nat, a, i, e)),
        Arr.AR.at.put.same(Rt(kd), F, a, v, hF))
    case False{}:
      Arr.AR.at.put.other(Rt(kd), F, a, i, v, hF, ha, hi, Equal.trans(Bool, Nat.is_eq(i, a), Nat.is_eq(a, i), False{}, K.eq.comm(i, a), eb))

# hfast_fill
# ----------
# k puts of v at 2^L j + r, 2^L (j + 1) + r, ...

def ffill(+kd: D.Tk, +k: Nat, +F: Arr.D.BT, +r: Nat, +L: Nat, +j: Nat, +v: U32) -> Arr.D.BT:
  match k:
    case 0n:
      F
    case 1n+(+p):
      ffill(kd, p, Arr.AR.A.put(Rt(kd), F, Nat.add(W.U(L, j), r), v), r, L, 1n+j, v)

def ffill.perf(+kd: D.Tk, +k: Nat, +F: Arr.D.BT, +r: Nat, +L: Nat, +j: Nat, +v: U32, +hF: {Arr.AR.perf(Rt(kd), F) == True{} : Bool}) -> {Arr.AR.perf(Rt(kd), ffill(kd, k, F, r, L, j, v)) == True{} : Bool}:
  match k:
    case 0n:
      hF
    case 1n+(+p):
      ffill.perf(kd, p, Arr.AR.A.put(Rt(kd), F, Nat.add(W.U(L, j), r), v), r, L, 1n+j, v, Arr.AR.perf.put(Rt(kd), F, Nat.add(W.U(L, j), r), v, hF))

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
def posb(+kd: D.Tk, +r: Nat, +L: Nat, +j: Nat, +Q: Nat, +hr: {Nat.is_lt(r, W.U(L, 1n)) == True{} : Bool}, +hj: {Nat.is_lt(j, Q) == True{} : Bool}, +hQ: {W.U(L, Q) == Arr.AR.P2(Rt(kd)) : Nat}) -> {Nat.is_lt(Nat.add(W.U(L, j), r), Arr.AR.P2(Rt(kd))) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Nat.add(W.U(L, j), r), Arr.AR.P2(Rt(kd))), Nat.is_lt(Nat.add(W.U(L, j), r), W.U(L, Q)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(W.U(L, j), r), z), Arr.AR.P2(Rt(kd)), W.U(L, Q), Equal.sym(Nat, W.U(L, Q), Arr.AR.P2(Rt(kd)), hQ)),
    PLT(L, j, r, Q, hr, hj))

# the entry at idx after the puts
def FR(+kd: D.Tk, +k: Nat, +F: Arr.D.BT, +hF: {Arr.AR.perf(Rt(kd), F) == True{} : Bool}, +r: Nat, +L: Nat, +j: Nat, +v: U32, +idx: Nat, +hidx: {Nat.is_lt(idx, Arr.AR.P2(Rt(kd))) == True{} : Bool}, +hr: {Nat.is_lt(r, W.U(L, 1n)) == True{} : Bool}, +Q: Nat, +hjk: {Nat.is_lt(Nat.add(j, k), 1n+Q) == True{} : Bool}, +hQ: {W.U(L, Q) == Arr.AR.P2(Rt(kd)) : Nat}) -> {Arr.AR.A.at(Rt(kd), ffill(kd, k, F, r, L, j, v), idx) == Bool.pick(U32, hitf(k, r, L, j, idx), v, Arr.AR.A.at(Rt(kd), F, idx)) : U32}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +a = Nat.add(W.U(L, j), r)
      +F2 = Arr.AR.A.put(Rt(kd), F, a, v)
      +ha = posb(kd, r, L, j, Q, hr, jq(j, p, Q, hjk), hQ)
      +ih = FR(kd, p, F2, Arr.AR.perf.put(Rt(kd), F, a, v, hF), r, L, 1n+j, v, idx, hidx, hr, Q, jstep(j, p, Q, hjk), hQ)
      +e = Nat.is_eq(a, idx)
      +h = hitf(p, r, L, 1n+j, idx)
      Equal.trans(U32, Arr.AR.A.at(Rt(kd), ffill(kd, p, F2, r, L, 1n+j, v), idx), Bool.pick(U32, h, v, Arr.AR.A.at(Rt(kd), F2, idx)), Bool.pick(U32, Bool.or(e, h), v, Arr.AR.A.at(Rt(kd), F, idx)), ih,
        Equal.trans(U32, Bool.pick(U32, h, v, Arr.AR.A.at(Rt(kd), F2, idx)), Bool.pick(U32, h, v, Bool.pick(U32, e, v, Arr.AR.A.at(Rt(kd), F, idx))), Bool.pick(U32, Bool.or(e, h), v, Arr.AR.A.at(Rt(kd), F, idx)),
          Equal.cong(U32, U32, z => Bool.pick(U32, h, v, z), Arr.AR.A.at(Rt(kd), F2, idx), Bool.pick(U32, e, v, Arr.AR.A.at(Rt(kd), F, idx)), putr(kd, e, F, a, idx, v, hF, ha, hidx, {==})),
          pp(e, h, v, Arr.AR.A.at(Rt(kd), F, idx))))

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
def FF(+kd: D.Tk, +k: Nat, +F: Arr.D.BT, +hF: {Arr.AR.perf(Rt(kd), F) == True{} : Bool}, +r: Nat, +L: Nat, +j: Nat, +v: U32, +aU: U32, +ha: {U32.to_nat(aU) == Nat.add(W.U(L, j), r) : Nat}, +sU: U32, +hs: {U32.to_nat(sU) == W.U(L, 1n) : Nat}, +hr: {Nat.is_lt(r, W.U(L, 1n)) == True{} : Bool}, +Q: Nat, +hjk: {Nat.is_lt(Nat.add(j, k), 1n+Q) == True{} : Bool}, +hQ: {W.U(L, Q) == Arr.AR.P2(Rt(kd)) : Nat}) -> {D.hfast_fill(k, Arr.AR.toArr(F), aU, sU, v) == Arr.AR.toArr(ffill(kd, k, F, r, L, j, v)) : Array<U32>}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +a = Nat.add(W.U(L, j), r)
      +F2 = Arr.AR.A.put(Rt(kd), F, a, v)
      +hjQ = jq(j, p, Q, hjk)
      +hpa = posb(kd, r, L, j, Q, hr, hjQ, hQ)
      +haU = Equal.trans(Bool, Nat.is_lt(U32.to_nat(aU), Arr.AR.P2(Rt(kd))), Nat.is_lt(a, Arr.AR.P2(Rt(kd))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(Rt(kd))), U32.to_nat(aU), a, ha), hpa)
      +s1 = Arr.AR.set.ok(Rt(kd), Arr.AR.toArr(F), F, {==}, hF, rt32(kd), aU, v, haU)
      +s2 = Equal.cong(Nat, Array<U32>, z => Arr.AR.toArr(Arr.AR.A.put(Rt(kd), F, z, v)), U32.to_nat(aU), a, ha)
      +hS = W.up.le(L, 1n, Q, H.lt.le(0n, Q, Arr.BP.le.lt.trans(0n, j, Q, Arr.V.Lt.no0(j), hjQ)))
      +hS9 = Equal.trans(Bool, Nat.is_lt(Arr.AR.P2(Rt(kd)), W.U(L, 1n)), Nat.is_lt(W.U(L, Q), W.U(L, 1n)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, W.U(L, 1n)), Arr.AR.P2(Rt(kd)), W.U(L, Q), Equal.sym(Nat, W.U(L, Q), Arr.AR.P2(Rt(kd)), hQ)), hS)
      +x10 = add2(a, W.U(L, 1n), Arr.AR.P2(Rt(kd)), hpa, hS9)
      +ex = Equal.trans(Nat, Nat.add(U32.to_nat(aU), U32.to_nat(sU)), Nat.add(a, U32.to_nat(sU)), Nat.add(a, W.U(L, 1n)),
        Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(sU)), U32.to_nat(aU), a, ha),
        Equal.cong(Nat, Nat, z => Nat.add(a, z), U32.to_nat(sU), W.U(L, 1n), hs))
      +hov = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(aU), U32.to_nat(sU)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(Nat.add(a, W.U(L, 1n)), Arr.C4.Nat.up(32n, 1n)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(U32.to_nat(aU), U32.to_nat(sU)), Nat.add(a, W.U(L, 1n)), ex),
        W.b32(1n+Rt(kd), rt32s(kd), Nat.add(a, W.U(L, 1n)), Nat.add(a, W.U(L, 1n)), H.lt.irr(Nat.add(a, W.U(L, 1n))), x10))
      +e3 = Equal.trans(Nat, Nat.add(a, W.U(L, 1n)), Nat.add(W.U(L, j), Nat.add(r, W.U(L, 1n))), Nat.add(W.U(L, 1n+j), r),
        Arr.C4.Nat.add_assoc(W.U(L, j), r, W.U(L, 1n)),
        Equal.trans(Nat, Nat.add(W.U(L, j), Nat.add(r, W.U(L, 1n))), Nat.add(W.U(L, j), Nat.add(W.U(L, 1n), r)), Nat.add(W.U(L, 1n+j), r),
          Equal.cong(Nat, Nat, z => Nat.add(W.U(L, j), z), Nat.add(r, W.U(L, 1n)), Nat.add(W.U(L, 1n), r), Arr.C4.Nat.add_comm(r, W.U(L, 1n))),
          Equal.trans(Nat, Nat.add(W.U(L, j), Nat.add(W.U(L, 1n), r)), Nat.add(Nat.add(W.U(L, j), W.U(L, 1n)), r), Nat.add(W.U(L, 1n+j), r),
            Equal.sym(Nat, Nat.add(Nat.add(W.U(L, j), W.U(L, 1n)), r), Nat.add(W.U(L, j), Nat.add(W.U(L, 1n), r)), Arr.C4.Nat.add_assoc(W.U(L, j), W.U(L, 1n), r)),
            Equal.cong(Nat, Nat, z => Nat.add(z, r), Nat.add(W.U(L, j), W.U(L, 1n)), W.U(L, 1n+j), Equal.sym(Nat, W.U(L, 1n+j), Nat.add(W.U(L, j), W.U(L, 1n)), W.ulin(L, j))))))
      +ha2 = Equal.trans(Nat, U32.to_nat((aU + sU : U32)), Nat.add(U32.to_nat(aU), U32.to_nat(sU)), Nat.add(W.U(L, 1n+j), r), Arr.BP.U.add(aU, sU, hov), Equal.trans(Nat, Nat.add(U32.to_nat(aU), U32.to_nat(sU)), Nat.add(a, W.U(L, 1n)), Nat.add(W.U(L, 1n+j), r), ex, e3))
      +ih = FF(kd, p, F2, Arr.AR.perf.put(Rt(kd), F, a, v, hF), r, L, 1n+j, v, (aU + sU : U32), ha2, sU, hs, hr, Q, jstep(j, p, Q, hjk), hQ)
      Equal.trans(Array<U32>, D.hfast_fill(p, Array.set(U32, Arr.AR.toArr(F), aU, v), (aU + sU : U32), sU, v), D.hfast_fill(p, Arr.AR.toArr(F2), (aU + sU : U32), sU, v), Arr.AR.toArr(ffill(kd, p, F2, r, L, 1n+j, v)),
        Equal.cong(Array<U32>, Array<U32>, x => D.hfast_fill(p, x, (aU + sU : U32), sU, v), Array.set(U32, Arr.AR.toArr(F), aU, v), Arr.AR.toArr(F2), Equal.trans(Array<U32>, Array.set(U32, Arr.AR.toArr(F), aU, v), Arr.AR.toArr(Arr.AR.A.put(Rt(kd), F, U32.to_nat(aU), v)), Arr.AR.toArr(F2), s1, s2)),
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

def l32(+kd: D.Tk, +L: Nat, +hL: {Nat.is_lt(L, 1n+Rt(kd)) == True{} : Bool}) -> {Nat.is_lt(L, 32n) == True{} : Bool}:
  Arr.BP.lt.trans(L, 1n+Rt(kd), 32n, hL, rt32s(kd))

def e9(+kd: D.Tk, +L: Nat, +hL: {Nat.is_lt(L, 1n+Rt(kd)) == True{} : Bool}) -> {Nat.add(L, Nat.sub(Rt(kd), L)) == Rt(kd) : Nat}:
  T.add.sub(L, Rt(kd), Arr.BP.lt.succ.flip(L, Rt(kd), hL))

def heT(+kd: D.Tk, +L: Nat, +hL: {Nat.is_lt(L, 1n+Rt(kd)) == True{} : Bool}, +cU: U32, +C: Nat, +hC: {U32.to_nat(cU) == C : Nat}, +hCL: {Nat.is_lt(C, S.p2(L)) == True{} : Bool}, +idx: Nat, +hidx: {Nat.is_lt(idx, Arr.AR.P2(Rt(kd))) == True{} : Bool}, +X: Nat, +hX: {B.lsb(Rt(kd), idx) == B.lsb(Rt(kd), X) : List<&2, Bool>}, +e: {W.rv(L, X) == C : Nat}) -> {hitf(Arr.AR.P2(Nat.sub(Rt(kd), L)), U32.to_nat(D.hrev(L, cU, 0)), L, 0n, idx) == True{} : Bool}:
  +r = U32.to_nat(D.hrev(L, cU, 0))
  +M = Nat.sub(Rt(kd), L)
  +q9 = e9(kd, L, hL)
  +er = ER(L, l32(kd, L, hL), cU, C, hC, hCL)
  +hx9 = Equal.trans(List<&2, Bool>, B.lsb(Nat.add(L, M), idx), B.lsb(Rt(kd), idx), B.lsb(Nat.add(L, M), X),
    Equal.cong(Nat, List<&2, Bool>, z => B.lsb(z, idx), Nat.add(L, M), Rt(kd), q9),
    Equal.trans(List<&2, Bool>, B.lsb(Rt(kd), idx), B.lsb(Rt(kd), X), B.lsb(Nat.add(L, M), X), hX, Equal.cong(Nat, List<&2, Bool>, z => B.lsb(z, X), Rt(kd), Nat.add(L, M), Equal.sym(Nat, Nat.add(L, M), Rt(kd), q9))))
  +pl = PRE(L, M, idx, X, hx9)
  +eI = Equal.trans(List<&2, Bool>, B.lsb(L, idx), B.lsb(L, X), B.lsb(L, r), pl,
    Equal.trans(List<&2, Bool>, B.lsb(L, X), S.msb(L, W.rv(L, X)), B.lsb(L, r), LMR(L, X),
      Equal.trans(List<&2, Bool>, S.msb(L, W.rv(L, X)), S.msb(L, C), B.lsb(L, r), Equal.cong(Nat, List<&2, Bool>, z => S.msb(L, z), W.rv(L, X), C, e), Equal.sym(List<&2, Bool>, B.lsb(L, r), S.msb(L, C), er))))
  +ev = Equal.trans(Nat, S.val(B.lsb(L, idx)), S.val(B.lsb(L, r)), r, Equal.cong(List<&2, Bool>, Nat, z => S.val(z), B.lsb(L, idx), B.lsb(L, r), eI), VL(L, r, REVB(L, cU, l32(kd, L, hL))))
  +t = W.hj(L, idx)
  +he = Equal.trans(Nat, idx, Nat.add(W.U(L, t), S.val(B.lsb(L, idx))), Nat.add(W.U(L, t), r), DEC(L, idx), Equal.cong(Nat, Nat, z => Nat.add(W.U(L, t), z), S.val(B.lsb(L, idx)), r, ev))
  +hi2 = Equal.trans(Bool, Nat.is_lt(idx, S.p2(Nat.add(L, M))), Nat.is_lt(idx, S.p2(Rt(kd))), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(idx, S.p2(z)), Nat.add(L, M), Rt(kd), q9),
    Equal.trans(Bool, Nat.is_lt(idx, S.p2(Rt(kd))), Nat.is_lt(idx, Arr.AR.P2(Rt(kd))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(idx, z), S.p2(Rt(kd)), Arr.AR.P2(Rt(kd)), B.p2.P2(Rt(kd))), hidx))
  +ht = Equal.trans(Bool, Nat.is_lt(t, Arr.AR.P2(M)), Nat.is_lt(t, S.p2(M)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(t, z), Arr.AR.P2(M), S.p2(M), Equal.sym(Nat, S.p2(M), Arr.AR.P2(M), B.p2.P2(M))), HJB(L, M, idx, hi2))
  HBt(Arr.AR.P2(M), r, L, 0n, idx, t, ht, he)

def heF(+kd: D.Tk, c: Bool, +L: Nat, +hL: {Nat.is_lt(L, 1n+Rt(kd)) == True{} : Bool}, +cU: U32, +C: Nat, +hC: {U32.to_nat(cU) == C : Nat}, +hCL: {Nat.is_lt(C, S.p2(L)) == True{} : Bool}, +idx: Nat, +X: Nat, +hX: {B.lsb(Rt(kd), idx) == B.lsb(Rt(kd), X) : List<&2, Bool>}, +ne: {Nat.is_eq(W.rv(L, X), C) == False{} : Bool}, +ec: {hitf(Arr.AR.P2(Nat.sub(Rt(kd), L)), U32.to_nat(D.hrev(L, cU, 0)), L, 0n, idx) == c : Bool}) -> {hitf(Arr.AR.P2(Nat.sub(Rt(kd), L)), U32.to_nat(D.hrev(L, cU, 0)), L, 0n, idx) == False{} : Bool}:
  match c:
    case False{}:
      ec
    case True{}:
      +r = U32.to_nat(D.hrev(L, cU, 0))
      +M = Nat.sub(Rt(kd), L)
      +q9 = e9(kd, L, hL)
      +eM = Equal.trans(List<&2, Bool>, B.lsb(L, idx), B.lsb(L, r), S.msb(L, C), HA(Arr.AR.P2(M), r, L, 0n, idx, ec), ER(L, l32(kd, L, hL), cU, C, hC, hCL))
      +R = B.lsb(M, W.hj(L, idx))
      +es = Equal.trans(List<&2, Bool>, B.lsb(Nat.add(L, M), X), B.lsb(Rt(kd), X), S.app(S.msb(L, C), R),
        Equal.cong(Nat, List<&2, Bool>, z => B.lsb(z, X), Nat.add(L, M), Rt(kd), q9),
        Equal.trans(List<&2, Bool>, B.lsb(Rt(kd), X), B.lsb(Rt(kd), idx), S.app(S.msb(L, C), R), Equal.sym(List<&2, Bool>, B.lsb(Rt(kd), idx), B.lsb(Rt(kd), X), hX),
          Equal.trans(List<&2, Bool>, B.lsb(Rt(kd), idx), B.lsb(Nat.add(L, M), idx), S.app(S.msb(L, C), R), Equal.cong(Nat, List<&2, Bool>, z => B.lsb(z, idx), Rt(kd), Nat.add(L, M), Equal.sym(Nat, Nat.add(L, M), Rt(kd), q9)),
            Equal.trans(List<&2, Bool>, B.lsb(Nat.add(L, M), idx), S.app(B.lsb(L, idx), R), S.app(S.msb(L, C), R), W.lsb.split(L, M, idx),
              Equal.cong(List<&2, Bool>, List<&2, Bool>, z => S.app(z, R), B.lsb(L, idx), S.msb(L, C), eM)))))
      +ev = W.RVL(L, M, X, C, R, hCL, es)
      Arr.C1.Bool.clash.tf({hitf(Arr.AR.P2(M), r, L, 0n, idx) == False{} : Bool}, Equal.trans(Bool, True{}, Nat.is_eq(W.rv(L, X), C), False{}, Equal.sym(Bool, Nat.is_eq(W.rv(L, X), C), True{}, T.toEq(W.rv(L, X), C, ev)), ne))

def heb(+kd: D.Tk, b: Bool, +L: Nat, +hL: {Nat.is_lt(L, 1n+Rt(kd)) == True{} : Bool}, +cU: U32, +C: Nat, +hC: {U32.to_nat(cU) == C : Nat}, +hCL: {Nat.is_lt(C, S.p2(L)) == True{} : Bool}, +idx: Nat, +hidx: {Nat.is_lt(idx, Arr.AR.P2(Rt(kd))) == True{} : Bool}, +X: Nat, +hX: {B.lsb(Rt(kd), idx) == B.lsb(Rt(kd), X) : List<&2, Bool>}, +eb: {Nat.is_eq(W.rv(L, X), C) == b : Bool}) -> {hitf(Arr.AR.P2(Nat.sub(Rt(kd), L)), U32.to_nat(D.hrev(L, cU, 0)), L, 0n, idx) == b : Bool}:
  match b:
    case True{}:
      heT(kd, L, hL, cU, C, hC, hCL, idx, hidx, X, hX, K.eqt(W.rv(L, X), C, eb))
    case False{}:
      heF(kd, hitf(Arr.AR.P2(Nat.sub(Rt(kd), L)), U32.to_nat(D.hrev(L, cU, 0)), L, 0n, idx), L, hL, cU, C, hC, hCL, idx, X, hX, eb, {==})

def HE(+kd: D.Tk, +L: Nat, +hL: {Nat.is_lt(L, 1n+Rt(kd)) == True{} : Bool}, +cU: U32, +C: Nat, +hC: {U32.to_nat(cU) == C : Nat}, +hCL: {Nat.is_lt(C, S.p2(L)) == True{} : Bool}, +idx: Nat, +hidx: {Nat.is_lt(idx, Arr.AR.P2(Rt(kd))) == True{} : Bool}, +X: Nat, +hX: {B.lsb(Rt(kd), idx) == B.lsb(Rt(kd), X) : List<&2, Bool>}) -> {hitf(Arr.AR.P2(Nat.sub(Rt(kd), L)), U32.to_nat(D.hrev(L, cU, 0)), L, 0n, idx) == Nat.is_eq(W.rv(L, X), C) : Bool}:
  heb(kd, Nat.is_eq(W.rv(L, X), C), L, hL, cU, C, hC, hCL, idx, hidx, X, hX, {==})

# hf_loop
# -------

# a length the fast table takes: 1 <= h <= Rt(kd) (hf_at's test, on Nats)
def lv9(+kd: D.Tk, +h: Nat) -> Bool:
  Bool.and(Bool.not(Cmp.is_eq(Nat.cmp(h, 0n))), Cmp.is_le(Nat.cmp(h, Rt(kd))))

def LV(+kd: D.Tk, +v: U32, +h: Nat, +ev: {U32.to_nat(v) == h : Nat}) -> {Bool.and(U32.is_ne(v, 0), U32.is_le(v, D.tk_root(kd))) == lv9(kd, h) : Bool}:
  +c0 = Arr.BP.U.cmp(v, 0)
  +c9 = Arr.BP.U.cmp(v, D.tk_root(kd))
  Equal.trans(Bool, Bool.and(Bool.not(Cmp.is_eq(U32.cmp(v, 0))), Cmp.is_le(U32.cmp(v, D.tk_root(kd)))), Bool.and(Bool.not(Cmp.is_eq(Nat.cmp(U32.to_nat(v), U32.to_nat(0)))), Cmp.is_le(Nat.cmp(U32.to_nat(v), U32.to_nat(D.tk_root(kd))))), lv9(kd, h),
    Equal.trans(Bool, Bool.and(Bool.not(Cmp.is_eq(U32.cmp(v, 0))), Cmp.is_le(U32.cmp(v, D.tk_root(kd)))), Bool.and(Bool.not(Cmp.is_eq(Nat.cmp(U32.to_nat(v), U32.to_nat(0)))), Cmp.is_le(U32.cmp(v, D.tk_root(kd)))), Bool.and(Bool.not(Cmp.is_eq(Nat.cmp(U32.to_nat(v), U32.to_nat(0)))), Cmp.is_le(Nat.cmp(U32.to_nat(v), U32.to_nat(D.tk_root(kd))))),
      Equal.cong(Cmp, Bool, c => Bool.and(Bool.not(Cmp.is_eq(c)), Cmp.is_le(U32.cmp(v, D.tk_root(kd)))), U32.cmp(v, 0), Nat.cmp(U32.to_nat(v), U32.to_nat(0)), Equal.sym(Cmp, Nat.cmp(U32.to_nat(v), U32.to_nat(0)), U32.cmp(v, 0), c0)),
      Equal.cong(Cmp, Bool, c => Bool.and(Bool.not(Cmp.is_eq(Nat.cmp(U32.to_nat(v), U32.to_nat(0)))), Cmp.is_le(c)), U32.cmp(v, D.tk_root(kd)), Nat.cmp(U32.to_nat(v), U32.to_nat(D.tk_root(kd))), Equal.sym(Cmp, Nat.cmp(U32.to_nat(v), U32.to_nat(D.tk_root(kd))), U32.cmp(v, D.tk_root(kd)), c9))),
    Equal.cong(Nat, Bool, z => Bool.and(Bool.not(Cmp.is_eq(Nat.cmp(z, 0n))), Cmp.is_le(Nat.cmp(z, Rt(kd)))), U32.to_nat(v), h, ev))

def le.lt(+a: Nat, +b: Nat) -> {Cmp.is_le(Nat.cmp(a, b)) == Cmp.is_lt(Nat.cmp(a, 1n+b)) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+(+c):
      {==}
    case 1n+(+x) 0n:
      Equal.sym(Bool, Nat.is_lt(x, 0n), False{}, Arr.V.Lt.no0(x))
    case 1n+(+x) 1n+(+c):
      le.lt(x, c)

def LV1(+kd: D.Tk, +K: Nat) -> {lv9(kd, 1n+K) == Nat.is_lt(K, Rt(kd)) : Bool}:
  le.lt(1n+K, Rt(kd))

def LVlt(+kd: D.Tk, +h: Nat, +hl: {lv9(kd, h) == True{} : Bool}) -> {Nat.is_lt(h, 1n+Rt(kd)) == True{} : Bool}:
  match h:
    case 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, 1n+Rt(kd)) == True{} : Bool}, hl)
    case 1n+(+m):
      Equal.trans(Bool, Nat.is_lt(m, Rt(kd)), lv9(kd, 1n+m), True{}, Equal.sym(Bool, lv9(kd, 1n+m), Nat.is_lt(m, Rt(kd)), LV1(kd, m)), hl)

def up0(+L: Nat) -> {Arr.C4.Nat.up(L, 0n) == 0n : Nat}:
  match L:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => Nat.double(z), Arr.C4.Nat.up(p, 0n), 0n, up0(p))

def pw(+d: Nat) -> {U32.shln(1, d) == Arr.AR.A.pow(d) : U32}:
  match d:
    case 0n:
      {==}
    case 1n+(+e):
      Equal.cong(U32, U32, u => U32.shl(u), U32.shln(1, e), Arr.AR.A.pow(e), pw(e))

def pwv(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}) -> {U32.to_nat(U32.shln(1, d)) == Arr.AR.P2(d) : Nat}:
  Equal.trans(Nat, U32.to_nat(U32.shln(1, d)), U32.to_nat(Arr.AR.A.pow(d)), Arr.AR.P2(d), Equal.cong(U32, Nat, u => U32.to_nat(u), U32.shln(1, d), Arr.AR.A.pow(d), pw(d)), Arr.AR.pow.val(d, hd))

def sublt(+a: Nat, +b: Nat, +B: Nat, +h: {Nat.is_lt(a, B) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(a, b), B) == True{} : Bool}:
  match a b:
    case 0n b:
      h
    case 1n+(+x) 0n:
      h
    case 1n+(+x) 1n+(+y):
      sublt(x, y, B, Arr.BP.lt.trans(x, 1n+x, B, H.lt.self0(x), h))

def pkperf(b: Bool, +d: Nat, +x: Arr.D.BT, +y: Arr.D.BT, +hx: {Arr.AR.perf(d, x) == True{} : Bool}, +hy: {Arr.AR.perf(d, y) == True{} : Bool}) -> {Arr.AR.perf(d, Bool.pick(Arr.D.BT, b, x, y)) == True{} : Bool}:
  match b:
    case True{}:
      hx
    case False{}:
      hy

# the entry for symbol i of length l
def fv(+kd: D.Tk, +lU: U32, +iU: U32) -> U32:
  D.tk_ent(kd, lU, iU)

def frev(+NN: Arr.D.BT, +h: Nat) -> Nat:
  U32.to_nat(D.hrev(h, Arr.AR.A.at(4n, NN, h), 0))

# one symbol of length h: its fill, and the next code bumped
def stF(+kd: D.Tk, +F: Arr.D.BT, +NN: Arr.D.BT, +h: Nat, +v: U32) -> Arr.D.BT:
  Bool.pick(Arr.D.BT, lv9(kd, h), ffill(kd, Arr.AR.P2(Nat.sub(Rt(kd), h)), F, frev(NN, h), h, 0n, v), F)

def stN9(+kd: D.Tk, +NN: Arr.D.BT, +h: Nat) -> Arr.D.BT:
  Bool.pick(Arr.D.BT, lv9(kd, h), E.stN(NN, h), NN)

def stF.perf(+kd: D.Tk, +F: Arr.D.BT, +NN: Arr.D.BT, +h: Nat, +v: U32, +hF: {Arr.AR.perf(Rt(kd), F) == True{} : Bool}) -> {Arr.AR.perf(Rt(kd), stF(kd, F, NN, h, v)) == True{} : Bool}:
  pkperf(lv9(kd, h), Rt(kd), ffill(kd, Arr.AR.P2(Nat.sub(Rt(kd), h)), F, frev(NN, h), h, 0n, v), F, ffill.perf(kd, Arr.AR.P2(Nat.sub(Rt(kd), h)), F, frev(NN, h), h, 0n, v, hF), hF)

def stN9.perf(+kd: D.Tk, +NN: Arr.D.BT, +h: Nat, +hN: {Arr.AR.perf(4n, NN) == True{} : Bool}) -> {Arr.AR.perf(4n, stN9(kd, NN, h)) == True{} : Bool}:
  pkperf(lv9(kd, h), 4n, E.stN(NN, h), NN, E.stN.perf(NN, h, hN), hN)

# hf_loop over symbols i, i + 1, ..: the next codes and the table
def flN(+kd: D.Tk, +m: Nat, +i: Nat, +l: List<&2, Nat>, +NN: Arr.D.BT) -> Arr.D.BT:
  match m:
    case 0n:
      NN
    case 1n+(+p):
      flN(kd, p, 1n+i, l, stN9(kd, NN, S.nth(l, i)))

def flF(+kd: D.Tk, +m: Nat, +i: Nat, +l: List<&2, Nat>, +dl: Nat, +Lt: Arr.D.BT, +NN: Arr.D.BT, +F: Arr.D.BT, +iU: U32) -> Arr.D.BT:
  match m:
    case 0n:
      F
    case 1n+(+p):
      flF(kd, p, 1n+i, l, dl, Lt, stN9(kd, NN, S.nth(l, i)), stF(kd, F, NN, S.nth(l, i), fv(kd, Arr.AR.A.at(dl, Lt, i), iU)), (iU + 1 : U32))

# hf_live on a live length 1 + m (m < 9)
def hfs1(+kd: D.Tk, +m: Nat, +hm: {Nat.is_lt(m, Rt(kd)) == True{} : Bool}, +Lt: Arr.D.BT, +v: U32, +ev: {U32.to_nat(v) == 1n+m : Nat}, +iU: U32, +NN: Arr.D.BT, +hN: {Arr.AR.perf(4n, NN) == True{} : Bool}, +F: Arr.D.BT, +hF: {Arr.AR.perf(Rt(kd), F) == True{} : Bool}) -> {D.hf_live(Arr.AR.toArr(Lt), Arr.AR.toArr(NN), Arr.AR.toArr(F), iU, v, kd, True{}) == D.Hf{Arr.AR.toArr(Lt), Arr.AR.toArr(E.stN(NN, 1n+m)), Arr.AR.toArr(ffill(kd, Arr.AR.P2(Nat.sub(Rt(kd), 1n+m)), F, frev(NN, 1n+m), 1n+m, 0n, fv(kd, v, iU)))} : D.Hf}:
  +L : Nat = 1n+m
  +hL : {Nat.is_lt(L, 1n+Rt(kd)) == True{} : Bool} = hm
  +hv4 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(v), Arr.AR.P2(4n)), Nat.is_lt(L, 16n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 16n), U32.to_nat(v), L, ev), Arr.BP.lt.trans(L, 1n+Rt(kd), 16n, hL, rt16(kd)))
  +g = Arr.AR.get.ok(4n, Arr.AR.toArr(NN), NN, {==}, hN, {==}, v, hv4)
  +o = Arr.AR.A.at(4n, NN, U32.to_nat(v))
  +s1 = Arr.AR.set.ok(4n, Arr.AR.toArr(NN), NN, {==}, hN, {==}, v, (o + 1 : U32), hv4)
  +cnt = U32.to_nat(U32.shln(1, U32.to_nat((D.tk_root(kd) - v : U32))))
  +Q = Arr.AR.P2(Nat.sub(Rt(kd), L))
  +hn9 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(D.tk_root(kd)), U32.to_nat(v)), Nat.is_lt(Rt(kd), L), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Rt(kd), z), U32.to_nat(v), L, ev), Arr.BP.lt.succ.flip(L, Rt(kd), hL))
  +ea = Equal.trans(Nat, U32.to_nat((D.tk_root(kd) - v : U32)), Nat.sub(U32.to_nat(D.tk_root(kd)), U32.to_nat(v)), Nat.sub(Rt(kd), L), Arr.BP.U.sub(D.tk_root(kd), v, hn9), Equal.cong(Nat, Nat, z => Nat.sub(Rt(kd), z), U32.to_nat(v), L, ev))
  +h32a = Equal.trans(Bool, Nat.is_lt(U32.to_nat((D.tk_root(kd) - v : U32)), 32n), Nat.is_lt(Nat.sub(Rt(kd), L), 32n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 32n), U32.to_nat((D.tk_root(kd) - v : U32)), Nat.sub(Rt(kd), L), ea), sublt(Rt(kd), L, 32n, rt32(kd)))
  +ecnt = Equal.trans(Nat, cnt, Arr.AR.P2(U32.to_nat((D.tk_root(kd) - v : U32))), Q, pwv(U32.to_nat((D.tk_root(kd) - v : U32)), h32a), Equal.cong(Nat, Nat, z => Arr.AR.P2(z), U32.to_nat((D.tk_root(kd) - v : U32)), Nat.sub(Rt(kd), L), ea))
  +NX = Arr.AR.A.at(4n, NN, L)
  +r = frev(NN, L)
  +ha = Equal.sym(Nat, Nat.add(W.U(L, 0n), r), U32.to_nat(D.hrev(L, NX, 0)), Equal.cong(Nat, Nat, z => Nat.add(z, r), W.U(L, 0n), 0n, up0(L)))
  +hs = pwv(L, l32(kd, L, hL))
  +hr = Equal.trans(Bool, Nat.is_lt(r, W.U(L, 1n)), Nat.is_lt(r, S.p2(L)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(r, z), W.U(L, 1n), S.p2(L), Equal.sym(Nat, S.p2(L), Arr.AR.P2(L), B.p2.P2(L))), REVB(L, NX, l32(kd, L, hL)))
  +hQ = Equal.trans(Nat, W.U(L, Q), Arr.C4.Nat.up(Nat.add(L, Nat.sub(Rt(kd), L)), 1n), Arr.AR.P2(Rt(kd)), upa(L, Nat.sub(Rt(kd), L), 1n), Equal.cong(Nat, Nat, z => Arr.C4.Nat.up(z, 1n), Nat.add(L, Nat.sub(Rt(kd), L)), Rt(kd), e9(kd, L, hL)))
  +ff = FF(kd, Q, F, hF, r, L, 0n, fv(kd, v, iU), D.hrev(L, NX, 0), ha, U32.shln(1, L), hs, hr, Q, H.lt.self0(Q), hQ)
  T1 : D.Hf = D.hf_code((Arr.AR.toArr(NN), o), Arr.AR.toArr(Lt), Arr.AR.toArr(F), iU, v, kd)
  T2 : D.Hf = D.Hf{Arr.AR.toArr(Lt), Arr.AR.toArr(Arr.AR.A.put(4n, NN, U32.to_nat(v), (o + 1 : U32))), D.hfast_fill(cnt, Arr.AR.toArr(F), D.hrev(U32.to_nat(v), o, 0), U32.shln(1, U32.to_nat(v)), fv(kd, v, iU))}
  T3 : D.Hf = D.Hf{Arr.AR.toArr(Lt), Arr.AR.toArr(E.stN(NN, L)), D.hfast_fill(cnt, Arr.AR.toArr(F), D.hrev(L, NX, 0), U32.shln(1, L), fv(kd, v, iU))}
  T4 : D.Hf = D.Hf{Arr.AR.toArr(Lt), Arr.AR.toArr(E.stN(NN, L)), D.hfast_fill(Q, Arr.AR.toArr(F), D.hrev(L, NX, 0), U32.shln(1, L), fv(kd, v, iU))}
  R : D.Hf = D.Hf{Arr.AR.toArr(Lt), Arr.AR.toArr(E.stN(NN, L)), Arr.AR.toArr(ffill(kd, Q, F, r, L, 0n, fv(kd, v, iU)))}
  Equal.trans(D.Hf, D.hf_code(Array.get(U32, Arr.AR.toArr(NN), v), Arr.AR.toArr(Lt), Arr.AR.toArr(F), iU, v, kd), T1, R,
    Equal.cong(Array<U32> & U32, D.Hf, x => D.hf_code(x, Arr.AR.toArr(Lt), Arr.AR.toArr(F), iU, v, kd), Array.get(U32, Arr.AR.toArr(NN), v), (Arr.AR.toArr(NN), o), g),
    Equal.trans(D.Hf, T1, T2, R,
      Equal.cong(Array<U32>, D.Hf, x => D.Hf{Arr.AR.toArr(Lt), x, D.hfast_fill(cnt, Arr.AR.toArr(F), D.hrev(U32.to_nat(v), o, 0), U32.shln(1, U32.to_nat(v)), fv(kd, v, iU))}, Array.set(U32, Arr.AR.toArr(NN), v, (o + 1 : U32)), Arr.AR.toArr(Arr.AR.A.put(4n, NN, U32.to_nat(v), (o + 1 : U32))), s1),
      Equal.trans(D.Hf, T2, T3, R,
        Equal.cong(Nat, D.Hf, z => D.Hf{Arr.AR.toArr(Lt), Arr.AR.toArr(Arr.AR.A.put(4n, NN, z, (Arr.AR.A.at(4n, NN, z) + 1 : U32))), D.hfast_fill(cnt, Arr.AR.toArr(F), D.hrev(z, Arr.AR.A.at(4n, NN, z), 0), U32.shln(1, z), fv(kd, v, iU))}, U32.to_nat(v), L, ev),
        Equal.trans(D.Hf, T3, T4, R,
          Equal.cong(Nat, D.Hf, z => D.Hf{Arr.AR.toArr(Lt), Arr.AR.toArr(E.stN(NN, L)), D.hfast_fill(z, Arr.AR.toArr(F), D.hrev(L, NX, 0), U32.shln(1, L), fv(kd, v, iU))}, cnt, Q, ecnt),
          Equal.cong(Array<U32>, D.Hf, x => D.Hf{Arr.AR.toArr(Lt), Arr.AR.toArr(E.stN(NN, L)), x}, D.hfast_fill(Q, Arr.AR.toArr(F), D.hrev(L, NX, 0), U32.shln(1, L), fv(kd, v, iU)), Arr.AR.toArr(ffill(kd, Q, F, r, L, 0n, fv(kd, v, iU))), ff)))))

def hfsb(+kd: D.Tk, b: Bool, +h: Nat, +Lt: Arr.D.BT, +v: U32, +ev: {U32.to_nat(v) == h : Nat}, +iU: U32, +NN: Arr.D.BT, +hN: {Arr.AR.perf(4n, NN) == True{} : Bool}, +F: Arr.D.BT, +hF: {Arr.AR.perf(Rt(kd), F) == True{} : Bool}, +eb: {lv9(kd, h) == b : Bool}) -> {D.hf_live(Arr.AR.toArr(Lt), Arr.AR.toArr(NN), Arr.AR.toArr(F), iU, v, kd, b) == D.Hf{Arr.AR.toArr(Lt), Arr.AR.toArr(stN9(kd, NN, h)), Arr.AR.toArr(stF(kd, F, NN, h, fv(kd, v, iU)))} : D.Hf}:
  match b:
    case False{}:
      Equal.cong(Bool, D.Hf, c => D.Hf{Arr.AR.toArr(Lt), Arr.AR.toArr(Bool.pick(Arr.D.BT, c, E.stN(NN, h), NN)), Arr.AR.toArr(Bool.pick(Arr.D.BT, c, ffill(kd, Arr.AR.P2(Nat.sub(Rt(kd), h)), F, frev(NN, h), h, 0n, fv(kd, v, iU)), F))}, False{}, lv9(kd, h), Equal.sym(Bool, lv9(kd, h), False{}, eb))
    case True{}:
      match h:
        case 0n:
          Arr.C1.Bool.clash.ft({D.hf_live(Arr.AR.toArr(Lt), Arr.AR.toArr(NN), Arr.AR.toArr(F), iU, v, kd, True{}) == D.Hf{Arr.AR.toArr(Lt), Arr.AR.toArr(stN9(kd, NN, 0n)), Arr.AR.toArr(stF(kd, F, NN, 0n, fv(kd, v, iU)))} : D.Hf}, eb)
        case 1n+(+m):
          +hm = Equal.trans(Bool, Nat.is_lt(m, Rt(kd)), lv9(kd, 1n+m), True{}, Equal.sym(Bool, lv9(kd, 1n+m), Nat.is_lt(m, Rt(kd)), LV1(kd, m)), eb)
          Equal.trans(D.Hf, D.hf_live(Arr.AR.toArr(Lt), Arr.AR.toArr(NN), Arr.AR.toArr(F), iU, v, kd, True{}), D.Hf{Arr.AR.toArr(Lt), Arr.AR.toArr(E.stN(NN, 1n+m)), Arr.AR.toArr(ffill(kd, Arr.AR.P2(Nat.sub(Rt(kd), 1n+m)), F, frev(NN, 1n+m), 1n+m, 0n, fv(kd, v, iU)))}, D.Hf{Arr.AR.toArr(Lt), Arr.AR.toArr(stN9(kd, NN, 1n+m)), Arr.AR.toArr(stF(kd, F, NN, 1n+m, fv(kd, v, iU)))},
            hfs1(kd, m, hm, Lt, v, ev, iU, NN, hN, F, hF),
            Equal.cong(Bool, D.Hf, c => D.Hf{Arr.AR.toArr(Lt), Arr.AR.toArr(Bool.pick(Arr.D.BT, c, E.stN(NN, 1n+m), NN)), Arr.AR.toArr(Bool.pick(Arr.D.BT, c, ffill(kd, Arr.AR.P2(Nat.sub(Rt(kd), 1n+m)), F, frev(NN, 1n+m), 1n+m, 0n, fv(kd, v, iU)), F))}, True{}, lv9(kd, 1n+m), Equal.sym(Bool, lv9(kd, 1n+m), True{}, eb)))

# one symbol of hf_loop
def HFS(+kd: D.Tk, +Lt: Arr.D.BT, +v: U32, +h: Nat, +ev: {U32.to_nat(v) == h : Nat}, +iU: U32, +NN: Arr.D.BT, +hN: {Arr.AR.perf(4n, NN) == True{} : Bool}, +F: Arr.D.BT, +hF: {Arr.AR.perf(Rt(kd), F) == True{} : Bool}) -> {D.hf_at((Arr.AR.toArr(Lt), v), Arr.AR.toArr(NN), Arr.AR.toArr(F), iU, kd) == D.Hf{Arr.AR.toArr(Lt), Arr.AR.toArr(stN9(kd, NN, h)), Arr.AR.toArr(stF(kd, F, NN, h, fv(kd, v, iU)))} : D.Hf}:
  Equal.trans(D.Hf, D.hf_live(Arr.AR.toArr(Lt), Arr.AR.toArr(NN), Arr.AR.toArr(F), iU, v, kd, Bool.and(U32.is_ne(v, 0), U32.is_le(v, D.tk_root(kd)))), D.hf_live(Arr.AR.toArr(Lt), Arr.AR.toArr(NN), Arr.AR.toArr(F), iU, v, kd, lv9(kd, h)), D.Hf{Arr.AR.toArr(Lt), Arr.AR.toArr(stN9(kd, NN, h)), Arr.AR.toArr(stF(kd, F, NN, h, fv(kd, v, iU)))},
    Equal.cong(Bool, D.Hf, c => D.hf_live(Arr.AR.toArr(Lt), Arr.AR.toArr(NN), Arr.AR.toArr(F), iU, v, kd, c), Bool.and(U32.is_ne(v, 0), U32.is_le(v, D.tk_root(kd))), lv9(kd, h), LV(kd, v, h, ev)),
    hfsb(kd, lv9(kd, h), h, Lt, v, ev, iU, NN, hN, F, hF, {==}))

# hf_loop over the lengths i.. of a mirrored array is flN / flF
def HFR(+kd: D.Tk, +dl: Nat, +hd: {Nat.is_lt(dl, 32n) == True{} : Bool}, +Lt: Arr.D.BT, +hp: {Arr.AR.perf(dl, Lt) == True{} : Bool}, +l: List<&2, Nat>, +hm: {K.mirr(dl, Lt, l, 0n) == True{} : Bool}, +hdl: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)) == True{} : Bool}, +m: Nat, +i: Nat, +iU: U32, +hi: {U32.to_nat(iU) == i : Nat}, +hb: {Nat.is_lt(Nat.add(i, m), 1n+S.lenl(l)) == True{} : Bool}, +NN: Arr.D.BT, +hN: {Arr.AR.perf(4n, NN) == True{} : Bool}, +F: Arr.D.BT, +hF: {Arr.AR.perf(Rt(kd), F) == True{} : Bool}) -> {D.hf_loop(m, D.Hf{Arr.AR.toArr(Lt), Arr.AR.toArr(NN), Arr.AR.toArr(F)}, iU, kd) == D.Hf{Arr.AR.toArr(Lt), Arr.AR.toArr(flN(kd, m, i, l, NN)), Arr.AR.toArr(flF(kd, m, i, l, dl, Lt, NN, F, iU))} : D.Hf}:
  match m:
    case 0n:
      {==}
    case 1n+(+p):
      +hil = Arr.V.Lt.mono(i, p, S.lenl(l), K.lt.of.add(i, p, S.lenl(l), hb))
      +hidl = E.lt.le1(i, S.lenl(l), Arr.AR.P2(dl), hil, hdl)
      +hiU = Equal.trans(Bool, Nat.is_lt(U32.to_nat(iU), Arr.AR.P2(dl)), Nat.is_lt(i, Arr.AR.P2(dl)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(dl)), U32.to_nat(iU), i, hi), hidl)
      +v = Arr.AR.A.at(dl, Lt, i)
      +h = S.nth(l, i)
      +ev = K.mirr.at(dl, Lt, l, hm, i, hil)
      +g1 = Equal.trans(Array<U32> & U32, Array.get(U32, Arr.AR.toArr(Lt), iU), (Arr.AR.toArr(Lt), Arr.AR.A.at(dl, Lt, U32.to_nat(iU))), (Arr.AR.toArr(Lt), v),
        Arr.AR.get.ok(dl, Arr.AR.toArr(Lt), Lt, {==}, hp, hd, iU, hiU),
        Equal.cong(Nat, Array<U32> & U32, z => (Arr.AR.toArr(Lt), Arr.AR.A.at(dl, Lt, z)), U32.to_nat(iU), i, hi))
      +st = HFS(kd, Lt, v, h, ev, iU, NN, hN, F, hF)
      +hb2 = Equal.trans(Bool, Nat.is_lt(Nat.add(1n+i, p), 1n+S.lenl(l)), Nat.is_lt(Nat.add(i, 1n+p), 1n+S.lenl(l)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+S.lenl(l)), 1n+Nat.add(i, p), Nat.add(i, 1n+p), Equal.sym(Nat, Nat.add(i, 1n+p), 1n+Nat.add(i, p), Arr.C4.Nat.add_succ(i, p))), hb)
      +ih = HFR(kd, dl, hd, Lt, hp, l, hm, hdl, p, 1n+i, (iU + 1 : U32), K.inc(dl, hd, iU, i, hi, hidl), hb2, stN9(kd, NN, h), stN9.perf(kd, NN, h, hN), stF(kd, F, NN, h, fv(kd, v, iU)), stF.perf(kd, F, NN, h, fv(kd, v, iU), hF))
      L0 : D.Hf = D.hf_loop(p, D.hf_at(Array.get(U32, Arr.AR.toArr(Lt), iU), Arr.AR.toArr(NN), Arr.AR.toArr(F), iU, kd), (iU + 1 : U32), kd)
      L1 : D.Hf = D.hf_loop(p, D.hf_at((Arr.AR.toArr(Lt), v), Arr.AR.toArr(NN), Arr.AR.toArr(F), iU, kd), (iU + 1 : U32), kd)
      L2 : D.Hf = D.hf_loop(p, D.Hf{Arr.AR.toArr(Lt), Arr.AR.toArr(stN9(kd, NN, h)), Arr.AR.toArr(stF(kd, F, NN, h, fv(kd, v, iU)))}, (iU + 1 : U32), kd)
      R : D.Hf = D.Hf{Arr.AR.toArr(Lt), Arr.AR.toArr(flN(kd, p, 1n+i, l, stN9(kd, NN, h))), Arr.AR.toArr(flF(kd, p, 1n+i, l, dl, Lt, stN9(kd, NN, h), stF(kd, F, NN, h, fv(kd, v, iU)), (iU + 1 : U32)))}
      Equal.trans(D.Hf, L0, L1, R, Equal.cong(Array<U32> & U32, D.Hf, x => D.hf_loop(p, D.hf_at(x, Arr.AR.toArr(NN), Arr.AR.toArr(F), iU, kd), (iU + 1 : U32), kd), Array.get(U32, Arr.AR.toArr(Lt), iU), (Arr.AR.toArr(Lt), v), g1),
        Equal.trans(D.Hf, L1, L2, R, Equal.cong(D.Hf, D.Hf, x => D.hf_loop(p, x, (iU + 1 : U32), kd), D.hf_at((Arr.AR.toArr(Lt), v), Arr.AR.toArr(NN), Arr.AR.toArr(F), iU, kd), D.Hf{Arr.AR.toArr(Lt), Arr.AR.toArr(stN9(kd, NN, h)), Arr.AR.toArr(stF(kd, F, NN, h, fv(kd, v, iU)))}, st), ih))

# The next codes, lengths 1..9
# ----------------------------
# next[x] = hfirst(x) + (symbols of length x before i), for x = 1..k

def nx9(+k: Nat, +NN: Arr.D.BT, +l: List<&2, Nat>, +i: Nat) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n+(+q):
      Bool.and(Nat.is_eq(U32.to_nat(Arr.AR.A.at(4n, NN, 1n+q)), Nat.add(S.hfirst(l, 1n+q), S.hcnt(l, i, 1n+q))), nx9(q, NN, l, i))

def nx9.at(+k: Nat, +NN: Arr.D.BT, +l: List<&2, Nat>, +i: Nat, +h: {nx9(k, NN, l, i) == True{} : Bool}, +q: Nat, +hq: {Nat.is_lt(q, k) == True{} : Bool}, b: Bool, +eb: {Nat.is_eq(1n+q, k) == b : Bool}) -> {U32.to_nat(Arr.AR.A.at(4n, NN, 1n+q)) == Nat.add(S.hfirst(l, 1n+q), S.hcnt(l, i, 1n+q)) : Nat}:
  match k b:
    case 0n b:
      Arr.C1.Bool.clash.ft({U32.to_nat(Arr.AR.A.at(4n, NN, 1n+q)) == Nat.add(S.hfirst(l, 1n+q), S.hcnt(l, i, 1n+q)) : Nat}, Equal.trans(Bool, False{}, Nat.is_lt(q, 0n), True{}, Equal.sym(Bool, Nat.is_lt(q, 0n), False{}, Arr.V.Lt.no0(q)), hq))
    case 1n+(+c) True{}:
      +eq = K.eqt(q, c, eb)
      +a = Arr.BP.and.l(Nat.is_eq(U32.to_nat(Arr.AR.A.at(4n, NN, 1n+c)), Nat.add(S.hfirst(l, 1n+c), S.hcnt(l, i, 1n+c))), nx9(c, NN, l, i), h)
      +r = K.eqt(U32.to_nat(Arr.AR.A.at(4n, NN, 1n+c)), Nat.add(S.hfirst(l, 1n+c), S.hcnt(l, i, 1n+c)), a)
      %Equal.sym(Nat, q, c, eq) : {U32.to_nat(Arr.AR.A.at(4n, NN, 1n+_)) == Nat.add(S.hfirst(l, 1n+_), S.hcnt(l, i, 1n+_)) : Nat}
      r
    case 1n+(+c) False{}:
      +lt = E.lt.of.le.ne(q, c, Arr.BP.lt.succ.flip(q, c, hq), eb)
      nx9.at(c, NN, l, i, Arr.BP.and.r(Nat.is_eq(U32.to_nat(Arr.AR.A.at(4n, NN, 1n+c)), Nat.add(S.hfirst(l, 1n+c), S.hcnt(l, i, 1n+c))), nx9(c, NN, l, i), h), q, lt, Nat.is_eq(1n+q, c), {==})

# a length that is not live is none of 1..9
def ne9(+kd: D.Tk, +h: Nat, +q: Nat, +hq: {Nat.is_lt(q, Rt(kd)) == True{} : Bool}, +hl: {lv9(kd, h) == False{} : Bool}, b: Bool, +eb: {Nat.is_eq(h, 1n+q) == b : Bool}) -> {Nat.is_eq(h, 1n+q) == False{} : Bool}:
  match b:
    case False{}:
      eb
    case True{}:
      +e = K.eqt(h, 1n+q, eb)
      +t = Equal.trans(Bool, lv9(kd, h), lv9(kd, 1n+q), True{}, Equal.cong(Nat, Bool, z => lv9(kd, z), h, 1n+q, e), Equal.trans(Bool, lv9(kd, 1n+q), Nat.is_lt(q, Rt(kd)), True{}, LV1(kd, q), hq))
      Arr.C1.Bool.clash.tf({Nat.is_eq(h, 1n+q) == False{} : Bool}, Equal.trans(Bool, True{}, lv9(kd, h), False{}, Equal.sym(Bool, lv9(kd, h), True{}, t), hl))

# Wd(l, 1 + q) + .. fits 16 bits
def wdb(+kd: D.Tk, +l: List<&2, Nat>, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +q: Nat, +hq: {Nat.is_lt(q, Rt(kd)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(S.hfirst(l, 1n+q), S.hcnt(l, S.lenl(l), 1n+q)), Arr.AR.P2(16n)) == True{} : Bool}:
  +w = H.Wd(l, 1n+q)
  +k = H.kraft(l, P, hP, hv, 1n+q, Arr.BP.lt.trans(1n+q, 1n+Rt(kd), 16n, hq, rt16(kd)))
  +lt2 = Arr.BP.le.lt.trans(w, S.p2(1n+q), S.p2(2n+q), k, E.p2.dbl(1n+q))
  +b = B.toP2(w, 2n+q, 16n, lt2, Arr.BP.lt.trans(2n+q, 2n+Rt(kd), 16n, hq, rt16s(kd)))
  Equal.trans(Bool, Nat.is_lt(Nat.add(S.hfirst(l, 1n+q), S.hcnt(l, S.lenl(l), 1n+q)), Arr.AR.P2(16n)), Nat.is_lt(w, Arr.AR.P2(16n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(16n)), Nat.add(S.hfirst(l, 1n+q), S.hcnt(l, S.lenl(l), 1n+q)), w, H.W.eq(l, 1n+q)), b)

def nxs1(+kd: D.Tk, b: Bool, +l: List<&2, Nat>, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +q: Nat, +hq: {Nat.is_lt(q, Rt(kd)) == True{} : Bool}, +NN: Arr.D.BT, +hN: {Arr.AR.perf(4n, NN) == True{} : Bool}, +i: Nat, +hil: {Nat.is_lt(i, S.lenl(l)) == True{} : Bool}, +hI: {U32.to_nat(Arr.AR.A.at(4n, NN, 1n+q)) == Nat.add(S.hfirst(l, 1n+q), S.hcnt(l, i, 1n+q)) : Nat}, +eb: {lv9(kd, S.nth(l, i)) == b : Bool}) -> {U32.to_nat(Arr.AR.A.at(4n, stN9(kd, NN, S.nth(l, i)), 1n+q)) == Nat.add(S.hfirst(l, 1n+q), S.hcnt(l, 1n+i, 1n+q)) : Nat}:
  match b:
    case True{}:
      +h = S.nth(l, i)
      +es = Equal.cong(Bool, Nat, c => U32.to_nat(Arr.AR.A.at(4n, Bool.pick(Arr.D.BT, c, E.stN(NN, h), NN), 1n+q)), lv9(kd, h), True{}, eb)
      +c = E.CN1(16n, {==}, l, H.hv.le15(l, P, hv), q, Arr.BP.lt.trans(1n+q, 1n+Rt(kd), 16n, hq, rt16(kd)), S.hfirst(l, 1n+q), wdb(kd, l, P, hP, hv, q, hq), i, hil, NN, hN, hI)
      Equal.trans(Nat, U32.to_nat(Arr.AR.A.at(4n, stN9(kd, NN, h), 1n+q)), U32.to_nat(Arr.AR.A.at(4n, E.stN(NN, h), 1n+q)), Nat.add(S.hfirst(l, 1n+q), S.hcnt(l, 1n+i, 1n+q)), es, c)
    case False{}:
      +h = S.nth(l, i)
      +x : Nat = 1n+q
      +es = Equal.cong(Bool, Nat, c => U32.to_nat(Arr.AR.A.at(4n, Bool.pick(Arr.D.BT, c, E.stN(NN, h), NN), 1n+q)), lv9(kd, h), False{}, eb)
      +ne = ne9(kd, h, q, hq, eb, Nat.is_eq(h, 1n+q), {==})
      +e2 = Equal.trans(Nat, Nat.add(S.hcnt(l, i, x), H.pk(Nat.is_eq(h, x))), Nat.add(S.hcnt(l, i, x), 0n), S.hcnt(l, i, x), Equal.cong(Bool, Nat, z => Nat.add(S.hcnt(l, i, x), H.pk(z)), Nat.is_eq(h, x), False{}, ne), Arr.C4.Nat.add_zero(S.hcnt(l, i, x)))
      +e3 = Equal.trans(Nat, S.hcnt(l, 1n+i, x), Nat.add(S.hcnt(l, i, x), H.pk(Nat.is_eq(h, x))), S.hcnt(l, i, x), H.hcnt.step(l, i, x, hil), e2)
      Equal.trans(Nat, U32.to_nat(Arr.AR.A.at(4n, stN9(kd, NN, h), x)), U32.to_nat(Arr.AR.A.at(4n, NN, x)), Nat.add(S.hfirst(l, x), S.hcnt(l, 1n+i, x)), es,
        Equal.trans(Nat, U32.to_nat(Arr.AR.A.at(4n, NN, x)), Nat.add(S.hfirst(l, x), S.hcnt(l, i, x)), Nat.add(S.hfirst(l, x), S.hcnt(l, 1n+i, x)), hI,
          Equal.cong(Nat, Nat, z => Nat.add(S.hfirst(l, x), z), S.hcnt(l, i, x), S.hcnt(l, 1n+i, x), Equal.sym(Nat, S.hcnt(l, 1n+i, x), S.hcnt(l, i, x), e3))))

def nx9.step(+kd: D.Tk, +l: List<&2, Nat>, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +k: Nat, +hk: {Nat.is_lt(k, 1n+Rt(kd)) == True{} : Bool}, +NN: Arr.D.BT, +hN: {Arr.AR.perf(4n, NN) == True{} : Bool}, +i: Nat, +hil: {Nat.is_lt(i, S.lenl(l)) == True{} : Bool}, +h: {nx9(k, NN, l, i) == True{} : Bool}) -> {nx9(k, stN9(kd, NN, S.nth(l, i)), l, 1n+i) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+(+q):
      +hq : {Nat.is_lt(q, Rt(kd)) == True{} : Bool} = hk
      +E0 = Nat.is_eq(U32.to_nat(Arr.AR.A.at(4n, NN, 1n+q)), Nat.add(S.hfirst(l, 1n+q), S.hcnt(l, i, 1n+q)))
      +hI = K.eqt(U32.to_nat(Arr.AR.A.at(4n, NN, 1n+q)), Nat.add(S.hfirst(l, 1n+q), S.hcnt(l, i, 1n+q)), Arr.BP.and.l(E0, nx9(q, NN, l, i), h))
      +c1 = nxs1(kd, lv9(kd, S.nth(l, i)), l, P, hP, hv, q, hq, NN, hN, i, hil, hI, {==})
      +ih = nx9.step(kd, l, P, hP, hv, q, Arr.BP.lt.trans(q, 1n+q, 1n+Rt(kd), H.lt.self0(q), hk), NN, hN, i, hil, Arr.BP.and.r(E0, nx9(q, NN, l, i), h))
      Arr.BP.and.mk(Nat.is_eq(U32.to_nat(Arr.AR.A.at(4n, stN9(kd, NN, S.nth(l, i)), 1n+q)), Nat.add(S.hfirst(l, 1n+q), S.hcnt(l, 1n+i, 1n+q))), nx9(q, stN9(kd, NN, S.nth(l, i)), l, 1n+i), T.toEq(U32.to_nat(Arr.AR.A.at(4n, stN9(kd, NN, S.nth(l, i)), 1n+q)), Nat.add(S.hfirst(l, 1n+q), S.hcnt(l, 1n+i, 1n+q)), c1), ih)

def nx9.init(+l: List<&2, Nat>, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +k: Nat, +hk: {Nat.is_lt(k, 16n) == True{} : Bool}) -> {nx9(k, E.NXT(l), l, 0n) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+(+q):
      +x : Nat = 1n+q
      +F = S.hfirst(l, x)
      +nb = E.NXb(10n, {==}, l, P, hP, hv, T.n10(l, h9), 15n, 0n, 0, {==}, Pk.Zt(4n), Pk.Zt.perf(4n), x, {==}, hk, {==}, Nat.is_eq(x, 1n), {==})
      +e = Equal.trans(Nat, Nat.add(F, S.hcnt(l, 0n, x)), Nat.add(F, 0n), F, Equal.cong(Nat, Nat, z => Nat.add(F, z), S.hcnt(l, 0n, x), 0n, H.hcnt.zero(l, x)), Arr.C4.Nat.add_zero(F))
      +hd = T.toEq(U32.to_nat(Arr.AR.A.at(4n, E.NXT(l), x)), Nat.add(F, S.hcnt(l, 0n, x)), Equal.trans(Nat, U32.to_nat(Arr.AR.A.at(4n, E.NXT(l), x)), F, Nat.add(F, S.hcnt(l, 0n, x)), nb, Equal.sym(Nat, Nat.add(F, S.hcnt(l, 0n, x)), F, e)))
      Arr.BP.and.mk(Nat.is_eq(U32.to_nat(Arr.AR.A.at(4n, E.NXT(l), x)), Nat.add(F, S.hcnt(l, 0n, x))), nx9(q, E.NXT(l), l, 0n), hd, nx9.init(l, P, hP, hv, h9, q, Arr.BP.lt.trans(q, 1n+q, 16n, H.lt.self0(q), hk)))

# Prefix-freeness on the buffer
# -----------------------------
# when the first 1 + K bits of X are s's code, no other live symbol's code
# is a prefix of X

def canc(+a: Nat, +x: Nat, +y: Nat, +e: {Nat.add(a, x) == Nat.add(a, y) : Nat}) -> {x == y : Nat}:
  match a:
    case 0n:
      e
    case 1n+(+p):
      canc(p, x, y, Equal.cong(Nat, Nat, z => Nt.prd(z), 1n+Nat.add(p, x), 1n+Nat.add(p, y), e))

# a shorter code a < K cannot be read too
def pf.lt(+l: List<&2, Nat>, +i: Nat, +s: Nat, +a: Nat, +K: Nat, +hia: {S.nth(l, i) == 1n+a : Nat}, +hil: {Nat.is_lt(i, S.lenl(l)) == True{} : Bool}, +hsK: {S.nth(l, s) == 1n+K : Nat}, +X: Nat, +hX: {W.rv(1n+K, X) == S.hcode(l, s) : Nat}, +e: {W.rv(1n+a, X) == S.hcode(l, i) : Nat}, +hlt: {Nat.is_lt(a, K) == True{} : Bool}) -> {True{} == False{} : Bool}:
  +k = Nat.sub(K, 1n+a)
  +eK = Equal.trans(Nat, Nat.add(k, 1n+a), Nat.add(1n+a, k), K, Arr.C4.Nat.add_comm(k, 1n+a), T.add.sub(1n+a, K, H.lt.le(a, K, hlt)))
  +hL = Equal.trans(Nat, S.nth(l, s), 1n+K, 1n+Nat.add(k, 1n+a), hsK, Equal.cong(Nat, Nat, z => 1n+z, K, Nat.add(k, 1n+a), Equal.sym(Nat, Nat.add(k, 1n+a), K, eK)))
  +hc = Equal.trans(Nat, W.rv(1n+Nat.add(k, 1n+a), X), W.rv(1n+K, X), S.hcode(l, s), Equal.cong(Nat, Nat, z => W.rv(1n+z, X), Nat.add(k, 1n+a), K, eK), hX)
  +nh = W.NOHIT(l, s, k, 1n+a, X, hL, hc)
  +cl = H.code.lt.W(l, i, a, hil, hia)
  +cl2 = Equal.trans(Bool, Nat.is_lt(W.rv(1n+a, X), H.Wd(l, 1n+a)), Nat.is_lt(S.hcode(l, i), H.Wd(l, 1n+a)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, H.Wd(l, 1n+a)), W.rv(1n+a, X), S.hcode(l, i), e), cl)
  Equal.trans(Bool, True{}, Nat.is_lt(W.rv(1n+a, X), H.Wd(l, 1n+a)), False{}, Equal.sym(Bool, Nat.is_lt(W.rv(1n+a, X), H.Wd(l, 1n+a)), True{}, cl2), nh)

# equal lengths: equal codes only for the same symbol
def pf.eqb(c: Bool, +l: List<&2, Nat>, +i: Nat, +s: Nat, +K: Nat, +hia: {S.nth(l, i) == 1n+K : Nat}, +hil: {Nat.is_lt(i, S.lenl(l)) == True{} : Bool}, +hsK: {S.nth(l, s) == 1n+K : Nat}, +hsl: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, +hne: {Nat.is_eq(i, s) == False{} : Bool}, +ec: {S.hcnt(l, i, 1n+K) == S.hcnt(l, s, 1n+K) : Nat}, +eo: {Nat.is_lt(i, s) == c : Bool}) -> {True{} == False{} : Bool}:
  match c:
    case True{}:
      +o = W.osc(l, 1n+K)
      +d = T.DIS(l, i, s, eo, hsl, K, hia, K, hsK, Nat.is_eq(K, K), {==}, Nat.is_lt(K, K), {==})
      +t = T.toEq(Nat.add(o, S.hcnt(l, i, 1n+K)), Nat.add(o, S.hcnt(l, s, 1n+K)), Equal.cong(Nat, Nat, z => Nat.add(o, z), S.hcnt(l, i, 1n+K), S.hcnt(l, s, 1n+K), ec))
      Equal.trans(Bool, True{}, Nat.is_eq(Nat.add(o, S.hcnt(l, i, 1n+K)), Nat.add(o, S.hcnt(l, s, 1n+K))), False{}, Equal.sym(Bool, Nat.is_eq(Nat.add(o, S.hcnt(l, i, 1n+K)), Nat.add(o, S.hcnt(l, s, 1n+K))), True{}, t), d)
    case False{}:
      +o = W.osc(l, 1n+K)
      +lt = E.lt.of.le.ne(s, i, eo, Equal.trans(Bool, Nat.is_eq(s, i), Nat.is_eq(i, s), False{}, K.eq.comm(s, i), hne))
      +d = T.DIS(l, s, i, lt, hil, K, hsK, K, hia, Nat.is_eq(K, K), {==}, Nat.is_lt(K, K), {==})
      +t = T.toEq(Nat.add(o, S.hcnt(l, s, 1n+K)), Nat.add(o, S.hcnt(l, i, 1n+K)), Equal.cong(Nat, Nat, z => Nat.add(o, z), S.hcnt(l, s, 1n+K), S.hcnt(l, i, 1n+K), Equal.sym(Nat, S.hcnt(l, i, 1n+K), S.hcnt(l, s, 1n+K), ec)))
      Equal.trans(Bool, True{}, Nat.is_eq(Nat.add(o, S.hcnt(l, s, 1n+K)), Nat.add(o, S.hcnt(l, i, 1n+K))), False{}, Equal.sym(Bool, Nat.is_eq(Nat.add(o, S.hcnt(l, s, 1n+K)), Nat.add(o, S.hcnt(l, i, 1n+K))), True{}, t), d)

def pf.eq(+l: List<&2, Nat>, +i: Nat, +s: Nat, +K: Nat, +hia: {S.nth(l, i) == 1n+K : Nat}, +hil: {Nat.is_lt(i, S.lenl(l)) == True{} : Bool}, +hsK: {S.nth(l, s) == 1n+K : Nat}, +hsl: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, +hne: {Nat.is_eq(i, s) == False{} : Bool}, +e: {S.hcode(l, i) == S.hcode(l, s) : Nat}) -> {True{} == False{} : Bool}:
  +F = S.hfirst(l, 1n+K)
  +ci = Equal.cong(Nat, Nat, z => Nat.add(S.hfirst(l, z), S.hcnt(l, i, z)), S.nth(l, i), 1n+K, hia)
  +cs = Equal.cong(Nat, Nat, z => Nat.add(S.hfirst(l, z), S.hcnt(l, s, z)), S.nth(l, s), 1n+K, hsK)
  +ea = Equal.trans(Nat, Nat.add(F, S.hcnt(l, i, 1n+K)), S.hcode(l, i), Nat.add(F, S.hcnt(l, s, 1n+K)), Equal.sym(Nat, S.hcode(l, i), Nat.add(F, S.hcnt(l, i, 1n+K)), ci), Equal.trans(Nat, S.hcode(l, i), S.hcode(l, s), Nat.add(F, S.hcnt(l, s, 1n+K)), e, cs))
  pf.eqb(Nat.is_lt(i, s), l, i, s, K, hia, hil, hsK, hsl, hne, canc(F, S.hcnt(l, i, 1n+K), S.hcnt(l, s, 1n+K), ea), {==})

def pf.cmp(c1: Bool, c2: Bool, +l: List<&2, Nat>, +i: Nat, +s: Nat, +a: Nat, +K: Nat, +hia: {S.nth(l, i) == 1n+a : Nat}, +hil: {Nat.is_lt(i, S.lenl(l)) == True{} : Bool}, +hsK: {S.nth(l, s) == 1n+K : Nat}, +hsl: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, +hne: {Nat.is_eq(i, s) == False{} : Bool}, +X: Nat, +hX: {W.rv(1n+K, X) == S.hcode(l, s) : Nat}, +e: {W.rv(1n+a, X) == S.hcode(l, i) : Nat}, +e1: {Nat.is_eq(a, K) == c1 : Bool}, +e2: {Nat.is_lt(a, K) == c2 : Bool}) -> {True{} == False{} : Bool}:
  match c1 c2:
    case True{} c2:
      +q = K.eqt(a, K, e1)
      +hiK = Equal.trans(Nat, S.nth(l, i), 1n+a, 1n+K, hia, Equal.cong(Nat, Nat, z => 1n+z, a, K, q))
      +ec = Equal.trans(Nat, S.hcode(l, i), W.rv(1n+a, X), S.hcode(l, s), Equal.sym(Nat, W.rv(1n+a, X), S.hcode(l, i), e), Equal.trans(Nat, W.rv(1n+a, X), W.rv(1n+K, X), S.hcode(l, s), Equal.cong(Nat, Nat, z => W.rv(1n+z, X), a, K, q), hX))
      pf.eq(l, i, s, K, hiK, hil, hsK, hsl, hne, ec)
    case False{} True{}:
      pf.lt(l, i, s, a, K, hia, hil, hsK, X, hX, e, e2)
    case False{} False{}:
      +lt = E.lt.of.le.ne(K, a, e2, Equal.trans(Bool, Nat.is_eq(K, a), Nat.is_eq(a, K), False{}, K.eq.comm(K, a), e1))
      pf.lt(l, s, i, K, a, hsK, hsl, hia, X, e, hX, lt)

def pfb(b: Bool, +l: List<&2, Nat>, +i: Nat, +s: Nat, +a: Nat, +K: Nat, +hia: {S.nth(l, i) == 1n+a : Nat}, +hil: {Nat.is_lt(i, S.lenl(l)) == True{} : Bool}, +hsK: {S.nth(l, s) == 1n+K : Nat}, +hsl: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, +hne: {Nat.is_eq(i, s) == False{} : Bool}, +X: Nat, +hX: {W.rv(1n+K, X) == S.hcode(l, s) : Nat}, +eb: {Nat.is_eq(W.rv(1n+a, X), S.hcode(l, i)) == b : Bool}) -> {Nat.is_eq(W.rv(1n+a, X), S.hcode(l, i)) == False{} : Bool}:
  match b:
    case False{}:
      eb
    case True{}:
      +e = K.eqt(W.rv(1n+a, X), S.hcode(l, i), eb)
      Arr.C1.Bool.clash.tf({Nat.is_eq(W.rv(1n+a, X), S.hcode(l, i)) == False{} : Bool}, pf.cmp(Nat.is_eq(a, K), Nat.is_lt(a, K), l, i, s, a, K, hia, hil, hsK, hsl, hne, X, hX, e, {==}, {==}))

# another live symbol i (length 1 + a) does not match X
def PF(+l: List<&2, Nat>, +i: Nat, +s: Nat, +a: Nat, +K: Nat, +hia: {S.nth(l, i) == 1n+a : Nat}, +hil: {Nat.is_lt(i, S.lenl(l)) == True{} : Bool}, +hsK: {S.nth(l, s) == 1n+K : Nat}, +hsl: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, +hne: {Nat.is_eq(i, s) == False{} : Bool}, +X: Nat, +hX: {W.rv(1n+K, X) == S.hcode(l, s) : Nat}) -> {Nat.is_eq(W.rv(1n+a, X), S.hcode(l, i)) == False{} : Bool}:
  pfb(Nat.is_eq(W.rv(1n+a, X), S.hcode(l, i)), l, i, s, a, K, hia, hil, hsK, hsl, hne, X, hX, {==})

# U32s are their values
# ---------------------

# The entry at one index
# ----------------------

def hrL(+kd: D.Tk, +NN: Arr.D.BT, +h: Nat, +hL: {Nat.is_lt(h, 1n+Rt(kd)) == True{} : Bool}) -> {Nat.is_lt(frev(NN, h), W.U(h, 1n)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(frev(NN, h), W.U(h, 1n)), Nat.is_lt(frev(NN, h), S.p2(h)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(frev(NN, h), z), W.U(h, 1n), S.p2(h), Equal.sym(Nat, S.p2(h), Arr.AR.P2(h), B.p2.P2(h))), REVB(h, Arr.AR.A.at(4n, NN, h), l32(kd, h, hL)))

def hQL(+kd: D.Tk, +h: Nat, +hL: {Nat.is_lt(h, 1n+Rt(kd)) == True{} : Bool}) -> {W.U(h, Arr.AR.P2(Nat.sub(Rt(kd), h))) == Arr.AR.P2(Rt(kd)) : Nat}:
  Equal.trans(Nat, W.U(h, Arr.AR.P2(Nat.sub(Rt(kd), h))), Arr.C4.Nat.up(Nat.add(h, Nat.sub(Rt(kd), h)), 1n), Arr.AR.P2(Rt(kd)), upa(h, Nat.sub(Rt(kd), h), 1n), Equal.cong(Nat, Nat, z => Arr.C4.Nat.up(z, 1n), Nat.add(h, Nat.sub(Rt(kd), h)), Rt(kd), e9(kd, h, hL)))

# a live symbol's fill, read at idx: its entry when its code is X's first h bits
def SRT(+kd: D.Tk, +F: Arr.D.BT, +hF: {Arr.AR.perf(Rt(kd), F) == True{} : Bool}, +NN: Arr.D.BT, +h: Nat, +hlv: {lv9(kd, h) == True{} : Bool}, +v: U32, +C: Nat, +hC: {U32.to_nat(Arr.AR.A.at(4n, NN, h)) == C : Nat}, +hCL: {Nat.is_lt(C, S.p2(h)) == True{} : Bool}, +idx: Nat, +hidx: {Nat.is_lt(idx, Arr.AR.P2(Rt(kd))) == True{} : Bool}, +X: Nat, +hX: {B.lsb(Rt(kd), idx) == B.lsb(Rt(kd), X) : List<&2, Bool>}) -> {Arr.AR.A.at(Rt(kd), stF(kd, F, NN, h, v), idx) == Bool.pick(U32, Nat.is_eq(W.rv(h, X), C), v, Arr.AR.A.at(Rt(kd), F, idx)) : U32}:
  +hL = LVlt(kd, h, hlv)
  +Q = Arr.AR.P2(Nat.sub(Rt(kd), h))
  +r = frev(NN, h)
  +e1 = Equal.cong(Bool, U32, c => Arr.AR.A.at(Rt(kd), Bool.pick(Arr.D.BT, c, ffill(kd, Q, F, r, h, 0n, v), F), idx), lv9(kd, h), True{}, hlv)
  +e2 = FR(kd, Q, F, hF, r, h, 0n, v, idx, hidx, hrL(kd, NN, h, hL), Q, H.lt.self0(Q), hQL(kd, h, hL))
  +e3 = Equal.cong(Bool, U32, c => Bool.pick(U32, c, v, Arr.AR.A.at(Rt(kd), F, idx)), hitf(Q, r, h, 0n, idx), Nat.is_eq(W.rv(h, X), C), HE(kd, h, hL, Arr.AR.A.at(4n, NN, h), C, hC, hCL, idx, hidx, X, hX))
  Equal.trans(U32, Arr.AR.A.at(Rt(kd), stF(kd, F, NN, h, v), idx), Arr.AR.A.at(Rt(kd), ffill(kd, Q, F, r, h, 0n, v), idx), Bool.pick(U32, Nat.is_eq(W.rv(h, X), C), v, Arr.AR.A.at(Rt(kd), F, idx)), e1,
    Equal.trans(U32, Arr.AR.A.at(Rt(kd), ffill(kd, Q, F, r, h, 0n, v), idx), Bool.pick(U32, hitf(Q, r, h, 0n, idx), v, Arr.AR.A.at(Rt(kd), F, idx)), Bool.pick(U32, Nat.is_eq(W.rv(h, X), C), v, Arr.AR.A.at(Rt(kd), F, idx)), e2, e3))

def SRF(+kd: D.Tk, +F: Arr.D.BT, +NN: Arr.D.BT, +h: Nat, +v: U32, +hlv: {lv9(kd, h) == False{} : Bool}) -> {stF(kd, F, NN, h, v) == F : Arr.D.BT}:
  Equal.cong(Bool, Arr.D.BT, c => Bool.pick(Arr.D.BT, c, ffill(kd, Arr.AR.P2(Nat.sub(Rt(kd), h)), F, frev(NN, h), h, 0n, v), F), lv9(kd, h), False{}, hlv)

def andF(+x: Bool) -> {Bool.and(x, False{}) == False{} : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

def ltsb(c: Bool, +s: Nat, +i: Nat, +ne: {Nat.is_eq(i, s) == False{} : Bool}, +ec: {Nat.is_lt(s, i) == c : Bool}) -> {Nat.is_lt(s, 1n+i) == Nat.is_lt(s, i) : Bool}:
  match c:
    case True{}:
      Equal.trans(Bool, Nat.is_lt(s, 1n+i), True{}, Nat.is_lt(s, i), Arr.V.Lt.succ(s, i, ec), Equal.sym(Bool, Nat.is_lt(s, i), True{}, ec))
    case False{}:
      Equal.trans(Bool, Nat.is_lt(s, 1n+i), False{}, Nat.is_lt(s, i), H.lt.le(i, s, E.lt.of.le.ne(i, s, ec, ne)), Equal.sym(Bool, Nat.is_lt(s, i), False{}, ec))

def ltsi(+s: Nat, +i: Nat, +ne: {Nat.is_eq(i, s) == False{} : Bool}) -> {Nat.is_lt(s, 1n+i) == Nat.is_lt(s, i) : Bool}:
  ltsb(Nat.is_lt(s, i), s, i, ne, {==})

# the entry at idx once symbols 0 .. i - 1 are in: s's entry if s < i
def tg(+kd: D.Tk, +s: Nat, +K: Nat, +i: Nat, +V: U32) -> U32:
  Bool.pick(U32, Bool.and(Nat.is_lt(s, i), lv9(kd, 1n+K)), V, D.tk_miss(kd))

def enf.b(+kd: D.Tk, b: Bool, +l: List<&2, Nat>, +s: Nat, +K: Nat, +hsK: {S.nth(l, s) == 1n+K : Nat}, +i: Nat, +hlv: {lv9(kd, S.nth(l, i)) == False{} : Bool}, +eb: {Nat.is_eq(i, s) == b : Bool}) -> {Bool.and(Nat.is_lt(s, i), lv9(kd, 1n+K)) == Bool.and(Nat.is_lt(s, 1n+i), lv9(kd, 1n+K)) : Bool}:
  match b:
    case False{}:
      Equal.cong(Bool, Bool, z => Bool.and(z, lv9(kd, 1n+K)), Nat.is_lt(s, i), Nat.is_lt(s, 1n+i), Equal.sym(Bool, Nat.is_lt(s, 1n+i), Nat.is_lt(s, i), ltsi(s, i, eb)))
    case True{}:
      +e = K.eqt(i, s, eb)
      +lk = Equal.trans(Bool, lv9(kd, 1n+K), lv9(kd, S.nth(l, s)), False{}, Equal.cong(Nat, Bool, z => lv9(kd, z), 1n+K, S.nth(l, s), Equal.sym(Nat, S.nth(l, s), 1n+K, hsK)),
        Equal.trans(Bool, lv9(kd, S.nth(l, s)), lv9(kd, S.nth(l, i)), False{}, Equal.cong(Nat, Bool, z => lv9(kd, S.nth(l, z)), s, i, Equal.sym(Nat, i, s, e)), hlv))
      Equal.trans(Bool, Bool.and(Nat.is_lt(s, i), lv9(kd, 1n+K)), False{}, Bool.and(Nat.is_lt(s, 1n+i), lv9(kd, 1n+K)),
        Equal.trans(Bool, Bool.and(Nat.is_lt(s, i), lv9(kd, 1n+K)), Bool.and(Nat.is_lt(s, i), False{}), False{}, Equal.cong(Bool, Bool, z => Bool.and(Nat.is_lt(s, i), z), lv9(kd, 1n+K), False{}, lk), andF(Nat.is_lt(s, i))),
        Equal.sym(Bool, Bool.and(Nat.is_lt(s, 1n+i), lv9(kd, 1n+K)), False{}, Equal.trans(Bool, Bool.and(Nat.is_lt(s, 1n+i), lv9(kd, 1n+K)), Bool.and(Nat.is_lt(s, 1n+i), False{}), False{}, Equal.cong(Bool, Bool, z => Bool.and(Nat.is_lt(s, 1n+i), z), lv9(kd, 1n+K), False{}, lk), andF(Nat.is_lt(s, 1n+i)))))

# a symbol the fast table skips
def ENF(+kd: D.Tk, +F: Arr.D.BT, +NN: Arr.D.BT, +l: List<&2, Nat>, +s: Nat, +K: Nat, +hsK: {S.nth(l, s) == 1n+K : Nat}, +i: Nat, +v: U32, +V: U32, +idx: Nat, +hlv: {lv9(kd, S.nth(l, i)) == False{} : Bool}, +hE: {Arr.AR.A.at(Rt(kd), F, idx) == tg(kd, s, K, i, V) : U32}) -> {Arr.AR.A.at(Rt(kd), stF(kd, F, NN, S.nth(l, i), v), idx) == tg(kd, s, K, 1n+i, V) : U32}:
  Equal.trans(U32, Arr.AR.A.at(Rt(kd), stF(kd, F, NN, S.nth(l, i), v), idx), Arr.AR.A.at(Rt(kd), F, idx), tg(kd, s, K, 1n+i, V),
    Equal.cong(Arr.D.BT, U32, t => Arr.AR.A.at(Rt(kd), t, idx), stF(kd, F, NN, S.nth(l, i), v), F, SRF(kd, F, NN, S.nth(l, i), v, hlv)),
    Equal.trans(U32, Arr.AR.A.at(Rt(kd), F, idx), tg(kd, s, K, i, V), tg(kd, s, K, 1n+i, V), hE,
      Equal.cong(Bool, U32, c => Bool.pick(U32, c, V, D.tk_miss(kd)), Bool.and(Nat.is_lt(s, i), lv9(kd, 1n+K)), Bool.and(Nat.is_lt(s, 1n+i), lv9(kd, 1n+K)), enf.b(kd, Nat.is_eq(i, s), l, s, K, hsK, i, hlv, {==}))))

# a live symbol i (length 1 + a <= 9): s's entry when i is s, else nothing
def enl.b(+kd: D.Tk, b: Bool, +l: List<&2, Nat>, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +dl: Nat, +Lt: Arr.D.BT, +s: Nat, +hsl: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, +K: Nat, +hsK: {S.nth(l, s) == 1n+K : Nat}, +sU: U32, +hsU: {U32.to_nat(sU) == s : Nat}, +X: Nat, +hX9: {W.rv(1n+K, X) == S.hcode(l, s) : Nat}, +idx: Nat, +hidx: {Nat.is_lt(idx, Arr.AR.P2(Rt(kd))) == True{} : Bool}, +hXi: {B.lsb(Rt(kd), idx) == B.lsb(Rt(kd), X) : List<&2, Bool>}, +i: Nat, +hil: {Nat.is_lt(i, S.lenl(l)) == True{} : Bool}, +iU: U32, +hi: {U32.to_nat(iU) == i : Nat}, +a: Nat, +hia: {S.nth(l, i) == 1n+a : Nat}, +ha9: {Nat.is_lt(a, Rt(kd)) == True{} : Bool}, +NN: Arr.D.BT, +hNX: {nx9(Rt(kd), NN, l, i) == True{} : Bool}, +F: Arr.D.BT, +hF: {Arr.AR.perf(Rt(kd), F) == True{} : Bool}, +hE: {Arr.AR.A.at(Rt(kd), F, idx) == tg(kd, s, K, i, fv(kd, Arr.AR.A.at(dl, Lt, s), sU)) : U32}, +eb: {Nat.is_eq(i, s) == b : Bool}) -> {Arr.AR.A.at(Rt(kd), stF(kd, F, NN, S.nth(l, i), fv(kd, Arr.AR.A.at(dl, Lt, i), iU)), idx) == tg(kd, s, K, 1n+i, fv(kd, Arr.AR.A.at(dl, Lt, s), sU)) : U32}:
  match b:
    case True{}:
      +V = fv(kd, Arr.AR.A.at(dl, Lt, s), sU)
      +vi = fv(kd, Arr.AR.A.at(dl, Lt, i), iU)
      +h = S.nth(l, i)
      +hlv = Equal.trans(Bool, lv9(kd, h), lv9(kd, 1n+a), True{}, Equal.cong(Nat, Bool, z => lv9(kd, z), h, 1n+a, hia), Equal.trans(Bool, lv9(kd, 1n+a), Nat.is_lt(a, Rt(kd)), True{}, LV1(kd, a), ha9))
      +n1 = nx9.at(Rt(kd), NN, l, i, hNX, a, ha9, Nat.is_eq(1n+a, Rt(kd)), {==})
      +hC = Equal.trans(Nat, U32.to_nat(Arr.AR.A.at(4n, NN, h)), U32.to_nat(Arr.AR.A.at(4n, NN, 1n+a)), S.hcode(l, i), Equal.cong(Nat, Nat, z => U32.to_nat(Arr.AR.A.at(4n, NN, z)), h, 1n+a, hia),
        Equal.trans(Nat, U32.to_nat(Arr.AR.A.at(4n, NN, 1n+a)), Nat.add(S.hfirst(l, 1n+a), S.hcnt(l, i, 1n+a)), S.hcode(l, i), n1, Equal.cong(Nat, Nat, z => Nat.add(S.hfirst(l, z), S.hcnt(l, i, z)), 1n+a, h, Equal.sym(Nat, h, 1n+a, hia))))
      +cl = H.code.lt(l, P, hP, hv, i, a, hil, hia, Arr.BP.lt.trans(a, Rt(kd), 15n, ha9, rt15(kd)))
      +hCL = Equal.trans(Bool, Nat.is_lt(S.hcode(l, i), S.p2(h)), Nat.is_lt(S.hcode(l, i), S.p2(1n+a)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(S.hcode(l, i), S.p2(z)), h, 1n+a, hia), cl)
      +srt = SRT(kd, F, hF, NN, h, hlv, vi, S.hcode(l, i), hC, hCL, idx, hidx, X, hXi)
      +e = K.eqt(i, s, eb)
      +rs = Equal.trans(Nat, W.rv(S.nth(l, s), X), W.rv(1n+K, X), S.hcode(l, s), Equal.cong(Nat, Nat, z => W.rv(z, X), S.nth(l, s), 1n+K, hsK), hX9)
      +ri = Equal.trans(Nat, W.rv(h, X), W.rv(S.nth(l, s), X), S.hcode(l, i), Equal.cong(Nat, Nat, z => W.rv(S.nth(l, z), X), i, s, e), Equal.trans(Nat, W.rv(S.nth(l, s), X), S.hcode(l, s), S.hcode(l, i), rs, Equal.cong(Nat, Nat, z => S.hcode(l, z), s, i, Equal.sym(Nat, i, s, e))))
      +m1 = T.toEq(W.rv(h, X), S.hcode(l, i), ri)
      +m2 = Equal.trans(U32, vi, fv(kd, Arr.AR.A.at(dl, Lt, s), iU), V, Equal.cong(Nat, U32, z => fv(kd, Arr.AR.A.at(dl, Lt, z), iU), i, s, e),
        Equal.cong(U32, U32, u => fv(kd, Arr.AR.A.at(dl, Lt, s), u), iU, sU, Nt.uinj(iU, sU, Equal.trans(Nat, U32.to_nat(iU), i, U32.to_nat(sU), hi, Equal.trans(Nat, i, s, U32.to_nat(sU), e, Equal.sym(Nat, U32.to_nat(sU), s, hsU))))))
      +l1 = Equal.trans(Bool, Nat.is_lt(s, 1n+i), Nat.is_lt(s, 1n+s), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(s, 1n+z), i, s, e), H.lt.self0(s))
      +l2 = Equal.trans(Bool, lv9(kd, 1n+K), lv9(kd, S.nth(l, s)), True{}, Equal.cong(Nat, Bool, z => lv9(kd, z), 1n+K, S.nth(l, s), Equal.sym(Nat, S.nth(l, s), 1n+K, hsK)),
        Equal.trans(Bool, lv9(kd, S.nth(l, s)), lv9(kd, h), True{}, Equal.cong(Nat, Bool, z => lv9(kd, S.nth(l, z)), s, i, Equal.sym(Nat, i, s, e)), hlv))
      +m3 = Arr.BP.and.mk(Nat.is_lt(s, 1n+i), lv9(kd, 1n+K), l1, l2)
      Equal.trans(U32, Arr.AR.A.at(Rt(kd), stF(kd, F, NN, h, vi), idx), Bool.pick(U32, Nat.is_eq(W.rv(h, X), S.hcode(l, i)), vi, Arr.AR.A.at(Rt(kd), F, idx)), tg(kd, s, K, 1n+i, V), srt,
        Equal.trans(U32, Bool.pick(U32, Nat.is_eq(W.rv(h, X), S.hcode(l, i)), vi, Arr.AR.A.at(Rt(kd), F, idx)), vi, tg(kd, s, K, 1n+i, V), Equal.cong(Bool, U32, c => Bool.pick(U32, c, vi, Arr.AR.A.at(Rt(kd), F, idx)), Nat.is_eq(W.rv(h, X), S.hcode(l, i)), True{}, m1),
          Equal.trans(U32, vi, V, tg(kd, s, K, 1n+i, V), m2, Equal.cong(Bool, U32, c => Bool.pick(U32, c, V, D.tk_miss(kd)), True{}, Bool.and(Nat.is_lt(s, 1n+i), lv9(kd, 1n+K)), Equal.sym(Bool, Bool.and(Nat.is_lt(s, 1n+i), lv9(kd, 1n+K)), True{}, m3)))))
    case False{}:
      +V = fv(kd, Arr.AR.A.at(dl, Lt, s), sU)
      +vi = fv(kd, Arr.AR.A.at(dl, Lt, i), iU)
      +h = S.nth(l, i)
      +hlv = Equal.trans(Bool, lv9(kd, h), lv9(kd, 1n+a), True{}, Equal.cong(Nat, Bool, z => lv9(kd, z), h, 1n+a, hia), Equal.trans(Bool, lv9(kd, 1n+a), Nat.is_lt(a, Rt(kd)), True{}, LV1(kd, a), ha9))
      +n1 = nx9.at(Rt(kd), NN, l, i, hNX, a, ha9, Nat.is_eq(1n+a, Rt(kd)), {==})
      +hC = Equal.trans(Nat, U32.to_nat(Arr.AR.A.at(4n, NN, h)), U32.to_nat(Arr.AR.A.at(4n, NN, 1n+a)), S.hcode(l, i), Equal.cong(Nat, Nat, z => U32.to_nat(Arr.AR.A.at(4n, NN, z)), h, 1n+a, hia),
        Equal.trans(Nat, U32.to_nat(Arr.AR.A.at(4n, NN, 1n+a)), Nat.add(S.hfirst(l, 1n+a), S.hcnt(l, i, 1n+a)), S.hcode(l, i), n1, Equal.cong(Nat, Nat, z => Nat.add(S.hfirst(l, z), S.hcnt(l, i, z)), 1n+a, h, Equal.sym(Nat, h, 1n+a, hia))))
      +cl = H.code.lt(l, P, hP, hv, i, a, hil, hia, Arr.BP.lt.trans(a, Rt(kd), 15n, ha9, rt15(kd)))
      +hCL = Equal.trans(Bool, Nat.is_lt(S.hcode(l, i), S.p2(h)), Nat.is_lt(S.hcode(l, i), S.p2(1n+a)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(S.hcode(l, i), S.p2(z)), h, 1n+a, hia), cl)
      +srt = SRT(kd, F, hF, NN, h, hlv, vi, S.hcode(l, i), hC, hCL, idx, hidx, X, hXi)
      +pf = PF(l, i, s, a, K, hia, hil, hsK, hsl, eb, X, hX9)
      +m1 = Equal.trans(Bool, Nat.is_eq(W.rv(h, X), S.hcode(l, i)), Nat.is_eq(W.rv(1n+a, X), S.hcode(l, i)), False{}, Equal.cong(Nat, Bool, z => Nat.is_eq(W.rv(z, X), S.hcode(l, i)), h, 1n+a, hia), pf)
      Equal.trans(U32, Arr.AR.A.at(Rt(kd), stF(kd, F, NN, h, vi), idx), Bool.pick(U32, Nat.is_eq(W.rv(h, X), S.hcode(l, i)), vi, Arr.AR.A.at(Rt(kd), F, idx)), tg(kd, s, K, 1n+i, V), srt,
        Equal.trans(U32, Bool.pick(U32, Nat.is_eq(W.rv(h, X), S.hcode(l, i)), vi, Arr.AR.A.at(Rt(kd), F, idx)), Arr.AR.A.at(Rt(kd), F, idx), tg(kd, s, K, 1n+i, V), Equal.cong(Bool, U32, c => Bool.pick(U32, c, vi, Arr.AR.A.at(Rt(kd), F, idx)), Nat.is_eq(W.rv(h, X), S.hcode(l, i)), False{}, m1),
          Equal.trans(U32, Arr.AR.A.at(Rt(kd), F, idx), tg(kd, s, K, i, V), tg(kd, s, K, 1n+i, V), hE,
            Equal.cong(Bool, U32, z => Bool.pick(U32, Bool.and(z, lv9(kd, 1n+K)), V, D.tk_miss(kd)), Nat.is_lt(s, i), Nat.is_lt(s, 1n+i), Equal.sym(Bool, Nat.is_lt(s, 1n+i), Nat.is_lt(s, i), ltsi(s, i, eb))))))

def ens.c(+kd: D.Tk, c: Bool, +l: List<&2, Nat>, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +dl: Nat, +Lt: Arr.D.BT, +s: Nat, +hsl: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, +K: Nat, +hsK: {S.nth(l, s) == 1n+K : Nat}, +sU: U32, +hsU: {U32.to_nat(sU) == s : Nat}, +X: Nat, +hX9: {W.rv(1n+K, X) == S.hcode(l, s) : Nat}, +idx: Nat, +hidx: {Nat.is_lt(idx, Arr.AR.P2(Rt(kd))) == True{} : Bool}, +hXi: {B.lsb(Rt(kd), idx) == B.lsb(Rt(kd), X) : List<&2, Bool>}, +i: Nat, +hil: {Nat.is_lt(i, S.lenl(l)) == True{} : Bool}, +iU: U32, +hi: {U32.to_nat(iU) == i : Nat}, +a: Nat, +hia: {S.nth(l, i) == 1n+a : Nat}, +NN: Arr.D.BT, +hNX: {nx9(Rt(kd), NN, l, i) == True{} : Bool}, +F: Arr.D.BT, +hF: {Arr.AR.perf(Rt(kd), F) == True{} : Bool}, +hE: {Arr.AR.A.at(Rt(kd), F, idx) == tg(kd, s, K, i, fv(kd, Arr.AR.A.at(dl, Lt, s), sU)) : U32}, +ec: {Nat.is_lt(a, Rt(kd)) == c : Bool}) -> {Arr.AR.A.at(Rt(kd), stF(kd, F, NN, S.nth(l, i), fv(kd, Arr.AR.A.at(dl, Lt, i), iU)), idx) == tg(kd, s, K, 1n+i, fv(kd, Arr.AR.A.at(dl, Lt, s), sU)) : U32}:
  match c:
    case True{}:
      enl.b(kd, Nat.is_eq(i, s), l, P, hP, hv, dl, Lt, s, hsl, K, hsK, sU, hsU, X, hX9, idx, hidx, hXi, i, hil, iU, hi, a, hia, ec, NN, hNX, F, hF, hE, {==})
    case False{}:
      +hlv = Equal.trans(Bool, lv9(kd, S.nth(l, i)), lv9(kd, 1n+a), False{}, Equal.cong(Nat, Bool, z => lv9(kd, z), S.nth(l, i), 1n+a, hia), Equal.trans(Bool, lv9(kd, 1n+a), Nat.is_lt(a, Rt(kd)), False{}, LV1(kd, a), ec))
      ENF(kd, F, NN, l, s, K, hsK, i, fv(kd, Arr.AR.A.at(dl, Lt, i), iU), fv(kd, Arr.AR.A.at(dl, Lt, s), sU), idx, hlv, hE)

def ens.h(+kd: D.Tk, hN: Nat, +l: List<&2, Nat>, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +dl: Nat, +Lt: Arr.D.BT, +s: Nat, +hsl: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, +K: Nat, +hsK: {S.nth(l, s) == 1n+K : Nat}, +sU: U32, +hsU: {U32.to_nat(sU) == s : Nat}, +X: Nat, +hX9: {W.rv(1n+K, X) == S.hcode(l, s) : Nat}, +idx: Nat, +hidx: {Nat.is_lt(idx, Arr.AR.P2(Rt(kd))) == True{} : Bool}, +hXi: {B.lsb(Rt(kd), idx) == B.lsb(Rt(kd), X) : List<&2, Bool>}, +i: Nat, +hil: {Nat.is_lt(i, S.lenl(l)) == True{} : Bool}, +iU: U32, +hi: {U32.to_nat(iU) == i : Nat}, +eh: {S.nth(l, i) == hN : Nat}, +NN: Arr.D.BT, +hNX: {nx9(Rt(kd), NN, l, i) == True{} : Bool}, +F: Arr.D.BT, +hF: {Arr.AR.perf(Rt(kd), F) == True{} : Bool}, +hE: {Arr.AR.A.at(Rt(kd), F, idx) == tg(kd, s, K, i, fv(kd, Arr.AR.A.at(dl, Lt, s), sU)) : U32}) -> {Arr.AR.A.at(Rt(kd), stF(kd, F, NN, S.nth(l, i), fv(kd, Arr.AR.A.at(dl, Lt, i), iU)), idx) == tg(kd, s, K, 1n+i, fv(kd, Arr.AR.A.at(dl, Lt, s), sU)) : U32}:
  match hN:
    case 0n:
      ENF(kd, F, NN, l, s, K, hsK, i, fv(kd, Arr.AR.A.at(dl, Lt, i), iU), fv(kd, Arr.AR.A.at(dl, Lt, s), sU), idx, Equal.cong(Nat, Bool, z => lv9(kd, z), S.nth(l, i), 0n, eh), hE)
    case 1n+(+a):
      ens.c(kd, Nat.is_lt(a, Rt(kd)), l, P, hP, hv, dl, Lt, s, hsl, K, hsK, sU, hsU, X, hX9, idx, hidx, hXi, i, hil, iU, hi, a, eh, NN, hNX, F, hF, hE, {==})

# the entry at idx after hf_loop's symbols i .. i + m - 1
def ENT(+kd: D.Tk, +l: List<&2, Nat>, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +dl: Nat, +Lt: Arr.D.BT, +s: Nat, +hsl: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, +K: Nat, +hsK: {S.nth(l, s) == 1n+K : Nat}, +sU: U32, +hsU: {U32.to_nat(sU) == s : Nat}, +X: Nat, +hX9: {W.rv(1n+K, X) == S.hcode(l, s) : Nat}, +idx: Nat, +hidx: {Nat.is_lt(idx, Arr.AR.P2(Rt(kd))) == True{} : Bool}, +hXi: {B.lsb(Rt(kd), idx) == B.lsb(Rt(kd), X) : List<&2, Bool>}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +m: Nat, +i: Nat, +iU: U32, +hi: {U32.to_nat(iU) == i : Nat}, +hb: {Nat.is_lt(Nat.add(i, m), 1n+S.lenl(l)) == True{} : Bool}, +NN: Arr.D.BT, +hN: {Arr.AR.perf(4n, NN) == True{} : Bool}, +hNX: {nx9(Rt(kd), NN, l, i) == True{} : Bool}, +F: Arr.D.BT, +hF: {Arr.AR.perf(Rt(kd), F) == True{} : Bool}, +hE: {Arr.AR.A.at(Rt(kd), F, idx) == tg(kd, s, K, i, fv(kd, Arr.AR.A.at(dl, Lt, s), sU)) : U32}) -> {Arr.AR.A.at(Rt(kd), flF(kd, m, i, l, dl, Lt, NN, F, iU), idx) == tg(kd, s, K, Nat.add(i, m), fv(kd, Arr.AR.A.at(dl, Lt, s), sU)) : U32}:
  match m:
    case 0n:
      Equal.trans(U32, Arr.AR.A.at(Rt(kd), F, idx), tg(kd, s, K, i, fv(kd, Arr.AR.A.at(dl, Lt, s), sU)), tg(kd, s, K, Nat.add(i, 0n), fv(kd, Arr.AR.A.at(dl, Lt, s), sU)), hE, Equal.cong(Nat, U32, z => tg(kd, s, K, z, fv(kd, Arr.AR.A.at(dl, Lt, s), sU)), i, Nat.add(i, 0n), Equal.sym(Nat, Nat.add(i, 0n), i, Arr.C4.Nat.add_zero(i))))
    case 1n+(+p):
      +hil = Arr.V.Lt.mono(i, p, S.lenl(l), K.lt.of.add(i, p, S.lenl(l), hb))
      +h = S.nth(l, i)
      +vi = fv(kd, Arr.AR.A.at(dl, Lt, i), iU)
      +st = ens.h(kd, h, l, P, hP, hv, dl, Lt, s, hsl, K, hsK, sU, hsU, X, hX9, idx, hidx, hXi, i, hil, iU, hi, {==}, NN, hNX, F, hF, hE)
      +hb2 = Equal.trans(Bool, Nat.is_lt(Nat.add(1n+i, p), 1n+S.lenl(l)), Nat.is_lt(Nat.add(i, 1n+p), 1n+S.lenl(l)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+S.lenl(l)), 1n+Nat.add(i, p), Nat.add(i, 1n+p), Equal.sym(Nat, Nat.add(i, 1n+p), 1n+Nat.add(i, p), Arr.C4.Nat.add_succ(i, p))), hb)
      +hi2 = K.inc(10n, {==}, iU, i, hi, Arr.BP.lt.trans(i, S.lenl(l), Arr.AR.P2(10n), hil, T.n10(l, h9)))
      +ih = ENT(kd, l, P, hP, hv, dl, Lt, s, hsl, K, hsK, sU, hsU, X, hX9, idx, hidx, hXi, h9, p, 1n+i, (iU + 1 : U32), hi2, hb2, stN9(kd, NN, h), stN9.perf(kd, NN, h, hN), nx9.step(kd, l, P, hP, hv, Rt(kd), H.lt.self0(Rt(kd)), NN, hN, i, hil, hNX), stF(kd, F, NN, h, vi), stF.perf(kd, F, NN, h, vi, hF), st)
      Equal.trans(U32, Arr.AR.A.at(Rt(kd), flF(kd, p, 1n+i, l, dl, Lt, stN9(kd, NN, h), stF(kd, F, NN, h, vi), (iU + 1 : U32)), idx), tg(kd, s, K, 1n+Nat.add(i, p), fv(kd, Arr.AR.A.at(dl, Lt, s), sU)), tg(kd, s, K, Nat.add(i, 1n+p), fv(kd, Arr.AR.A.at(dl, Lt, s), sU)), ih,
        Equal.cong(Nat, U32, z => tg(kd, s, K, z, fv(kd, Arr.AR.A.at(dl, Lt, s), sU)), 1n+Nat.add(i, p), Nat.add(i, 1n+p), Equal.sym(Nat, Nat.add(i, 1n+p), 1n+Nat.add(i, p), Arr.C4.Nat.add_succ(i, p))))

# The fast table
# --------------

def FTt(+kd: D.Tk, +l: List<&2, Nat>, +dl: Nat, +Lt: Arr.D.BT) -> Arr.D.BT:
  flF(kd, S.lenl(l), 0n, l, dl, Lt, E.NXT(l), Ct(Rt(kd), D.tk_miss(kd)), 0)

# hfast_of builds FTt
def FT.eq(+kd: D.Tk, +dl: Nat, +hd: {Nat.is_lt(dl, 32n) == True{} : Bool}, +Lt: Arr.D.BT, +hp: {Arr.AR.perf(dl, Lt) == True{} : Bool}, +l: List<&2, Nat>, +hm: {K.mirr(dl, Lt, l, 0n) == True{} : Bool}, +hdl: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)) == True{} : Bool}, +nU: U32, +hn: {U32.to_nat(nU) == S.lenl(l) : Nat}) -> {D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, kd) == Arr.AR.toArr(FTt(kd, l, dl, Lt)) : Array<U32>}:
  +n = S.lenl(l)
  +NX = E.NXT(l)
  +hr = HFR(kd, dl, hd, Lt, hp, l, hm, hdl, n, 0n, 0, {==}, H.lt.self0(n), NX, E.nxg.perf(15n, 0n, 0, K.Cz(l), Pk.Zt(4n), Pk.Zt.perf(4n)), Ct(Rt(kd), D.tk_miss(kd)), Ct.perf(Rt(kd), D.tk_miss(kd)))
  Equal.trans(Array<U32>, D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, kd), D.hf_fast(D.hf_loop(U32.to_nat(nU), D.Hf{Arr.AR.toArr(Lt), Arr.AR.toArr(NX), Array.new(U32, Rt(kd), D.tk_miss(kd))}, 0, kd)), Arr.AR.toArr(FTt(kd, l, dl, Lt)),
    HF.HFO(Arr.AR.toArr(Lt), l, nU, kd),
    Equal.trans(Array<U32>, D.hf_fast(D.hf_loop(U32.to_nat(nU), D.Hf{Arr.AR.toArr(Lt), Arr.AR.toArr(NX), Array.new(U32, Rt(kd), D.tk_miss(kd))}, 0, kd)), D.hf_fast(D.hf_loop(n, D.Hf{Arr.AR.toArr(Lt), Arr.AR.toArr(NX), Arr.AR.toArr(Ct(Rt(kd), D.tk_miss(kd)))}, 0, kd)), Arr.AR.toArr(FTt(kd, l, dl, Lt)),
      Equal.trans(Array<U32>, D.hf_fast(D.hf_loop(U32.to_nat(nU), D.Hf{Arr.AR.toArr(Lt), Arr.AR.toArr(NX), Array.new(U32, Rt(kd), D.tk_miss(kd))}, 0, kd)), D.hf_fast(D.hf_loop(n, D.Hf{Arr.AR.toArr(Lt), Arr.AR.toArr(NX), Array.new(U32, Rt(kd), D.tk_miss(kd))}, 0, kd)), D.hf_fast(D.hf_loop(n, D.Hf{Arr.AR.toArr(Lt), Arr.AR.toArr(NX), Arr.AR.toArr(Ct(Rt(kd), D.tk_miss(kd)))}, 0, kd)),
        Equal.cong(Nat, Array<U32>, z => D.hf_fast(D.hf_loop(z, D.Hf{Arr.AR.toArr(Lt), Arr.AR.toArr(NX), Array.new(U32, Rt(kd), D.tk_miss(kd))}, 0, kd)), U32.to_nat(nU), n, hn),
        Equal.cong(Array<U32>, Array<U32>, x => D.hf_fast(D.hf_loop(n, D.Hf{Arr.AR.toArr(Lt), Arr.AR.toArr(NX), x}, 0, kd)), Array.new(U32, Rt(kd), D.tk_miss(kd)), Arr.AR.toArr(Ct(Rt(kd), D.tk_miss(kd))), Ct.new(Rt(kd), D.tk_miss(kd)))),
      Equal.cong(D.Hf, Array<U32>, x => D.hf_fast(x), D.hf_loop(n, D.Hf{Arr.AR.toArr(Lt), Arr.AR.toArr(NX), Arr.AR.toArr(Ct(Rt(kd), D.tk_miss(kd)))}, 0, kd), D.Hf{Arr.AR.toArr(Lt), Arr.AR.toArr(flN(kd, n, 0n, l, NX)), Arr.AR.toArr(FTt(kd, l, dl, Lt))}, hr)))

# the entry at idx for a buffer X whose first 1 + K bits are s's code, idx
# sharing X's low nine bits: (L << 16) | s if L = 1 + K <= 9, else 0
def FAST(+kd: D.Tk, +l: List<&2, Nat>, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +dl: Nat, +Lt: Arr.D.BT, +s: Nat, +hsl: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, +K: Nat, +hsK: {S.nth(l, s) == 1n+K : Nat}, +sU: U32, +hsU: {U32.to_nat(sU) == s : Nat}, +X: Nat, +hX9: {W.rv(1n+K, X) == S.hcode(l, s) : Nat}, +idx: Nat, +hidx: {Nat.is_lt(idx, Arr.AR.P2(Rt(kd))) == True{} : Bool}, +hXi: {B.lsb(Rt(kd), idx) == B.lsb(Rt(kd), X) : List<&2, Bool>}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}) -> {Arr.AR.A.at(Rt(kd), FTt(kd, l, dl, Lt), idx) == Bool.pick(U32, lv9(kd, 1n+K), fv(kd, Arr.AR.A.at(dl, Lt, s), sU), D.tk_miss(kd)) : U32}:
  +n = S.lenl(l)
  +NX = E.NXT(l)
  +z0 = Equal.trans(U32, Arr.AR.A.at(Rt(kd), Ct(Rt(kd), D.tk_miss(kd)), idx), D.tk_miss(kd), tg(kd, s, K, 0n, fv(kd, Arr.AR.A.at(dl, Lt, s), sU)), Ct.at(Rt(kd), D.tk_miss(kd), idx),
    Equal.cong(Bool, U32, c => Bool.pick(U32, Bool.and(c, lv9(kd, 1n+K)), fv(kd, Arr.AR.A.at(dl, Lt, s), sU), D.tk_miss(kd)), False{}, Nat.is_lt(s, 0n), Equal.sym(Bool, Nat.is_lt(s, 0n), False{}, Arr.V.Lt.no0(s))))
  +e = ENT(kd, l, P, hP, hv, dl, Lt, s, hsl, K, hsK, sU, hsU, X, hX9, idx, hidx, hXi, h9, n, 0n, 0, {==}, H.lt.self0(n), NX, E.nxg.perf(15n, 0n, 0, K.Cz(l), Pk.Zt(4n), Pk.Zt.perf(4n)), nx9.init(l, P, hP, hv, h9, Rt(kd), rt16w(kd)), Ct(Rt(kd), D.tk_miss(kd)), Ct.perf(Rt(kd), D.tk_miss(kd)), z0)
  Equal.trans(U32, Arr.AR.A.at(Rt(kd), FTt(kd, l, dl, Lt), idx), tg(kd, s, K, n, fv(kd, Arr.AR.A.at(dl, Lt, s), sU)), Bool.pick(U32, lv9(kd, 1n+K), fv(kd, Arr.AR.A.at(dl, Lt, s), sU), D.tk_miss(kd)), e,
    Equal.cong(Bool, U32, c => Bool.pick(U32, Bool.and(c, lv9(kd, 1n+K)), fv(kd, Arr.AR.A.at(dl, Lt, s), sU), D.tk_miss(kd)), Nat.is_lt(s, n), True{}, hsl))
