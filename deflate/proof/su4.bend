# SPEC.bend's parses are unique (soundness plan S0, xsd 3), continued: a
# block (Block) and a run of blocks (Blocks), read from bits that agree
# once extended by whole bytes (y1, y2: a stored block's padding is fixed
# by the byte boundary, so the bits that follow must be whole bytes) and
# after the same output, write the same output and leave the same rest.
import Base
import ../SPEC.bend as Sp
import ./spec.bend as S
import ./decoder.bend as Dc
import ./cs1.bend as C1
import ./cs6.bend as C6
import ./cs9.bend as C9
import ./cs10.bend as C10
import ./cr1.bend as R1
import ./su1.bend as U
import ./su2.bend as U2
import ./su3.bend as U3
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

# Bytes as bits
# -------------

def bblen(+k: Nat, +b: U32) -> {List.length(&2, Bool, Sp.byte_bits(k, b)) == k : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Bool, Sp.byte_bits(p, (b >> 1n : U32))), p, bblen(p, (b >> 1n : U32)))

def bo.cons(+a: U32, +t: List<&2, U32>) -> {List.length(&2, Bool, Sp.bits_of(Con{a, t})) == Nat.add(8n, List.length(&2, Bool, Sp.bits_of(t))) : Nat}:
  Equal.trans(Nat, List.length(&2, Bool, Sp.bits_of(Con{a, t})), Nat.add(List.length(&2, Bool, Sp.byte_bits(8n, a)), List.length(&2, Bool, Sp.bits_of(t))), Nat.add(8n, List.length(&2, Bool, Sp.bits_of(t))),
    U.len.app(Bool, Sp.byte_bits(8n, a), Sp.bits_of(t)),
    Equal.cong(Nat, Nat, z => Nat.add(z, List.length(&2, Bool, Sp.bits_of(t))), List.length(&2, Bool, Sp.byte_bits(8n, a)), 8n, bblen(8n, a)))

# byte strings of one length are bit strings of one length
def bo.len.eq(+ys1: List<&2, U32>, +ys2: List<&2, U32>, +el: {List.length(&2, U32, ys1) == List.length(&2, U32, ys2) : Nat}) -> {List.length(&2, Bool, Sp.bits_of(ys1)) == List.length(&2, Bool, Sp.bits_of(ys2)) : Nat}:
  match ys1 ys2:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+b, +t}:
      Nt.clash0({0n == List.length(&2, Bool, Sp.bits_of(Con{b, t})) : Nat}, List.length(&2, U32, t), el)
    case Con{+a, +t} Nil{}:
      Nt.clash0({List.length(&2, Bool, Sp.bits_of(Con{a, t})) == 0n : Nat}, List.length(&2, U32, t), Equal.sym(Nat, 1n+List.length(&2, U32, t), 0n, el))
    case Con{+a, +t} Con{+b, +u}:
      +ih = bo.len.eq(t, u, U.succ.inj(List.length(&2, U32, t), List.length(&2, U32, u), el))
      Equal.trans(Nat, List.length(&2, Bool, Sp.bits_of(Con{a, t})), Nat.add(8n, List.length(&2, Bool, Sp.bits_of(t))), List.length(&2, Bool, Sp.bits_of(Con{b, u})), bo.cons(a, t),
        Equal.trans(Nat, Nat.add(8n, List.length(&2, Bool, Sp.bits_of(t))), Nat.add(8n, List.length(&2, Bool, Sp.bits_of(u))), List.length(&2, Bool, Sp.bits_of(Con{b, u})),
          Equal.cong(Nat, Nat, z => Nat.add(8n, z), List.length(&2, Bool, Sp.bits_of(t)), List.length(&2, Bool, Sp.bits_of(u)), ih),
          Equal.sym(Nat, List.length(&2, Bool, Sp.bits_of(Con{b, u})), Nat.add(8n, List.length(&2, Bool, Sp.bits_of(u))), bo.cons(b, u))))

def byte.inj(+a: U32, +b: U32, +ha: {U32.is_lt(a, 256) == True{} : Bool}, +hb: {U32.is_lt(b, 256) == True{} : Bool}, +e: {Sp.byte_bits(8n, a) == Sp.byte_bits(8n, b) : List<&2, Bool>}) -> {a == b : U32}:
  +e2 = Equal.trans(List<&2, Bool>, S.bitsn(8n, a), Sp.byte_bits(8n, a), S.bitsn(8n, b), Equal.sym(List<&2, Bool>, Sp.byte_bits(8n, a), S.bitsn(8n, a), C1.bb.eq(8n, a)), Equal.trans(List<&2, Bool>, Sp.byte_bits(8n, a), Sp.byte_bits(8n, b), S.bitsn(8n, b), e, C1.bb.eq(8n, b)))
  +ev = Equal.trans(Nat, U32.to_nat(a), S.val(S.bitsn(8n, a)), U32.to_nat(b), Equal.sym(Nat, S.val(S.bitsn(8n, a)), U32.to_nat(a), R1.val.bitsn(8n, a, Nt.u.lt(a, 256, ha))),
    Equal.trans(Nat, S.val(S.bitsn(8n, a)), S.val(S.bitsn(8n, b)), U32.to_nat(b), Equal.cong(List<&2, Bool>, Nat, z => S.val(z), S.bitsn(8n, a), S.bitsn(8n, b), e2), R1.val.bitsn(8n, b, Nt.u.lt(b, 256, hb))))
  Nt.uinj(a, b, ev)

# byte strings with the same bits are one
def bytes.inj(+ys1: List<&2, U32>, +ys2: List<&2, U32>, +h1: {Sp.is_bytes(ys1) == True{} : Bool}, +h2: {Sp.is_bytes(ys2) == True{} : Bool}, +e: {Sp.bits_of(ys1) == Sp.bits_of(ys2) : List<&2, Bool>}) -> {ys1 == ys2 : List<&2, U32>}:
  match ys1 ys2:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+b, +t}:
      Nt.clash0({[] == Con{b, t} : List<&2, U32>}, Nat.add(7n, List.length(&2, Bool, Sp.bits_of(t))),
        Equal.trans(Nat, 0n, List.length(&2, Bool, Sp.bits_of(Con{b, t})), Nat.add(8n, List.length(&2, Bool, Sp.bits_of(t))), Equal.cong(List<&2, Bool>, Nat, z => List.length(&2, Bool, z), [], Sp.bits_of(Con{b, t}), e), bo.cons(b, t)))
    case Con{+a, +t} Nil{}:
      Nt.clash0({Con{a, t} == [] : List<&2, U32>}, Nat.add(7n, List.length(&2, Bool, Sp.bits_of(t))),
        Equal.trans(Nat, 0n, List.length(&2, Bool, Sp.bits_of(Con{a, t})), Nat.add(8n, List.length(&2, Bool, Sp.bits_of(t))), Equal.cong(List<&2, Bool>, Nat, z => List.length(&2, Bool, z), [], Sp.bits_of(Con{a, t}), Equal.sym(List<&2, Bool>, Sp.bits_of(Con{a, t}), [], e)), bo.cons(a, t)))
    case Con{+a, +t} Con{+b, +u}:
      +c = U.cancel(Bool, Sp.byte_bits(8n, a), Sp.bits_of(t), Sp.byte_bits(8n, b), Sp.bits_of(u), Equal.trans(Nat, List.length(&2, Bool, Sp.byte_bits(8n, a)), 8n, List.length(&2, Bool, Sp.byte_bits(8n, b)), bblen(8n, a), Equal.sym(Nat, List.length(&2, Bool, Sp.byte_bits(8n, b)), 8n, bblen(8n, b))), e)
      +ea = byte.inj(a, b, Arr.BP.and.l(U32.is_lt(a, 256), Sp.is_bytes(t), h1), Arr.BP.and.l(U32.is_lt(b, 256), Sp.is_bytes(u), h2), U.fst({Sp.byte_bits(8n, a) == Sp.byte_bits(8n, b) : List<&2, Bool>}, {Sp.bits_of(t) == Sp.bits_of(u) : List<&2, Bool>}, c))
      +et = bytes.inj(t, u, Arr.BP.and.r(U32.is_lt(a, 256), Sp.is_bytes(t), h1), Arr.BP.and.r(U32.is_lt(b, 256), Sp.is_bytes(u), h2), U.snd({Sp.byte_bits(8n, a) == Sp.byte_bits(8n, b) : List<&2, Bool>}, {Sp.bits_of(t) == Sp.bits_of(u) : List<&2, Bool>}, c))
      U.con.eq(U32, a, b, t, u, ea, et)

# Padding
# -------

def r8.small(+a: Nat, +h: {Nat.is_lt(a, 8n) == True{} : Bool}) -> {Dc.r8(a) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n+(+y):
      Arr.C1.Bool.clash.ft({Dc.r8(8n+y) == 8n+y : Nat}, Equal.trans(Bool, False{}, Nat.is_lt(8n+y, 8n), True{}, Equal.sym(Bool, Nat.is_lt(8n+y, 8n), False{}, Nt.le.flip(8n, 8n+y, Nt.le.addr(8n, y))), h))

# whole bytes, then whole bytes
def al(+b: List<&2, Bool>, +y: List<&2, Bool>, +ha: {Nat.mod(List.length(&2, Bool, b), 8n) == 0n : Nat}, +hy: {Dc.r8(List.length(&2, Bool, y)) == 0n : Nat}) -> {Dc.r8(List.length(&2, Bool, List.append(&2, Bool, b, y))) == 0n : Nat}:
  +B = List.length(&2, Bool, b)
  +Y = List.length(&2, Bool, y)
  +rb = Equal.trans(Nat, Dc.r8(B), Nat.mod(B, 8n), 0n, Equal.sym(Nat, Nat.mod(B, 8n), Dc.r8(B), C9.r8.mod(B)), ha)
  Equal.trans(Nat, Dc.r8(List.length(&2, Bool, List.append(&2, Bool, b, y))), Dc.r8(Nat.add(B, Y)), 0n, Equal.cong(Nat, Nat, z => Dc.r8(z), List.length(&2, Bool, List.append(&2, Bool, b, y)), Nat.add(B, Y), U.len.app(Bool, b, y)),
    Equal.trans(Nat, Dc.r8(Nat.add(B, Y)), Dc.r8(Nat.add(Dc.r8(B), Y)), 0n, Dc.r8.add(B, Y),
      Equal.trans(Nat, Dc.r8(Nat.add(Dc.r8(B), Y)), Dc.r8(Y), 0n, Equal.cong(Nat, Nat, z => Dc.r8(Nat.add(z, Y)), Dc.r8(B), 0n, rb), hy)))

# a padding (under 8 bits) before whole bytes is the bit count mod 8
def pad.r8(+p: List<&2, Bool>, +W: List<&2, Bool>, +h: {Nat.is_lt(List.length(&2, Bool, p), 8n) == True{} : Bool}, +a: {Dc.r8(List.length(&2, Bool, W)) == 0n : Nat}) -> {Dc.r8(List.length(&2, Bool, List.append(&2, Bool, p, W))) == List.length(&2, Bool, p) : Nat}:
  +L = List.length(&2, Bool, p)
  +M = List.length(&2, Bool, W)
  Equal.trans(Nat, Dc.r8(List.length(&2, Bool, List.append(&2, Bool, p, W))), Dc.r8(Nat.add(M, L)), L,
    Equal.cong(Nat, Nat, z => Dc.r8(z), List.length(&2, Bool, List.append(&2, Bool, p, W)), Nat.add(M, L), Equal.trans(Nat, List.length(&2, Bool, List.append(&2, Bool, p, W)), Nat.add(L, M), Nat.add(M, L), U.len.app(Bool, p, W), Nt.add.comm(L, M))),
    Equal.trans(Nat, Dc.r8(Nat.add(M, L)), Dc.r8(Nat.add(Dc.r8(M), L)), L, Dc.r8.add(M, L),
      Equal.trans(Nat, Dc.r8(Nat.add(Dc.r8(M), L)), Dc.r8(L), L, Equal.cong(Nat, Nat, z => Dc.r8(Nat.add(z, L)), Dc.r8(M), 0n, a), r8.small(L, h))))

def pad.eq(+p1: List<&2, Bool>, +W1: List<&2, Bool>, +p2: List<&2, Bool>, +W2: List<&2, Bool>, +h1: {Nat.is_lt(List.length(&2, Bool, p1), 8n) == True{} : Bool}, +h2: {Nat.is_lt(List.length(&2, Bool, p2), 8n) == True{} : Bool},
    +a1: {Dc.r8(List.length(&2, Bool, W1)) == 0n : Nat}, +a2: {Dc.r8(List.length(&2, Bool, W2)) == 0n : Nat}, +e: {List.append(&2, Bool, p1, W1) == List.append(&2, Bool, p2, W2) : List<&2, Bool>}) -> {List.length(&2, Bool, p1) == List.length(&2, Bool, p2) : Nat}:
  Equal.trans(Nat, List.length(&2, Bool, p1), Dc.r8(List.length(&2, Bool, List.append(&2, Bool, p1, W1))), List.length(&2, Bool, p2), Equal.sym(Nat, Dc.r8(List.length(&2, Bool, List.append(&2, Bool, p1, W1))), List.length(&2, Bool, p1), pad.r8(p1, W1, h1, a1)),
    Equal.trans(Nat, Dc.r8(List.length(&2, Bool, List.append(&2, Bool, p1, W1))), Dc.r8(List.length(&2, Bool, List.append(&2, Bool, p2, W2))), List.length(&2, Bool, p2),
      Equal.cong(List<&2, Bool>, Nat, z => Dc.r8(List.length(&2, Bool, z)), List.append(&2, Bool, p1, W1), List.append(&2, Bool, p2, W2), e), pad.r8(p2, W2, h2, a2)))

# Code length bounds
# ------------------

def len.set(+xs: List<&2, U32>, +n: Nat, +x: U32) -> {List.length(&2, U32, List.set(&2, U32, xs, n, x)) == List.length(&2, U32, xs) : Nat}:
  match xs n:
    case Nil{} n:
      {==}
    case Con{+h, +t} 0n:
      {==}
    case Con{+h, +t} 1n+(+p):
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, List.set(&2, U32, t, p, x)), List.length(&2, U32, t), len.set(t, p, x))

def len.place(+order: List<&2, U32>, +cs: List<&2, U32>, +acc: List<&2, U32>) -> {List.length(&2, U32, Sp.cl_place(order, cs, acc)) == List.length(&2, U32, acc) : Nat}:
  match order cs:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+c, +ct}:
      {==}
    case Con{+o, +os} Nil{}:
      {==}
    case Con{+o, +os} Con{+c, +ct}:
      Equal.trans(Nat, List.length(&2, U32, Sp.cl_place(os, ct, List.set(&2, U32, acc, U32.to_nat(o), c))), List.length(&2, U32, List.set(&2, U32, acc, U32.to_nat(o), c)), List.length(&2, U32, acc),
        len.place(os, ct, List.set(&2, U32, acc, U32.to_nat(o), c)), len.set(acc, U32.to_nat(o), c))

def cl.n(+cs: List<&2, U32>) -> {Nat.is_lt(512n, List.length(&2, U32, Sp.cl_lengths(cs))) == False{} : Bool}:
  %Equal.sym(Nat, List.length(&2, U32, Sp.cl_lengths(cs)), 19n, len.place(Sp.CL_ORDER(), cs, List.replicate(U32, 19n, 0))) : {Nat.is_lt(512n, _) == False{} : Bool}
  {==}

def tk.le(+xs: List<&2, U32>, +n: Nat) -> {Nat.is_lt(List.length(&2, U32, List.take(&2, U32, xs, n)), 1n+List.length(&2, U32, xs)) == True{} : Bool}:
  match xs n:
    case Nil{} n:
      {==}
    case Con{+h, +t} 0n:
      {==}
    case Con{+h, +t} 1n+(+p):
      tk.le(t, p)

def dp.le(+xs: List<&2, U32>, +n: Nat) -> {Nat.is_lt(List.length(&2, U32, List.drop(&2, U32, xs, n)), 1n+List.length(&2, U32, xs)) == True{} : Bool}:
  match xs n:
    case Nil{} n:
      {==}
    case Con{+h, +t} 0n:
      Nt.le.refl(1n+List.length(&2, U32, t))
    case Con{+h, +t} 1n+(+p):
      Nt.lt.succ(List.length(&2, U32, List.drop(&2, U32, t, p)), 1n+List.length(&2, U32, t), dp.le(t, p))

def nlt.of(+a: Nat, +b: Nat, +h: {Nat.is_lt(a, 1n+b) == True{} : Bool}, +hb: {Nat.is_lt(512n, b) == False{} : Bool}) -> {Nat.is_lt(512n, a) == False{} : Bool}:
  Nt.le.flip(a, 512n, Nt.le.trans(a, b, 512n, h, Nt.nlt.le(b, 512n, hb)))

# HLIT + 258 + HDIST lengths, each field 5 bits: at most 512
def dyn.n(+ls: List<&2, U32>, +L: U32, +D: U32, +hn: {List.length(&2, U32, ls) == U32.to_nat((L + 258 + D : U32)) : Nat}, +hL: {Nat.is_lt(U32.to_nat(L), S.p2(5n)) == True{} : Bool}, +hD: {Nat.is_lt(U32.to_nat(D), S.p2(5n)) == True{} : Bool}) -> {Nat.is_lt(512n, List.length(&2, U32, ls)) == False{} : Bool}:
  +X = Nat.add(U32.to_nat(L), 258n)
  +hX = Nt.lt.add2(U32.to_nat(L), 32n, 258n, 258n, hL, {==})
  +eX = C10.uadd(L, 258, Arr.BP.lt.trans(U32.to_nat(L), 32n, 512n, hL, {==}), {==})
  +hX5 = Nt.lt.rw(U32.to_nat((L + 258 : U32)), X, 512n, eX, Arr.BP.lt.trans(X, 290n, 512n, hX, {==}))
  +eS = C10.uadd((L + 258 : U32), D, hX5, Arr.BP.lt.trans(U32.to_nat(D), 32n, 512n, hD, {==}))
  +hS = Nt.lt.add2(X, 290n, U32.to_nat(D), 31n, hX, hD)
  +eT = Equal.trans(Nat, List.length(&2, U32, ls), U32.to_nat((L + 258 + D : U32)), Nat.add(X, U32.to_nat(D)), hn,
    Equal.trans(Nat, U32.to_nat((L + 258 + D : U32)), Nat.add(U32.to_nat((L + 258 : U32)), U32.to_nat(D)), Nat.add(X, U32.to_nat(D)), eS, Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(D)), U32.to_nat((L + 258 : U32)), X, eX)))
  +h = Nt.lt.rw(List.length(&2, U32, ls), Nat.add(X, U32.to_nat(D)), 513n, eT, Arr.BP.lt.trans(Nat.add(X, U32.to_nat(D)), 321n, 513n, hS, {==}))
  Nt.le.flip(List.length(&2, U32, ls), 512n, h)

# Moving derivations along equal codes
# ------------------------------------

def tr.lens(+cl1: List<&2, U32>, +cl2: List<&2, U32>, +e: {cl2 == cl1 : List<&2, U32>}, +p: Maybe<&2, U32>, +b: List<&2, Bool>, +ls: List<&2, U32>, +r: List<&2, Bool>, +kd: Sp.Lens<cl2, p, b, ls, r>) -> Sp.Lens<cl1, p, b, ls, r>:
  %e : Sp.Lens<_, p, b, ls, r>
  kd

def tr.codes(+ll1: List<&2, U32>, +ll2: List<&2, U32>, +dl1: List<&2, U32>, +dl2: List<&2, U32>, +el: {ll2 == ll1 : List<&2, U32>}, +ed: {dl2 == dl1 : List<&2, U32>}, +o: List<&2, U32>, +b: List<&2, Bool>, +p: List<&2, U32>, +r: List<&2, Bool>, +kd: Sp.Codes<ll2, dl2, o, b, p, r>) -> Sp.Codes<ll1, dl1, o, b, p, r>:
  %el : Sp.Codes<_, dl1, o, b, p, r>
  %ed : Sp.Codes<ll2, _, o, b, p, r>
  kd

# Blocks
# ------

def app2(+a: List<&2, U32>, +b: List<&2, U32>, +c: List<&2, U32>, +d: List<&2, U32>, +e1: {a == b : List<&2, U32>}, +e2: {c == d : List<&2, U32>}) -> {List.append(&2, U32, a, c) == List.append(&2, U32, b, d) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, List.append(&2, U32, a, c), List.append(&2, U32, b, c), List.append(&2, U32, b, d), Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, c), a, b, e1), Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, b, z), c, d, e2))

def clash.bt(-T: Type, +v1: U32, +v2: U32, +ev: {v1 == v2 : U32}, +ha: {U32.is_eq(v1, v2) == False{} : Bool}) -> T:
  U2.clash.u(T, z => U32.is_eq(z, v2), v1, v2, ev, ha, Nt.ueqr(v2))

def stored.u(+o1: List<&2, U32>, +p1: List<&2, U32>, +r1: List<&2, Bool>, +o2: List<&2, U32>, +p2: List<&2, U32>, +r2: List<&2, Bool>, +eo: {o1 == o2 : List<&2, U32>}, +y1: List<&2, Bool>, +y2: List<&2, Bool>,
    +hy1: {Dc.r8(List.length(&2, Bool, y1)) == 0n : Nat}, +hy2: {Dc.r8(List.length(&2, Bool, y2)) == 0n : Nat},
    +c1: List<&2, Bool>, +pad1: List<&2, Bool>, +d1: List<&2, Bool>, +hp1: {c1 == List.append(&2, Bool, pad1, d1) : List<&2, Bool>}, +hpl1: {Nat.is_lt(List.length(&2, Bool, pad1), 8n) == True{} : Bool}, +ha1: {Nat.mod(List.length(&2, Bool, d1), 8n) == 0n : Nat},
    +len1: U32, +f1: List<&2, Bool>, +l1: Sp.Bits<16n, d1, len1, f1>, +nlen1: U32, +g1: List<&2, Bool>, +nl1: Sp.Bits<16n, f1, nlen1, g1>, +ys1: List<&2, U32>, +hyb1: {Sp.is_bytes(ys1) == True{} : Bool}, +hyl1: {List.length(&2, U32, ys1) == U32.to_nat(len1) : Nat}, +hyr1: {g1 == List.append(&2, Bool, Sp.bits_of(ys1), r1) : List<&2, Bool>}, +ho1: {p1 == List.append(&2, U32, o1, ys1) : List<&2, U32>},
    +c2: List<&2, Bool>, +pad2: List<&2, Bool>, +d2: List<&2, Bool>, +hp2: {c2 == List.append(&2, Bool, pad2, d2) : List<&2, Bool>}, +hpl2: {Nat.is_lt(List.length(&2, Bool, pad2), 8n) == True{} : Bool}, +ha2: {Nat.mod(List.length(&2, Bool, d2), 8n) == 0n : Nat},
    +len2: U32, +f2: List<&2, Bool>, +l2: Sp.Bits<16n, d2, len2, f2>, +nlen2: U32, +g2: List<&2, Bool>, +nl2: Sp.Bits<16n, f2, nlen2, g2>, +ys2: List<&2, U32>, +hyb2: {Sp.is_bytes(ys2) == True{} : Bool}, +hyl2: {List.length(&2, U32, ys2) == U32.to_nat(len2) : Nat}, +hyr2: {g2 == List.append(&2, Bool, Sp.bits_of(ys2), r2) : List<&2, Bool>}, +ho2: {p2 == List.append(&2, U32, o2, ys2) : List<&2, U32>},
    +e: {List.append(&2, Bool, c1, y1) == List.append(&2, Bool, c2, y2) : List<&2, Bool>}) -> U3.codes.T(p1, p2, r1, y1, r2, y2):
  +E1 = U.ext2(Bool, c1, pad1, d1, y1, hp1, c2, pad2, d2, y2, hp2, e)
  +epl = pad.eq(pad1, List.append(&2, Bool, d1, y1), pad2, List.append(&2, Bool, d2, y2), hpl1, hpl2, al(d1, y1, ha1, hy1), al(d2, y2, ha2, hy2), E1)
  +E2 = U.snd({pad1 == pad2 : List<&2, Bool>}, {List.append(&2, Bool, d1, y1) == List.append(&2, Bool, d2, y2) : List<&2, Bool>}, U.cancel(Bool, pad1, List.append(&2, Bool, d1, y1), pad2, List.append(&2, Bool, d2, y2), epl, E1))
  +u1 = U.bits.u(16n, 16n, {==}, d1, len1, f1, l1, d2, len2, f2, l2, y1, y2, E2)
  +elen = U.fst({len1 == len2 : U32}, {List.append(&2, Bool, f1, y1) == List.append(&2, Bool, f2, y2) : List<&2, Bool>}, u1)
  +u2 = U.bits.u(16n, 16n, {==}, f1, nlen1, g1, nl1, f2, nlen2, g2, nl2, y1, y2, U.snd({len1 == len2 : U32}, {List.append(&2, Bool, f1, y1) == List.append(&2, Bool, f2, y2) : List<&2, Bool>}, u1))
  +E3 = U.snd({nlen1 == nlen2 : U32}, {List.append(&2, Bool, g1, y1) == List.append(&2, Bool, g2, y2) : List<&2, Bool>}, u2)
  +E4 = U.ext2(Bool, g1, Sp.bits_of(ys1), r1, y1, hyr1, g2, Sp.bits_of(ys2), r2, y2, hyr2, E3)
  +eyl = Equal.trans(Nat, List.length(&2, U32, ys1), U32.to_nat(len1), List.length(&2, U32, ys2), hyl1, Equal.trans(Nat, U32.to_nat(len1), U32.to_nat(len2), List.length(&2, U32, ys2), Equal.cong(U32, Nat, z => U32.to_nat(z), len1, len2, elen), Equal.sym(Nat, List.length(&2, U32, ys2), U32.to_nat(len2), hyl2)))
  +c = U.cancel(Bool, Sp.bits_of(ys1), List.append(&2, Bool, r1, y1), Sp.bits_of(ys2), List.append(&2, Bool, r2, y2), bo.len.eq(ys1, ys2, eyl), E4)
  +eys = bytes.inj(ys1, ys2, hyb1, hyb2, U.fst({Sp.bits_of(ys1) == Sp.bits_of(ys2) : List<&2, Bool>}, {List.append(&2, Bool, r1, y1) == List.append(&2, Bool, r2, y2) : List<&2, Bool>}, c))
  +ep = Equal.trans(List<&2, U32>, p1, List.append(&2, U32, o1, ys1), p2, ho1,
    Equal.trans(List<&2, U32>, List.append(&2, U32, o1, ys1), List.append(&2, U32, o2, ys2), p2, app2(o1, o2, ys1, ys2, eo, eys), Equal.sym(List<&2, U32>, p2, List.append(&2, U32, o2, ys2), ho2)))
  (ep, U.snd({Sp.bits_of(ys1) == Sp.bits_of(ys2) : List<&2, Bool>}, {List.append(&2, Bool, r1, y1) == List.append(&2, Bool, r2, y2) : List<&2, Bool>}, c))

def fixed.u(+P: Nat, +eP: {S.p2(15n) == P : Nat}, +o1: List<&2, U32>, +c1: List<&2, Bool>, +p1: List<&2, U32>, +r1: List<&2, Bool>, +k1: Sp.Codes<Sp.FIXED_LL(), Sp.FIXED_DL(), o1, c1, p1, r1>,
    +o2: List<&2, U32>, +c2: List<&2, Bool>, +p2: List<&2, U32>, +r2: List<&2, Bool>, +k2: Sp.Codes<Sp.FIXED_LL(), Sp.FIXED_DL(), o2, c2, p2, r2>,
    +eo: {o1 == o2 : List<&2, U32>}, +y1: List<&2, Bool>, +y2: List<&2, Bool>, +e: {List.append(&2, Bool, c1, y1) == List.append(&2, Bool, c2, y2) : List<&2, Bool>}) -> U3.codes.T(p1, p2, r1, y1, r2, y2):
  U3.codes.u(1n+C6.csz(Sp.FIXED_LL(), Sp.FIXED_DL(), o1, c1, p1, r1, k1), Sp.FIXED_LL(), Sp.FIXED_DL(), P, eP, {==}, {==}, {==}, {==}, o1, c1, p1, r1, k1, o2, c2, p2, r2, k2, eo, y1, y2, e, Nt.lt.self2(C6.csz(Sp.FIXED_LL(), Sp.FIXED_DL(), o1, c1, p1, r1, k1)))

def dyn.u(+P: Nat, +eP: {S.p2(15n) == P : Nat}, +o1: List<&2, U32>, +p1: List<&2, U32>, +r1: List<&2, Bool>, +o2: List<&2, U32>, +p2: List<&2, U32>, +r2: List<&2, Bool>, +eo: {o1 == o2 : List<&2, U32>}, +y1: List<&2, Bool>, +y2: List<&2, Bool>,
    +c1: List<&2, Bool>, +L1: U32, +c2: List<&2, Bool>, +f1: Sp.Bits<5n, c1, L1, c2>, +D1: U32, +c3: List<&2, Bool>, +f2: Sp.Bits<5n, c2, D1, c3>, +H1: U32, +c4: List<&2, Bool>, +f3: Sp.Bits<4n, c3, H1, c4>,
    +cs1: List<&2, U32>, +c5: List<&2, Bool>, +f4: Sp.Fields<3n, U32.to_nat((H1 + 4 : U32)), c4, cs1, c5>, +hk1: {Sp.code_ok(Sp.cl_lengths(cs1)) == True{} : Bool},
    +ls1: List<&2, U32>, +c6: List<&2, Bool>, +f5: Sp.Lens<Sp.cl_lengths(cs1), None{}, c5, ls1, c6>, +hn1: {List.length(&2, U32, ls1) == U32.to_nat((L1 + 258 + D1 : U32)) : Nat},
    +hl1: {Sp.code_ok(List.take(&2, U32, ls1, U32.to_nat((L1 + 257 : U32)))) == True{} : Bool}, +hd1: {Sp.code_ok(List.drop(&2, U32, ls1, U32.to_nat((L1 + 257 : U32)))) == True{} : Bool},
    +k1: Sp.Codes<List.take(&2, U32, ls1, U32.to_nat((L1 + 257 : U32))), List.drop(&2, U32, ls1, U32.to_nat((L1 + 257 : U32))), o1, c6, p1, r1>,
    +e1: List<&2, Bool>, +L2: U32, +e2: List<&2, Bool>, +g1: Sp.Bits<5n, e1, L2, e2>, +D2: U32, +e3: List<&2, Bool>, +g2: Sp.Bits<5n, e2, D2, e3>, +H2: U32, +e4: List<&2, Bool>, +g3: Sp.Bits<4n, e3, H2, e4>,
    +cs2: List<&2, U32>, +e5: List<&2, Bool>, +g4: Sp.Fields<3n, U32.to_nat((H2 + 4 : U32)), e4, cs2, e5>,
    +ls2: List<&2, U32>, +e6: List<&2, Bool>, +g5: Sp.Lens<Sp.cl_lengths(cs2), None{}, e5, ls2, e6>, +hn2: {List.length(&2, U32, ls2) == U32.to_nat((L2 + 258 + D2 : U32)) : Nat},
    +k2: Sp.Codes<List.take(&2, U32, ls2, U32.to_nat((L2 + 257 : U32))), List.drop(&2, U32, ls2, U32.to_nat((L2 + 257 : U32))), o2, e6, p2, r2>,
    +E0: {List.append(&2, Bool, c1, y1) == List.append(&2, Bool, e1, y2) : List<&2, Bool>}) -> U3.codes.T(p1, p2, r1, y1, r2, y2):
  +u1 = U.bits.u(5n, 5n, {==}, c1, L1, c2, f1, e1, L2, e2, g1, y1, y2, E0)
  +eL = U.fst({L1 == L2 : U32}, {List.append(&2, Bool, c2, y1) == List.append(&2, Bool, e2, y2) : List<&2, Bool>}, u1)
  +u2 = U.bits.u(5n, 5n, {==}, c2, D1, c3, f2, e2, D2, e3, g2, y1, y2, U.snd({L1 == L2 : U32}, {List.append(&2, Bool, c2, y1) == List.append(&2, Bool, e2, y2) : List<&2, Bool>}, u1))
  +eD = U.fst({D1 == D2 : U32}, {List.append(&2, Bool, c3, y1) == List.append(&2, Bool, e3, y2) : List<&2, Bool>}, u2)
  +u3 = U.bits.u(4n, 4n, {==}, c3, H1, c4, f3, e3, H2, e4, g3, y1, y2, U.snd({D1 == D2 : U32}, {List.append(&2, Bool, c3, y1) == List.append(&2, Bool, e3, y2) : List<&2, Bool>}, u2))
  +eH = U.fst({H1 == H2 : U32}, {List.append(&2, Bool, c4, y1) == List.append(&2, Bool, e4, y2) : List<&2, Bool>}, u3)
  +K1 = U32.to_nat((H1 + 4 : U32))
  +u4 = U.fields.u(1n+U.fsz(3n, K1, c4, cs1, c5, f4), 3n, K1, c4, cs1, c5, f4, U32.to_nat((H2 + 4 : U32)), e4, cs2, e5, g4, Equal.cong(U32, Nat, z => U32.to_nat((z + 4 : U32)), H1, H2, eH), y1, y2,
    U.snd({H1 == H2 : U32}, {List.append(&2, Bool, c4, y1) == List.append(&2, Bool, e4, y2) : List<&2, Bool>}, u3), Nt.lt.self2(U.fsz(3n, K1, c4, cs1, c5, f4)))
  +ecs = U.fst({cs1 == cs2 : List<&2, U32>}, {List.append(&2, Bool, c5, y1) == List.append(&2, Bool, e5, y2) : List<&2, Bool>}, u4)
  +CL = Sp.cl_lengths(cs1)
  +g5t = tr.lens(CL, Sp.cl_lengths(cs2), Equal.cong(List<&2, U32>, List<&2, U32>, z => Sp.cl_lengths(z), cs2, cs1, Equal.sym(List<&2, U32>, cs1, cs2, ecs)), None{}, e5, ls2, e6, g5)
  +eS = Equal.trans(Nat, U32.to_nat((L1 + 258 + D1 : U32)), U32.to_nat((L2 + 258 + D1 : U32)), U32.to_nat((L2 + 258 + D2 : U32)), Equal.cong(U32, Nat, z => U32.to_nat((z + 258 + D1 : U32)), L1, L2, eL), Equal.cong(U32, Nat, z => U32.to_nat((L2 + 258 + z : U32)), D1, D2, eD))
  +el = Equal.trans(Nat, List.length(&2, U32, ls1), U32.to_nat((L1 + 258 + D1 : U32)), List.length(&2, U32, ls2), hn1, Equal.trans(Nat, U32.to_nat((L1 + 258 + D1 : U32)), U32.to_nat((L2 + 258 + D2 : U32)), List.length(&2, U32, ls2), eS, Equal.sym(Nat, List.length(&2, U32, ls2), U32.to_nat((L2 + 258 + D2 : U32)), hn2)))
  +u5 = U2.lens.u(1n+U2.lens.lsz(CL, None{}, c5, ls1, c6, f5), CL, P, eP, hk1, cl.n(cs1), None{}, c5, ls1, c6, f5, None{}, e5, ls2, e6, g5t, {==}, el, y1, y2,
    U.snd({cs1 == cs2 : List<&2, U32>}, {List.append(&2, Bool, c5, y1) == List.append(&2, Bool, e5, y2) : List<&2, Bool>}, u4), Nt.lt.self2(U2.lens.lsz(CL, None{}, c5, ls1, c6, f5)))
  +els = U.fst({ls1 == ls2 : List<&2, U32>}, {List.append(&2, Bool, c6, y1) == List.append(&2, Bool, e6, y2) : List<&2, Bool>}, u5)
  +N1 = U32.to_nat((L1 + 257 : U32))
  +N2 = U32.to_nat((L2 + 257 : U32))
  +eN = Equal.cong(U32, Nat, z => U32.to_nat((z + 257 : U32)), L2, L1, Equal.sym(U32, L1, L2, eL))
  +ell = Equal.trans(List<&2, U32>, List.take(&2, U32, ls2, N2), List.take(&2, U32, ls1, N2), List.take(&2, U32, ls1, N1), Equal.cong(List<&2, U32>, List<&2, U32>, z => List.take(&2, U32, z, N2), ls2, ls1, Equal.sym(List<&2, U32>, ls1, ls2, els)), Equal.cong(Nat, List<&2, U32>, z => List.take(&2, U32, ls1, z), N2, N1, eN))
  +edl = Equal.trans(List<&2, U32>, List.drop(&2, U32, ls2, N2), List.drop(&2, U32, ls1, N2), List.drop(&2, U32, ls1, N1), Equal.cong(List<&2, U32>, List<&2, U32>, z => List.drop(&2, U32, z, N2), ls2, ls1, Equal.sym(List<&2, U32>, ls1, ls2, els)), Equal.cong(Nat, List<&2, U32>, z => List.drop(&2, U32, ls1, z), N2, N1, eN))
  +k2t = tr.codes(List.take(&2, U32, ls1, N1), List.take(&2, U32, ls2, N2), List.drop(&2, U32, ls1, N1), List.drop(&2, U32, ls2, N2), ell, edl, o2, e6, p2, r2, k2)
  +hb = dyn.n(ls1, L1, D1, hn1, C1.B.lt(5n, c1, L1, c2, {==}, f1), C1.B.lt(5n, c2, D1, c3, {==}, f2))
  +LL = List.take(&2, U32, ls1, N1)
  +DL = List.drop(&2, U32, ls1, N1)
  U3.codes.u(1n+C6.csz(LL, DL, o1, c6, p1, r1, k1), LL, DL, P, eP, hl1, nlt.of(List.length(&2, U32, LL), List.length(&2, U32, ls1), tk.le(ls1, N1), hb), hd1, nlt.of(List.length(&2, U32, DL), List.length(&2, U32, ls1), dp.le(ls1, N1), hb),
    o1, c6, p1, r1, k1, o2, e6, p2, r2, k2t, eo, y1, y2, U.snd({ls1 == ls2 : List<&2, U32>}, {List.append(&2, Bool, c6, y1) == List.append(&2, Bool, e6, y2) : List<&2, Bool>}, u5), Nt.lt.self2(C6.csz(LL, DL, o1, c6, p1, r1, k1)))

def T2(+r1: List<&2, Bool>, +y1: List<&2, Bool>, +r2: List<&2, Bool>, +y2: List<&2, Bool>) -> Data:
  {List.append(&2, Bool, r1, y1) == List.append(&2, Bool, r2, y2) : List<&2, Bool>}

# a block, read from bits that agree once extended by whole bytes, after
# the same output
def block.u(+P: Nat, +eP: {S.p2(15n) == P : Nat}, +o1: List<&2, U32>, +b1: List<&2, Bool>, +p1: List<&2, U32>, +r1: List<&2, Bool>, +kd1: Sp.Block<o1, b1, p1, r1>,
    +o2: List<&2, U32>, +b2: List<&2, Bool>, +p2: List<&2, U32>, +r2: List<&2, Bool>, +kd2: Sp.Block<o2, b2, p2, r2>,
    +eo: {o1 == o2 : List<&2, U32>}, +y1: List<&2, Bool>, +y2: List<&2, Bool>, +hy1: {Dc.r8(List.length(&2, Bool, y1)) == 0n : Nat}, +hy2: {Dc.r8(List.length(&2, Bool, y2)) == 0n : Nat},
    +e: {List.append(&2, Bool, b1, y1) == List.append(&2, Bool, b2, y2) : List<&2, Bool>}) -> U3.codes.T(p1, p2, r1, y1, r2, y2):
  match kd1:
    case Sp.Stored{+c1, +t1, +pad1, +d1, +hp1, +hpl1, +ha1, +len1, +f1, +l1, +nlen1, +g1, +nl1, +hn1, +ys1, +hyb1, +hyl1, +hyr1, +ho1}:
      match kd2:
        case Sp.Stored{+c2, +t2, +pad2, +d2, +hp2, +hpl2, +ha2, +len2, +f2, +l2, +nlen2, +g2, +nl2, +hn2, +ys2, +hyb2, +hyl2, +hyr2, +ho2}:
          +u = U.bits.u(2n, 2n, {==}, b1, 0, c1, t1, b2, 0, c2, t2, y1, y2, e)
          stored.u(o1, p1, r1, o2, p2, r2, eo, y1, y2, hy1, hy2, c1, pad1, d1, hp1, hpl1, ha1, len1, f1, l1, nlen1, g1, nl1, ys1, hyb1, hyl1, hyr1, ho1, c2, pad2, d2, hp2, hpl2, ha2, len2, f2, l2, nlen2, g2, nl2, ys2, hyb2, hyl2, hyr2, ho2,
            U.snd({0 == 0 : U32}, T2(c1, y1, c2, y2), u))
        case Sp.Fixed{+c2, +t2, +k2}:
          +u = U.bits.u(2n, 2n, {==}, b1, 0, c1, t1, b2, 1, c2, t2, y1, y2, e)
          clash.bt(U3.codes.T(p1, p2, r1, y1, r2, y2), 0, 1, U.fst({0 == 1 : U32}, T2(c1, y1, c2, y2), u), {==})
        case Sp.Dynamic{+c2, +t2, +L2, +e2, +g1, +hr2, +D2, +e3, +g2, +H2, +e4, +g3, +cs2, +e5, +g4, +hk2, +ls2, +e6, +g5, +hn2, +hl2, +hd2, +k2}:
          +u = U.bits.u(2n, 2n, {==}, b1, 0, c1, t1, b2, 2, c2, t2, y1, y2, e)
          clash.bt(U3.codes.T(p1, p2, r1, y1, r2, y2), 0, 2, U.fst({0 == 2 : U32}, T2(c1, y1, c2, y2), u), {==})
    case Sp.Fixed{+c1, +t1, +k1}:
      match kd2:
        case Sp.Stored{+c2, +t2, +pad2, +d2, +hp2, +hpl2, +ha2, +len2, +f2, +l2, +nlen2, +g2, +nl2, +hn2, +ys2, +hyb2, +hyl2, +hyr2, +ho2}:
          +u = U.bits.u(2n, 2n, {==}, b1, 1, c1, t1, b2, 0, c2, t2, y1, y2, e)
          clash.bt(U3.codes.T(p1, p2, r1, y1, r2, y2), 1, 0, U.fst({1 == 0 : U32}, T2(c1, y1, c2, y2), u), {==})
        case Sp.Fixed{+c2, +t2, +k2}:
          +u = U.bits.u(2n, 2n, {==}, b1, 1, c1, t1, b2, 1, c2, t2, y1, y2, e)
          fixed.u(P, eP, o1, c1, p1, r1, k1, o2, c2, p2, r2, k2, eo, y1, y2, U.snd({1 == 1 : U32}, T2(c1, y1, c2, y2), u))
        case Sp.Dynamic{+c2, +t2, +L2, +e2, +g1, +hr2, +D2, +e3, +g2, +H2, +e4, +g3, +cs2, +e5, +g4, +hk2, +ls2, +e6, +g5, +hn2, +hl2, +hd2, +k2}:
          +u = U.bits.u(2n, 2n, {==}, b1, 1, c1, t1, b2, 2, c2, t2, y1, y2, e)
          clash.bt(U3.codes.T(p1, p2, r1, y1, r2, y2), 1, 2, U.fst({1 == 2 : U32}, T2(c1, y1, c2, y2), u), {==})
    case Sp.Dynamic{+c1, +t1, +L1, +d2, +f1, +hr1, +D1, +d3, +f2, +H1, +d4, +f3, +cs1, +d5, +f4, +hk1, +ls1, +d6, +f5, +hn1, +hl1, +hd1, +k1}:
      match kd2:
        case Sp.Stored{+c2, +t2, +pad2, +x2, +hp2, +hpl2, +ha2, +len2, +q2, +l2, +nlen2, +w2, +nl2, +hn2, +ys2, +hyb2, +hyl2, +hyr2, +ho2}:
          +u = U.bits.u(2n, 2n, {==}, b1, 2, c1, t1, b2, 0, c2, t2, y1, y2, e)
          clash.bt(U3.codes.T(p1, p2, r1, y1, r2, y2), 2, 0, U.fst({2 == 0 : U32}, T2(c1, y1, c2, y2), u), {==})
        case Sp.Fixed{+c2, +t2, +k2}:
          +u = U.bits.u(2n, 2n, {==}, b1, 2, c1, t1, b2, 1, c2, t2, y1, y2, e)
          clash.bt(U3.codes.T(p1, p2, r1, y1, r2, y2), 2, 1, U.fst({2 == 1 : U32}, T2(c1, y1, c2, y2), u), {==})
        case Sp.Dynamic{+c2, +t2, +L2, +e2, +g1, +hr2, +D2, +e3, +g2, +H2, +e4, +g3, +cs2, +e5, +g4, +hk2, +ls2, +e6, +g5, +hn2, +hl2, +hd2, +k2}:
          +u = U.bits.u(2n, 2n, {==}, b1, 2, c1, t1, b2, 2, c2, t2, y1, y2, e)
          dyn.u(P, eP, o1, p1, r1, o2, p2, r2, eo, y1, y2, c1, L1, d2, f1, D1, d3, f2, H1, d4, f3, cs1, d5, f4, hk1, ls1, d6, f5, hn1, hl1, hd1, k1,
            c2, L2, e2, g1, D2, e3, g2, H2, e4, g3, cs2, e5, g4, ls2, e6, g5, hn2, k2, U.snd({2 == 2 : U32}, T2(c1, y1, c2, y2), u))

def bsz(-o: List<&2, U32>, -b: List<&2, Bool>, -p: List<&2, U32>, -r: List<&2, Bool>, kd: Sp.Blocks<o, b, p, r>) -> Nat:
  match kd:
    case Sp.Last{b1, f, blk}:
      0n
    case Sp.More{b1, f, mid, b2, blk, k}:
      1n+bsz(mid, b2, p, r, k)

# a run of blocks, likewise
def blocks.u(fu: Nat, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +o1: List<&2, U32>, +b1: List<&2, Bool>, +p1: List<&2, U32>, +r1: List<&2, Bool>, +kd1: Sp.Blocks<o1, b1, p1, r1>,
    +o2: List<&2, U32>, +b2: List<&2, Bool>, +p2: List<&2, U32>, +r2: List<&2, Bool>, +kd2: Sp.Blocks<o2, b2, p2, r2>,
    +eo: {o1 == o2 : List<&2, U32>}, +y1: List<&2, Bool>, +y2: List<&2, Bool>, +hy1: {Dc.r8(List.length(&2, Bool, y1)) == 0n : Nat}, +hy2: {Dc.r8(List.length(&2, Bool, y2)) == 0n : Nat},
    +e: {List.append(&2, Bool, b1, y1) == List.append(&2, Bool, b2, y2) : List<&2, Bool>}, +hf: {Nat.is_lt(bsz(o1, b1, p1, r1, kd1), fu) == True{} : Bool}) -> U3.codes.T(p1, p2, r1, y1, r2, y2):
  match fu kd1:
    case 0n kd1:
      Nt.nolt0(U3.codes.T(p1, p2, r1, y1, r2, y2), bsz(o1, b1, p1, r1, kd1), hf)
    case 1n+(+fp) Sp.Last{+c1, +f1, +k1}:
      match kd2:
        case Sp.Last{+c2, +f2, +k2}:
          +u = U.bits.u(1n, 1n, {==}, b1, 1, c1, f1, b2, 1, c2, f2, y1, y2, e)
          block.u(P, eP, o1, c1, p1, r1, k1, o2, c2, p2, r2, k2, eo, y1, y2, hy1, hy2, U.snd({1 == 1 : U32}, T2(c1, y1, c2, y2), u))
        case Sp.More{+c2, +f2, +m2, +d2, +k2, +q2}:
          +u = U.bits.u(1n, 1n, {==}, b1, 1, c1, f1, b2, 0, c2, f2, y1, y2, e)
          clash.bt(U3.codes.T(p1, p2, r1, y1, r2, y2), 1, 0, U.fst({1 == 0 : U32}, T2(c1, y1, c2, y2), u), {==})
    case 1n+(+fp) Sp.More{+c1, +f1, +m1, +d1, +k1, +q1}:
      match kd2:
        case Sp.Last{+c2, +f2, +k2}:
          +u = U.bits.u(1n, 1n, {==}, b1, 0, c1, f1, b2, 1, c2, f2, y1, y2, e)
          clash.bt(U3.codes.T(p1, p2, r1, y1, r2, y2), 0, 1, U.fst({0 == 1 : U32}, T2(c1, y1, c2, y2), u), {==})
        case Sp.More{+c2, +f2, +m2, +d2, +k2, +q2}:
          +u = U.bits.u(1n, 1n, {==}, b1, 0, c1, f1, b2, 0, c2, f2, y1, y2, e)
          +v = block.u(P, eP, o1, c1, m1, d1, k1, o2, c2, m2, d2, k2, eo, y1, y2, hy1, hy2, U.snd({0 == 0 : U32}, T2(c1, y1, c2, y2), u))
          blocks.u(fp, P, eP, m1, d1, p1, r1, q1, m2, d2, p2, r2, q2, U.fst({m1 == m2 : List<&2, U32>}, T2(d1, y1, d2, y2), v), y1, y2, hy1, hy2, U.snd({m1 == m2 : List<&2, U32>}, T2(d1, y1, d2, y2), v), hf)
