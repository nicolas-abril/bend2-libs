# The accept step's resolve on arrays (acc.bend's rv_loop): two byte
# planes packed in arrays, read from the oldest, resolved through the true
# window W (32768 bytes, oldest first, packed) and put into a fresh array,
# pack rmap2(W, os1, os2) (specx.bend), what proof/sfx.bend's ACC3 says
# the true window is.
import Base
import ../../deflate/SPEC.bend as S
import ../specx.bend as X
import ../planes.bend as Pl
import ../acc.bend as Ac
import ../../byte-words/words.bend as Words
import ../../deflate/wdrive.bend as Wd
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../deflate/proof/wput.bend as Wu
import ./valid.bend as Va
import ../pair.bend as P2
import ../../deflate/deflate.bend as D
import ../../deflate/window.bend as Wn

def AR(+d: Nat, +l: List<&2, U32>) -> Array<U32>:
  Arr.AR.toArr(Pk.packr(d, l))

# Lists
# -----

def len.eq(xs: List<&2, U32>) -> {Pk.lenn(xs) == List.length(&2, U32, xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(t), List.length(&2, U32, t), len.eq(t))

def at.and(xs: List<&2, U32>, +i: Nat) -> {Lk.at(xs, i) == U32.and(S.at(xs, i), 255) : U32}:
  match xs i:
    case Nil{} _:
      {==}
    case Con{+x, +t} 0n:
      {==}
    case Con{+x, +t} 1n+(+p):
      at.and(t, p)

def at.S(+xs: List<&2, U32>, +i: Nat, +h: {S.is_bytes(xs) == True{} : Bool}) -> {Lk.at(xs, i) == S.at(xs, i) : U32}:
  Equal.trans(U32, Lk.at(xs, i), U32.and(S.at(xs, i), 255), S.at(xs, i), at.and(xs, i), Nt.M255(S.at(xs, i), Va.isb.at(xs, i, h)))

def at.high(xs: List<&2, U32>, +i: Nat, +h: {Nat.is_lt(i, List.length(&2, U32, xs)) == False{} : Bool}) -> {S.at(xs, i) == 0 : U32}:
  match xs i:
    case Nil{} _:
      {==}
    case Con{+x, +t} 0n:
      Arr.C1.Bool.clash.ft({S.at(Con{x, t}, 0n) == 0 : U32}, Equal.sym(Bool, True{}, False{}, h))
    case Con{+x, +t} 1n+(+p):
      at.high(t, p, h)

# what rv_loop puts: res2 of the planes' low bytes
def rvm(+w: List<&2, U32>, a: List<&2, U32>, b: List<&2, U32>) -> List<&2, U32>:
  match a:
    case Nil{}:
      Nil{}
    case Con{x, t}:
      match b:
        case Nil{}:
          Nil{}
        case Con{y, u}:
          Con{X.res2(w, U32.and(x, 255), U32.and(y, 255)), rvm(w, t, u)}

# One element
# -----------

def RVK(+W: List<&2, U32>, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +hWe: {Nat.is_lt(Pk.lenn(Lk.rev_onto(W, [])), Lk.Bd(e)) == True{} : Bool}, +hWb: {S.is_bytes(W) == True{} : Bool}, +N: Nat, +hN: {U32.to_nat(32768) == N : Nat}, +hWL: {List.length(&2, U32, W) == N : Nat},
    +k: U32, c: Bool, +ec: {U32.is_lt(k, 32768) == c : Bool}) -> {Ac.rv_k(AR(e, Lk.rev_onto(W, [])), k, c) == (AR(e, Lk.rev_onto(W, [])), S.at(W, U32.to_nat(k))) : Array<U32> & U32}:
  match c:
    case True{}:
      +K = U32.to_nat(k)
      +R = Lk.rev_onto(W, [])
      +hK = Equal.trans(Bool, Nat.is_lt(K, N), U32.is_lt(k, 32768), True{}, Equal.sym(Bool, U32.is_lt(k, 32768), Nat.is_lt(K, N), Equal.trans(Bool, U32.is_lt(k, 32768), Nat.is_lt(K, U32.to_nat(32768)), Nat.is_lt(K, N), Arr.AR.u32.lt(k, 32768), Equal.cong(Nat, Bool, z => Nat.is_lt(K, z), U32.to_nat(32768), N, hN))), ec)
      +eL = Equal.trans(Nat, N, List.length(&2, U32, W), Pk.lenn(R), Equal.sym(Nat, List.length(&2, U32, W), N, hWL), Equal.trans(Nat, List.length(&2, U32, W), Pk.lenn(W), Pk.lenn(R), Equal.sym(Nat, Pk.lenn(W), List.length(&2, U32, W), len.eq(W)), Equal.sym(Nat, Pk.lenn(R), Pk.lenn(W), Lk.ro.len0(W))))
      +hKR = Equal.trans(Bool, Nat.is_lt(K, Pk.lenn(R)), Nat.is_lt(K, N), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(K, z), Pk.lenn(R), N, Equal.sym(Nat, N, Pk.lenn(R), eL)), hK)
      +hp = Arr.BP.lt.trans(K, Pk.lenn(R), Lk.Bd(e), hKR, hWe)
      +e1 = Lk.RDB(e, he, R, hWe, k, K, {==}, hp)
      +e2 = Equal.trans(U32, Pk.Sp(R, K), Lk.at(W, K), S.at(W, K), Lk.at.ro(W, [], K), at.S(W, K, hWb))
      Equal.trans(Array<U32> & U32, Words.byte_at(AR(e, R), k), (AR(e, R), Pk.Sp(R, K)), (AR(e, R), S.at(W, K)), e1,
        Equal.cong(U32, Array<U32> & U32, v => (AR(e, R), v), Pk.Sp(R, K), S.at(W, K), e2))
    case False{}:
      +K = U32.to_nat(k)
      +hK = Equal.trans(Bool, Nat.is_lt(K, List.length(&2, U32, W)), Nat.is_lt(K, N), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(K, z), List.length(&2, U32, W), N, hWL),
        Equal.trans(Bool, Nat.is_lt(K, N), U32.is_lt(k, 32768), False{}, Equal.sym(Bool, U32.is_lt(k, 32768), Nat.is_lt(K, N), Equal.trans(Bool, U32.is_lt(k, 32768), Nat.is_lt(K, U32.to_nat(32768)), Nat.is_lt(K, N), Arr.AR.u32.lt(k, 32768), Equal.cong(Nat, Bool, z => Nat.is_lt(K, z), U32.to_nat(32768), N, hN))), ec))
      Equal.cong(U32, Array<U32> & U32, v => (AR(e, Lk.rev_onto(W, [])), v), 0, S.at(W, K), Equal.sym(U32, S.at(W, K), 0, at.high(W, K, hK)))

def RVV.c(+W: List<&2, U32>, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +hWe: {Nat.is_lt(Pk.lenn(Lk.rev_onto(W, [])), Lk.Bd(e)) == True{} : Bool}, +hWb: {S.is_bytes(W) == True{} : Bool}, +N: Nat, +hN: {U32.to_nat(32768) == N : Nat}, +hWL: {List.length(&2, U32, W) == N : Nat},
    +a: U32, +b: U32, c: Bool) -> {Ac.rv_val(AR(e, Lk.rev_onto(W, [])), a, b, c) == (AR(e, Lk.rev_onto(W, [])), X.res2.if(W, a, b, c)) : Array<U32> & U32}:
  match c:
    case True{}:
      {==}
    case False{}:
      RVK(W, e, he, hWe, hWb, N, hN, hWL, Pl.pidx(a, b), U32.is_lt(Pl.pidx(a, b), 32768), {==})

# Exported: one pair of plane bytes resolves to res2
def RVV(+W: List<&2, U32>, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +hWe: {Nat.is_lt(Pk.lenn(Lk.rev_onto(W, [])), Lk.Bd(e)) == True{} : Bool}, +hWb: {S.is_bytes(W) == True{} : Bool}, +N: Nat, +hN: {U32.to_nat(32768) == N : Nat}, +hWL: {List.length(&2, U32, W) == N : Nat},
    +a: U32, +b: U32) -> {Ac.rv_val(AR(e, Lk.rev_onto(W, [])), a, b, U32.is_eq(a, b)) == (AR(e, Lk.rev_onto(W, [])), X.res2(W, a, b)) : Array<U32> & U32}:
  RVV.c(W, e, he, hWe, hWb, N, hN, hWL, a, b, U32.is_eq(a, b))

# The loop
# --------

def pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

# the oldest plane byte left, at position |P| of the packed list
def HD(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +a: U32, +t: List<&2, U32>, +P: List<&2, U32>, +i: U32, +h: {U32.to_nat(i) == Pk.lenn(P) : Nat},
    +hb: {Nat.is_lt(Pk.lenn(Lk.rev_onto(t, Con{a, P})), Lk.Bd(d)) == True{} : Bool}, +hp: {Nat.is_lt(Pk.lenn(P), Lk.Bd(d)) == True{} : Bool})
    -> {Words.byte_at(AR(d, Lk.rev_onto(t, Con{a, P})), i) == (AR(d, Lk.rev_onto(t, Con{a, P})), U32.and(a, 255)) : Array<U32> & U32}:
  +R = Lk.rev_onto(t, Con{a, P})
  +L = Pk.lenn(P)
  +eS = Equal.trans(U32, Pk.Sp(R, L), Pk.Sp(R, Nat.add(L, 0n)), U32.and(a, 255), Equal.cong(Nat, U32, z => Pk.Sp(R, z), L, Nat.add(L, 0n), Equal.sym(Nat, Nat.add(L, 0n), L, Arr.C4.Nat.add_zero(L))), Lk.at.ro(Con{a, t}, P, 0n))
  Equal.trans(Array<U32> & U32, Words.byte_at(AR(d, R), i), (AR(d, R), Pk.Sp(R, L)), (AR(d, R), U32.and(a, 255)), Lk.RDB(d, hd, R, hb, i, L, h, hp),
    Equal.cong(U32, Array<U32> & U32, v => (AR(d, R), v), Pk.Sp(R, L), U32.and(a, 255), eS))

# one step: both planes' bytes at i, resolved, put at i
def STEP(+W: List<&2, U32>, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +hWe: {Nat.is_lt(Pk.lenn(Lk.rev_onto(W, [])), Lk.Bd(e)) == True{} : Bool}, +hWb: {S.is_bytes(W) == True{} : Bool}, +N: Nat, +hN: {U32.to_nat(32768) == N : Nat}, +hWL: {List.length(&2, U32, W) == N : Nat},
    +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +a: U32, +t: List<&2, U32>, +P1: List<&2, U32>, +b: U32, +u: List<&2, U32>, +P2: List<&2, U32>, +rs: List<&2, U32>, +i: U32,
    +h1: {U32.to_nat(i) == Pk.lenn(P1) : Nat}, +h2l: {U32.to_nat(i) == Pk.lenn(P2) : Nat}, +hr: {U32.to_nat(i) == Pk.lenn(rs) : Nat},
    +hb1: {Nat.is_lt(Pk.lenn(Lk.rev_onto(t, Con{a, P1})), Lk.Bd(d)) == True{} : Bool}, +hb2: {Nat.is_lt(Pk.lenn(Lk.rev_onto(u, Con{b, P2})), Lk.Bd(d)) == True{} : Bool}, +hbr: {Nat.is_lt(1n+Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool})
    -> {Ac.rv_step(Ac.Rv{AR(d, Lk.rev_onto(t, Con{a, P1})), AR(d, Lk.rev_onto(u, Con{b, P2})), AR(e, Lk.rev_onto(W, [])), AR(d, rs)}, i) == Ac.Rv{AR(d, Lk.rev_onto(t, Con{a, P1})), AR(d, Lk.rev_onto(u, Con{b, P2})), AR(e, Lk.rev_onto(W, [])), AR(d, Con{X.res2(W, U32.and(a, 255), U32.and(b, 255)), rs})} : Ac.Rv}:
  +va = U32.and(a, 255)
  +vb = U32.and(b, 255)
  +v = X.res2(W, va, vb)
  +hpr = Pk.lt.pred(Pk.lenn(rs), Lk.Bd(d), hbr)
  +eR1 = Equal.trans(Nat, Pk.lenn(P1), U32.to_nat(i), Pk.lenn(rs), Equal.sym(Nat, U32.to_nat(i), Pk.lenn(P1), h1), hr)
  +eR2 = Equal.trans(Nat, Pk.lenn(P2), U32.to_nat(i), Pk.lenn(rs), Equal.sym(Nat, U32.to_nat(i), Pk.lenn(P2), h2l), hr)
  +hp1 = Equal.trans(Bool, Nat.is_lt(Pk.lenn(P1), Lk.Bd(d)), Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(d)), Pk.lenn(P1), Pk.lenn(rs), eR1), hpr)
  +hp2 = Equal.trans(Bool, Nat.is_lt(Pk.lenn(P2), Lk.Bd(d)), Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(d)), Pk.lenn(P2), Pk.lenn(rs), eR2), hpr)
  +eA = HD(d, hd, a, t, P1, i, h1, hb1, hp1)
  +eB = HD(d, hd, b, u, P2, i, h2l, hb2, hp2)
  +eV = RVV(W, e, he, hWe, hWb, N, hN, hWL, va, vb)
  +eP = Wu.PB(d, hd, rs, v, i, hr, hbr)
  Equal.trans(Ac.Rv, Ac.rv_a(Words.byte_at(AR(d, Lk.rev_onto(t, Con{a, P1})), i), AR(d, Lk.rev_onto(u, Con{b, P2})), AR(e, Lk.rev_onto(W, [])), AR(d, rs), i), Ac.rv_a((AR(d, Lk.rev_onto(t, Con{a, P1})), va), AR(d, Lk.rev_onto(u, Con{b, P2})), AR(e, Lk.rev_onto(W, [])), AR(d, rs), i), Ac.Rv{AR(d, Lk.rev_onto(t, Con{a, P1})), AR(d, Lk.rev_onto(u, Con{b, P2})), AR(e, Lk.rev_onto(W, [])), AR(d, Con{v, rs})},
    Equal.cong(Array<U32> & U32, Ac.Rv, z => Ac.rv_a(z, AR(d, Lk.rev_onto(u, Con{b, P2})), AR(e, Lk.rev_onto(W, [])), AR(d, rs), i), Words.byte_at(AR(d, Lk.rev_onto(t, Con{a, P1})), i), (AR(d, Lk.rev_onto(t, Con{a, P1})), va), eA),
    Equal.trans(Ac.Rv, Ac.rv_b(Words.byte_at(AR(d, Lk.rev_onto(u, Con{b, P2})), i), AR(d, Lk.rev_onto(t, Con{a, P1})), va, AR(e, Lk.rev_onto(W, [])), AR(d, rs), i), Ac.rv_b((AR(d, Lk.rev_onto(u, Con{b, P2})), vb), AR(d, Lk.rev_onto(t, Con{a, P1})), va, AR(e, Lk.rev_onto(W, [])), AR(d, rs), i), Ac.Rv{AR(d, Lk.rev_onto(t, Con{a, P1})), AR(d, Lk.rev_onto(u, Con{b, P2})), AR(e, Lk.rev_onto(W, [])), AR(d, Con{v, rs})},
      Equal.cong(Array<U32> & U32, Ac.Rv, z => Ac.rv_b(z, AR(d, Lk.rev_onto(t, Con{a, P1})), va, AR(e, Lk.rev_onto(W, [])), AR(d, rs), i), Words.byte_at(AR(d, Lk.rev_onto(u, Con{b, P2})), i), (AR(d, Lk.rev_onto(u, Con{b, P2})), vb), eB),
      Equal.trans(Ac.Rv, Ac.rv_put(Ac.rv_val(AR(e, Lk.rev_onto(W, [])), va, vb, U32.is_eq(va, vb)), AR(d, Lk.rev_onto(t, Con{a, P1})), AR(d, Lk.rev_onto(u, Con{b, P2})), AR(d, rs), i), Ac.rv_put((AR(e, Lk.rev_onto(W, [])), v), AR(d, Lk.rev_onto(t, Con{a, P1})), AR(d, Lk.rev_onto(u, Con{b, P2})), AR(d, rs), i), Ac.Rv{AR(d, Lk.rev_onto(t, Con{a, P1})), AR(d, Lk.rev_onto(u, Con{b, P2})), AR(e, Lk.rev_onto(W, [])), AR(d, Con{v, rs})},
        Equal.cong(Array<U32> & U32, Ac.Rv, z => Ac.rv_put(z, AR(d, Lk.rev_onto(t, Con{a, P1})), AR(d, Lk.rev_onto(u, Con{b, P2})), AR(d, rs), i), Ac.rv_val(AR(e, Lk.rev_onto(W, [])), va, vb, U32.is_eq(va, vb)), (AR(e, Lk.rev_onto(W, [])), v), eV),
        Equal.cong(Array<U32>, Ac.Rv, z => Ac.Rv{AR(d, Lk.rev_onto(t, Con{a, P1})), AR(d, Lk.rev_onto(u, Con{b, P2})), AR(e, Lk.rev_onto(W, [])), z}, Wd.put_byte(Array.get(U32, AR(d, rs), (i >> 2n : U32)), (i >> 2n : U32), ((i .&. 3) << 3n : U32), v), AR(d, Con{v, rs}), eP))))

# Exported: the loop over the planes left (oldest first) packs rvm after rs
def RVL(+W: List<&2, U32>, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +hWe: {Nat.is_lt(Pk.lenn(Lk.rev_onto(W, [])), Lk.Bd(e)) == True{} : Bool}, +hWb: {S.is_bytes(W) == True{} : Bool}, +N: Nat, +hN: {U32.to_nat(32768) == N : Nat}, +hWL: {List.length(&2, U32, W) == N : Nat},
    +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, Y1: List<&2, U32>, +P1: List<&2, U32>, +Y2: List<&2, U32>, +P2: List<&2, U32>, +rs: List<&2, U32>, +i: U32,
    +h1: {U32.to_nat(i) == Pk.lenn(P1) : Nat}, +h2l: {U32.to_nat(i) == Pk.lenn(P2) : Nat}, +hr: {U32.to_nat(i) == Pk.lenn(rs) : Nat}, +hY: {Pk.lenn(Y2) == Pk.lenn(Y1) : Nat},
    +hb1: {Nat.is_lt(Pk.lenn(Lk.rev_onto(Y1, P1)), Lk.Bd(d)) == True{} : Bool}, +hb2: {Nat.is_lt(Pk.lenn(Lk.rev_onto(Y2, P2)), Lk.Bd(d)) == True{} : Bool}, +hbr: {Nat.is_lt(Pk.lenn(Lk.rev_onto(Y1, rs)), Lk.Bd(d)) == True{} : Bool})
    -> {Ac.rv_loop(Pk.lenn(Y1), Ac.Rv{AR(d, Lk.rev_onto(Y1, P1)), AR(d, Lk.rev_onto(Y2, P2)), AR(e, Lk.rev_onto(W, [])), AR(d, rs)}, i) == Ac.Rv{AR(d, Lk.rev_onto(Y1, P1)), AR(d, Lk.rev_onto(Y2, P2)), AR(e, Lk.rev_onto(W, [])), AR(d, Lk.rev_onto(rvm(W, Y1, Y2), rs))} : Ac.Rv}:
  match Y1:
    case Nil{}:
      {==}
    case Con{+a, +t}:
      match Y2:
        case Nil{}:
          Nt.clash0({Ac.rv_loop(Pk.lenn(Con{a, t}), Ac.Rv{AR(d, Lk.rev_onto(Con{a, t}, P1)), AR(d, Lk.rev_onto(Nil{}, P2)), AR(e, Lk.rev_onto(W, [])), AR(d, rs)}, i) == Ac.Rv{AR(d, Lk.rev_onto(Con{a, t}, P1)), AR(d, Lk.rev_onto(Nil{}, P2)), AR(e, Lk.rev_onto(W, [])), AR(d, Lk.rev_onto(rvm(W, Con{a, t}, Nil{}), rs))} : Ac.Rv}, Pk.lenn(t), hY)
        case Con{+b, +u}:
          +v = X.res2(W, U32.and(a, 255), U32.and(b, 255))
          +hbs = Lk.RB(t, Con{a, rs}, Lk.Bd(d), hbr)
          +hr2 = Lk.succ.ok(d, h2, i, Pk.lenn(rs), hr, hbs)
          +eR1 = Equal.trans(Nat, Pk.lenn(rs), U32.to_nat(i), Pk.lenn(P1), Equal.sym(Nat, U32.to_nat(i), Pk.lenn(rs), hr), h1)
          +eR2 = Equal.trans(Nat, Pk.lenn(rs), U32.to_nat(i), Pk.lenn(P2), Equal.sym(Nat, U32.to_nat(i), Pk.lenn(rs), hr), h2l)
          +h1b = Equal.trans(Nat, U32.to_nat((i + 1 : U32)), 1n+Pk.lenn(rs), 1n+Pk.lenn(P1), hr2, Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(rs), Pk.lenn(P1), eR1))
          +h2b = Equal.trans(Nat, U32.to_nat((i + 1 : U32)), 1n+Pk.lenn(rs), 1n+Pk.lenn(P2), hr2, Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(rs), Pk.lenn(P2), eR2))
          +hYt = Equal.cong(Nat, Nat, z => pred(z), 1n+Pk.lenn(u), 1n+Pk.lenn(t), hY)
          +eL = Equal.trans(Nat, Pk.lenn(Lk.rev_onto(t, Con{v, rs})), Nat.add(Pk.lenn(t), 1n+Pk.lenn(rs)), Pk.lenn(Lk.rev_onto(t, Con{a, rs})), Lk.ro.len(t, Con{v, rs}), Equal.sym(Nat, Pk.lenn(Lk.rev_onto(t, Con{a, rs})), Nat.add(Pk.lenn(t), 1n+Pk.lenn(rs)), Lk.ro.len(t, Con{a, rs})))
          +hbr2 = Equal.trans(Bool, Nat.is_lt(Pk.lenn(Lk.rev_onto(t, Con{v, rs})), Lk.Bd(d)), Nat.is_lt(Pk.lenn(Lk.rev_onto(t, Con{a, rs})), Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(d)), Pk.lenn(Lk.rev_onto(t, Con{v, rs})), Pk.lenn(Lk.rev_onto(t, Con{a, rs})), eL), hbr)
          +eS = STEP(W, e, he, hWe, hWb, N, hN, hWL, d, hd, a, t, P1, b, u, P2, rs, i, h1, h2l, hr, hb1, hb2, hbs)
          Equal.trans(Ac.Rv, Ac.rv_loop(Pk.lenn(t), Ac.rv_step(Ac.Rv{AR(d, Lk.rev_onto(t, Con{a, P1})), AR(d, Lk.rev_onto(u, Con{b, P2})), AR(e, Lk.rev_onto(W, [])), AR(d, rs)}, i), (i + 1 : U32)), Ac.rv_loop(Pk.lenn(t), Ac.Rv{AR(d, Lk.rev_onto(t, Con{a, P1})), AR(d, Lk.rev_onto(u, Con{b, P2})), AR(e, Lk.rev_onto(W, [])), AR(d, Con{v, rs})}, (i + 1 : U32)), Ac.Rv{AR(d, Lk.rev_onto(t, Con{a, P1})), AR(d, Lk.rev_onto(u, Con{b, P2})), AR(e, Lk.rev_onto(W, [])), AR(d, Lk.rev_onto(rvm(W, t, u), Con{v, rs}))},
            Equal.cong(Ac.Rv, Ac.Rv, z => Ac.rv_loop(Pk.lenn(t), z, (i + 1 : U32)), Ac.rv_step(Ac.Rv{AR(d, Lk.rev_onto(t, Con{a, P1})), AR(d, Lk.rev_onto(u, Con{b, P2})), AR(e, Lk.rev_onto(W, [])), AR(d, rs)}, i), Ac.Rv{AR(d, Lk.rev_onto(t, Con{a, P1})), AR(d, Lk.rev_onto(u, Con{b, P2})), AR(e, Lk.rev_onto(W, [])), AR(d, Con{v, rs})}, eS),
            RVL(W, e, he, hWe, hWb, N, hN, hWL, d, hd, h2, t, Con{a, P1}, u, Con{b, P2}, Con{v, rs}, (i + 1 : U32), h1b, h2b, hr2, hYt, hb1, hb2, hbr2))

# Back to the planes, most recent first
# -------------------------------------

def app.nil(xs: List<&2, U32>) -> {List.append(&2, U32, xs, []) == xs : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{x, z}, List.append(&2, U32, t, []), t, app.nil(t))

def rr(xs: List<&2, U32>, +acc: List<&2, U32>, +ys: List<&2, U32>) -> {Lk.rev_onto(Lk.rev_onto(xs, acc), ys) == Lk.rev_onto(acc, List.append(&2, U32, xs, ys)) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      rr(t, Con{x, acc}, ys)

def rr0(+xs: List<&2, U32>) -> {Lk.rev_onto(Lk.rev_onto(xs, []), []) == xs : List<&2, U32>}:
  Equal.trans(List<&2, U32>, Lk.rev_onto(Lk.rev_onto(xs, []), []), List.append(&2, U32, xs, []), xs, rr(xs, [], []), app.nil(xs))

def isb.ro(xs: List<&2, U32>, +acc: List<&2, U32>, +hx: {S.is_bytes(xs) == True{} : Bool}, +ha: {S.is_bytes(acc) == True{} : Bool}) -> {S.is_bytes(Lk.rev_onto(xs, acc)) == True{} : Bool}:
  match xs:
    case Nil{}:
      ha
    case Con{+x, +t}:
      isb.ro(t, Con{x, acc}, Arr.BP.and.r(U32.is_lt(x, 256), S.is_bytes(t), hx), Arr.BP.and.mk(U32.is_lt(x, 256), S.is_bytes(acc), Arr.BP.and.l(U32.is_lt(x, 256), S.is_bytes(t), hx), ha))

def rvm.bytes(+w: List<&2, U32>, a: List<&2, U32>, +b: List<&2, U32>, +ha: {S.is_bytes(a) == True{} : Bool}, +hb: {S.is_bytes(b) == True{} : Bool}) -> {rvm(w, a, b) == X.rmap2(w, a, b) : List<&2, U32>}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      match b:
        case Nil{}:
          {==}
        case Con{+y, +u}:
          +ex = Nt.M255(x, Arr.BP.and.l(U32.is_lt(x, 256), S.is_bytes(t), ha))
          +ey = Nt.M255(y, Arr.BP.and.l(U32.is_lt(y, 256), S.is_bytes(u), hb))
          +ih = rvm.bytes(w, t, u, Arr.BP.and.r(U32.is_lt(x, 256), S.is_bytes(t), ha), Arr.BP.and.r(U32.is_lt(y, 256), S.is_bytes(u), hb))
          Equal.trans(List<&2, U32>, Con{X.res2(w, U32.and(x, 255), U32.and(y, 255)), rvm(w, t, u)}, Con{X.res2(w, x, U32.and(y, 255)), rvm(w, t, u)}, Con{X.res2(w, x, y), X.rmap2(w, t, u)},
            Equal.cong(U32, List<&2, U32>, z => Con{X.res2(w, z, U32.and(y, 255)), rvm(w, t, u)}, U32.and(x, 255), x, ex),
            Equal.trans(List<&2, U32>, Con{X.res2(w, x, U32.and(y, 255)), rvm(w, t, u)}, Con{X.res2(w, x, y), rvm(w, t, u)}, Con{X.res2(w, x, y), X.rmap2(w, t, u)},
              Equal.cong(U32, List<&2, U32>, z => Con{X.res2(w, x, z), rvm(w, t, u)}, U32.and(y, 255), y, ey),
              Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{X.res2(w, x, y), z}, rvm(w, t, u), X.rmap2(w, t, u), ih)))

def ro.rmap2(+w: List<&2, U32>, a: List<&2, U32>, b: List<&2, U32>, +c: List<&2, U32>, +dd: List<&2, U32>, +hab: {Pk.lenn(b) == Pk.lenn(a) : Nat}) -> {Lk.rev_onto(X.rmap2(w, a, b), X.rmap2(w, c, dd)) == X.rmap2(w, Lk.rev_onto(a, c), Lk.rev_onto(b, dd)) : List<&2, U32>}:
  match a:
    case Nil{}:
      match b:
        case Nil{}:
          {==}
        case Con{+y, +u}:
          Nt.clash0({Lk.rev_onto(X.rmap2(w, Nil{}, Con{y, u}), X.rmap2(w, c, dd)) == X.rmap2(w, Lk.rev_onto(Nil{}, c), Lk.rev_onto(Con{y, u}, dd)) : List<&2, U32>}, Pk.lenn(u), Equal.sym(Nat, 1n+Pk.lenn(u), 0n, hab))
    case Con{+x, +t}:
      match b:
        case Nil{}:
          Nt.clash0({Lk.rev_onto(X.rmap2(w, Con{x, t}, Nil{}), X.rmap2(w, c, dd)) == X.rmap2(w, Lk.rev_onto(Con{x, t}, c), Lk.rev_onto(Nil{}, dd)) : List<&2, U32>}, Pk.lenn(t), hab)
        case Con{+y, +u}:
          ro.rmap2(w, t, u, Con{x, c}, Con{y, dd}, Equal.cong(Nat, Nat, z => pred(z), 1n+Pk.lenn(u), 1n+Pk.lenn(t), hab))

# Exported: acc_res on planes oldest first
def ACCY(+W: List<&2, U32>, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +hWe: {Nat.is_lt(Pk.lenn(Lk.rev_onto(W, [])), Lk.Bd(e)) == True{} : Bool}, +hWb: {S.is_bytes(W) == True{} : Bool}, +N: Nat, +hN: {U32.to_nat(32768) == N : Nat}, +hWL: {List.length(&2, U32, W) == N : Nat}, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +Y1: List<&2, U32>, +Y2: List<&2, U32>, -br: D.Br, +pos: U32, -ph: Wn.Ph, +last: Bool,
    +hP: {U32.to_nat(pos) == Pk.lenn(Y1) : Nat}, +hY: {Pk.lenn(Y2) == Pk.lenn(Y1) : Nat}, +hb1: {Nat.is_lt(Pk.lenn(Lk.rev_onto(Y1, [])), Lk.Bd(d)) == True{} : Bool}, +hb2: {Nat.is_lt(Pk.lenn(Lk.rev_onto(Y2, [])), Lk.Bd(d)) == True{} : Bool})
    -> {Ac.acc_res(P2.Wz2{br, AR(d, Lk.rev_onto(Y1, [])), AR(d, Lk.rev_onto(Y2, [])), pos, ph, last}, AR(e, Lk.rev_onto(W, [])), d) == Wn.Wz{br, AR(d, Lk.rev_onto(rvm(W, Y1, Y2), [])), pos, ph, last} : Wn.Wz}:
  Equal.trans(Wn.Wz, Wn.Wz{br, Ac.rv_out(Ac.rv_loop(U32.to_nat(pos), Ac.Rv{AR(d, Lk.rev_onto(Y1, [])), AR(d, Lk.rev_onto(Y2, [])), AR(e, Lk.rev_onto(W, [])), Array.new(U32, d, 0)}, 0)), pos, ph, last}, Wn.Wz{br, Ac.rv_out(Ac.rv_loop(Pk.lenn(Y1), Ac.Rv{AR(d, Lk.rev_onto(Y1, [])), AR(d, Lk.rev_onto(Y2, [])), AR(e, Lk.rev_onto(W, [])), Array.new(U32, d, 0)}, 0)), pos, ph, last}, Wn.Wz{br, AR(d, Lk.rev_onto(rvm(W, Y1, Y2), [])), pos, ph, last},
    Equal.cong(Nat, Wn.Wz, z => Wn.Wz{br, Ac.rv_out(Ac.rv_loop(z, Ac.Rv{AR(d, Lk.rev_onto(Y1, [])), AR(d, Lk.rev_onto(Y2, [])), AR(e, Lk.rev_onto(W, [])), Array.new(U32, d, 0)}, 0)), pos, ph, last}, U32.to_nat(pos), Pk.lenn(Y1), hP),
    Equal.trans(Wn.Wz, Wn.Wz{br, Ac.rv_out(Ac.rv_loop(Pk.lenn(Y1), Ac.Rv{AR(d, Lk.rev_onto(Y1, [])), AR(d, Lk.rev_onto(Y2, [])), AR(e, Lk.rev_onto(W, [])), Array.new(U32, d, 0)}, 0)), pos, ph, last}, Wn.Wz{br, Ac.rv_out(Ac.rv_loop(Pk.lenn(Y1), Ac.Rv{AR(d, Lk.rev_onto(Y1, [])), AR(d, Lk.rev_onto(Y2, [])), AR(e, Lk.rev_onto(W, [])), AR(d, [])}, 0)), pos, ph, last}, Wn.Wz{br, AR(d, Lk.rev_onto(rvm(W, Y1, Y2), [])), pos, ph, last},
      Equal.cong(Array<U32>, Wn.Wz, a => Wn.Wz{br, Ac.rv_out(Ac.rv_loop(Pk.lenn(Y1), Ac.Rv{AR(d, Lk.rev_onto(Y1, [])), AR(d, Lk.rev_onto(Y2, [])), AR(e, Lk.rev_onto(W, [])), a}, 0)), pos, ph, last}, Array.new(U32, d, 0), AR(d, []), Pk.Zt.new(d)),
      Equal.cong(Ac.Rv, Wn.Wz, r => Wn.Wz{br, Ac.rv_out(r), pos, ph, last}, Ac.rv_loop(Pk.lenn(Y1), Ac.Rv{AR(d, Lk.rev_onto(Y1, [])), AR(d, Lk.rev_onto(Y2, [])), AR(e, Lk.rev_onto(W, [])), AR(d, [])}, 0), Ac.Rv{AR(d, Lk.rev_onto(Y1, [])), AR(d, Lk.rev_onto(Y2, [])), AR(e, Lk.rev_onto(W, [])), AR(d, Lk.rev_onto(rvm(W, Y1, Y2), []))},
        RVL(W, e, he, hWe, hWb, N, hN, hWL, d, hd, h2, Y1, [], Y2, [], [], 0, {==}, {==}, {==}, hY, hb1, hb2, hb1))))

# Exported: the accepted state's window is rmap2(W, os1, os2), packed
def ACCR(+W: List<&2, U32>, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +hWe: {Nat.is_lt(Pk.lenn(Lk.rev_onto(W, [])), Lk.Bd(e)) == True{} : Bool}, +hWb: {S.is_bytes(W) == True{} : Bool}, +N: Nat, +hN: {U32.to_nat(32768) == N : Nat}, +hWL: {List.length(&2, U32, W) == N : Nat}, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +os1: List<&2, U32>, +os2: List<&2, U32>, -br: D.Br, +pos: U32, -ph: Wn.Ph, +last: Bool,
    +hP: {U32.to_nat(pos) == Pk.lenn(os1) : Nat}, +hL: {Pk.lenn(os2) == Pk.lenn(os1) : Nat}, +hb: {Nat.is_lt(Pk.lenn(os1), Lk.Bd(d)) == True{} : Bool}, +hB1: {S.is_bytes(os1) == True{} : Bool}, +hB2: {S.is_bytes(os2) == True{} : Bool})
    -> {Ac.acc_res(P2.Wz2{br, AR(d, os1), AR(d, os2), pos, ph, last}, AR(e, Lk.rev_onto(W, [])), d) == Wn.Wz{br, AR(d, X.rmap2(W, os1, os2)), pos, ph, last} : Wn.Wz}:
  +Y1 = Lk.rev_onto(os1, [])
  +Y2 = Lk.rev_onto(os2, [])
  +l1 = Lk.ro.len0(os1)
  +l2 = Lk.ro.len0(os2)
  +hP2 = Equal.trans(Nat, U32.to_nat(pos), Pk.lenn(os1), Pk.lenn(Y1), hP, Equal.sym(Nat, Pk.lenn(Y1), Pk.lenn(os1), l1))
  +hY = Equal.trans(Nat, Pk.lenn(Y2), Pk.lenn(os2), Pk.lenn(Y1), l2, Equal.trans(Nat, Pk.lenn(os2), Pk.lenn(os1), Pk.lenn(Y1), hL, Equal.sym(Nat, Pk.lenn(Y1), Pk.lenn(os1), l1)))
  +e1 = rr0(os1)
  +e2 = rr0(os2)
  +hb1 = Equal.trans(Bool, Nat.is_lt(Pk.lenn(Lk.rev_onto(Y1, [])), Lk.Bd(d)), Nat.is_lt(Pk.lenn(os1), Lk.Bd(d)), True{}, Equal.cong(List<&2, U32>, Bool, z => Nat.is_lt(Pk.lenn(z), Lk.Bd(d)), Lk.rev_onto(Y1, []), os1, e1), hb)
  +hb2 = Equal.trans(Bool, Nat.is_lt(Pk.lenn(Lk.rev_onto(Y2, [])), Lk.Bd(d)), Nat.is_lt(Pk.lenn(os1), Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(d)), Pk.lenn(Lk.rev_onto(Y2, [])), Pk.lenn(os1), Equal.trans(Nat, Pk.lenn(Lk.rev_onto(Y2, [])), Pk.lenn(os2), Pk.lenn(os1), Equal.cong(List<&2, U32>, Nat, z => Pk.lenn(z), Lk.rev_onto(Y2, []), os2, e2), hL)), hb)
  +eM = Equal.trans(List<&2, U32>, Lk.rev_onto(rvm(W, Y1, Y2), []), Lk.rev_onto(X.rmap2(W, Y1, Y2), []), X.rmap2(W, os1, os2),
    Equal.cong(List<&2, U32>, List<&2, U32>, z => Lk.rev_onto(z, []), rvm(W, Y1, Y2), X.rmap2(W, Y1, Y2), rvm.bytes(W, Y1, Y2, isb.ro(os1, [], hB1, {==}), isb.ro(os2, [], hB2, {==}))),
    Equal.trans(List<&2, U32>, Lk.rev_onto(X.rmap2(W, Y1, Y2), []), X.rmap2(W, Lk.rev_onto(Y1, []), Lk.rev_onto(Y2, [])), X.rmap2(W, os1, os2), ro.rmap2(W, Y1, Y2, [], [], hY),
      Equal.trans(List<&2, U32>, X.rmap2(W, Lk.rev_onto(Y1, []), Lk.rev_onto(Y2, [])), X.rmap2(W, os1, Lk.rev_onto(Y2, [])), X.rmap2(W, os1, os2),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => X.rmap2(W, z, Lk.rev_onto(Y2, [])), Lk.rev_onto(Y1, []), os1, e1),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => X.rmap2(W, os1, z), Lk.rev_onto(Y2, []), os2, e2))))
  Equal.trans(Wn.Wz, Ac.acc_res(P2.Wz2{br, AR(d, os1), AR(d, os2), pos, ph, last}, AR(e, Lk.rev_onto(W, [])), d), Ac.acc_res(P2.Wz2{br, AR(d, Lk.rev_onto(Y1, [])), AR(d, os2), pos, ph, last}, AR(e, Lk.rev_onto(W, [])), d), Wn.Wz{br, AR(d, X.rmap2(W, os1, os2)), pos, ph, last},
    Equal.cong(List<&2, U32>, Wn.Wz, z => Ac.acc_res(P2.Wz2{br, AR(d, z), AR(d, os2), pos, ph, last}, AR(e, Lk.rev_onto(W, [])), d), os1, Lk.rev_onto(Y1, []), Equal.sym(List<&2, U32>, Lk.rev_onto(Y1, []), os1, e1)),
    Equal.trans(Wn.Wz, Ac.acc_res(P2.Wz2{br, AR(d, Lk.rev_onto(Y1, [])), AR(d, os2), pos, ph, last}, AR(e, Lk.rev_onto(W, [])), d), Ac.acc_res(P2.Wz2{br, AR(d, Lk.rev_onto(Y1, [])), AR(d, Lk.rev_onto(Y2, [])), pos, ph, last}, AR(e, Lk.rev_onto(W, [])), d), Wn.Wz{br, AR(d, X.rmap2(W, os1, os2)), pos, ph, last},
      Equal.cong(List<&2, U32>, Wn.Wz, z => Ac.acc_res(P2.Wz2{br, AR(d, Lk.rev_onto(Y1, [])), AR(d, z), pos, ph, last}, AR(e, Lk.rev_onto(W, [])), d), os2, Lk.rev_onto(Y2, []), Equal.sym(List<&2, U32>, Lk.rev_onto(Y2, []), os2, e2)),
      Equal.trans(Wn.Wz, Ac.acc_res(P2.Wz2{br, AR(d, Lk.rev_onto(Y1, [])), AR(d, Lk.rev_onto(Y2, [])), pos, ph, last}, AR(e, Lk.rev_onto(W, [])), d), Wn.Wz{br, AR(d, Lk.rev_onto(rvm(W, Y1, Y2), [])), pos, ph, last}, Wn.Wz{br, AR(d, X.rmap2(W, os1, os2)), pos, ph, last},
        ACCY(W, e, he, hWe, hWb, N, hN, hWL, d, hd, h2, Y1, Y2, br, pos, ph, last, hP2, hY, hb1, hb2),
        Equal.cong(List<&2, U32>, Wn.Wz, z => Wn.Wz{br, AR(d, z), pos, ph, last}, Lk.rev_onto(rvm(W, Y1, Y2), []), X.rmap2(W, os1, os2), eM))))
