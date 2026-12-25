# gzip-frame soundness, the header's fast path backwards (PROOF-PLAN S6,
# xgs 5; hand-written). Where gch5's GB / ghm's HM walk a Member's header
# forward, these take the reader's fast path back (in gch2's window model:
# the window's bytes zw = W ++ t, packed at depth d as AZ, n = |zw|):
# - SKM: head.bend's NUL walk (sk_loop) from p ends at or after p, and at
#   or before any bound B of p and n (it moves a byte at a time while the
#   window has the next one); SKP: it keeps the window's array;
# - OW/OX/OY: a walk from the header's fixed part (g1..g4: FEXTRA, FNAME,
#   FCOMMENT, FHCRC skips) started out of the window ends at or after its
#   start (bounds BB, PB: d < 29 keeps every sum below 2^32);
# - STN: an FNAME/FCOMMENT step from inside the window either finds the
#   field (FIn: zstr_ok, the end is the field's) or runs out (FOut).
# Still to come (xgs 6): the FEXTRA and FHCRC steps and HDB, the whole
# fast path backwards (the header's fields from gz_body_at's q < n);
import Base
import ../SPEC.bend as G
import ../head.bend as Gzh
import ./gch2.bend as H2
import ./gx3.bend as Gx3
import ../../deflate/SPEC.bend as Sp
import ../../byte-words/lists.bend as BL
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/array.bend as Arr
import ../../byte-words/words.bend as Words
import ./gch1.bend as H1
import ./gch4.bend as H4
import ./ghm.bend as Hm
import ./gzwf.bend as Gf
import ./gsc.bend as Gc
import ./gds.bend as Gs
import ../../deflate/proof/cr8.bend as Cr8
import ../../deflate/proof/hrich.bend as Hr

# Bounds
# ------

# r is at or after lo and at or before B
type BW<-r: U32, -lo: Nat, -B: Nat> is Data:
  BW{h1: {Nat.is_lt(lo, 1n+U32.to_nat(r)) == True{} : Bool}, h2: {Nat.is_lt(U32.to_nat(r), 1n+B) == True{} : Bool}}

def BW0(+p: U32, +P: Nat, +hp: {U32.to_nat(p) == P : Nat}, +B: Nat, +hPB: {Nat.is_lt(P, 1n+B) == True{} : Bool}) -> BW<p, P, B>:
  BW{Equal.trans(Bool, Nat.is_lt(P, 1n+U32.to_nat(p)), Nat.is_lt(P, 1n+P), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(P, 1n+x), U32.to_nat(p), P, hp), Lk.lt.self(P)),
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(p), 1n+B), Nat.is_lt(P, 1n+B), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, 1n+B), U32.to_nat(p), P, hp), hPB)}

# moved along an equation of ends
def BWE(+r1: U32, +r2: U32, +e: {r1 == r2 : U32}, +lo: Nat, +B: Nat, w: BW<r1, lo, B>) -> BW<r2, lo, B>:
  match w:
    case BW{+h1, +h2}:
      BW{Equal.trans(Bool, Nat.is_lt(lo, 1n+U32.to_nat(r2)), Nat.is_lt(lo, 1n+U32.to_nat(r1)), True{}, Equal.cong(U32, Bool, x => Nat.is_lt(lo, 1n+U32.to_nat(x)), r2, r1, Equal.sym(U32, r1, r2, e)), h1),
        Equal.trans(Bool, Nat.is_lt(U32.to_nat(r2), 1n+B), Nat.is_lt(U32.to_nat(r1), 1n+B), True{}, Equal.cong(U32, Bool, x => Nat.is_lt(U32.to_nat(x), 1n+B), r2, r1, Equal.sym(U32, r1, r2, e)), h2)}

# a lower bound one less
def BWW(+r: U32, +P: Nat, +B: Nat, w: BW<r, 1n+P, B>) -> BW<r, P, B>:
  match w:
    case BW{+h1, +h2}:
      BW{Nt.lt.succ(P, U32.to_nat(r), h1), h2}

# moved along an equation of lower bounds
def BWL(+r: U32, +a: Nat, +b: Nat, +e: {a == b : Nat}, +B: Nat, w: BW<r, a, B>) -> BW<r, b, B>:
  match w:
    case BW{+h1, +h2}:
      BW{Equal.trans(Bool, Nat.is_lt(b, 1n+U32.to_nat(r)), Nat.is_lt(a, 1n+U32.to_nat(r)), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, 1n+U32.to_nat(r)), b, a, Equal.sym(Nat, a, b, e)), h1), h2}

def ORNA(a: Bool, c: Bool) -> {Bool.or(Bool.not(Bool.and(a, c)), c) == True{} : Bool}:
  match a c:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

# The NUL walk's bounds
# ---------------------

# a walk asked to go on at the window's end: absurd
def SKM.n(-A: Type, +z: List<&2, U32>, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat}, +pre: List<&2, U32>, +hz: {z == BL.app(pre, Nil{}) : List<&2, U32>}, +p: U32, +hp: {U32.to_nat(p) == Pk.lenn(pre) : Nat}, +hm: {U32.is_lt(p, n) == True{} : Bool}) -> A:
  +J = Pk.lenn(pre)
  +ez = Equal.trans(Nat, Pk.lenn(z), Pk.lenn(BL.app(pre, Nil{})), J, Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), z, BL.app(pre, Nil{}), hz), Equal.trans(Nat, Pk.lenn(BL.app(pre, Nil{})), Nat.add(J, 0n), J, Lk.lenn.app(pre, Nil{}), Nt.add.comm(J, 0n)))
  +h1 = Equal.trans(Bool, Nat.is_lt(J, J), Nat.is_lt(U32.to_nat(p), U32.to_nat(n)), True{},
    Equal.trans(Bool, Nat.is_lt(J, J), Nat.is_lt(U32.to_nat(p), J), Nat.is_lt(U32.to_nat(p), U32.to_nat(n)), Equal.cong(Nat, Bool, x => Nat.is_lt(x, J), J, U32.to_nat(p), Equal.sym(Nat, U32.to_nat(p), J, hp)),
      Equal.cong(Nat, Bool, x => Nat.is_lt(U32.to_nat(p), x), J, U32.to_nat(n), Equal.sym(Nat, U32.to_nat(n), J, Equal.trans(Nat, U32.to_nat(n), Pk.lenn(z), J, hn, ez)))),
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(p), U32.to_nat(n)), U32.is_lt(p, n), True{}, Equal.sym(Bool, U32.is_lt(p, n), Nat.is_lt(U32.to_nat(p), U32.to_nat(n)), Arr.AR.u32.lt(p, n)), hm))
  Nt.clash.ft(A, Equal.trans(Bool, False{}, Nat.is_lt(J, J), True{}, Equal.sym(Bool, Nat.is_lt(J, J), False{}, Gx3.LTI(J)), h1))

# Exported: the walk from p = |pre| (asked to go on only inside the
# window) ends at or after p and at or before B, for any B at or after p
# and the window's end
def SKM(fuel: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat},
    +pre: List<&2, U32>, +zs: List<&2, U32>, +hz: {z == BL.app(pre, zs) : List<&2, U32>}, +hbz: {Sp.is_bytes(zs) == True{} : Bool}, +p: U32, +hp: {U32.to_nat(p) == Pk.lenn(pre) : Nat},
    m: Bool, +hm: {Bool.or(Bool.not(m), U32.is_lt(p, n)) == True{} : Bool}, +B: Nat, +hPB: {Nat.is_lt(Pk.lenn(pre), 1n+B) == True{} : Bool}, +hzB: {Nat.is_lt(Pk.lenn(z), 1n+B) == True{} : Bool})
    -> BW<Gx3.sq(Gzh.sk_of(Gzh.sk_loop(fuel, Gzh.Sk{H2.AZ(d, z), p, m}, n))), Pk.lenn(pre), B>:
  match fuel:
    case 0n:
      BW0(p, Pk.lenn(pre), hp, B, hPB)
    case 1n+(+f):
      match zs:
        case Nil{}:
          match m:
            case False{}:
              BW0(p, Pk.lenn(pre), hp, B, hPB)
            case True{}:
              SKM.n(BW<Gx3.sq(Gzh.sk_of(Gzh.sk_loop(1n+f, Gzh.Sk{H2.AZ(d, z), p, True{}}, n))), Pk.lenn(pre), B>, z, n, hn, pre, hz, p, hp, hm)
        case Con{+b, +y}:
          match m:
            case False{}:
              BW0(p, Pk.lenn(pre), hp, B, hPB)
            case True{}:
              +J = Pk.lenn(pre)
              +hb0 = Arr.BP.and.l(U32.is_lt(b, 256), Sp.is_bytes(y), hbz)
              +hbt = Arr.BP.and.r(U32.is_lt(b, 256), Sp.is_bytes(y), hbz)
              +e1 = H2.SKA(d, hd, h2, z, hL, n, f, pre, b, y, hz, p, hp, hb0)
              +hJz = H2.LTP(z, pre, b, y, hz)
              +hp1 = Nt.succ.gen(p, J, hp, Nt.lelt(1n+J, Pk.lenn(z), Arr.C4.Nat.up(32n, 1n), hJz, H2.ZU(d, h2, z, hL)))
              +P1 = BL.app(pre, [b])
              +eP1 = Equal.trans(Nat, Pk.lenn(P1), Nat.add(J, 1n), 1n+J, Lk.lenn.app(pre, [b]), Nt.add.comm(J, 1n))
              +hz1 = Equal.trans(List<&2, U32>, z, BL.app(pre, BL.app([b], y)), BL.app(P1, y), hz, Equal.sym(List<&2, U32>, BL.app(P1, y), BL.app(pre, BL.app([b], y)), Lk.app.assoc(pre, [b], y)))
              +hp1b = Equal.trans(Nat, U32.to_nat((p + 1 : U32)), 1n+J, Pk.lenn(P1), hp1, Equal.sym(Nat, Pk.lenn(P1), 1n+J, eP1))
              +hJB = Nt.lt.le(Pk.lenn(z), J, B, hJz, hzB)
              +hP1B = Equal.trans(Bool, Nat.is_lt(Pk.lenn(P1), 1n+B), Nat.is_lt(1n+J, 1n+B), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, 1n+B), Pk.lenn(P1), 1n+J, eP1), hJB)
              +B1 = Bool.and(U32.is_ne(b, 0), U32.is_lt((p + 1 : U32), n))
              +r = SKM(f, d, hd, h2, z, hL, n, hn, P1, y, hz1, hbt, (p + 1 : U32), hp1b, B1, ORNA(U32.is_ne(b, 0), U32.is_lt((p + 1 : U32), n)), B, hP1B, hzB)
              +r1 = BWW(Gx3.sq(Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{H2.AZ(d, z), (p + 1 : U32), B1}, n))), J, B, BWL(Gx3.sq(Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{H2.AZ(d, z), (p + 1 : U32), B1}, n))), Pk.lenn(P1), 1n+J, eP1, B, r))
              BWE(Gx3.sq(Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{H2.AZ(d, z), (p + 1 : U32), B1}, n))), Gx3.sq(Gzh.sk_of(Gzh.sk_loop(1n+f, Gzh.Sk{H2.AZ(d, z), p, True{}}, n))),
                Equal.cong(Array<U32> & U32, U32, s => Gx3.sq(s), Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{H2.AZ(d, z), (p + 1 : U32), B1}, n)), Gzh.sk_of(Gzh.sk_loop(1n+f, Gzh.Sk{H2.AZ(d, z), p, True{}}, n)), Equal.sym(Array<U32> & U32, Gzh.sk_of(Gzh.sk_loop(1n+f, Gzh.Sk{H2.AZ(d, z), p, True{}}, n)), Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{H2.AZ(d, z), (p + 1 : U32), B1}, n)), e1)),
                J, B, r1)

# Small facts
# -----------

def EQN(x: Nat) -> {Nat.is_eq(x, x) == True{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+(+m):
      EQN(m)

def ATL(y: List<&2, U32>, +k: Nat) -> {U32.is_lt(Lk.at(y, k), 256) == True{} : Bool}:
  match y, k:
    case Nil{}, j:
      {==}
    case Con{+x, +r}, 0n:
      Cr8.mask.lt(x)
    case Con{+x, +r}, 1n+(+j):
      ATL(r, j)

# a take of at most a list's length is that long
def TKE(+l: List<&2, U32>, +K: Nat, +h: {Nat.is_lt(K, 1n+Pk.lenn(l)) == True{} : Bool}) -> {Pk.lenn(List.take(&2, U32, l, K)) == K : Nat}:
  match l K:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+(+k):
      Nt.clash.ft({Pk.lenn(List.take(&2, U32, Nil{}, 1n+k)) == 1n+k : Nat}, Equal.trans(Bool, False{}, Nat.is_lt(k, 0n), True{}, Equal.sym(Bool, Nat.is_lt(k, 0n), False{}, Nt.lt0(k)), h))
    case Con{+x, +r} 0n:
      {==}
    case Con{+x, +r} 1n+(+k):
      Equal.cong(Nat, Nat, y => 1n+y, Pk.lenn(List.take(&2, U32, r, k)), k, TKE(r, k, h))

# |P ++ []| = |P|
def LN0(+P: List<&2, U32>) -> {Pk.lenn(BL.app(P, Nil{})) == Pk.lenn(P) : Nat}:
  Equal.trans(Nat, Pk.lenn(BL.app(P, Nil{})), Nat.add(Pk.lenn(P), 0n), Pk.lenn(P), Lk.lenn.app(P, Nil{}), Nt.add.comm(Pk.lenn(P), 0n))

# a suffix is no longer than the whole
def LSF(+z: List<&2, U32>, +P: List<&2, U32>, +y: List<&2, U32>, +hz: {z == BL.app(P, y) : List<&2, U32>}) -> {Nat.is_lt(Pk.lenn(y), 1n+Pk.lenn(z)) == True{} : Bool}:
  Nt.le.rwb(Pk.lenn(y), Nat.add(Pk.lenn(P), Pk.lenn(y)), Pk.lenn(z), Equal.sym(Nat, Pk.lenn(z), Nat.add(Pk.lenn(P), Pk.lenn(y)), Equal.trans(Nat, Pk.lenn(z), Pk.lenn(BL.app(P, y)), Nat.add(Pk.lenn(P), Pk.lenn(y)), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), z, BL.app(P, y), hz), Lk.lenn.app(P, y))), Nt.le.addl(Pk.lenn(P), Pk.lenn(y)))

# a contradiction of two answers
def CL(-T: Type, +b: Bool, +h1: {b == False{} : Bool}, +h2: {b == True{} : Bool}) -> T:
  Nt.clash.ft(T, Equal.trans(Bool, False{}, b, True{}, Equal.sym(Bool, b, False{}, h1), h2))

# U32.is_lt(s, n) false from positions
def ULF(+s: U32, +n: U32, +S: Nat, +zN: Nat, +hs: {U32.to_nat(s) == S : Nat}, +hn: {U32.to_nat(n) == zN : Nat}, +hge: {Nat.is_lt(S, zN) == False{} : Bool}) -> {U32.is_lt(s, n) == False{} : Bool}:
  Equal.trans(Bool, U32.is_lt(s, n), Nat.is_lt(U32.to_nat(s), U32.to_nat(n)), False{}, Arr.AR.u32.lt(s, n),
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(s), U32.to_nat(n)), Nat.is_lt(S, zN), False{}, Equal.trans(Bool, Nat.is_lt(U32.to_nat(s), U32.to_nat(n)), Nat.is_lt(S, U32.to_nat(n)), Nat.is_lt(S, zN), Equal.cong(Nat, Bool, x => Nat.is_lt(x, U32.to_nat(n)), U32.to_nat(s), S, hs), Equal.cong(Nat, Bool, x => Nat.is_lt(S, x), U32.to_nat(n), zN, hn)), hge))

# U32 sums below 2^32
def NWB(+s: U32, +S: Nat, +hs: {U32.to_nat(s) == S : Nat}, +k: U32, +K: Nat, +hk: {U32.to_nat(k) == K : Nat}, +hb: {Nat.is_lt(Nat.add(S, K), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {U32.to_nat(U32.add(s, k)) == Nat.add(S, K) : Nat}:
  Equal.trans(Nat, U32.to_nat(U32.add(s, k)), Nat.add(U32.to_nat(s), U32.to_nat(k)), Nat.add(S, K), Arr.BP.U.add(s, k, Nt.lt.rw(Nat.add(U32.to_nat(s), U32.to_nat(k)), Nat.add(S, K), Arr.C4.Nat.up(32n, 1n), Nt.uaeq(s, k, S, K, hs, hk), hb)), Nt.uaeq(s, k, S, K, hs, hk))

# The bound B
# -----------

def BB(+d: Nat) -> Nat:
  Nat.add(Lk.Bd(d), 131070n)

# the window is below B
def ZB(+d: Nat, +zw: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(zw), 8n), Lk.Bd(d)) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(zw), Lk.Bd(d)) == True{} : Bool}:
  Nt.lt.addr(8n, Pk.lenn(zw), Lk.Bd(d), Nt.lt.rw(Nat.add(8n, Pk.lenn(zw)), Nat.add(Pk.lenn(zw), 8n), Lk.Bd(d), Nt.add.comm(8n, Pk.lenn(zw)), hL))

def ZBB(+d: Nat, +zw: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(zw), 8n), Lk.Bd(d)) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(zw), 1n+BB(d)) == True{} : Bool}:
  Nt.lt.le1(Pk.lenn(zw), BB(d), Nt.lt.le(Lk.Bd(d), Pk.lenn(zw), BB(d), ZB(d, zw, hL), Nt.le.addr(Lk.Bd(d), 131070n)))

# a + (2 + b) = 2 + (a + b)
def ADD2R(a: Nat, +b: Nat) -> {Nat.add(a, 2n+b) == 2n+Nat.add(a, b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+m):
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(m, 2n+b), 2n+Nat.add(m, b), ADD2R(m, b))

# B + 2 < 2^32 (d < 29)
def PB(+d: Nat, +h29: {Nat.is_lt(d, 29n) == True{} : Bool}) -> {Nat.is_lt(Nat.add(BB(d), 2n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  +e = Equal.trans(Nat, Nat.add(BB(d), 2n), 2n+BB(d), Nat.add(Lk.Bd(d), 131072n), Nt.add.comm(BB(d), 2n), Equal.sym(Nat, Nat.add(Lk.Bd(d), 131072n), 2n+BB(d), ADD2R(Lk.Bd(d), 131070n)))
  Nt.lt.rw(Nat.add(BB(d), 2n), Nat.add(Lk.Bd(d), 131072n), Arr.C4.Nat.up(32n, 1n), e, Gs.BK(d, h29))

# The rest of the header walk
# ---------------------------

def sa(r: Array<U32> & U32) -> Array<U32>:
  (a, q) = r
  a

def g4(r: Array<U32> & U32, +c2: Bool) -> Array<U32> & U32:
  Gzh.skip_n(r, 2, c2)

def g3(r: Array<U32> & U32, +n: U32, +c16: Bool, +c2: Bool) -> Array<U32> & U32:
  g4(Gzh.skip_nul(r, n, c16), c2)

def g2(r: Array<U32> & U32, +n: U32, +c8: Bool, +c16: Bool, +c2: Bool) -> Array<U32> & U32:
  g3(Gzh.skip_nul(r, n, c8), n, c16, c2)

def g1(r: Array<U32> & U32, +n: U32, +c4: Bool, +c8: Bool, +c16: Bool, +c2: Bool) -> Array<U32> & U32:
  g2(Gzh.skip_extra(r, c4), n, c8, c16, c2)

# gz_body_from of any read flags byte is g1 from p + 10
def GBE(r: Array<U32> & U32, +p: U32, +n: U32) -> {Gzh.gz_body_from(r, p, n) == g1((sa(r), U32.add(p, 10)), n, U32.is_ne(U32.and(Gx3.sq(r), 4), 0), U32.is_ne(U32.and(Gx3.sq(r), 8), 0), U32.is_ne(U32.and(Gx3.sq(r), 16), 0), U32.is_ne(U32.and(Gx3.sq(r), 2), 0)) : Array<U32> & U32}:
  match r:
    case (a, +f):
      {==}

# skip_xlen of any read
def XE(r: Array<U32> & U32, +pos: U32) -> {Gzh.skip_xlen(r, pos) == (sa(r), U32.add(U32.add(pos, 2), U32.and(Gx3.sq(r), 65535))) : Array<U32> & U32}:
  match r:
    case (a, +w):
      {==}

# Out of the window: the walks stay, the end is at or after
# --------------------------------------------------------

# the CRC16's skip: at or after s (s + 2 at most B + 2)
def O4(-A: Array<U32>, +s: U32, +S: Nat, +hs: {U32.to_nat(s) == S : Nat}, +B: Nat, +hSB: {Nat.is_lt(S, 1n+B) == True{} : Bool}, +hB2: {Nat.is_lt(Nat.add(B, 2n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, c2: Bool, -A2: Array<U32>, +q: U32, +hv: {g4((A, s), c2) == (A2, q) : Array<U32> & U32}) -> {Nat.is_lt(U32.to_nat(q), S) == False{} : Bool}:
  match c2:
    case True{}:
      +eq = Equal.cong(Array<U32> & U32, U32, r => Gx3.sq(r), (A, U32.add(s, 2)), (A2, q), hv)
      +hb = Nt.le.lt(Nat.add(S, 2n), Nat.add(B, 2n), Arr.C4.Nat.up(32n, 1n), Nt.add.le.l(S, B, 2n, hSB), hB2)
      +eQ = Equal.trans(Nat, U32.to_nat(q), U32.to_nat(U32.add(s, 2)), Nat.add(S, 2n), Equal.cong(U32, Nat, x => U32.to_nat(x), q, U32.add(s, 2), Equal.sym(U32, U32.add(s, 2), q, eq)), NWB(s, S, hs, 2, 2n, {==}, hb))
      Equal.trans(Bool, Nat.is_lt(U32.to_nat(q), S), Nat.is_lt(Nat.add(S, 2n), S), False{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, S), U32.to_nat(q), Nat.add(S, 2n), eQ), Nt.le.nlt(S, Nat.add(S, 2n), Nt.le.addr(S, 2n)))
    case False{}:
      +eq = Equal.cong(Array<U32> & U32, U32, r => Gx3.sq(r), (A, U32.add(s, 0)), (A2, q), hv)
      +hb = Nt.le.lt(Nat.add(S, 0n), Nat.add(B, 2n), Arr.C4.Nat.up(32n, 1n), Nt.add.le(S, 0n, B, 2n, hSB, {==}), hB2)
      +eQ = Equal.trans(Nat, U32.to_nat(q), U32.to_nat(U32.add(s, 0)), Nat.add(S, 0n), Equal.cong(U32, Nat, x => U32.to_nat(x), q, U32.add(s, 0), Equal.sym(U32, U32.add(s, 0), q, eq)), NWB(s, S, hs, 0, 0n, {==}, hb))
      Equal.trans(Bool, Nat.is_lt(U32.to_nat(q), S), Nat.is_lt(Nat.add(S, 0n), S), False{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, S), U32.to_nat(q), Nat.add(S, 0n), eQ), Nt.le.nlt(S, Nat.add(S, 0n), Nt.le.addr(S, 0n)))

# a NUL walk from outside the window does not move
def O3(-A: Array<U32>, +s: U32, +n: U32, +hl: {U32.is_lt(s, n) == False{} : Bool}, c: Bool) -> {Gzh.skip_nul((A, s), n, c) == (A, s) : Array<U32> & U32}:
  match c:
    case False{}:
      {==}
    case True{}:
      Equal.trans(Array<U32> & U32, Gzh.sk_of(Gzh.sk_loop(U32.to_nat(n), Gzh.Sk{A, s, U32.is_lt(s, n)}, n)), Gzh.sk_of(Gzh.sk_loop(U32.to_nat(n), Gzh.Sk{A, s, False{}}, n)), (A, s), Equal.cong(Bool, Array<U32> & U32, m => Gzh.sk_of(Gzh.sk_loop(U32.to_nat(n), Gzh.Sk{A, s, m}, n)), U32.is_lt(s, n), False{}, hl), H2.SKF(U32.to_nat(n), A, s, n))

# Exported: after FCOMMENT's walk, out of the window: the end is at or after
def OY(-A: Array<U32>, +s: U32, +S: Nat, +hs: {U32.to_nat(s) == S : Nat}, +n: U32, +zN: Nat, +hn: {U32.to_nat(n) == zN : Nat}, +hge: {Nat.is_lt(S, zN) == False{} : Bool}, +B: Nat, +hSB: {Nat.is_lt(S, 1n+B) == True{} : Bool}, +hB2: {Nat.is_lt(Nat.add(B, 2n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +c16: Bool, +c2: Bool, -A2: Array<U32>, +q: U32, +hv: {g3((A, s), n, c16, c2) == (A2, q) : Array<U32> & U32}) -> {Nat.is_lt(U32.to_nat(q), S) == False{} : Bool}:
  +hl = ULF(s, n, S, zN, hs, hn, hge)
  +e1 = Equal.cong(Array<U32> & U32, Array<U32> & U32, r => g4(r, c2), Gzh.skip_nul((A, s), n, c16), (A, s), O3(A, s, n, hl, c16))
  O4(A, s, S, hs, B, hSB, hB2, c2, A2, q, Equal.trans(Array<U32> & U32, g4((A, s), c2), g3((A, s), n, c16, c2), (A2, q), Equal.sym(Array<U32> & U32, g3((A, s), n, c16, c2), g4((A, s), c2), e1), hv))

# Exported: after FNAME's walk, out of the window
def OX(-A: Array<U32>, +s: U32, +S: Nat, +hs: {U32.to_nat(s) == S : Nat}, +n: U32, +zN: Nat, +hn: {U32.to_nat(n) == zN : Nat}, +hge: {Nat.is_lt(S, zN) == False{} : Bool}, +B: Nat, +hSB: {Nat.is_lt(S, 1n+B) == True{} : Bool}, +hB2: {Nat.is_lt(Nat.add(B, 2n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +c8: Bool, +c16: Bool, +c2: Bool, -A2: Array<U32>, +q: U32, +hv: {g2((A, s), n, c8, c16, c2) == (A2, q) : Array<U32> & U32}) -> {Nat.is_lt(U32.to_nat(q), S) == False{} : Bool}:
  +hl = ULF(s, n, S, zN, hs, hn, hge)
  +e1 = Equal.cong(Array<U32> & U32, Array<U32> & U32, r => g3(r, n, c16, c2), Gzh.skip_nul((A, s), n, c8), (A, s), O3(A, s, n, hl, c8))
  OY(A, s, S, hs, n, zN, hn, hge, B, hSB, hB2, c16, c2, A2, q, Equal.trans(Array<U32> & U32, g3((A, s), n, c16, c2), g2((A, s), n, c8, c16, c2), (A2, q), Equal.sym(Array<U32> & U32, g2((A, s), n, c8, c16, c2), g3((A, s), n, c16, c2), e1), hv))

# the extra field's skip from any read L of XLEN, then out of the window
def OW.t(-L: Array<U32> & U32, +w: U32, +s: U32, +S: Nat, +hs: {U32.to_nat(s) == S : Nat}, +n: U32, +zN: Nat, +hn: {U32.to_nat(n) == zN : Nat}, +hge: {Nat.is_lt(S, zN) == False{} : Bool}, +B: Nat, +hSB: {Nat.is_lt(Nat.add(Nat.add(S, 2n), Arr.AR.P2(16n)), 1n+B) == True{} : Bool}, +hB2: {Nat.is_lt(Nat.add(B, 2n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +c8: Bool, +c16: Bool, +c2: Bool, -A2: Array<U32>, +q: U32, +hv: {g2((sa(L), U32.add(U32.add(s, 2), U32.and(w, 65535))), n, c8, c16, c2) == (A2, q) : Array<U32> & U32}) -> {Nat.is_lt(U32.to_nat(q), S) == False{} : Bool}:
  +hS2 = Nt.le.trans(Nat.add(S, 2n), Nat.add(Nat.add(S, 2n), Arr.AR.P2(16n)), B, Nt.le.addr(Nat.add(S, 2n), Arr.AR.P2(16n)), hSB)
  +M = U32.to_nat(U32.and(w, 65535))
  +hM = Nt.lt.le1(M, Arr.AR.P2(16n), Hr.and.lt(w, 65535, 16n, {==}, {==}))
  +h1 = Nt.le.lt(Nat.add(S, 2n), Nat.add(B, 2n), Arr.C4.Nat.up(32n, 1n), Nt.le.trans(Nat.add(S, 2n), B, Nat.add(B, 2n), hS2, Nt.le.addr(B, 2n)), hB2)
  +e2 = NWB(s, S, hs, 2, 2n, {==}, h1)
  +S1 = Nat.add(Nat.add(S, 2n), M)
  +hS3 = Nt.le.trans(S1, Nat.add(Nat.add(S, 2n), Arr.AR.P2(16n)), B, Nt.add.le.r(Nat.add(S, 2n), M, Arr.AR.P2(16n), hM), hSB)
  +h3 = Nt.le.lt(S1, Nat.add(B, 2n), Arr.C4.Nat.up(32n, 1n), Nt.le.trans(S1, B, Nat.add(B, 2n), hS3, Nt.le.addr(B, 2n)), hB2)
  +e3 = NWB(U32.add(s, 2), Nat.add(S, 2n), e2, U32.and(w, 65535), M, {==}, h3)
  +hSS = Nt.le.nlt(S, S1, Nt.le.trans(S, Nat.add(S, 2n), S1, Nt.le.addr(S, 2n), Nt.le.addr(Nat.add(S, 2n), M)))
  +r = OX(sa(L), U32.add(U32.add(s, 2), U32.and(w, 65535)), S1, e3, n, zN, hn, Lk.ge.trans(S1, S, zN, hSS, hge), B, hS3, hB2, c8, c16, c2, A2, q, hv)
  Lk.ge.trans(U32.to_nat(q), S1, S, r, hSS)

# Exported: from the header's fixed part, out of the window (S + 2 + 2^16
# at most B): the end is at or after S
def OW(+d: Nat, +zw: List<&2, U32>, +s: U32, +S: Nat, +hs: {U32.to_nat(s) == S : Nat}, +n: U32, +zN: Nat, +hn: {U32.to_nat(n) == zN : Nat}, +hge: {Nat.is_lt(S, zN) == False{} : Bool}, +B: Nat, +hSB: {Nat.is_lt(Nat.add(Nat.add(S, 2n), Arr.AR.P2(16n)), 1n+B) == True{} : Bool}, +hB2: {Nat.is_lt(Nat.add(B, 2n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, c4: Bool, +c8: Bool, +c16: Bool, +c2: Bool, -A2: Array<U32>, +q: U32, +hv: {g1((H2.AZ(d, zw), s), n, c4, c8, c16, c2) == (A2, q) : Array<U32> & U32}) -> {Nat.is_lt(U32.to_nat(q), S) == False{} : Bool}:
  match c4:
    case False{}:
      +hS2 = Nt.le.trans(Nat.add(S, 2n), Nat.add(Nat.add(S, 2n), Arr.AR.P2(16n)), B, Nt.le.addr(Nat.add(S, 2n), Arr.AR.P2(16n)), hSB)
      OX(H2.AZ(d, zw), s, S, hs, n, zN, hn, hge, B, Nt.le.trans(S, Nat.add(S, 2n), B, Nt.le.addr(S, 2n), hS2), hB2, c8, c16, c2, A2, q, hv)
    case True{}:
      OW.t(Words.le32_at(H2.AZ(d, zw), s), Gx3.sq(Words.le32_at(H2.AZ(d, zw), s)), s, S, hs, n, zN, hn, hge, B, hSB, hB2, c8, c16, c2, A2, q, Equal.trans(Array<U32> & U32, g2((sa(Words.le32_at(H2.AZ(d, zw), s)), U32.add(U32.add(s, 2), U32.and(Gx3.sq(Words.le32_at(H2.AZ(d, zw), s)), 65535))), n, c8, c16, c2), g1((H2.AZ(d, zw), s), n, True{}, c8, c16, c2), (A2, q), Equal.cong(Array<U32> & U32, Array<U32> & U32, r => g2(r, n, c8, c16, c2), (sa(Words.le32_at(H2.AZ(d, zw), s)), U32.add(U32.add(s, 2), U32.and(Gx3.sq(Words.le32_at(H2.AZ(d, zw), s)), 65535))), Gzh.skip_extra((H2.AZ(d, zw), s), True{}), Equal.sym(Array<U32> & U32, Gzh.skip_extra((H2.AZ(d, zw), s), True{}), (sa(Words.le32_at(H2.AZ(d, zw), s)), U32.add(U32.add(s, 2), U32.and(Gx3.sq(Words.le32_at(H2.AZ(d, zw), s)), 65535))), XE(Words.le32_at(H2.AZ(d, zw), s), s))), hv))

# The NUL walk's end with its array
# ---------------------------------

# Exported: the walk's result is the window's array and its end
def SKP(fuel: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat},
    +pre: List<&2, U32>, +zs: List<&2, U32>, +hz: {z == BL.app(pre, zs) : List<&2, U32>}, +hbz: {Sp.is_bytes(zs) == True{} : Bool}, +p: U32, +hp: {U32.to_nat(p) == Pk.lenn(pre) : Nat},
    m: Bool, +hm: {Bool.or(Bool.not(m), U32.is_lt(p, n)) == True{} : Bool})
    -> {Gzh.sk_of(Gzh.sk_loop(fuel, Gzh.Sk{H2.AZ(d, z), p, m}, n)) == (H2.AZ(d, z), Gx3.sq(Gzh.sk_of(Gzh.sk_loop(fuel, Gzh.Sk{H2.AZ(d, z), p, m}, n)))) : Array<U32> & U32}:
  match fuel:
    case 0n:
      {==}
    case 1n+(+f):
      match zs:
        case Nil{}:
          match m:
            case False{}:
              {==}
            case True{}:
              SKM.n({Gzh.sk_of(Gzh.sk_loop(1n+f, Gzh.Sk{H2.AZ(d, z), p, True{}}, n)) == (H2.AZ(d, z), Gx3.sq(Gzh.sk_of(Gzh.sk_loop(1n+f, Gzh.Sk{H2.AZ(d, z), p, True{}}, n)))) : Array<U32> & U32}, z, n, hn, pre, hz, p, hp, hm)
        case Con{+b, +y}:
          match m:
            case False{}:
              {==}
            case True{}:
              +J = Pk.lenn(pre)
              +hb0 = Arr.BP.and.l(U32.is_lt(b, 256), Sp.is_bytes(y), hbz)
              +hbt = Arr.BP.and.r(U32.is_lt(b, 256), Sp.is_bytes(y), hbz)
              +e1 = H2.SKA(d, hd, h2, z, hL, n, f, pre, b, y, hz, p, hp, hb0)
              +hJz = H2.LTP(z, pre, b, y, hz)
              +hp1 = Nt.succ.gen(p, J, hp, Nt.lelt(1n+J, Pk.lenn(z), Arr.C4.Nat.up(32n, 1n), hJz, H2.ZU(d, h2, z, hL)))
              +P1 = BL.app(pre, [b])
              +eP1 = Equal.trans(Nat, Pk.lenn(P1), Nat.add(J, 1n), 1n+J, Lk.lenn.app(pre, [b]), Nt.add.comm(J, 1n))
              +hz1 = Equal.trans(List<&2, U32>, z, BL.app(pre, BL.app([b], y)), BL.app(P1, y), hz, Equal.sym(List<&2, U32>, BL.app(P1, y), BL.app(pre, BL.app([b], y)), Lk.app.assoc(pre, [b], y)))
              +hp1b = Equal.trans(Nat, U32.to_nat((p + 1 : U32)), 1n+J, Pk.lenn(P1), hp1, Equal.sym(Nat, Pk.lenn(P1), 1n+J, eP1))
              +B1 = Bool.and(U32.is_ne(b, 0), U32.is_lt((p + 1 : U32), n))
              +ih = SKP(f, d, hd, h2, z, hL, n, hn, P1, y, hz1, hbt, (p + 1 : U32), hp1b, B1, ORNA(U32.is_ne(b, 0), U32.is_lt((p + 1 : U32), n)))
              Equal.trans(Array<U32> & U32, Gzh.sk_of(Gzh.sk_loop(1n+f, Gzh.Sk{H2.AZ(d, z), p, True{}}, n)), Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{H2.AZ(d, z), (p + 1 : U32), (Bool.and(U32.is_ne(b, 0), U32.is_lt((p + 1 : U32), n)))}, n)), (H2.AZ(d, z), Gx3.sq(Gzh.sk_of(Gzh.sk_loop(1n+f, Gzh.Sk{H2.AZ(d, z), p, True{}}, n)))), e1, Equal.trans(Array<U32> & U32, Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{H2.AZ(d, z), (p + 1 : U32), (Bool.and(U32.is_ne(b, 0), U32.is_lt((p + 1 : U32), n)))}, n)), (H2.AZ(d, z), Gx3.sq(Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{H2.AZ(d, z), (p + 1 : U32), (Bool.and(U32.is_ne(b, 0), U32.is_lt((p + 1 : U32), n)))}, n)))), (H2.AZ(d, z), Gx3.sq(Gzh.sk_of(Gzh.sk_loop(1n+f, Gzh.Sk{H2.AZ(d, z), p, True{}}, n)))), ih, Equal.cong(Array<U32> & U32, Array<U32> & U32, r => (H2.AZ(d, z), Gx3.sq(r)), Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{H2.AZ(d, z), (p + 1 : U32), (Bool.and(U32.is_ne(b, 0), U32.is_lt((p + 1 : U32), n)))}, n)), Gzh.sk_of(Gzh.sk_loop(1n+f, Gzh.Sk{H2.AZ(d, z), p, True{}}, n)), Equal.sym(Array<U32> & U32, Gzh.sk_of(Gzh.sk_loop(1n+f, Gzh.Sk{H2.AZ(d, z), p, True{}}, n)), Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{H2.AZ(d, z), (p + 1 : U32), (Bool.and(U32.is_ne(b, 0), U32.is_lt((p + 1 : U32), n)))}, n)), e1))))

# FNAME, FCOMMENT backwards
# ------------------------

# a NUL field's step: inside the window (the field nm, then post), or its
# end out of the window
type FN<-A: Array<U32>, -s: U32, -n: U32, -c: Bool, -y: List<&2, U32>, -P: List<&2, U32>, -zN: Nat, -B: Nat> is Data:
  FIn{nm: List<&2, U32>, post: List<&2, U32>, hy: {y == BL.app(nm, post) : List<&2, U32>}, hok: {G.zstr_ok.if(nm, c) == True{} : Bool}, r: U32, hr: {Gzh.skip_nul((A, s), n, c) == (A, r) : Array<U32> & U32}, hpr: {U32.to_nat(r) == Pk.lenn(BL.app(P, nm)) : Nat}}
  FOut{r: U32, hr: {Gzh.skip_nul((A, s), n, c) == (A, r) : Array<U32> & U32}, ho: {Nat.is_lt(U32.to_nat(r), zN) == False{} : Bool}, hb: {Nat.is_lt(U32.to_nat(r), 1n+B) == True{} : Bool}}

# the walk stopped inside the window: SKB's field
def STN.i(+d: Nat, +zw: List<&2, U32>, +n: U32, +P: List<&2, U32>, +b: U32, +y2: List<&2, U32>, +s: U32, +B: Nat, +r: U32, +hr: {Gzh.skip_nul((H2.AZ(d, zw), s), n, True{}) == (H2.AZ(d, zw), r) : Array<U32> & U32}, nb: Gx3.NB<Con{b, y2}, U32.to_nat(r), Pk.lenn(P)>) -> FN<H2.AZ(d, zw), s, n, True{}, Con{b, y2}, P, Pk.lenn(zw), B>:
  match nb:
    case Gx3.NB{+nm, +post, +hs, +hok, +hl}:
      FIn{nm, post, hs, hok, r, hr, Equal.trans(Nat, U32.to_nat(r), Nat.add(Pk.lenn(P), Pk.lenn(nm)), Pk.lenn(BL.app(P, nm)), Equal.sym(Nat, Nat.add(Pk.lenn(P), Pk.lenn(nm)), U32.to_nat(r), hl), Equal.sym(Nat, Pk.lenn(BL.app(P, nm)), Nat.add(Pk.lenn(P), Pk.lenn(nm)), Lk.lenn.app(P, nm)))}

# the walk ran out of the window: SKM's bound
def STN.o(+d: Nat, +zw: List<&2, U32>, +n: U32, +P: List<&2, U32>, +b: U32, +y2: List<&2, U32>, +s: U32, +B: Nat, +r: U32, +hr: {Gzh.skip_nul((H2.AZ(d, zw), s), n, True{}) == (H2.AZ(d, zw), r) : Array<U32> & U32}, +ho: {Nat.is_lt(U32.to_nat(r), Pk.lenn(zw)) == False{} : Bool}, w: BW<r, Pk.lenn(P), B>) -> FN<H2.AZ(d, zw), s, n, True{}, Con{b, y2}, P, Pk.lenn(zw), B>:
  match w:
    case BW{+h1, +hb}:
      FOut{r, hr, ho, hb}

# the walk from inside the window, by where it stopped
def STN.r(k: Bool, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +zw: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(zw), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(zw) : Nat}, +isb: {Sp.is_bytes(zw) == True{} : Bool}, +P: List<&2, U32>, +b: U32, +y2: List<&2, U32>, +hz: {zw == BL.app(P, Con{b, y2}) : List<&2, U32>}, +s: U32, +hp: {U32.to_nat(s) == Pk.lenn(P) : Nat}, +B: Nat, +hzB: {Nat.is_lt(Pk.lenn(zw), 1n+B) == True{} : Bool},
    +hl: {U32.is_lt(s, n) == True{} : Bool}, +hk: {Nat.is_lt(U32.to_nat(Gx3.sq(Gzh.sk_of(Gzh.sk_loop(U32.to_nat(n), Gzh.Sk{H2.AZ(d, zw), s, True{}}, n)))), Pk.lenn(zw)) == k : Bool}) -> FN<H2.AZ(d, zw), s, n, True{}, Con{b, y2}, P, Pk.lenn(zw), B>:
  match k:
    case True{}:
      +hbz = Gf.IBR(zw, P, Con{b, y2}, hz, isb)
      +hr = Equal.trans(Array<U32> & U32, Gzh.skip_nul((H2.AZ(d, zw), s), n, True{}), Gzh.sk_of(Gzh.sk_loop(U32.to_nat(n), Gzh.Sk{H2.AZ(d, zw), s, True{}}, n)), (H2.AZ(d, zw), Gx3.sq(Gzh.sk_of(Gzh.sk_loop(U32.to_nat(n), Gzh.Sk{H2.AZ(d, zw), s, True{}}, n)))), Equal.cong(Bool, Array<U32> & U32, m => Gzh.sk_of(Gzh.sk_loop(U32.to_nat(n), Gzh.Sk{H2.AZ(d, zw), s, m}, n)), U32.is_lt(s, n), True{}, hl), SKP(U32.to_nat(n), d, hd, h2, zw, hL, n, hn, P, Con{b, y2}, hz, hbz, s, hp, True{}, hl))
      +hf = Nt.le.rwb(Pk.lenn(Con{b, y2}), Pk.lenn(zw), U32.to_nat(n), Equal.sym(Nat, U32.to_nat(n), Pk.lenn(zw), hn), LSF(zw, P, Con{b, y2}, hz))
      STN.i(d, zw, n, P, b, y2, s, B, Gx3.sq(Gzh.sk_of(Gzh.sk_loop(U32.to_nat(n), Gzh.Sk{H2.AZ(d, zw), s, True{}}, n))), hr, Gx3.SKB(U32.to_nat(n), d, hd, h2, zw, hL, n, hn, P, b, y2, hz, hbz, s, hp, hf, Gx3.sq(Gzh.sk_of(Gzh.sk_loop(U32.to_nat(n), Gzh.Sk{H2.AZ(d, zw), s, True{}}, n))), {==}, hk))
    case False{}:
      +hbz = Gf.IBR(zw, P, Con{b, y2}, hz, isb)
      +hr = Equal.trans(Array<U32> & U32, Gzh.skip_nul((H2.AZ(d, zw), s), n, True{}), Gzh.sk_of(Gzh.sk_loop(U32.to_nat(n), Gzh.Sk{H2.AZ(d, zw), s, True{}}, n)), (H2.AZ(d, zw), Gx3.sq(Gzh.sk_of(Gzh.sk_loop(U32.to_nat(n), Gzh.Sk{H2.AZ(d, zw), s, True{}}, n)))), Equal.cong(Bool, Array<U32> & U32, m => Gzh.sk_of(Gzh.sk_loop(U32.to_nat(n), Gzh.Sk{H2.AZ(d, zw), s, m}, n)), U32.is_lt(s, n), True{}, hl), SKP(U32.to_nat(n), d, hd, h2, zw, hL, n, hn, P, Con{b, y2}, hz, hbz, s, hp, True{}, hl))
      +hPB = Nt.le.trans(Pk.lenn(P), Pk.lenn(zw), B, H2.LEZ(zw, P, Con{b, y2}, hz), hzB)
      STN.o(d, zw, n, P, b, y2, s, B, Gx3.sq(Gzh.sk_of(Gzh.sk_loop(U32.to_nat(n), Gzh.Sk{H2.AZ(d, zw), s, True{}}, n))), hr, hk, SKM(U32.to_nat(n), d, hd, h2, zw, hL, n, hn, P, Con{b, y2}, hz, hbz, s, hp, True{}, hl, B, hPB, hzB))

# the walk asked for: by whether the window has the field's first byte
def STN.t(y: List<&2, U32>, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +zw: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(zw), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(zw) : Nat}, +isb: {Sp.is_bytes(zw) == True{} : Bool}, +P: List<&2, U32>, +hz: {zw == BL.app(P, y) : List<&2, U32>}, +s: U32, +hp: {U32.to_nat(s) == Pk.lenn(P) : Nat}, +B: Nat, +hzB: {Nat.is_lt(Pk.lenn(zw), 1n+B) == True{} : Bool}, l: Bool, +hl: {U32.is_lt(s, n) == l : Bool}) -> FN<H2.AZ(d, zw), s, n, True{}, y, P, Pk.lenn(zw), B>:
  match y:
    case Nil{}:
      match l:
        case True{}:
          SKM.n(FN<H2.AZ(d, zw), s, n, True{}, Nil{}, P, Pk.lenn(zw), B>, zw, n, hn, P, hz, s, hp, hl)
        case False{}:
          +hPB = Nt.le.trans(Pk.lenn(P), Pk.lenn(zw), B, H2.LEZ(zw, P, Nil{}, hz), hzB)
          +ho = Equal.trans(Bool, Nat.is_lt(U32.to_nat(s), Pk.lenn(zw)), U32.is_lt(s, n), False{}, Equal.trans(Bool, Nat.is_lt(U32.to_nat(s), Pk.lenn(zw)), Nat.is_lt(U32.to_nat(s), U32.to_nat(n)), U32.is_lt(s, n), Equal.cong(Nat, Bool, x => Nat.is_lt(U32.to_nat(s), x), Pk.lenn(zw), U32.to_nat(n), Equal.sym(Nat, U32.to_nat(n), Pk.lenn(zw), hn)), Equal.sym(Bool, U32.is_lt(s, n), Nat.is_lt(U32.to_nat(s), U32.to_nat(n)), Arr.AR.u32.lt(s, n))), hl)
          FOut{s, O3(H2.AZ(d, zw), s, n, hl, True{}), ho, Nt.le.rw(U32.to_nat(s), Pk.lenn(P), B, hp, hPB)}
    case Con{+b, +y2}:
      match l:
        case True{}:
          STN.r(Nat.is_lt(U32.to_nat(Gx3.sq(Gzh.sk_of(Gzh.sk_loop(U32.to_nat(n), Gzh.Sk{H2.AZ(d, zw), s, True{}}, n)))), Pk.lenn(zw)), d, hd, h2, zw, hL, n, hn, isb, P, b, y2, hz, s, hp, B, hzB, hl, {==})
        case False{}:
          +hPB = Nt.le.trans(Pk.lenn(P), Pk.lenn(zw), B, H2.LEZ(zw, P, Con{b, y2}, hz), hzB)
          +ho = Equal.trans(Bool, Nat.is_lt(U32.to_nat(s), Pk.lenn(zw)), U32.is_lt(s, n), False{}, Equal.trans(Bool, Nat.is_lt(U32.to_nat(s), Pk.lenn(zw)), Nat.is_lt(U32.to_nat(s), U32.to_nat(n)), U32.is_lt(s, n), Equal.cong(Nat, Bool, x => Nat.is_lt(U32.to_nat(s), x), Pk.lenn(zw), U32.to_nat(n), Equal.sym(Nat, U32.to_nat(n), Pk.lenn(zw), hn)), Equal.sym(Bool, U32.is_lt(s, n), Nat.is_lt(U32.to_nat(s), U32.to_nat(n)), Arr.AR.u32.lt(s, n))), hl)
          FOut{s, O3(H2.AZ(d, zw), s, n, hl, True{}), ho, Nt.le.rw(U32.to_nat(s), Pk.lenn(P), B, hp, hPB)}

# Exported: FNAME's or FCOMMENT's step from s = |P| (zw = P ++ y), as
# FLG's bit says
def STN(c: Bool, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +zw: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(zw), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(zw) : Nat}, +isb: {Sp.is_bytes(zw) == True{} : Bool}, +P: List<&2, U32>, +y: List<&2, U32>, +hz: {zw == BL.app(P, y) : List<&2, U32>}, +s: U32, +hp: {U32.to_nat(s) == Pk.lenn(P) : Nat}, +B: Nat, +hzB: {Nat.is_lt(Pk.lenn(zw), 1n+B) == True{} : Bool}) -> FN<H2.AZ(d, zw), s, n, c, y, P, Pk.lenn(zw), B>:
  match c:
    case False{}:
      FIn{Nil{}, y, {==}, {==}, s, {==}, Equal.trans(Nat, U32.to_nat(s), Pk.lenn(P), Pk.lenn(BL.app(P, Nil{})), hp, Equal.sym(Nat, Pk.lenn(BL.app(P, Nil{})), Pk.lenn(P), LN0(P)))}
    case True{}:
      STN.t(y, d, hd, h2, zw, hL, n, hn, isb, P, hz, s, hp, B, hzB, U32.is_lt(s, n), {==})
