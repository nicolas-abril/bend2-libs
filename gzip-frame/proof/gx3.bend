# gzip-frame soundness, the header's fields backwards (PROOF-PLAN S6, xgs
# 3): where gch2's SKL walks a NUL-terminated field forward (FNAME,
# FCOMMENT: bytes other than 0, then a 0), SKB takes gzip.bend's sk_loop
# back: a walk from p over the window z = pre ++ b :: y (bytes, packed at
# depth d as gch2's AZ) that stops at a byte q still inside the window
# (q < |z|) read a field nm of SPEC.bend's zstr_ok.go shape, z's bytes
# from p are nm then the rest, and q is p + |nm|. (A walk that stops at
# the window's end found no 0: the reader asks for more input or, at the
# input's end, has a header cut short.)
import Base
import ../SPEC.bend as G
import ../head.bend as Gzh
import ./gch2.bend as H2
import ../../deflate/SPEC.bend as Sp
import ../../byte-words/lists.bend as BL
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/array.bend as Arr

# a walk's end byte
def sq(r: Array<U32> & U32) -> U32:
  (a, q) = r
  q

# z's bytes from J: a NUL-terminated field nm, then post, its end Q
type NB<-zs: List<&2, U32>, -Q: Nat, -J: Nat> is Data:
  NB{nm: List<&2, U32>, post: List<&2, U32>, hs: {zs == BL.app(nm, post) : List<&2, U32>}, hok: {G.zstr_ok.go(nm) == True{} : Bool}, hl: {Nat.add(J, Pk.lenn(nm)) == Q : Nat}}

# Small facts
# -----------

def NOTF(x: Bool, +h: {Bool.not(x) == False{} : Bool}) -> {x == True{} : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      Nt.clash.ft({False{} == True{} : Bool}, Equal.sym(Bool, True{}, False{}, h))

def LTI(x: Nat) -> {Nat.is_lt(x, x) == False{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+(+m):
      LTI(m)

# go of b :: nm from go of nm (nm not empty) and b not 0
def ZSC(+b: U32, nm: List<&2, U32>, +hne: {U32.is_ne(b, 0) == True{} : Bool}, +hok: {G.zstr_ok.go(nm) == True{} : Bool}) -> {G.zstr_ok.go(Con{b, nm}) == True{} : Bool}:
  match nm:
    case Nil{}:
      Nt.clash.ft({G.zstr_ok.go(Con{b, Nil{}}) == True{} : Bool}, hok)
    case Con{+c, +t2}:
      +L2 = List.length(&2, U32, t2)
      +E = G.bytes_eq(List.drop(&2, U32, Con{c, t2}, L2), [0])
      +N = G.all_nonzero(List.take(&2, U32, Con{c, t2}, L2))
      +h1 = Equal.trans(Bool, Bool.and(E, N), Bool.and(G.bytes_eq(List.drop(&2, U32, Con{c, t2}, Nat.sub(L2, 0n)), [0]), G.all_nonzero(List.take(&2, U32, Con{c, t2}, Nat.sub(L2, 0n)))), True{},
        Equal.cong(Nat, Bool, k => Bool.and(G.bytes_eq(List.drop(&2, U32, Con{c, t2}, k), [0]), G.all_nonzero(List.take(&2, U32, Con{c, t2}, k))), L2, Nat.sub(L2, 0n), Equal.sym(Nat, Nat.sub(L2, 0n), L2, Lk.sub0(L2))), hok)
      +hE = Arr.BP.and.l(E, N, h1)
      +hN = Arr.BP.and.r(E, N, h1)
      Equal.trans(Bool, Bool.and(E, Bool.and(U32.is_ne(b, 0), N)), Bool.and(True{}, Bool.and(True{}, N)), True{},
        Equal.trans(Bool, Bool.and(E, Bool.and(U32.is_ne(b, 0), N)), Bool.and(True{}, Bool.and(U32.is_ne(b, 0), N)), Bool.and(True{}, Bool.and(True{}, N)), Equal.cong(Bool, Bool, x => Bool.and(x, Bool.and(U32.is_ne(b, 0), N)), E, True{}, hE),
          Equal.cong(Bool, Bool, x => Bool.and(True{}, Bool.and(x, N)), U32.is_ne(b, 0), True{}, hne)), hN)

# The walk
# --------

# the walk's first step with the byte b read and its two tests known
def SKB.c(c1: Bool, c2: Bool, +f: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat},
    +pre: List<&2, U32>, +b: U32, +y: List<&2, U32>, +hz: {z == BL.app(pre, Con{b, y}) : List<&2, U32>}, +hbz: {Sp.is_bytes(Con{b, y}) == True{} : Bool}, +p: U32, +hp: {U32.to_nat(p) == Pk.lenn(pre) : Nat},
    +hf: {Nat.is_lt(Pk.lenn(Con{b, y}), 1n+1n+f) == True{} : Bool}, +q: U32, +hv: {sq(Gzh.sk_of(Gzh.sk_loop(1n+f, Gzh.Sk{H2.AZ(d, z), p, True{}}, n))) == q : U32}, +hql: {Nat.is_lt(U32.to_nat(q), Pk.lenn(z)) == True{} : Bool},
    +he1: {U32.is_ne(b, 0) == c1 : Bool}, +he2: {U32.is_lt((p + 1 : U32), n) == c2 : Bool}, k: {U32.is_ne(b, 0) == True{} : Bool} -> {U32.to_nat((p + 1 : U32)) == 1n+Pk.lenn(pre) : Nat} -> {sq(Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{H2.AZ(d, z), (p + 1 : U32), True{}}, n))) == q : U32} -> {Nat.is_lt(1n+Pk.lenn(pre), Pk.lenn(z)) == True{} : Bool} -> NB<Con{b, y}, U32.to_nat(q), Pk.lenn(pre)>) -> NB<Con{b, y}, U32.to_nat(q), Pk.lenn(pre)>:
  match c1, c2:
    case False{}, k:
      +J = Pk.lenn(pre)
      +hb0 = Arr.BP.and.l(U32.is_lt(b, 256), Sp.is_bytes(y), hbz)
      +e1 = H2.SKA(d, hd, h2, z, hL, n, f, pre, b, y, hz, p, hp, hb0)
      +hJz = H2.LTP(z, pre, b, y, hz)
      +hp1 = Nt.succ.gen(p, J, hp, Nt.lelt(1n+J, Pk.lenn(z), Arr.C4.Nat.up(32n, 1n), hJz, H2.ZU(d, h2, z, hL)))
      +B1 = Bool.and(U32.is_ne(b, 0), U32.is_lt((p + 1 : U32), n))
      +eS = Equal.trans(Array<U32> & U32, Gzh.sk_of(Gzh.sk_loop(1n+f, Gzh.Sk{H2.AZ(d, z), p, True{}}, n)), Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{H2.AZ(d, z), (p + 1 : U32), B1}, n)), (H2.AZ(d, z), (p + 1 : U32)), e1,
        Equal.trans(Array<U32> & U32, Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{H2.AZ(d, z), (p + 1 : U32), B1}, n)), Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{H2.AZ(d, z), (p + 1 : U32), False{}}, n)), (H2.AZ(d, z), (p + 1 : U32)),
          Equal.cong(Bool, Array<U32> & U32, x => Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{H2.AZ(d, z), (p + 1 : U32), Bool.and(x, U32.is_lt((p + 1 : U32), n))}, n)), U32.is_ne(b, 0), False{}, he1),
          H2.SKF(f, H2.AZ(d, z), (p + 1 : U32), n)))
      +eq = Equal.trans(U32, (p + 1 : U32), sq(Gzh.sk_of(Gzh.sk_loop(1n+f, Gzh.Sk{H2.AZ(d, z), p, True{}}, n))), q, Equal.cong(Array<U32> & U32, U32, r => sq(r), (H2.AZ(d, z), (p + 1 : U32)), Gzh.sk_of(Gzh.sk_loop(1n+f, Gzh.Sk{H2.AZ(d, z), p, True{}}, n)), Equal.sym(Array<U32> & U32, Gzh.sk_of(Gzh.sk_loop(1n+f, Gzh.Sk{H2.AZ(d, z), p, True{}}, n)), (H2.AZ(d, z), (p + 1 : U32)), eS)), hv)
      +hz0 = NOTF(U32.is_eq(b, 0), he1)
      +hok = Equal.cong(Bool, Bool, x => Bool.and(Bool.and(x, True{}), True{}), U32.is_eq(b, 0), True{}, hz0)
      +hl = Equal.trans(Nat, Nat.add(J, 1n), 1n+J, U32.to_nat(q), Nt.add.comm(J, 1n), Equal.trans(Nat, 1n+J, U32.to_nat((p + 1 : U32)), U32.to_nat(q), Equal.sym(Nat, U32.to_nat((p + 1 : U32)), 1n+J, hp1), Equal.cong(U32, Nat, x => U32.to_nat(x), (p + 1 : U32), q, eq)))
      NB{Con{b, Nil{}}, y, {==}, hok, hl}
    case True{}, False{}:
      +J = Pk.lenn(pre)
      +hb0 = Arr.BP.and.l(U32.is_lt(b, 256), Sp.is_bytes(y), hbz)
      +e1 = H2.SKA(d, hd, h2, z, hL, n, f, pre, b, y, hz, p, hp, hb0)
      +hJz = H2.LTP(z, pre, b, y, hz)
      +hp1 = Nt.succ.gen(p, J, hp, Nt.lelt(1n+J, Pk.lenn(z), Arr.C4.Nat.up(32n, 1n), hJz, H2.ZU(d, h2, z, hL)))
      +B1 = Bool.and(U32.is_ne(b, 0), U32.is_lt((p + 1 : U32), n))
      +eB = Equal.trans(Bool, B1, Bool.and(True{}, U32.is_lt((p + 1 : U32), n)), False{}, Equal.cong(Bool, Bool, x => Bool.and(x, U32.is_lt((p + 1 : U32), n)), U32.is_ne(b, 0), True{}, he1), he2)
      +eS = Equal.trans(Array<U32> & U32, Gzh.sk_of(Gzh.sk_loop(1n+f, Gzh.Sk{H2.AZ(d, z), p, True{}}, n)), Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{H2.AZ(d, z), (p + 1 : U32), B1}, n)), (H2.AZ(d, z), (p + 1 : U32)), e1,
        Equal.trans(Array<U32> & U32, Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{H2.AZ(d, z), (p + 1 : U32), B1}, n)), Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{H2.AZ(d, z), (p + 1 : U32), False{}}, n)), (H2.AZ(d, z), (p + 1 : U32)),
          Equal.cong(Bool, Array<U32> & U32, x => Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{H2.AZ(d, z), (p + 1 : U32), x}, n)), B1, False{}, eB),
          H2.SKF(f, H2.AZ(d, z), (p + 1 : U32), n)))
      +eq = Equal.trans(U32, (p + 1 : U32), sq(Gzh.sk_of(Gzh.sk_loop(1n+f, Gzh.Sk{H2.AZ(d, z), p, True{}}, n))), q, Equal.cong(Array<U32> & U32, U32, r => sq(r), (H2.AZ(d, z), (p + 1 : U32)), Gzh.sk_of(Gzh.sk_loop(1n+f, Gzh.Sk{H2.AZ(d, z), p, True{}}, n)), Equal.sym(Array<U32> & U32, Gzh.sk_of(Gzh.sk_loop(1n+f, Gzh.Sk{H2.AZ(d, z), p, True{}}, n)), (H2.AZ(d, z), (p + 1 : U32)), eS)), hv)
      +eQ = Equal.trans(Nat, U32.to_nat(q), U32.to_nat((p + 1 : U32)), 1n+J, Equal.cong(U32, Nat, x => U32.to_nat(x), q, (p + 1 : U32), Equal.sym(U32, (p + 1 : U32), q, eq)), hp1)
      +hno = Equal.trans(Bool, Nat.is_lt(1n+J, Pk.lenn(z)), Nat.is_lt(U32.to_nat((p + 1 : U32)), U32.to_nat(n)), False{},
        Equal.trans(Bool, Nat.is_lt(1n+J, Pk.lenn(z)), Nat.is_lt(U32.to_nat((p + 1 : U32)), Pk.lenn(z)), Nat.is_lt(U32.to_nat((p + 1 : U32)), U32.to_nat(n)), Equal.cong(Nat, Bool, x => Nat.is_lt(x, Pk.lenn(z)), 1n+J, U32.to_nat((p + 1 : U32)), Equal.sym(Nat, U32.to_nat((p + 1 : U32)), 1n+J, hp1)),
          Equal.cong(Nat, Bool, x => Nat.is_lt(U32.to_nat((p + 1 : U32)), x), Pk.lenn(z), U32.to_nat(n), Equal.sym(Nat, U32.to_nat(n), Pk.lenn(z), hn))),
        Equal.trans(Bool, Nat.is_lt(U32.to_nat((p + 1 : U32)), U32.to_nat(n)), U32.is_lt((p + 1 : U32), n), False{}, Equal.sym(Bool, U32.is_lt((p + 1 : U32), n), Nat.is_lt(U32.to_nat((p + 1 : U32)), U32.to_nat(n)), Arr.AR.u32.lt((p + 1 : U32), n)), he2))
      +hyes = Equal.trans(Bool, Nat.is_lt(1n+J, Pk.lenn(z)), Nat.is_lt(U32.to_nat(q), Pk.lenn(z)), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, Pk.lenn(z)), 1n+J, U32.to_nat(q), Equal.sym(Nat, U32.to_nat(q), 1n+J, eQ)), hql)
      Nt.clash.ft(NB<Con{b, y}, U32.to_nat(q), J>, Equal.trans(Bool, False{}, Nat.is_lt(1n+J, Pk.lenn(z)), True{}, Equal.sym(Bool, Nat.is_lt(1n+J, Pk.lenn(z)), False{}, hno), hyes))
    case True{}, True{}:
      +J = Pk.lenn(pre)
      +hb0 = Arr.BP.and.l(U32.is_lt(b, 256), Sp.is_bytes(y), hbz)
      +e1 = H2.SKA(d, hd, h2, z, hL, n, f, pre, b, y, hz, p, hp, hb0)
      +hJz = H2.LTP(z, pre, b, y, hz)
      +hp1 = Nt.succ.gen(p, J, hp, Nt.lelt(1n+J, Pk.lenn(z), Arr.C4.Nat.up(32n, 1n), hJz, H2.ZU(d, h2, z, hL)))
      +B1 = Bool.and(U32.is_ne(b, 0), U32.is_lt((p + 1 : U32), n))
      +eB = Equal.trans(Bool, B1, Bool.and(True{}, U32.is_lt((p + 1 : U32), n)), True{}, Equal.cong(Bool, Bool, x => Bool.and(x, U32.is_lt((p + 1 : U32), n)), U32.is_ne(b, 0), True{}, he1), he2)
      +eS = Equal.trans(Array<U32> & U32, Gzh.sk_of(Gzh.sk_loop(1n+f, Gzh.Sk{H2.AZ(d, z), p, True{}}, n)), Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{H2.AZ(d, z), (p + 1 : U32), B1}, n)), Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{H2.AZ(d, z), (p + 1 : U32), True{}}, n)), e1,
        Equal.cong(Bool, Array<U32> & U32, x => Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{H2.AZ(d, z), (p + 1 : U32), x}, n)), B1, True{}, eB))
      +hv2 = Equal.trans(U32, sq(Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{H2.AZ(d, z), (p + 1 : U32), True{}}, n))), sq(Gzh.sk_of(Gzh.sk_loop(1n+f, Gzh.Sk{H2.AZ(d, z), p, True{}}, n))), q, Equal.cong(Array<U32> & U32, U32, r => sq(r), Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{H2.AZ(d, z), (p + 1 : U32), True{}}, n)), Gzh.sk_of(Gzh.sk_loop(1n+f, Gzh.Sk{H2.AZ(d, z), p, True{}}, n)), Equal.sym(Array<U32> & U32, Gzh.sk_of(Gzh.sk_loop(1n+f, Gzh.Sk{H2.AZ(d, z), p, True{}}, n)), Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{H2.AZ(d, z), (p + 1 : U32), True{}}, n)), eS)), hv)
      +hgo = Equal.trans(Bool, Nat.is_lt(1n+J, Pk.lenn(z)), Nat.is_lt(U32.to_nat((p + 1 : U32)), U32.to_nat(n)), True{},
        Equal.trans(Bool, Nat.is_lt(1n+J, Pk.lenn(z)), Nat.is_lt(U32.to_nat((p + 1 : U32)), Pk.lenn(z)), Nat.is_lt(U32.to_nat((p + 1 : U32)), U32.to_nat(n)), Equal.cong(Nat, Bool, x => Nat.is_lt(x, Pk.lenn(z)), 1n+J, U32.to_nat((p + 1 : U32)), Equal.sym(Nat, U32.to_nat((p + 1 : U32)), 1n+J, hp1)),
          Equal.cong(Nat, Bool, x => Nat.is_lt(U32.to_nat((p + 1 : U32)), x), Pk.lenn(z), U32.to_nat(n), Equal.sym(Nat, U32.to_nat(n), Pk.lenn(z), hn))),
        Equal.trans(Bool, Nat.is_lt(U32.to_nat((p + 1 : U32)), U32.to_nat(n)), U32.is_lt((p + 1 : U32), n), True{}, Equal.sym(Bool, U32.is_lt((p + 1 : U32), n), Nat.is_lt(U32.to_nat((p + 1 : U32)), U32.to_nat(n)), Arr.AR.u32.lt((p + 1 : U32), n)), he2))
      k(he1, hp1, hv2, hgo)

# the field one byte longer: b (not 0) before it
def SKB.w(+pre: List<&2, U32>, +b: U32, +c: U32, +y2: List<&2, U32>, +q: U32, +he1: {U32.is_ne(b, 0) == True{} : Bool}, r: NB<Con{c, y2}, U32.to_nat(q), Pk.lenn(BL.app(pre, [b]))>) -> NB<Con{b, Con{c, y2}}, U32.to_nat(q), Pk.lenn(pre)>:
  match r:
    case NB{+nm, +post, +hs, +hok, +hl}:
      +J = Pk.lenn(pre)
      +P1 = BL.app(pre, [b])
      +hl2 = Equal.trans(Nat, Nat.add(J, 1n+Pk.lenn(nm)), Nat.add(Pk.lenn(P1), Pk.lenn(nm)), U32.to_nat(q),
        Equal.sym(Nat, Nat.add(Pk.lenn(P1), Pk.lenn(nm)), Nat.add(J, 1n+Pk.lenn(nm)), Equal.trans(Nat, Nat.add(Pk.lenn(P1), Pk.lenn(nm)), Nat.add(Nat.add(J, 1n), Pk.lenn(nm)), Nat.add(J, 1n+Pk.lenn(nm)),
          Equal.cong(Nat, Nat, x => Nat.add(x, Pk.lenn(nm)), Pk.lenn(P1), Nat.add(J, 1n), Lk.lenn.app(pre, [b])), Arr.C4.Nat.add_assoc(J, 1n, Pk.lenn(nm)))), hl)
      NB{Con{b, nm}, post, Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{b, l}, Con{c, y2}, BL.app(nm, post), hs), ZSC(b, nm, he1, hok), hl2}

# b the window's last byte: p + 1 is not inside the window
def SKB.n(+z: List<&2, U32>, +pre: List<&2, U32>, +b: U32, +q: U32, +hz: {z == BL.app(pre, Con{b, Nil{}}) : List<&2, U32>}, +hgo: {Nat.is_lt(1n+Pk.lenn(pre), Pk.lenn(z)) == True{} : Bool}) -> NB<Con{b, Nil{}}, U32.to_nat(q), Pk.lenn(pre)>:
  +J = Pk.lenn(pre)
  +P1 = BL.app(pre, [b])
  +eP1 = Equal.trans(Nat, Pk.lenn(P1), Nat.add(J, 1n), 1n+J, Lk.lenn.app(pre, [b]), Nt.add.comm(J, 1n))
  +ez = Equal.trans(Nat, Pk.lenn(z), Pk.lenn(P1), 1n+J, Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), z, P1, hz), eP1)
  Nt.clash.ft(NB<Con{b, Nil{}}, U32.to_nat(q), J>, Equal.trans(Bool, False{}, Nat.is_lt(1n+J, 1n+J), True{}, Equal.sym(Bool, Nat.is_lt(1n+J, 1n+J), False{}, LTI(1n+J)),
    Equal.trans(Bool, Nat.is_lt(1n+J, 1n+J), Nat.is_lt(1n+J, Pk.lenn(z)), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(1n+J, x), 1n+J, Pk.lenn(z), Equal.sym(Nat, Pk.lenn(z), 1n+J, ez)), hgo)))

# Exported: the walk from p (inside the window: b the byte there) over a
# window of bytes, stopped at q inside the window: z's bytes from p are a
# NUL-terminated field nm (zstr_ok.go) then the rest, q = p + |nm|
def SKB(fuel: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat},
    +pre: List<&2, U32>, +b: U32, +y: List<&2, U32>, +hz: {z == BL.app(pre, Con{b, y}) : List<&2, U32>}, +hbz: {Sp.is_bytes(Con{b, y}) == True{} : Bool}, +p: U32, +hp: {U32.to_nat(p) == Pk.lenn(pre) : Nat},
    +hf: {Nat.is_lt(Pk.lenn(Con{b, y}), 1n+fuel) == True{} : Bool}, +q: U32, +hv: {sq(Gzh.sk_of(Gzh.sk_loop(fuel, Gzh.Sk{H2.AZ(d, z), p, True{}}, n))) == q : U32}, +hql: {Nat.is_lt(U32.to_nat(q), Pk.lenn(z)) == True{} : Bool}) -> NB<Con{b, y}, U32.to_nat(q), Pk.lenn(pre)>:
  match fuel:
    case 0n:
      Nt.lt0.no(NB<Con{b, y}, U32.to_nat(q), Pk.lenn(pre)>, Pk.lenn(y), hf)
    case 1n+(+f):
      match y:
        case Nil{}:
          SKB.c(U32.is_ne(b, 0), U32.is_lt((p + 1 : U32), n), f, d, hd, h2, z, hL, n, hn, pre, b, Nil{}, hz, hbz, p, hp, hf, q, hv, hql, {==}, {==}, e1 => ep => ev => eg => SKB.n(z, pre, b, q, hz, eg))
        case Con{+c, +y2}:
          +J = Pk.lenn(pre)
          +P1 = BL.app(pre, [b])
          +eP1 = Equal.trans(Nat, Pk.lenn(P1), Nat.add(J, 1n), 1n+J, Lk.lenn.app(pre, [b]), Nt.add.comm(J, 1n))
          +hz1 = Equal.trans(List<&2, U32>, z, BL.app(pre, BL.app([b], Con{c, y2})), BL.app(P1, Con{c, y2}), hz, Equal.sym(List<&2, U32>, BL.app(P1, Con{c, y2}), BL.app(pre, BL.app([b], Con{c, y2})), Lk.app.assoc(pre, [b], Con{c, y2})))
          +hbt = Arr.BP.and.r(U32.is_lt(b, 256), Sp.is_bytes(Con{c, y2}), hbz)
          SKB.c(U32.is_ne(b, 0), U32.is_lt((p + 1 : U32), n), f, d, hd, h2, z, hL, n, hn, pre, b, Con{c, y2}, hz, hbz, p, hp, hf, q, hv, hql, {==}, {==},
            e1 => ep => ev => eg => SKB.w(pre, b, c, y2, q, e1, SKB(f, d, hd, h2, z, hL, n, hn, P1, c, y2, hz1, hbt, (p + 1 : U32), Equal.trans(Nat, U32.to_nat((p + 1 : U32)), 1n+J, Pk.lenn(P1), ep, Equal.sym(Nat, Pk.lenn(P1), 1n+J, eP1)), hf, q, ev, hql)))
