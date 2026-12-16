# SPEC.bend's parses are unique (soundness plan S0, xsd 3): list facts, and
# a field (Bits), a codeword (Sym) or a run of fields (Fields) read from
# bits reads one value and leaves one rest. Each lemma takes two parses,
# of bits b1 and b2 that agree once extended (b1 ++ y1 == b2 ++ y2), and
# says the values agree and so do the rests, extended the same way: a
# parse inside a longer one compares with one of the whole. A codeword is
# unique because canonical codes of a usable code (code_ok, at most 512
# lengths) are a prefix code: the code of the shorter of two symbols read
# from the same bits would be below the walk's Wd at its length (hmath's
# code.lt.W), which hdec's NOHIT rules out, and two codes of one length
# that are equal have one rank, which htab's symbol table maps to one
# symbol.
import Base
import ../SPEC.bend as Sp
import ./spec.bend as S
import ./hbits.bend as Hi
import ./hufflens.bend as Hl
import ./hblock.bend as Hb
import ./cs1.bend as C1
import ./cs2.bend as C2
import ./cs3.bend as C3
import ./cs4.bend as C4
import ./hdec.bend as Hd
import ./hmath.bend as H
import ./htab.bend as T
import ./rbits.bend as RB
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

# Pairs of facts
# --------------

def fst(-A: Data, -B: Data, +p: Sigma<&2, &2, A, _ => B>) -> A:
  match p:
    case (+a, +b):
      a

def snd(-A: Data, -B: Data, +p: Sigma<&2, &2, A, _ => B>) -> B:
  match p:
    case (+a, +b):
      b

# Lists
# -----

def assoc(-A: Data, +xs: List<&2, A>, +ys: List<&2, A>, +zs: List<&2, A>) -> {List.append(&2, A, List.append(&2, A, xs, ys), zs) == List.append(&2, A, xs, List.append(&2, A, ys, zs)) : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      %assoc(A, t, ys, zs) : {Con{h, List.append(&2, A, List.append(&2, A, t, ys), zs)} == Con{h, _} : List<&2, A>}
      {==}

def len.app(-A: Data, +xs: List<&2, A>, +ys: List<&2, A>) -> {List.length(&2, A, List.append(&2, A, xs, ys)) == Nat.add(List.length(&2, A, xs), List.length(&2, A, ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      %len.app(A, t, ys) : {1n+List.length(&2, A, List.append(&2, A, t, ys)) == 1n+_ : Nat}
      {==}

def app.nil(-A: Data, +xs: List<&2, A>) -> {List.append(&2, A, xs, []) == xs : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      %app.nil(A, t) : {Con{h, List.append(&2, A, t, [])} == Con{h, _} : List<&2, A>}
      {==}

def hd(-A: Data, +d: A, +xs: List<&2, A>) -> A:
  match xs:
    case Nil{}:
      d
    case Con{+h, +t}:
      h

def tl(-A: Data, +xs: List<&2, A>) -> List<&2, A>:
  match xs:
    case Nil{}:
      []
    case Con{+h, +t}:
      t

def con.eq(-A: Data, +h: A, +h2: A, +t: List<&2, A>, +t2: List<&2, A>, +eh: {h == h2 : A}, +et: {t == t2 : List<&2, A>}) -> {Con{h, t} == Con{h2, t2} : List<&2, A>}:
  %eh : {Con{h, t} == Con{_, t2} : List<&2, A>}
  %et : {Con{h, t} == Con{h, _} : List<&2, A>}
  {==}

def con.hd(-A: Data, +h: A, +h2: A, +t: List<&2, A>, +t2: List<&2, A>, +e: {Con{h, t} == Con{h2, t2} : List<&2, A>}) -> {h == h2 : A}:
  Equal.cong(List<&2, A>, A, l => hd(A, h, l), Con{h, t}, Con{h2, t2}, e)

def con.tl(-A: Data, +h: A, +h2: A, +t: List<&2, A>, +t2: List<&2, A>, +e: {Con{h, t} == Con{h2, t2} : List<&2, A>}) -> {t == t2 : List<&2, A>}:
  Equal.cong(List<&2, A>, List<&2, A>, l => tl(A, l), Con{h, t}, Con{h2, t2}, e)

# a list is not a longer one
def con.nil(-A: Data, -T: Type, +h: A, +t: List<&2, A>, +e: {Con{h, t} == [] : List<&2, A>}) -> T:
  Nt.clash0(T, List.length(&2, A, t), Equal.cong(List<&2, A>, Nat, l => List.length(&2, A, l), [], Con{h, t}, Equal.sym(List<&2, A>, Con{h, t}, [], e)))

def succ.inj(+a: Nat, +b: Nat, +e: {1n+a == 1n+b : Nat}) -> {a == b : Nat}:
  Equal.cong(Nat, Nat, n => RB.npred(n), 1n+a, 1n+b, e)

def add.cancel(+a: Nat, +b: Nat, +c: Nat, +e: {Nat.add(a, b) == Nat.add(a, c) : Nat}) -> {b == c : Nat}:
  match a:
    case 0n:
      e
    case 1n+(+p):
      add.cancel(p, b, c, succ.inj(Nat.add(p, b), Nat.add(p, c), e))

# two splits of one list, the first parts of one length: the parts agree
def cancel(-A: Data, +a: List<&2, A>, +b: List<&2, A>, +c: List<&2, A>, +d: List<&2, A>, +hl: {List.length(&2, A, a) == List.length(&2, A, c) : Nat}, +e: {List.append(&2, A, a, b) == List.append(&2, A, c, d) : List<&2, A>}) -> Sigma<&2, &2, {a == c : List<&2, A>}, _ => {b == d : List<&2, A>}>:
  match a c:
    case Nil{} Nil{}:
      ({==}, e)
    case Nil{} Con{+h, +t}:
      Nt.clash0(Sigma<&2, &2, {[] == Con{h, t} : List<&2, A>}, _ => {b == d : List<&2, A>}>, List.length(&2, A, t), hl)
    case Con{+h, +t} Nil{}:
      Nt.clash0(Sigma<&2, &2, {Con{h, t} == [] : List<&2, A>}, _ => {b == d : List<&2, A>}>, List.length(&2, A, t), Equal.sym(Nat, 1n+List.length(&2, A, t), 0n, hl))
    case Con{+h, +t} Con{+h2, +t2}:
      +eh = con.hd(A, h, h2, List.append(&2, A, t, b), List.append(&2, A, t2, d), e)
      +et = con.tl(A, h, h2, List.append(&2, A, t, b), List.append(&2, A, t2, d), e)
      +r = cancel(A, t, b, t2, d, succ.inj(List.length(&2, A, t), List.length(&2, A, t2), hl), et)
      +e1 = fst({t == t2 : List<&2, A>}, {b == d : List<&2, A>}, r)
      (con.eq(A, h, h2, t, t2, eh, e1), snd({t == t2 : List<&2, A>}, {b == d : List<&2, A>}, r))

# ... the second parts of one length
def cancel.r(-A: Data, +a: List<&2, A>, +b: List<&2, A>, +c: List<&2, A>, +d: List<&2, A>, +hl: {List.length(&2, A, b) == List.length(&2, A, d) : Nat}, +e: {List.append(&2, A, a, b) == List.append(&2, A, c, d) : List<&2, A>}) -> Sigma<&2, &2, {a == c : List<&2, A>}, _ => {b == d : List<&2, A>}>:
  +L = Equal.trans(Nat, Nat.add(List.length(&2, A, a), List.length(&2, A, b)), List.length(&2, A, List.append(&2, A, a, b)), Nat.add(List.length(&2, A, c), List.length(&2, A, d)),
    Equal.sym(Nat, List.length(&2, A, List.append(&2, A, a, b)), Nat.add(List.length(&2, A, a), List.length(&2, A, b)), len.app(A, a, b)),
    Equal.trans(Nat, List.length(&2, A, List.append(&2, A, a, b)), List.length(&2, A, List.append(&2, A, c, d)), Nat.add(List.length(&2, A, c), List.length(&2, A, d)),
      Equal.cong(List<&2, A>, Nat, l => List.length(&2, A, l), List.append(&2, A, a, b), List.append(&2, A, c, d), e), len.app(A, c, d)))
  +L2 = Equal.trans(Nat, Nat.add(List.length(&2, A, b), List.length(&2, A, a)), Nat.add(List.length(&2, A, a), List.length(&2, A, b)), Nat.add(List.length(&2, A, b), List.length(&2, A, c)),
    Nt.add.comm(List.length(&2, A, b), List.length(&2, A, a)),
    Equal.trans(Nat, Nat.add(List.length(&2, A, a), List.length(&2, A, b)), Nat.add(List.length(&2, A, c), List.length(&2, A, d)), Nat.add(List.length(&2, A, b), List.length(&2, A, c)), L,
      Equal.trans(Nat, Nat.add(List.length(&2, A, c), List.length(&2, A, d)), Nat.add(List.length(&2, A, c), List.length(&2, A, b)), Nat.add(List.length(&2, A, b), List.length(&2, A, c)),
        Equal.cong(Nat, Nat, n => Nat.add(List.length(&2, A, c), n), List.length(&2, A, d), List.length(&2, A, b), Equal.sym(Nat, List.length(&2, A, b), List.length(&2, A, d), hl)),
        Nt.add.comm(List.length(&2, A, c), List.length(&2, A, b)))))
  cancel(A, a, b, c, d, add.cancel(List.length(&2, A, b), List.length(&2, A, a), List.length(&2, A, c), L2), e)

# b == ex ++ r: b ++ y == ex ++ (r ++ y)
def ext(-A: Data, +b: List<&2, A>, +ex: List<&2, A>, +r: List<&2, A>, +y: List<&2, A>, +hb: {b == List.append(&2, A, ex, r) : List<&2, A>}) -> {List.append(&2, A, b, y) == List.append(&2, A, ex, List.append(&2, A, r, y)) : List<&2, A>}:
  %Equal.sym(List<&2, A>, b, List.append(&2, A, ex, r), hb) : {List.append(&2, A, _, y) == List.append(&2, A, ex, List.append(&2, A, r, y)) : List<&2, A>}
  assoc(A, ex, r, y)

# two parses' pieces: b1 == ex1 ++ r1, b2 == ex2 ++ r2, b1 ++ y1 == b2 ++ y2
def ext2(-A: Data, +b1: List<&2, A>, +ex1: List<&2, A>, +r1: List<&2, A>, +y1: List<&2, A>, +hb1: {b1 == List.append(&2, A, ex1, r1) : List<&2, A>}, +b2: List<&2, A>, +ex2: List<&2, A>, +r2: List<&2, A>, +y2: List<&2, A>, +hb2: {b2 == List.append(&2, A, ex2, r2) : List<&2, A>}, +e: {List.append(&2, A, b1, y1) == List.append(&2, A, b2, y2) : List<&2, A>}) -> {List.append(&2, A, ex1, List.append(&2, A, r1, y1)) == List.append(&2, A, ex2, List.append(&2, A, r2, y2)) : List<&2, A>}:
  Equal.trans(List<&2, A>, List.append(&2, A, ex1, List.append(&2, A, r1, y1)), List.append(&2, A, b1, y1), List.append(&2, A, ex2, List.append(&2, A, r2, y2)),
    Equal.sym(List<&2, A>, List.append(&2, A, b1, y1), List.append(&2, A, ex1, List.append(&2, A, r1, y1)), ext(A, b1, ex1, r1, y1, hb1)),
    Equal.trans(List<&2, A>, List.append(&2, A, b1, y1), List.append(&2, A, b2, y2), List.append(&2, A, ex2, List.append(&2, A, r2, y2)), e, ext(A, b2, ex2, r2, y2, hb2)))

# Bits
# ----

def bits.u(+n1: Nat, +n2: Nat, +en: {n1 == n2 : Nat}, +b1: List<&2, Bool>, +v1: U32, +r1: List<&2, Bool>, +f1: Sp.Bits<n1, b1, v1, r1>, +b2: List<&2, Bool>, +v2: U32, +r2: List<&2, Bool>, +f2: Sp.Bits<n2, b2, v2, r2>, +y1: List<&2, Bool>, +y2: List<&2, Bool>, +e: {List.append(&2, Bool, b1, y1) == List.append(&2, Bool, b2, y2) : List<&2, Bool>}) -> Sigma<&2, &2, {v1 == v2 : U32}, _ => {List.append(&2, Bool, r1, y1) == List.append(&2, Bool, r2, y2) : List<&2, Bool>}>:
  match f1:
    case Sp.Bits{+ex1, +hn1, +hb1, +hv1}:
      match f2:
        case Sp.Bits{+ex2, +hn2, +hb2, +hv2}:
          +E = ext2(Bool, b1, ex1, r1, y1, hb1, b2, ex2, r2, y2, hb2, e)
          +hl = Equal.trans(Nat, List.length(&2, Bool, ex1), n1, List.length(&2, Bool, ex2), hn1, Equal.trans(Nat, n1, n2, List.length(&2, Bool, ex2), en, Equal.sym(Nat, List.length(&2, Bool, ex2), n2, hn2)))
          +c = cancel(Bool, ex1, List.append(&2, Bool, r1, y1), ex2, List.append(&2, Bool, r2, y2), hl, E)
          +ee = fst({ex1 == ex2 : List<&2, Bool>}, {List.append(&2, Bool, r1, y1) == List.append(&2, Bool, r2, y2) : List<&2, Bool>}, c)
          +ev = Equal.trans(U32, v1, Sp.lsb(ex1), v2, Equal.sym(U32, Sp.lsb(ex1), v1, hv1), Equal.trans(U32, Sp.lsb(ex1), Sp.lsb(ex2), v2, Equal.cong(List<&2, Bool>, U32, l => Sp.lsb(l), ex1, ex2, ee), hv2))
          (ev, snd({ex1 == ex2 : List<&2, Bool>}, {List.append(&2, Bool, r1, y1) == List.append(&2, Bool, r2, y2) : List<&2, Bool>}, c))

# ... and a field's bits are as many as it says
def bits.len(+n: Nat, +b: List<&2, Bool>, +v: U32, +r: List<&2, Bool>, +f: Sp.Bits<n, b, v, r>) -> {List.length(&2, Bool, b) == Nat.add(n, List.length(&2, Bool, r)) : Nat}:
  match f:
    case Sp.Bits{+ex, +hn, +hb, +hv}:
      %Equal.sym(List<&2, Bool>, b, List.append(&2, Bool, ex, r), hb) : {List.length(&2, Bool, _) == Nat.add(n, List.length(&2, Bool, r)) : Nat}
      %hn : {List.length(&2, Bool, List.append(&2, Bool, ex, r)) == Nat.add(_, List.length(&2, Bool, r)) : Nat}
      len.app(Bool, ex, r)

# Codewords
# ---------

# 1 + a <= b is a < b
def le.s(+a: Nat, +b: Nat) -> {Nat.is_le(1n+a, b) == Nat.is_lt(a, b) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 1n+(+p) 0n:
      {==}
    case 0n 1n+(+q):
      match q:
        case 0n:
          {==}
        case 1n+(+r):
          {==}
    case 1n+(+p) 1n+(+q):
      le.s(p, q)

# the trichotomy of two Nats, with the gap
type Tri<-a: Nat, -b: Nat> is Data:
  TEq{e: {a == b : Nat}}
  TLt{k: Nat, e: {b == Nat.add(k, 1n+a) : Nat}}
  TGt{k: Nat, e: {a == Nat.add(k, 1n+b) : Nat}}

def a1(+k: Nat) -> {1n+k == Nat.add(k, 1n) : Nat}:
  Equal.sym(Nat, Nat.add(k, 1n), 1n+k, Arr.BP.add.one(k))

def a2(+k: Nat, +a: Nat) -> {1n+Nat.add(k, 1n+a) == Nat.add(k, 2n+a) : Nat}:
  Equal.sym(Nat, Nat.add(k, 2n+a), 1n+Nat.add(k, 1n+a), Arr.C4.Nat.add_succ(k, 1n+a))

def tri.s(+p: Nat, +q: Nat, +t: Tri<p, q>) -> Tri<1n+p, 1n+q>:
  match t:
    case TEq{+e}:
      TEq{Equal.cong(Nat, Nat, n => 1n+n, p, q, e)}
    case TLt{+k, +e}:
      TLt{k, Equal.trans(Nat, 1n+q, 1n+Nat.add(k, 1n+p), Nat.add(k, 2n+p), Equal.cong(Nat, Nat, n => 1n+n, q, Nat.add(k, 1n+p), e), a2(k, p))}
    case TGt{+k, +e}:
      TGt{k, Equal.trans(Nat, 1n+p, 1n+Nat.add(k, 1n+q), Nat.add(k, 2n+q), Equal.cong(Nat, Nat, n => 1n+n, p, Nat.add(k, 1n+q), e), a2(k, q))}

def tri(+a: Nat, +b: Nat) -> Tri<a, b>:
  match a b:
    case 0n 0n:
      TEq{{==}}
    case 0n 1n+(+q):
      TLt{q, a1(q)}
    case 1n+(+p) 0n:
      TGt{p, a1(p)}
    case 1n+(+p) 1n+(+q):
      tri.s(p, q, tri(p, q))

# s's code first, then R: the bits of their value read it (n = |code| + |R|)
def lsbB(+l: List<&2, Nat>, +n: Nat, +R: List<&2, Bool>, +K: Nat, +hL: {S.nth(l, n) == 1n+K : Nat}) -> {Hi.lsb(Nat.add(1n+K, S.blen(R)), S.val(S.app(S.hbits(l, n), R))) == S.app(S.msb(1n+K, S.hcode(l, n)), R) : List<&2, Bool>}:
  +B = S.app(S.hbits(l, n), R)
  +e2 = Equal.trans(Nat, S.blen(B), Nat.add(S.blen(S.hbits(l, n)), S.blen(R)), Nat.add(S.nth(l, n), S.blen(R)), RB.app.len(S.hbits(l, n), R),
    Equal.cong(Nat, Nat, z => Nat.add(z, S.blen(R)), S.blen(S.hbits(l, n)), S.nth(l, n), Hd.blen.msb(S.nth(l, n), S.hcode(l, n))))
  %hL : {Hi.lsb(Nat.add(_, S.blen(R)), S.val(B)) == S.app(S.msb(_, S.hcode(l, n)), R) : List<&2, Bool>}
  %e2 : {Hi.lsb(_, S.val(B)) == B : List<&2, Bool>}
  C1.lsb.val(B)

def hcode.k(+l: List<&2, Nat>, +n: Nat, +K: Nat, +hL: {S.nth(l, n) == 1n+K : Nat}) -> {S.hcode(l, n) == Nat.add(S.hfirst(l, 1n+K), S.hcnt(l, n, 1n+K)) : Nat}:
  %hL : {S.hcode(l, n) == Nat.add(S.hfirst(l, _), S.hcnt(l, n, _)) : Nat}
  {==}

# a shorter symbol a and a longer one b cannot both be read from X
def no.lt(+l: List<&2, Nat>, +na: Nat, +Ka: Nat, +hsa: {Nat.is_lt(na, S.lenl(l)) == True{} : Bool}, +hLa: {S.nth(l, na) == 1n+Ka : Nat}, +nb: Nat, +Kb: Nat, +hLb: {S.nth(l, nb) == 1n+Kb : Nat}, +k: Nat, +eK: {Kb == Nat.add(k, 1n+Ka) : Nat}, +X: Nat, +rva: {Hd.rv(1n+Ka, X) == S.hcode(l, na) : Nat}, +rvb: {Hd.rv(1n+Kb, X) == S.hcode(l, nb) : Nat}) -> {False{} == True{} : Bool}:
  +hL = Equal.trans(Nat, S.nth(l, nb), 1n+Kb, 1n+Nat.add(k, 1n+Ka), hLb, Equal.cong(Nat, Nat, z => 1n+z, Kb, Nat.add(k, 1n+Ka), eK))
  +hc = Equal.trans(Nat, Hd.rv(1n+Nat.add(k, 1n+Ka), X), Hd.rv(1n+Kb, X), S.hcode(l, nb), Equal.cong(Nat, Nat, z => Hd.rv(1n+z, X), Nat.add(k, 1n+Ka), Kb, Equal.sym(Nat, Kb, Nat.add(k, 1n+Ka), eK)), rvb)
  +nh = Hd.NOHIT(l, nb, k, 1n+Ka, X, hL, hc)
  +cw = H.code.lt.W(l, na, Ka, hsa, hLa)
  +t = Equal.trans(Bool, Nat.is_lt(Hd.rv(1n+Ka, X), H.Wd(l, 1n+Ka)), Nat.is_lt(S.hcode(l, na), H.Wd(l, 1n+Ka)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, H.Wd(l, 1n+Ka)), Hd.rv(1n+Ka, X), S.hcode(l, na), rva), cw)
  Equal.trans(Bool, False{}, Nat.is_lt(Hd.rv(1n+Ka, X), H.Wd(l, 1n+Ka)), True{}, Equal.sym(Bool, Nat.is_lt(Hd.rv(1n+Ka, X), H.Wd(l, 1n+Ka)), False{}, nh), t)

# two symbols of one length read from X are one
def same.k(+l: List<&2, Nat>, +hl: {S.all_le15(l) == True{} : Bool}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +n1: Nat, +K1: Nat, +hs1: {Nat.is_lt(n1, S.lenl(l)) == True{} : Bool}, +hL1: {S.nth(l, n1) == 1n+K1 : Nat}, +n2: Nat, +K2: Nat, +hs2: {Nat.is_lt(n2, S.lenl(l)) == True{} : Bool}, +hL2: {S.nth(l, n2) == 1n+K2 : Nat}, +eK: {K1 == K2 : Nat}, +X: Nat, +rv1: {Hd.rv(1n+K1, X) == S.hcode(l, n1) : Nat}, +rv2: {Hd.rv(1n+K2, X) == S.hcode(l, n2) : Nat}) -> {n1 == n2 : Nat}:
  +hL2b = Equal.trans(Nat, S.nth(l, n2), 1n+K2, 1n+K1, hL2, Equal.cong(Nat, Nat, z => 1n+z, K2, K1, Equal.sym(Nat, K1, K2, eK)))
  +ec = Equal.trans(Nat, S.hcode(l, n1), Hd.rv(1n+K1, X), S.hcode(l, n2), Equal.sym(Nat, Hd.rv(1n+K1, X), S.hcode(l, n1), rv1),
    Equal.trans(Nat, Hd.rv(1n+K1, X), Hd.rv(1n+K2, X), S.hcode(l, n2), Equal.cong(Nat, Nat, z => Hd.rv(1n+z, X), K1, K2, eK), rv2))
  +F = S.hfirst(l, 1n+K1)
  +ea = Equal.trans(Nat, Nat.add(F, S.hcnt(l, n1, 1n+K1)), S.hcode(l, n1), Nat.add(F, S.hcnt(l, n2, 1n+K1)), Equal.sym(Nat, S.hcode(l, n1), Nat.add(F, S.hcnt(l, n1, 1n+K1)), hcode.k(l, n1, K1, hL1)),
    Equal.trans(Nat, S.hcode(l, n1), S.hcode(l, n2), Nat.add(F, S.hcnt(l, n2, 1n+K1)), ec, hcode.k(l, n2, K1, hL2b)))
  +er = add.cancel(F, S.hcnt(l, n1, 1n+K1), S.hcnt(l, n2, 1n+K1), ea)
  +w1 = T.HW.sym(l, hl, h9, n1, hs1, K1, hL1)
  +w2 = T.HW.sym(l, hl, h9, n2, hs2, K1, hL2b)
  Equal.trans(Nat, n1, U32.to_nat(Arr.AR.A.at(9n, T.SY(l), Nat.add(Hd.osc(l, 1n+K1), S.hcnt(l, n1, 1n+K1)))), n2, Equal.sym(Nat, U32.to_nat(Arr.AR.A.at(9n, T.SY(l), Nat.add(Hd.osc(l, 1n+K1), S.hcnt(l, n1, 1n+K1)))), n1, w1),
    Equal.trans(Nat, U32.to_nat(Arr.AR.A.at(9n, T.SY(l), Nat.add(Hd.osc(l, 1n+K1), S.hcnt(l, n1, 1n+K1)))), U32.to_nat(Arr.AR.A.at(9n, T.SY(l), Nat.add(Hd.osc(l, 1n+K1), S.hcnt(l, n2, 1n+K1)))), n2, Equal.cong(Nat, Nat, z => U32.to_nat(Arr.AR.A.at(9n, T.SY(l), Nat.add(Hd.osc(l, 1n+K1), z))), S.hcnt(l, n1, 1n+K1), S.hcnt(l, n2, 1n+K1), er), w2))

def sym.core.t(+l: List<&2, Nat>, +n1: Nat, +R1: List<&2, Bool>, +n2: Nat, +R2: List<&2, Bool>, +en: {n1 == n2 : Nat}, +e: {S.app(S.hbits(l, n1), R1) == S.app(S.hbits(l, n2), R2) : List<&2, Bool>}) -> Sigma<&2, &2, {n1 == n2 : Nat}, _ => {R1 == R2 : List<&2, Bool>}>:
  +hb = Equal.cong(Nat, List<&2, Bool>, z => S.hbits(l, z), n1, n2, en)
  +hl = Equal.cong(List<&2, Bool>, Nat, z => S.blen(z), S.hbits(l, n1), S.hbits(l, n2), hb)
  (en, RB.cancel.r(S.hbits(l, n1), R1, S.hbits(l, n2), R2, hl, e))

def sym.tri(+l: List<&2, Nat>, +a15: {S.all_le15(l) == True{} : Bool}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +n1: Nat, +K1: Nat, +hs1: {Nat.is_lt(n1, S.lenl(l)) == True{} : Bool}, +hL1: {S.nth(l, n1) == 1n+K1 : Nat}, +R1: List<&2, Bool>, +n2: Nat, +K2: Nat, +hs2: {Nat.is_lt(n2, S.lenl(l)) == True{} : Bool}, +hL2: {S.nth(l, n2) == 1n+K2 : Nat}, +R2: List<&2, Bool>,
    +e: {S.app(S.hbits(l, n1), R1) == S.app(S.hbits(l, n2), R2) : List<&2, Bool>}, +X: Nat, +rv1: {Hd.rv(1n+K1, X) == S.hcode(l, n1) : Nat}, +rv2: {Hd.rv(1n+K2, X) == S.hcode(l, n2) : Nat}, +t: Tri<K1, K2>) -> Sigma<&2, &2, {n1 == n2 : Nat}, _ => {R1 == R2 : List<&2, Bool>}>:
  match t:
    case TEq{+eK}:
      sym.core.t(l, n1, R1, n2, R2, same.k(l, a15, h9, n1, K1, hs1, hL1, n2, K2, hs2, hL2, eK, X, rv1, rv2), e)
    case TLt{+k, +eK}:
      Arr.C1.Bool.clash.ft(Sigma<&2, &2, {n1 == n2 : Nat}, _ => {R1 == R2 : List<&2, Bool>}>, no.lt(l, n1, K1, hs1, hL1, n2, K2, hL2, k, eK, X, rv1, rv2))
    case TGt{+k, +eK}:
      Arr.C1.Bool.clash.ft(Sigma<&2, &2, {n1 == n2 : Nat}, _ => {R1 == R2 : List<&2, Bool>}>, no.lt(l, n2, K2, hs2, hL2, n1, K1, hL1, k, eK, X, rv2, rv1))

# Two live symbols of a valid code (at most 512 lengths) whose codewords
# begin one bit list are one, and so are the bits after them
def sym.core(+l: List<&2, Nat>, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool},
    +n1: Nat, +hl1: {Hb.live(l, n1) == True{} : Bool}, +R1: List<&2, Bool>, +n2: Nat, +hl2: {Hb.live(l, n2) == True{} : Bool}, +R2: List<&2, Bool>,
    +e: {S.app(S.hbits(l, n1), R1) == S.app(S.hbits(l, n2), R2) : List<&2, Bool>}) -> Sigma<&2, &2, {n1 == n2 : Nat}, _ => {R1 == R2 : List<&2, Bool>}>:
  +a15 = Arr.BP.and.l(S.all_le15(l), Nat.is_le(S.kraft_go(l), P), hv)
  +hs1 = Arr.BP.and.l(Nat.is_lt(n1, S.lenl(l)), Bool.not(Nat.is_eq(S.nth(l, n1), 0n)), hl1)
  +hs2 = Arr.BP.and.l(Nat.is_lt(n2, S.lenl(l)), Bool.not(Nat.is_eq(S.nth(l, n2), 0n)), hl2)
  +K1 = RB.npred(S.nth(l, n1))
  +K2 = RB.npred(S.nth(l, n2))
  +hL1 = Hb.nzp(S.nth(l, n1), Arr.BP.and.r(Nat.is_lt(n1, S.lenl(l)), Bool.not(Nat.is_eq(S.nth(l, n1), 0n)), hl1))
  +hL2 = Hb.nzp(S.nth(l, n2), Arr.BP.and.r(Nat.is_lt(n2, S.lenl(l)), Bool.not(Nat.is_eq(S.nth(l, n2), 0n)), hl2))
  +q1 = Equal.trans(Bool, Nat.is_lt(K1, 15n), Nat.is_le(1n+K1, 15n), True{}, Equal.sym(Bool, Nat.is_le(1n+K1, 15n), Nat.is_lt(K1, 15n), le.s(K1, 15n)),
    Equal.trans(Bool, Nat.is_le(1n+K1, 15n), Nat.is_le(S.nth(l, n1), 15n), True{}, Equal.cong(Nat, Bool, z => Nat.is_le(z, 15n), 1n+K1, S.nth(l, n1), Equal.sym(Nat, S.nth(l, n1), 1n+K1, hL1)), C3.le15.nth(l, a15, n1)))
  +q2 = Equal.trans(Bool, Nat.is_lt(K2, 15n), Nat.is_le(1n+K2, 15n), True{}, Equal.sym(Bool, Nat.is_le(1n+K2, 15n), Nat.is_lt(K2, 15n), le.s(K2, 15n)),
    Equal.trans(Bool, Nat.is_le(1n+K2, 15n), Nat.is_le(S.nth(l, n2), 15n), True{}, Equal.cong(Nat, Bool, z => Nat.is_le(z, 15n), 1n+K2, S.nth(l, n2), Equal.sym(Nat, S.nth(l, n2), 1n+K2, hL2)), C3.le15.nth(l, a15, n2)))
  +hc1 = H.code.lt(l, P, eP, hv, n1, K1, hs1, hL1, q1)
  +hc2 = H.code.lt(l, P, eP, hv, n2, K2, hs2, hL2, q2)
  +B1 = S.app(S.hbits(l, n1), R1)
  +B2 = S.app(S.hbits(l, n2), R2)
  +X = S.val(B1)
  +h1 = lsbB(l, n1, R1, K1, hL1)
  +h2 = Equal.trans(List<&2, Bool>, Hi.lsb(Nat.add(1n+K2, S.blen(R2)), X), Hi.lsb(Nat.add(1n+K2, S.blen(R2)), S.val(B2)), S.app(S.msb(1n+K2, S.hcode(l, n2)), R2),
    Equal.cong(List<&2, Bool>, List<&2, Bool>, z => Hi.lsb(Nat.add(1n+K2, S.blen(R2)), S.val(z)), B1, B2, e), lsbB(l, n2, R2, K2, hL2))
  +rv1 = Hd.RVL(1n+K1, S.blen(R1), X, S.hcode(l, n1), R1, hc1, h1)
  +rv2 = Hd.RVL(1n+K2, S.blen(R2), X, S.hcode(l, n2), R2, hc2, h2)
  sym.tri(l, a15, h9, n1, K1, hs1, hL1, R1, n2, K2, hs2, hL2, R2, e, X, rv1, rv2, tri(K1, K2))

def app.eq.sym(+xs: List<&2, Bool>, +ys: List<&2, Bool>) -> {S.app(xs, ys) == List.append(&2, Bool, xs, ys) : List<&2, Bool>}:
  Equal.sym(List<&2, Bool>, List.append(&2, Bool, xs, ys), S.app(xs, ys), C1.app.eq(xs, ys))

# A usable code of at most 512 lengths: two codewords that begin the same
# bits (once extended) are one symbol's, and leave the same rest
def sym.u(+lens: List<&2, U32>, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hk: {Sp.code_ok(lens) == True{} : Bool}, +hn: {Nat.is_lt(512n, List.length(&2, U32, lens)) == False{} : Bool},
    +b1: List<&2, Bool>, +s1: U32, +r1: List<&2, Bool>, +y1: Sp.Sym<lens, b1, s1, r1>, +b2: List<&2, Bool>, +s2: U32, +r2: List<&2, Bool>, +y2: Sp.Sym<lens, b2, s2, r2>,
    +Y1: List<&2, Bool>, +Y2: List<&2, Bool>, +e: {List.append(&2, Bool, b1, Y1) == List.append(&2, Bool, b2, Y2) : List<&2, Bool>}) -> Sigma<&2, &2, {s1 == s2 : U32}, _ => {List.append(&2, Bool, r1, Y1) == List.append(&2, Bool, r2, Y2) : List<&2, Bool>}>:
  +l = Hl.mt(lens)
  +hn2 = Equal.trans(Bool, Nat.is_lt(512n, S.lenl(l)), Nat.is_lt(512n, List.length(&2, U32, lens)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(512n, z), S.lenl(l), List.length(&2, U32, lens), C2.lenmt(lens)), hn)
  +hv = C2.cok(lens, P, eP, hn2, hk)
  +h9 = Nt.nlt.le(S.lenl(l), 512n, hn2)
  +H1 = S.hbits(l, U32.to_nat(s1))
  +H2 = S.hbits(l, U32.to_nat(s2))
  +R1 = List.append(&2, Bool, r1, Y1)
  +R2 = List.append(&2, Bool, r2, Y2)
  +q1 = Equal.trans(List<&2, Bool>, b1, S.app(H1, r1), List.append(&2, Bool, H1, r1), C4.sym.eq(lens, P, eP, hv, hn2, b1, s1, r1, y1), app.eq.sym(H1, r1))
  +q2 = Equal.trans(List<&2, Bool>, b2, S.app(H2, r2), List.append(&2, Bool, H2, r2), C4.sym.eq(lens, P, eP, hv, hn2, b2, s2, r2, y2), app.eq.sym(H2, r2))
  +E = Equal.trans(List<&2, Bool>, S.app(H1, R1), List.append(&2, Bool, H1, R1), S.app(H2, R2), app.eq.sym(H1, R1),
    Equal.trans(List<&2, Bool>, List.append(&2, Bool, H1, R1), List.append(&2, Bool, H2, R2), S.app(H2, R2), ext2(Bool, b1, H1, r1, Y1, q1, b2, H2, r2, Y2, q2, e), C1.app.eq(H2, R2)))
  +c = sym.core(l, P, eP, hv, h9, U32.to_nat(s1), C4.sym.live(lens, b1, s1, r1, y1), R1, U32.to_nat(s2), C4.sym.live(lens, b2, s2, r2, y2), R2, E)
  (Nt.uinj(s1, s2, fst({U32.to_nat(s1) == U32.to_nat(s2) : Nat}, {R1 == R2 : List<&2, Bool>}, c)), snd({U32.to_nat(s1) == U32.to_nat(s2) : Nat}, {R1 == R2 : List<&2, Bool>}, c))

# Runs of fields
# --------------

def fsz(-w: Nat, -k: Nat, -b: List<&2, Bool>, -vs: List<&2, U32>, -r: List<&2, Bool>, kd: Sp.Fields<w, k, b, vs, r>) -> Nat:
  match kd:
    case Sp.FNil{hk, hv, hb}:
      0n
    case Sp.FCon{v, c, f, j, hk, ws, hv, q}:
      1n+fsz(w, j, c, ws, r, q)

def fields.u(fu: Nat, +w: Nat, +k1: Nat, +b1: List<&2, Bool>, +vs1: List<&2, U32>, +r1: List<&2, Bool>, +fd1: Sp.Fields<w, k1, b1, vs1, r1>, +k2: Nat, +b2: List<&2, Bool>, +vs2: List<&2, U32>, +r2: List<&2, Bool>, +fd2: Sp.Fields<w, k2, b2, vs2, r2>, +ek: {k1 == k2 : Nat}, +y1: List<&2, Bool>, +y2: List<&2, Bool>, +e: {List.append(&2, Bool, b1, y1) == List.append(&2, Bool, b2, y2) : List<&2, Bool>}, +hf: {Nat.is_lt(fsz(w, k1, b1, vs1, r1, fd1), fu) == True{} : Bool}) -> Sigma<&2, &2, {vs1 == vs2 : List<&2, U32>}, _ => {List.append(&2, Bool, r1, y1) == List.append(&2, Bool, r2, y2) : List<&2, Bool>}>:
  match fu fd1:
    case 0n fd1:
      Nt.nolt0(Sigma<&2, &2, {vs1 == vs2 : List<&2, U32>}, _ => {List.append(&2, Bool, r1, y1) == List.append(&2, Bool, r2, y2) : List<&2, Bool>}>, fsz(w, k1, b1, vs1, r1, fd1), hf)
    case 1n+(+p) Sp.FNil{+hk1, +hv1, +hb1}:
      match fd2:
        case Sp.FNil{+hk2, +hv2, +hb2}:
          +ev = Equal.trans(List<&2, U32>, vs1, [], vs2, hv1, Equal.sym(List<&2, U32>, vs2, [], hv2))
          +er = Equal.trans(List<&2, Bool>, List.append(&2, Bool, r1, y1), List.append(&2, Bool, b1, y1), List.append(&2, Bool, r2, y2), Equal.cong(List<&2, Bool>, List<&2, Bool>, z => List.append(&2, Bool, z, y1), r1, b1, Equal.sym(List<&2, Bool>, b1, r1, hb1)),
            Equal.trans(List<&2, Bool>, List.append(&2, Bool, b1, y1), List.append(&2, Bool, b2, y2), List.append(&2, Bool, r2, y2), e, Equal.cong(List<&2, Bool>, List<&2, Bool>, z => List.append(&2, Bool, z, y2), b2, r2, hb2)))
          (ev, er)
        case Sp.FCon{+v2, +c2, +f2, +j2, +hk2, +ws2, +hv2, +q2}:
          Nt.clash0(Sigma<&2, &2, {vs1 == vs2 : List<&2, U32>}, _ => {List.append(&2, Bool, r1, y1) == List.append(&2, Bool, r2, y2) : List<&2, Bool>}>, j2, Equal.trans(Nat, 0n, k1, 1n+j2, Equal.sym(Nat, k1, 0n, hk1), Equal.trans(Nat, k1, k2, 1n+j2, ek, hk2)))
    case 1n+(+p) Sp.FCon{+v1, +c1, +f1, +j1, +hk1, +ws1, +hv1, +q1}:
      match fd2:
        case Sp.FNil{+hk2, +hv2, +hb2}:
          Nt.clash0(Sigma<&2, &2, {vs1 == vs2 : List<&2, U32>}, _ => {List.append(&2, Bool, r1, y1) == List.append(&2, Bool, r2, y2) : List<&2, Bool>}>, j1, Equal.trans(Nat, 0n, k2, 1n+j1, Equal.sym(Nat, k2, 0n, hk2), Equal.trans(Nat, k2, k1, 1n+j1, Equal.sym(Nat, k1, k2, ek), hk1)))
        case Sp.FCon{+v2, +c2, +f2, +j2, +hk2, +ws2, +hv2, +q2}:
          +bu = bits.u(w, w, {==}, b1, v1, c1, f1, b2, v2, c2, f2, y1, y2, e)
          +ev = fst({v1 == v2 : U32}, {List.append(&2, Bool, c1, y1) == List.append(&2, Bool, c2, y2) : List<&2, Bool>}, bu)
          +ec = snd({v1 == v2 : U32}, {List.append(&2, Bool, c1, y1) == List.append(&2, Bool, c2, y2) : List<&2, Bool>}, bu)
          +ej = succ.inj(j1, j2, Equal.trans(Nat, 1n+j1, k1, 1n+j2, Equal.sym(Nat, k1, 1n+j1, hk1), Equal.trans(Nat, k1, k2, 1n+j2, ek, hk2)))
          +ih = fields.u(p, w, j1, c1, ws1, r1, q1, j2, c2, ws2, r2, q2, ej, y1, y2, ec, hf)
          +ew = fst({ws1 == ws2 : List<&2, U32>}, {List.append(&2, Bool, r1, y1) == List.append(&2, Bool, r2, y2) : List<&2, Bool>}, ih)
          +evs = Equal.trans(List<&2, U32>, vs1, Con{v1, ws1}, vs2, hv1, Equal.trans(List<&2, U32>, Con{v1, ws1}, Con{v2, ws2}, vs2, con.eq(U32, v1, v2, ws1, ws2, ev, ew), Equal.sym(List<&2, U32>, vs2, Con{v2, ws2}, hv2)))
          (evs, snd({ws1 == ws2 : List<&2, U32>}, {List.append(&2, Bool, r1, y1) == List.append(&2, Bool, r2, y2) : List<&2, Bool>}, ih))
