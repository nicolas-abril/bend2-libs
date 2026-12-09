# The input window's view: the window win(z, I, n) (wput.bend) reads, from
# its byte P, the bits the whole input reads from byte I + P, up to the
# window's end (VWS: the whole input's view is the window's, then the
# bytes past it).
import Base
import ./spec.bend as S
import ./rbits.bend as RB
import ./reader.bend as Rd
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ./wput.bend as Wp

# byte j of xs (0 past its end)
def bat(+xs: List<&2, U32>, +j: Nat) -> U32:
  match xs j:
    case Nil{} j:
      0
    case Con{+h, +t} 0n:
      U32.and(h, 255)
    case Con{+h, +t} 1n+(+p):
      bat(t, p)

def eqr(+n: Nat) -> {Nat.is_eq(n, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      eqr(p)

def SRO.lo(+xs: List<&2, U32>, +acc: List<&2, U32>, +j: Nat, +hj: {Nat.is_lt(j, Pk.lenn(acc)) == True{} : Bool}) -> {Pk.Sp(Lk.rev_onto(xs, acc), j) == Pk.Sp(acc, j) : U32}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.trans(U32, Pk.Sp(Lk.rev_onto(t, Con{h, acc}), j), Pk.Sp(Con{h, acc}, j), Pk.Sp(acc, j), SRO.lo(t, Con{h, acc}, j, Nt.lt.le1(j, Pk.lenn(acc), hj)),
        Equal.cong(Bool, U32, c => Bool.pick(U32, c, U32.and(h, 255), Pk.Sp(acc, j)), Nat.is_eq(j, Pk.lenn(acc)), False{}, Lk.lt.ne(j, Pk.lenn(acc), hj)))

# byte |acc| + j of xs reversed onto acc is xs's byte j
def SRO(+xs: List<&2, U32>, +acc: List<&2, U32>, +j: Nat) -> {Pk.Sp(Lk.rev_onto(xs, acc), Nat.add(Pk.lenn(acc), j)) == bat(xs, j) : U32}:
  match xs j:
    case Nil{} j:
      Pk.Sp.high(acc, Nat.add(Pk.lenn(acc), j), Nt.le.flip(Pk.lenn(acc), Nat.add(Pk.lenn(acc), j), Nt.le.addr(Pk.lenn(acc), j)))
    case Con{+h, +t} 0n:
      +L = Pk.lenn(acc)
      Equal.trans(U32, Pk.Sp(Lk.rev_onto(t, Con{h, acc}), Nat.add(L, 0n)), Pk.Sp(Lk.rev_onto(t, Con{h, acc}), L), U32.and(h, 255),
        Equal.cong(Nat, U32, y => Pk.Sp(Lk.rev_onto(t, Con{h, acc}), y), Nat.add(L, 0n), L, Arr.C4.Nat.add_zero(L)),
        Equal.trans(U32, Pk.Sp(Lk.rev_onto(t, Con{h, acc}), L), Pk.Sp(Con{h, acc}, L), U32.and(h, 255), SRO.lo(t, Con{h, acc}, L, Lk.lt.self(L)),
          Equal.cong(Bool, U32, c => Bool.pick(U32, c, U32.and(h, 255), Pk.Sp(acc, L)), Nat.is_eq(L, L), True{}, eqr(L))))
    case Con{+h, +t} 1n+(+p):
      +L = Pk.lenn(acc)
      Equal.trans(U32, Pk.Sp(Lk.rev_onto(t, Con{h, acc}), Nat.add(L, 1n+p)), Pk.Sp(Lk.rev_onto(t, Con{h, acc}), 1n+Nat.add(L, p)), bat(t, p),
        Equal.cong(Nat, U32, y => Pk.Sp(Lk.rev_onto(t, Con{h, acc}), y), Nat.add(L, 1n+p), 1n+Nat.add(L, p), Arr.C4.Nat.add_succ(L, p)),
        SRO(t, Con{h, acc}, p))

def bat.take(+l: List<&2, U32>, +n: Nat, +j: Nat, +hj: {Nat.is_lt(j, n) == True{} : Bool}) -> {bat(List.take(&2, U32, l, n), j) == bat(l, j) : U32}:
  match l n:
    case Nil{} n:
      {==}
    case Con{+h, +t} 0n:
      match j:
        case 0n:
          Arr.C1.Bool.clash.ft({bat(List.take(&2, U32, Con{h, t}, 0n), 0n) == bat(Con{h, t}, 0n) : U32}, hj)
        case 1n+(+q):
          Arr.C1.Bool.clash.ft({bat(List.take(&2, U32, Con{h, t}, 0n), 1n+q) == bat(Con{h, t}, 1n+q) : U32}, hj)
    case Con{+h, +t} 1n+(+p):
      match j:
        case 0n:
          {==}
        case 1n+(+q):
          bat.take(t, p, q, hj)

def bat.drop(+l: List<&2, U32>, +I: Nat, +j: Nat) -> {bat(List.drop(&2, U32, l, I), j) == bat(l, Nat.add(I, j)) : U32}:
  match l I:
    case Nil{} I:
      {==}
    case Con{+h, +t} 0n:
      {==}
    case Con{+h, +t} 1n+(+p):
      bat.drop(t, p, j)

# Exported: byte j of the window is byte I + j of the input
def SPW(+z: List<&2, U32>, +I: Nat, +n: Nat, +j: Nat, +hj: {Nat.is_lt(j, n) == True{} : Bool}) -> {Pk.Sp(Wp.win(z, I, n), j) == Pk.Sp(Lk.rev_onto(z, []), Nat.add(I, j)) : U32}:
  +T = List.take(&2, U32, List.drop(&2, U32, z, I), n)
  Equal.trans(U32, Pk.Sp(Wp.win(z, I, n), j), bat(T, j), Pk.Sp(Lk.rev_onto(z, []), Nat.add(I, j)), SRO(T, [], j),
    Equal.trans(U32, bat(T, j), bat(List.drop(&2, U32, z, I), j), Pk.Sp(Lk.rev_onto(z, []), Nat.add(I, j)), bat.take(List.drop(&2, U32, z, I), n, j, hj),
      Equal.trans(U32, bat(List.drop(&2, U32, z, I), j), bat(z, Nat.add(I, j)), Pk.Sp(Lk.rev_onto(z, []), Nat.add(I, j)), bat.drop(z, I, j),
        Equal.sym(U32, Pk.Sp(Lk.rev_onto(z, []), Nat.add(I, j)), bat(z, Nat.add(I, j)), SRO(z, [], Nat.add(I, j))))))

def ltP(+n: Nat, +P: Nat, +k: Nat, +h: {Nat.is_lt(n, 1n+Nat.add(P, k)) == False{} : Bool}) -> {Nat.is_lt(P, n) == True{} : Bool}:
  match n P:
    case 0n P:
      Arr.C1.Bool.clash.tf({Nat.is_lt(P, 0n) == True{} : Bool}, h)
    case 1n+(+a) 0n:
      {==}
    case 1n+(+a) 1n+(+b):
      ltP(a, b, k, h)

# the window's bytes from P, m of them within it, are the input's from I + P
def segw(m: Nat, +z: List<&2, U32>, +I: Nat, +n: Nat, +P: Nat, +hm: {Nat.is_lt(n, Nat.add(P, m)) == False{} : Bool}) -> {Rd.seg(m, Wp.win(z, I, n), P) == Rd.seg(m, Lk.rev_onto(z, []), Nat.add(I, P)) : List<&2, U32>}:
  match m:
    case 0n:
      {==}
    case 1n+(+k):
      +zr = Lk.rev_onto(z, [])
      +w = Wp.win(z, I, n)
      +h1 = Equal.trans(Bool, Nat.is_lt(n, 1n+Nat.add(P, k)), Nat.is_lt(n, Nat.add(P, 1n+k)), False{},
        Equal.cong(Nat, Bool, y => Nat.is_lt(n, y), 1n+Nat.add(P, k), Nat.add(P, 1n+k), Equal.sym(Nat, Nat.add(P, 1n+k), 1n+Nat.add(P, k), Arr.C4.Nat.add_succ(P, k))), hm)
      +eh = SPW(z, I, n, P, ltP(n, P, k, h1))
      +et = Equal.trans(List<&2, U32>, Rd.seg(k, w, 1n+P), Rd.seg(k, zr, Nat.add(I, 1n+P)), Rd.seg(k, zr, 1n+Nat.add(I, P)), segw(k, z, I, n, 1n+P, h1),
        Equal.cong(Nat, List<&2, U32>, y => Rd.seg(k, zr, y), Nat.add(I, 1n+P), 1n+Nat.add(I, P), Arr.C4.Nat.add_succ(I, P)))
      Equal.trans(List<&2, U32>, Con{Pk.Sp(w, P), Rd.seg(k, w, 1n+P)}, Con{Pk.Sp(zr, Nat.add(I, P)), Rd.seg(k, w, 1n+P)}, Con{Pk.Sp(zr, Nat.add(I, P)), Rd.seg(k, zr, 1n+Nat.add(I, P))},
        Equal.cong(U32, List<&2, U32>, y => Con{y, Rd.seg(k, w, 1n+P)}, Pk.Sp(w, P), Pk.Sp(zr, Nat.add(I, P)), eh),
        Equal.cong(List<&2, U32>, List<&2, U32>, y => Con{Pk.Sp(zr, Nat.add(I, P)), y}, Rd.seg(k, w, 1n+P), Rd.seg(k, zr, 1n+Nat.add(I, P)), et))

def segapp(a: Nat, +rs: List<&2, U32>, +Q: Nat, +b: Nat) -> {Rd.seg(Nat.add(a, b), rs, Q) == Lk.lapp(Rd.seg(a, rs, Q), Rd.seg(b, rs, Nat.add(Q, a))) : List<&2, U32>}:
  match a:
    case 0n:
      Equal.cong(Nat, List<&2, U32>, y => Rd.seg(b, rs, y), Q, Nat.add(Q, 0n), Equal.sym(Nat, Nat.add(Q, 0n), Q, Arr.C4.Nat.add_zero(Q)))
    case 1n+(+k):
      +ih = Equal.trans(List<&2, U32>, Rd.seg(Nat.add(k, b), rs, 1n+Q), Lk.lapp(Rd.seg(k, rs, 1n+Q), Rd.seg(b, rs, 1n+Nat.add(Q, k))), Lk.lapp(Rd.seg(k, rs, 1n+Q), Rd.seg(b, rs, Nat.add(Q, 1n+k))), segapp(k, rs, 1n+Q, b),
        Equal.cong(Nat, List<&2, U32>, y => Lk.lapp(Rd.seg(k, rs, 1n+Q), Rd.seg(b, rs, y)), 1n+Nat.add(Q, k), Nat.add(Q, 1n+k), Equal.sym(Nat, Nat.add(Q, 1n+k), 1n+Nat.add(Q, k), Arr.C4.Nat.add_succ(Q, k))))
      Equal.cong(List<&2, U32>, List<&2, U32>, y => Con{Pk.Sp(rs, Q), y}, Rd.seg(Nat.add(k, b), rs, 1n+Q), Lk.lapp(Rd.seg(k, rs, 1n+Q), Rd.seg(b, rs, Nat.add(Q, 1n+k))), ih)

def bb.lapp(+xs: List<&2, U32>, +ys: List<&2, U32>) -> {S.bbits(Lk.lapp(xs, ys)) == S.app(S.bbits(xs), S.bbits(ys)) : List<&2, Bool>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      Equal.trans(List<&2, Bool>, S.app(S.bitsn(8n, b), S.bbits(Lk.lapp(t, ys))), S.app(S.bitsn(8n, b), S.app(S.bbits(t), S.bbits(ys))), S.app(S.app(S.bitsn(8n, b), S.bbits(t)), S.bbits(ys)),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(S.bitsn(8n, b), l), S.bbits(Lk.lapp(t, ys)), S.app(S.bbits(t), S.bbits(ys)), bb.lapp(t, ys)),
        Equal.sym(List<&2, Bool>, S.app(S.app(S.bitsn(8n, b), S.bbits(t)), S.bbits(ys)), S.app(S.bitsn(8n, b), S.app(S.bbits(t), S.bbits(ys))), RB.app.assoc(S.bitsn(8n, b), S.bbits(t), S.bbits(ys))))

# the window's view from P is the input's from I + P, up to the window's end
def VWW(+z: List<&2, U32>, +I: Nat, +n: Nat, +P: Nat, +C: Nat, +buf: U32, +hP: {Nat.is_lt(n, P) == False{} : Bool}) -> {Rd.VW(Wp.win(z, I, n), n, P, C, buf) == S.app(S.bitsn(C, buf), S.bbits(Rd.seg(Nat.sub(n, P), Lk.rev_onto(z, []), Nat.add(I, P)))) : List<&2, Bool>}:
  +hm = Equal.trans(Bool, Nat.is_lt(n, Nat.add(P, Nat.sub(n, P))), Nat.is_lt(n, n), False{},
    Equal.cong(Nat, Bool, y => Nat.is_lt(n, y), Nat.add(P, Nat.sub(n, P)), n, Arr.V.Sub.back(n, P, hP)), Pk.lt.irrefl(n))
  Equal.cong(List<&2, U32>, List<&2, Bool>, y => S.app(S.bitsn(C, buf), S.bbits(y)), Rd.seg(Nat.sub(n, P), Wp.win(z, I, n), P), Rd.seg(Nat.sub(n, P), Lk.rev_onto(z, []), Nat.add(I, P)), segw(Nat.sub(n, P), z, I, n, P, hm))

# Exported: the input's view from I + P (to its end Ez) is the window's view
# from P, then the input's bytes past the window
def VWS(+z: List<&2, U32>, +Ez: Nat, +I: Nat, +n: Nat, +P: Nat, +C: Nat, +buf: U32, +hP: {Nat.is_lt(n, P) == False{} : Bool}, +hz: {Nat.is_lt(Ez, Nat.add(I, n)) == False{} : Bool}) -> {Rd.VW(Lk.rev_onto(z, []), Ez, Nat.add(I, P), C, buf) == S.app(Rd.VW(Wp.win(z, I, n), n, P, C, buf), S.bbits(Rd.seg(Nat.sub(Ez, Nat.add(I, n)), Lk.rev_onto(z, []), Nat.add(I, n)))) : List<&2, Bool>}:
  +zr = Lk.rev_onto(z, [])
  +G = Nat.add(I, P)
  +a = Nat.sub(n, P)
  +b = Nat.sub(Ez, Nat.add(I, n))
  +X = S.bitsn(C, buf)
  +eQ = Equal.trans(Nat, Nat.add(G, a), Nat.add(I, Nat.add(P, a)), Nat.add(I, n), Arr.C4.Nat.add_assoc(I, P, a),
    Equal.cong(Nat, Nat, y => Nat.add(I, y), Nat.add(P, a), n, Arr.V.Sub.back(n, P, hP)))
  +eE = Equal.trans(Nat, Nat.add(G, Nat.add(a, b)), Nat.add(Nat.add(G, a), b), Ez, Equal.sym(Nat, Nat.add(Nat.add(G, a), b), Nat.add(G, Nat.add(a, b)), Arr.C4.Nat.add_assoc(G, a, b)),
    Equal.trans(Nat, Nat.add(Nat.add(G, a), b), Nat.add(Nat.add(I, n), b), Ez, Equal.cong(Nat, Nat, y => Nat.add(y, b), Nat.add(G, a), Nat.add(I, n), eQ), Arr.V.Sub.back(Ez, Nat.add(I, n), hz)))
  +eS = Equal.trans(Nat, Nat.sub(Ez, G), Nat.sub(Nat.add(G, Nat.add(a, b)), G), Nat.add(a, b), Equal.cong(Nat, Nat, y => Nat.sub(y, G), Ez, Nat.add(G, Nat.add(a, b)), Equal.sym(Nat, Nat.add(G, Nat.add(a, b)), Ez, eE)), Arr.V.Sub.add(G, Nat.add(a, b)))
  +A1 = S.bbits(Rd.seg(a, zr, G))
  +B1 = S.bbits(Rd.seg(b, zr, Nat.add(G, a)))
  +e1 = Equal.cong(Nat, List<&2, Bool>, y => S.app(X, S.bbits(Rd.seg(y, zr, G))), Nat.sub(Ez, G), Nat.add(a, b), eS)
  +e2 = Equal.cong(List<&2, U32>, List<&2, Bool>, y => S.app(X, S.bbits(y)), Rd.seg(Nat.add(a, b), zr, G), Lk.lapp(Rd.seg(a, zr, G), Rd.seg(b, zr, Nat.add(G, a))), segapp(a, zr, G, b))
  +e3 = Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(X, y), S.bbits(Lk.lapp(Rd.seg(a, zr, G), Rd.seg(b, zr, Nat.add(G, a)))), S.app(A1, B1), bb.lapp(Rd.seg(a, zr, G), Rd.seg(b, zr, Nat.add(G, a))))
  +e4 = Equal.sym(List<&2, Bool>, S.app(S.app(X, A1), B1), S.app(X, S.app(A1, B1)), RB.app.assoc(X, A1, B1))
  +e5 = Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(y, B1), S.app(X, A1), Rd.VW(Wp.win(z, I, n), n, P, C, buf), Equal.sym(List<&2, Bool>, Rd.VW(Wp.win(z, I, n), n, P, C, buf), S.app(X, A1), VWW(z, I, n, P, C, buf, hP)))
  +e6 = Equal.cong(Nat, List<&2, Bool>, y => S.app(Rd.VW(Wp.win(z, I, n), n, P, C, buf), S.bbits(Rd.seg(b, zr, y))), Nat.add(G, a), Nat.add(I, n), eQ)
  Equal.trans(List<&2, Bool>, Rd.VW(zr, Ez, G, C, buf), S.app(X, S.bbits(Rd.seg(Nat.add(a, b), zr, G))), S.app(Rd.VW(Wp.win(z, I, n), n, P, C, buf), S.bbits(Rd.seg(b, zr, Nat.add(I, n)))), e1,
    Equal.trans(List<&2, Bool>, S.app(X, S.bbits(Rd.seg(Nat.add(a, b), zr, G))), S.app(X, S.bbits(Lk.lapp(Rd.seg(a, zr, G), Rd.seg(b, zr, Nat.add(G, a))))), S.app(Rd.VW(Wp.win(z, I, n), n, P, C, buf), S.bbits(Rd.seg(b, zr, Nat.add(I, n)))), e2,
      Equal.trans(List<&2, Bool>, S.app(X, S.bbits(Lk.lapp(Rd.seg(a, zr, G), Rd.seg(b, zr, Nat.add(G, a))))), S.app(X, S.app(A1, B1)), S.app(Rd.VW(Wp.win(z, I, n), n, P, C, buf), S.bbits(Rd.seg(b, zr, Nat.add(I, n)))), e3,
        Equal.trans(List<&2, Bool>, S.app(X, S.app(A1, B1)), S.app(S.app(X, A1), B1), S.app(Rd.VW(Wp.win(z, I, n), n, P, C, buf), S.bbits(Rd.seg(b, zr, Nat.add(I, n)))), e4,
          Equal.trans(List<&2, Bool>, S.app(S.app(X, A1), B1), S.app(Rd.VW(Wp.win(z, I, n), n, P, C, buf), B1), S.app(Rd.VW(Wp.win(z, I, n), n, P, C, buf), S.bbits(Rd.seg(b, zr, Nat.add(I, n)))), e5, e6)))))

# Prefixes
# --------

# all but the first k bits
def bdrop(k: Nat, +V: List<&2, Bool>) -> List<&2, Bool>:
  match k V:
    case 0n V:
      V
    case 1n+(+p) Nil{}:
      []
    case 1n+(+p) Con{+x, +t}:
      bdrop(p, t)

def bhd(+l: List<&2, Bool>, +x: Bool) -> Bool:
  match l:
    case Nil{}:
      x
    case Con{+h, +t}:
      h

def btl(+l: List<&2, Bool>) -> List<&2, Bool>:
  match l:
    case Nil{}:
      []
    case Con{+h, +t}:
      t

def bdlen(k: Nat, +V: List<&2, Bool>) -> {S.blen(bdrop(k, V)) == Nat.sub(S.blen(V), k) : Nat}:
  match k V:
    case 0n V:
      Equal.sym(Nat, Nat.sub(S.blen(V), 0n), S.blen(V), Lk.sub0(S.blen(V)))
    case 1n+(+p) Nil{}:
      {==}
    case 1n+(+p) Con{+x, +t}:
      bdlen(p, t)

# Exported: a view V (then Y) reading enc (then R), V at least as long as
# enc, reads enc then the rest of V (PFX), and R is that rest then Y (PFX.r)
def PFX(+enc: List<&2, Bool>, +V: List<&2, Bool>, +Y: List<&2, Bool>, +R: List<&2, Bool>, +e: {S.app(V, Y) == S.app(enc, R) : List<&2, Bool>}, +h: {Nat.is_lt(S.blen(V), S.blen(enc)) == False{} : Bool}) -> {V == S.app(enc, bdrop(S.blen(enc), V)) : List<&2, Bool>}:
  match enc:
    case Nil{}:
      {==}
    case Con{+x, +et}:
      match V:
        case Nil{}:
          Arr.C1.Bool.clash.tf({Nil{} == S.app(Con{x, et}, bdrop(S.blen(Con{x, et}), Nil{})) : List<&2, Bool>}, h)
        case Con{+v, +Vt}:
          +ev = Equal.cong(List<&2, Bool>, Bool, l => bhd(l, v), Con{v, S.app(Vt, Y)}, Con{x, S.app(et, R)}, e)
          +et2 = Equal.cong(List<&2, Bool>, List<&2, Bool>, l => btl(l), Con{v, S.app(Vt, Y)}, Con{x, S.app(et, R)}, e)
          Equal.trans(List<&2, Bool>, Con{v, Vt}, Con{x, Vt}, Con{x, S.app(et, bdrop(S.blen(et), Vt))},
            Equal.cong(Bool, List<&2, Bool>, y => Con{y, Vt}, v, x, ev),
            Equal.cong(List<&2, Bool>, List<&2, Bool>, y => Con{x, y}, Vt, S.app(et, bdrop(S.blen(et), Vt)), PFX(et, Vt, Y, R, et2, h)))

def PFX.r(+enc: List<&2, Bool>, +V: List<&2, Bool>, +Y: List<&2, Bool>, +R: List<&2, Bool>, +e: {S.app(V, Y) == S.app(enc, R) : List<&2, Bool>}, +h: {Nat.is_lt(S.blen(V), S.blen(enc)) == False{} : Bool}) -> {R == S.app(bdrop(S.blen(enc), V), Y) : List<&2, Bool>}:
  match enc:
    case Nil{}:
      Equal.sym(List<&2, Bool>, S.app(V, Y), R, e)
    case Con{+x, +et}:
      match V:
        case Nil{}:
          Arr.C1.Bool.clash.tf({R == S.app(bdrop(S.blen(Con{x, et}), Nil{}), Y) : List<&2, Bool>}, h)
        case Con{+v, +Vt}:
          PFX.r(et, Vt, Y, R, Equal.cong(List<&2, Bool>, List<&2, Bool>, l => btl(l), Con{v, S.app(Vt, Y)}, Con{x, S.app(et, R)}, e), h)

# Exported: and that rest is at least k long when V has k bits to spare
def PFX.len(+enc: List<&2, Bool>, +V: List<&2, Bool>, +k: Nat, +h: {Nat.is_lt(S.blen(V), Nat.add(S.blen(enc), k)) == False{} : Bool}) -> {Nat.is_lt(S.blen(bdrop(S.blen(enc), V)), k) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(S.blen(bdrop(S.blen(enc), V)), k), Nat.is_lt(Nat.sub(S.blen(V), S.blen(enc)), k), False{},
    Equal.cong(Nat, Bool, y => Nat.is_lt(y, k), S.blen(bdrop(S.blen(enc), V)), Nat.sub(S.blen(V), S.blen(enc)), bdlen(S.blen(enc), V)),
    Wp.sub.ge(S.blen(V), S.blen(enc), k, h))
