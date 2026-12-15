# Lemma 4's converse (PAR-PLAN.md): an invalid marker is exactly an
# out-of-range reference. A derivation after J ++ g, where no element of
# J is ok (the markers before a member start, say) and whose eventual
# output after J is all ok, never reaches into J: a reference that did
# would copy an element of J first (every length is at least 1: lenc),
# and that element stays in the output. So the derivation is one after g
# alone, J before its output (CW, BW, WinB, WinR of win.bend). With
# valid.bend's ok lemmas: the symbolic decode after a short window has no
# invalid marker iff the real decode exists.
import Base
import ../../deflate/SPEC.bend as S
import ../specx.bend as X
import ./lst.bend as Ls
import ./sz.bend as Z
import ./run.bend as Rn
import ./pext.bend as Pe
import ./win.bend as Wn
import ./valid.bend as Va
import ./lenc.bend as Lc
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

# Facts
# -----

def le.false(+D: Nat, +G: Nat, +h: {Nat.is_le(D, G) == False{} : Bool}) -> {Nat.is_lt(G, D) == True{} : Bool}:
  match D G:
    case 0n G:
      Arr.C1.Bool.clash.ft({Nat.is_lt(G, 0n) == True{} : Bool}, Equal.sym(Bool, True{}, False{}, Equal.trans(Bool, True{}, Nat.is_le(0n, G), False{}, Equal.sym(Bool, Nat.is_le(0n, G), True{}, Ls.le0(G)), h)))
    case 1n+(+p) 0n:
      {==}
    case 1n+(+p) 1n+(+q):
      le.false(p, q, h)

def sub.le(+p: Nat, +q: Nat) -> {Nat.is_le(Nat.sub(p, q), p) == True{} : Bool}:
  match p q:
    case 0n q:
      {==}
    case 1n+(+a) 0n:
      Ls.le.refl(1n+a)
    case 1n+(+a) 1n+(+b):
      Ls.le.trans(Nat.sub(a, b), a, 1n+a, sub.le(a, b), Ls.le.succ(a, a, Ls.le.refl(a)))

# 0 < D <= Jn gives Jn - D < Jn
def sub.lt(+Jn: Nat, +D: Nat, +h1: {Nat.is_lt(0n, D) == True{} : Bool}, +h2: {Nat.is_le(D, Jn) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(Jn, D), Jn) == True{} : Bool}:
  match Jn D:
    case 0n 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(Nat.sub(0n, 0n), 0n) == True{} : Bool}, h1)
    case 0n 1n+(+q):
      Arr.C1.Bool.clash.ft({Nat.is_lt(Nat.sub(0n, 1n+q), 0n) == True{} : Bool}, h2)
    case 1n+(+p) 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(Nat.sub(1n+p, 0n), 1n+p) == True{} : Bool}, h1)
    case 1n+(+p) 1n+(+q):
      Ls.le.lt1(Nat.sub(p, q), p, sub.le(p, q))

# G < D <= Jn + G gives (Jn + G) - D < Jn
def sublt(+G: Nat, +D: Nat, +Jn: Nat, +h1: {Nat.is_lt(G, D) == True{} : Bool}, +h2: {Nat.is_le(D, Nat.add(Jn, G)) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(Nat.add(Jn, G), D), Jn) == True{} : Bool}:
  match G D:
    case 0n D:
      +e = Equal.sym(Nat, Nat.add(Jn, 0n), Jn, Arr.C4.Nat.add_zero(Jn))
      +h2b = Equal.trans(Bool, Nat.is_le(D, Jn), Nat.is_le(D, Nat.add(Jn, 0n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_le(D, z), Jn, Nat.add(Jn, 0n), e), h2)
      %e : {Nat.is_lt(Nat.sub(_, D), Jn) == True{} : Bool}
      sub.lt(Jn, D, h1, h2b)
    case 1n+(+q) 0n:
      Nt.lt0.no({Nat.is_lt(Nat.sub(Nat.add(Jn, 1n+q), 0n), Jn) == True{} : Bool}, 1n+q, h1)
    case 1n+(+q) 1n+(+r):
      +e = Equal.sym(Nat, Nat.add(Jn, 1n+q), 1n+Nat.add(Jn, q), Ls.add.succ(Jn, q))
      +h2b = Equal.trans(Bool, Nat.is_le(r, Nat.add(Jn, q)), Nat.is_le(1n+r, Nat.add(Jn, 1n+q)), True{}, Equal.cong(Nat, Bool, z => Nat.is_le(1n+r, z), 1n+Nat.add(Jn, q), Nat.add(Jn, 1n+q), e), h2)
      %e : {Nat.is_lt(Nat.sub(_, 1n+r), Jn) == True{} : Bool}
      sublt(q, r, Jn, h1, h2b)

def at.app.l(+J: List<&2, U32>, +g: List<&2, U32>, +i: Nat, +hi: {Nat.is_lt(i, List.length(&2, U32, J)) == True{} : Bool}) -> {S.at(List.append(&2, U32, J, g), i) == S.at(J, i) : U32}:
  match J i:
    case Nil{} i:
      Nt.lt0.no({S.at(List.append(&2, U32, [], g), i) == S.at([], i) : U32}, i, hi)
    case Con{+x, +t} 0n:
      {==}
    case Con{+x, +t} 1n+(+p):
      at.app.l(t, g, p, hi)

def allbad.at(+lo: U32, +J: List<&2, U32>, +i: Nat, +hi: {Nat.is_lt(i, List.length(&2, U32, J)) == True{} : Bool}, +hJ: {X.allbad(lo, J) == True{} : Bool}) -> {X.ok(lo, S.at(J, i)) == False{} : Bool}:
  match J i:
    case Nil{} i:
      Nt.lt0.no({X.ok(lo, S.at([], i)) == False{} : Bool}, i, hi)
    case Con{+x, +t} 0n:
      Lc.not.true(X.ok(lo, x), Arr.BP.and.l(Bool.not(X.ok(lo, x)), X.allbad(lo, t), hJ))
    case Con{+x, +t} 1n+(+p):
      allbad.at(lo, t, p, hi, Arr.BP.and.r(Bool.not(X.ok(lo, x)), X.allbad(lo, t), hJ))

def tl(xs: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      []
    case Con{x, t}:
      t

def app.cancel(+J: List<&2, U32>, +x: List<&2, U32>, +y: List<&2, U32>, +e: {List.append(&2, U32, J, x) == List.append(&2, U32, J, y) : List<&2, U32>}) -> {x == y : List<&2, U32>}:
  match J:
    case Nil{}:
      e
    case Con{+h, +t}:
      app.cancel(t, x, y, Equal.cong(List<&2, U32>, List<&2, U32>, l => tl(l), Con{h, List.append(&2, U32, t, x)}, Con{h, List.append(&2, U32, t, y)}, e))

# The step
# --------

def ok.of(+lo: U32, +g: List<&2, U32>, +a: U32, +R: List<&2, U32>, +z: List<&2, U32>, +ez: {z == List.append(&2, U32, g, Con{a, R}) : List<&2, U32>}, +hz: {X.allok(lo, z) == True{} : Bool}) -> {X.ok(lo, a) == True{} : Bool}:
  +h = Va.allok.eq(lo, List.append(&2, U32, g, Con{a, R}), z, ez, hz)
  Arr.BP.and.l(X.ok(lo, a), X.allok(lo, R), Va.allok.r(lo, g, Con{a, R}, h))

# the contradiction, when a copy of length 1 + l at distance D > |g|
# reaches into J and its output reaches F = J ++ z with z all ok
def reach(+lo: U32, +J: List<&2, U32>, +g: List<&2, U32>, +l: Nat, +D: Nat, +hlt: {Nat.is_lt(List.length(&2, U32, g), D) == True{} : Bool}, +hr: {Nat.is_le(D, List.length(&2, U32, List.append(&2, U32, J, g))) == True{} : Bool}, +hJ: {X.allbad(lo, J) == True{} : Bool}, +F: List<&2, U32>, +gF: X.Grow<S.copy(1n+l, List.append(&2, U32, J, g), D), F>, +z: List<&2, U32>, +eF: {F == List.append(&2, U32, J, z) : List<&2, U32>}, +hz: {X.allok(lo, z) == True{} : Bool}) -> Empty:
  match gF:
    case X.Grow{+y, +e}:
      +O = List.append(&2, U32, J, g)
      +LJ = List.length(&2, U32, J)
      +LG = List.length(&2, U32, g)
      +i = Nat.sub(List.length(&2, U32, O), D)
      +a = S.at(O, i)
      +T = Ls.copy.tail(l, List.append(&2, U32, O, [a]), D)
      +eC = Ls.copy.app(l, List.append(&2, U32, O, [a]), D)
      +R = List.append(&2, U32, T, y)
      +eW = Equal.trans(List<&2, U32>, F, List.append(&2, U32, List.append(&2, U32, List.append(&2, U32, O, [a]), T), y), List.append(&2, U32, J, List.append(&2, U32, g, Con{a, R})),
        Equal.trans(List<&2, U32>, F, List.append(&2, U32, S.copy(l, List.append(&2, U32, O, [a]), D), y), List.append(&2, U32, List.append(&2, U32, List.append(&2, U32, O, [a]), T), y), e,
          Equal.cong(List<&2, U32>, List<&2, U32>, q => List.append(&2, U32, q, y), S.copy(l, List.append(&2, U32, O, [a]), D), List.append(&2, U32, List.append(&2, U32, O, [a]), T), eC)),
        Equal.trans(List<&2, U32>, List.append(&2, U32, List.append(&2, U32, List.append(&2, U32, O, [a]), T), y), List.append(&2, U32, List.append(&2, U32, O, [a]), R), List.append(&2, U32, J, List.append(&2, U32, g, Con{a, R})),
          Ls.app.assoc(List.append(&2, U32, O, [a]), T, y),
          Equal.trans(List<&2, U32>, List.append(&2, U32, List.append(&2, U32, O, [a]), R), List.append(&2, U32, O, Con{a, R}), List.append(&2, U32, J, List.append(&2, U32, g, Con{a, R})),
            Ls.app.assoc(O, [a], R),
            Ls.app.assoc(J, g, Con{a, R}))))
      +ez = app.cancel(J, z, List.append(&2, U32, g, Con{a, R}), Equal.trans(List<&2, U32>, List.append(&2, U32, J, z), F, List.append(&2, U32, J, List.append(&2, U32, g, Con{a, R})), Equal.sym(List<&2, U32>, F, List.append(&2, U32, J, z), eF), eW))
      +hok = ok.of(lo, g, a, R, z, ez, hz)
      +hr2 = Equal.trans(Bool, Nat.is_le(D, Nat.add(LJ, LG)), Nat.is_le(D, List.length(&2, U32, O)), True{}, Equal.cong(Nat, Bool, q => Nat.is_le(D, q), Nat.add(LJ, LG), List.length(&2, U32, O), Equal.sym(Nat, List.length(&2, U32, O), Nat.add(LJ, LG), Ls.len.app(J, g))), hr)
      +hi0 = sublt(LG, D, LJ, hlt, hr2)
      +hi = Equal.trans(Bool, Nat.is_lt(i, LJ), Nat.is_lt(Nat.sub(Nat.add(LJ, LG), D), LJ), True{}, Equal.cong(Nat, Bool, q => Nat.is_lt(Nat.sub(q, D), LJ), List.length(&2, U32, O), Nat.add(LJ, LG), Ls.len.app(J, g)), hi0)
      +hbad = Equal.trans(Bool, X.ok(lo, a), X.ok(lo, S.at(J, i)), False{}, Equal.cong(U32, Bool, q => X.ok(lo, q), a, S.at(J, i), at.app.l(J, g, i, hi)), allbad.at(lo, J, i, hi, hJ))
      Arr.C1.Bool.no.tf(Equal.trans(Bool, True{}, X.ok(lo, a), False{}, Equal.sym(Bool, X.ok(lo, a), True{}, hok), hbad))

def near.l(+lo: U32, +J: List<&2, U32>, +g: List<&2, U32>, +L: Nat, +D: Nat, +hL: {Nat.is_le(1n, L) == True{} : Bool}, +hr: {Nat.is_le(D, List.length(&2, U32, List.append(&2, U32, J, g))) == True{} : Bool}, +hJ: {X.allbad(lo, J) == True{} : Bool}, +F: List<&2, U32>, +gF: X.Grow<S.copy(L, List.append(&2, U32, J, g), D), F>, +z: List<&2, U32>, +eF: {F == List.append(&2, U32, J, z) : List<&2, U32>}, +hz: {X.allok(lo, z) == True{} : Bool}, +hlt: {Nat.is_lt(List.length(&2, U32, g), D) == True{} : Bool}) -> {Nat.is_le(D, List.length(&2, U32, g)) == True{} : Bool}:
  match L:
    case 0n:
      Arr.C1.Bool.clash.ft({Nat.is_le(D, List.length(&2, U32, g)) == True{} : Bool}, hL)
    case 1n+(+l):
      Empty.absurd({Nat.is_le(D, List.length(&2, U32, g)) == True{} : Bool}, reach(lo, J, g, l, D, hlt, hr, hJ, F, gF, z, eF, hz))

def near.c(+lo: U32, +J: List<&2, U32>, +g: List<&2, U32>, +L: Nat, +D: Nat, +hL: {Nat.is_le(1n, L) == True{} : Bool}, +hr: {Nat.is_le(D, List.length(&2, U32, List.append(&2, U32, J, g))) == True{} : Bool}, +hJ: {X.allbad(lo, J) == True{} : Bool}, +F: List<&2, U32>, +gF: X.Grow<S.copy(L, List.append(&2, U32, J, g), D), F>, +z: List<&2, U32>, +eF: {F == List.append(&2, U32, J, z) : List<&2, U32>}, +hz: {X.allok(lo, z) == True{} : Bool}, c: Bool, +ec: {Nat.is_le(D, List.length(&2, U32, g)) == c : Bool}) -> {Nat.is_le(D, List.length(&2, U32, g)) == True{} : Bool}:
  match c:
    case True{}:
      ec
    case False{}:
      near.l(lo, J, g, L, D, hL, hr, hJ, F, gF, z, eF, hz, le.false(D, List.length(&2, U32, g), ec))

# The induction: no reference reaches into h
# ------------------------------------------

def cast.gr(+a: List<&2, U32>, +b: List<&2, U32>, +W: List<&2, U32>, +e: {b == a : List<&2, U32>}, +g: X.Grow<b, W>) -> X.Grow<a, W>:
  %e : X.Grow<_, W>
  g

def codes.back(fu: Nat, +h: List<&2, U32>, +ll: List<&2, U32>, +dl: List<&2, U32>, +o: List<&2, U32>, +O: List<&2, U32>, +eO: {O == List.append(&2, U32, h, o) : List<&2, U32>}, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +kd: S.Codes<ll, dl, O, bits, o2, rest>, +lo: U32, +hJ: {X.allbad(lo, h) == True{} : Bool}, +W: List<&2, U32>, +Zz: List<&2, U32>, +eW: {W == List.append(&2, U32, h, Zz) : List<&2, U32>}, +hz: {X.allok(lo, Zz) == True{} : Bool}, +gW: X.Grow<o2, W>, +hf: {Nat.is_lt(Z.csz(ll, dl, O, bits, o2, rest, kd), fu) == True{} : Bool}) -> Wn.CW<ll, dl, h, o, bits, o2, rest>:
  match fu kd:
    case 0n kd:
      Rn.lt0.no(Wn.CW<ll, dl, h, o, bits, o2, rest>, Z.csz(ll, dl, O, bits, o2, rest, kd), hf)
    case 1n+(+u) S.Stop{+s, +ho}:
      Wn.CW{o, S.Stop{s, {==}}, Equal.trans(List<&2, U32>, o2, O, List.append(&2, U32, h, o), Equal.sym(List<&2, U32>, O, o2, ho), eO)}
    case 1n+(+u) S.Lit{+x, +b1, +s, +hx, +k}:
      +ox = List.append(&2, U32, o, [x])
      +eX = Equal.trans(List<&2, U32>, List.append(&2, U32, O, [x]), List.append(&2, U32, List.append(&2, U32, h, o), [x]), List.append(&2, U32, h, ox),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, [x]), O, List.append(&2, U32, h, o), eO),
        Ls.app.assoc(h, o, [x]))
      Wn.cw.lit(ll, dl, h, o, bits, o2, rest, x, b1, s, hx, codes.back(u, h, ll, dl, ox, List.append(&2, U32, O, [x]), eX, b1, o2, rest, k, lo, hJ, W, Zz, eW, hz, gW, hf))
    case 1n+(+u) S.Ref{+c, +b1, +s, +e, +b2, +eb, +hc, +dc, +b3, +ds, +hd, +f, +b4, +fb, +hr, +k}:
      +L = U32.to_nat(S.length(c, e))
      +D = U32.to_nat(S.distance(dc, f))
      +hrO = Equal.trans(Bool, Nat.is_le(D, List.length(&2, U32, List.append(&2, U32, h, o))), Nat.is_le(D, List.length(&2, U32, O)), True{}, Equal.cong(List<&2, U32>, Bool, z => Nat.is_le(D, List.length(&2, U32, z)), List.append(&2, U32, h, o), O, Equal.sym(List<&2, U32>, O, List.append(&2, U32, h, o), eO)), hr)
      +gF = cast.gr(S.copy(L, List.append(&2, U32, h, o), D), S.copy(L, O, D), W, Equal.cong(List<&2, U32>, List<&2, U32>, z => S.copy(L, z, D), O, List.append(&2, U32, h, o), eO), Pe.grow.trans(S.copy(L, O, D), o2, W, Pe.codes.grow0(ll, dl, S.copy(L, O, D), b4, o2, rest, k), gW))
      +hro = near.c(lo, h, o, L, D, Lc.len.ge1(c, e, b1, b2, hc, eb), hrO, hJ, W, gF, Zz, eW, hz, Nat.is_le(D, List.length(&2, U32, o)), {==})
      +oc = S.copy(L, o, D)
      +eC = Equal.trans(List<&2, U32>, S.copy(L, O, D), S.copy(L, List.append(&2, U32, h, o), D), List.append(&2, U32, h, oc),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => S.copy(L, z, D), O, List.append(&2, U32, h, o), eO),
        Ls.copy.ext(L, h, o, D, hro))
      Wn.cw.ref(ll, dl, h, o, bits, o2, rest, c, b1, s, e, b2, eb, hc, dc, b3, ds, hd, f, b4, fb, hro, codes.back(u, h, ll, dl, oc, S.copy(L, O, D), eC, b4, o2, rest, k, lo, hJ, W, Zz, eW, hz, gW, hf))

def codes.back0(+h: List<&2, U32>, +ll: List<&2, U32>, +dl: List<&2, U32>, +o: List<&2, U32>, +O: List<&2, U32>, +eO: {O == List.append(&2, U32, h, o) : List<&2, U32>}, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +kd: S.Codes<ll, dl, O, bits, o2, rest>, +lo: U32, +hJ: {X.allbad(lo, h) == True{} : Bool}, +W: List<&2, U32>, +Zz: List<&2, U32>, +eW: {W == List.append(&2, U32, h, Zz) : List<&2, U32>}, +hz: {X.allok(lo, Zz) == True{} : Bool}, +gW: X.Grow<o2, W>) -> Wn.CW<ll, dl, h, o, bits, o2, rest>:
  codes.back(1n+Z.csz(ll, dl, O, bits, o2, rest, kd), h, ll, dl, o, O, eO, bits, o2, rest, kd, lo, hJ, W, Zz, eW, hz, gW, Rn.lt.self(Z.csz(ll, dl, O, bits, o2, rest, kd)))

def block.back(+h: List<&2, U32>, +o: List<&2, U32>, +O: List<&2, U32>, +eO: {O == List.append(&2, U32, h, o) : List<&2, U32>}, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +blk: S.Block<O, bits, o2, rest>, +lo: U32, +hJ: {X.allbad(lo, h) == True{} : Bool}, +W: List<&2, U32>, +Zz: List<&2, U32>, +eW: {W == List.append(&2, U32, h, Zz) : List<&2, U32>}, +hz: {X.allok(lo, Zz) == True{} : Bool}, +gW: X.Grow<o2, W>) -> Wn.BW<h, o, bits, o2, rest>:
  match blk:
    case S.Stored{+b1, +t, +pad, +b2, +hp, +hpl, +ha, +len, +b3, +l, +nlen, +b4, +nl, +hn, +ys, +hyb, +hyl, +hy, +ho}:
      +eo = Equal.trans(List<&2, U32>, o2, List.append(&2, U32, O, ys), List.append(&2, U32, h, List.append(&2, U32, o, ys)), ho,
        Equal.trans(List<&2, U32>, List.append(&2, U32, O, ys), List.append(&2, U32, List.append(&2, U32, h, o), ys), List.append(&2, U32, h, List.append(&2, U32, o, ys)),
          Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, ys), O, List.append(&2, U32, h, o), eO),
          Ls.app.assoc(h, o, ys)))
      Wn.BW{List.append(&2, U32, o, ys), S.Stored{b1, t, pad, b2, hp, hpl, ha, len, b3, l, nlen, b4, nl, hn, ys, hyb, hyl, hy, {==}}, eo}
    case S.Fixed{+b1, +t, +k}:
      Wn.bw.fixed(h, o, bits, o2, rest, b1, t, codes.back0(h, S.FIXED_LL(), S.FIXED_DL(), o, O, eO, b1, o2, rest, k, lo, hJ, W, Zz, eW, hz, gW))
    case S.Dynamic{+b1, +t, +hlit, +b2, +h1, +hr, +hdist, +b3, +h2, +hclen, +b4, +h3, +cs, +b5, +h4, +hk, +ls, +b6, +h5, +hn, +hl, +hd, +k}:
      +N = U32.to_nat((hlit + 257 : U32))
      Wn.bw.dyn(h, o, bits, o2, rest, b1, t, hlit, b2, h1, hr, hdist, b3, h2, hclen, b4, h3, cs, b5, h4, hk, ls, b6, h5, hn, hl, hd, codes.back0(h, List.take(&2, U32, ls, N), List.drop(&2, U32, ls, N), o, O, eO, b6, o2, rest, k, lo, hJ, W, Zz, eW, hz, gW))

def blocks.back(fu: Nat, +h: List<&2, U32>, +o: List<&2, U32>, +O: List<&2, U32>, +eO: {O == List.append(&2, U32, h, o) : List<&2, U32>}, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +kd: S.Blocks<O, bits, o2, rest>, +lo: U32, +hJ: {X.allbad(lo, h) == True{} : Bool}, +W: List<&2, U32>, +Zz: List<&2, U32>, +eW: {W == List.append(&2, U32, h, Zz) : List<&2, U32>}, +hz: {X.allok(lo, Zz) == True{} : Bool}, +gW: X.Grow<o2, W>, +hf: {Nat.is_lt(Z.bsz(O, bits, o2, rest, kd), fu) == True{} : Bool}) -> X.WinB<h, o, bits, o2, rest>:
  match fu kd:
    case 0n kd:
      Rn.lt0.no(X.WinB<h, o, bits, o2, rest>, Z.bsz(O, bits, o2, rest, kd), hf)
    case 1n+(+u) S.Last{+b1, +f, +blk}:
      Wn.wb.last(h, o, bits, o2, rest, b1, f, block.back(h, o, O, eO, b1, o2, rest, blk, lo, hJ, W, Zz, eW, hz, gW))
    case 1n+(+u) S.More{+b1, +f, +mid, +b2, +blk, +k}:
      +y1 = List.drop(&2, U32, mid, List.length(&2, U32, h))
      +gM = Pe.grow.trans(mid, o2, W, Pe.blocks.grow0(mid, b2, o2, rest, k), gW)
      +bk = Wn.bw.k(h, o, b1, mid, b2, block.back(h, o, O, eO, b1, mid, b2, blk, lo, hJ, W, Zz, eW, hz, gM))
      Wn.wb.more(h, o, bits, o2, rest, b1, f, y1, b2, bk, blocks.back(u, h, y1, mid, Wn.bw.e(h, o, b1, mid, b2, block.back(h, o, O, eO, b1, mid, b2, blk, lo, hJ, W, Zz, eW, hz, gM)), b2, o2, rest, k, lo, hJ, W, Zz, eW, hz, gW, hf))

def run.back(fu: Nat, +h: List<&2, U32>, +o: List<&2, U32>, +O: List<&2, U32>, +eO: {O == List.append(&2, U32, h, o) : List<&2, U32>}, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +r: X.Run<O, bits, o2, rest>, +lo: U32, +hJ: {X.allbad(lo, h) == True{} : Bool}, +W: List<&2, U32>, +Zz: List<&2, U32>, +eW: {W == List.append(&2, U32, h, Zz) : List<&2, U32>}, +hz: {X.allok(lo, Zz) == True{} : Bool}, +gW: X.Grow<o2, W>, +hf: {Nat.is_lt(X.rlen(O, bits, o2, rest, r), fu) == True{} : Bool}) -> X.WinR<h, o, bits, o2, rest>:
  match fu r:
    case 0n r:
      Rn.lt0.no(X.WinR<h, o, bits, o2, rest>, X.rlen(O, bits, o2, rest, r), hf)
    case 1n+(+u) X.RNil{+ho, +hb}:
      X.WinR{o, X.RNil{{==}, hb}, Equal.trans(List<&2, U32>, o2, O, List.append(&2, U32, h, o), Equal.sym(List<&2, U32>, O, o2, ho), eO)}
    case 1n+(+u) X.RCon{+b1, +f, +mid, +b2, +blk, +k}:
      +y1 = List.drop(&2, U32, mid, List.length(&2, U32, h))
      +gM = Pe.grow.trans(mid, o2, W, Pe.run.grow0(mid, b2, o2, rest, k), gW)
      +bk = Wn.bw.k(h, o, b1, mid, b2, block.back(h, o, O, eO, b1, mid, b2, blk, lo, hJ, W, Zz, eW, hz, gM))
      Wn.wr.con(h, o, bits, o2, rest, b1, f, y1, b2, bk, run.back(u, h, y1, mid, Wn.bw.e(h, o, b1, mid, b2, block.back(h, o, O, eO, b1, mid, b2, blk, lo, hJ, W, Zz, eW, hz, gM)), b2, o2, rest, k, lo, hJ, W, Zz, eW, hz, gW, hf))

# blocks after h ++ o, h with no ok element, whose output after h is all
# ok: the blocks are ones after o alone, h before their output
def blocks.back0(+h: List<&2, U32>, +o: List<&2, U32>, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +kd: S.Blocks<List.append(&2, U32, h, o), bits, o2, rest>, +lo: U32, +hJ: {X.allbad(lo, h) == True{} : Bool}, +Zz: List<&2, U32>, +eW: {o2 == List.append(&2, U32, h, Zz) : List<&2, U32>}, +hz: {X.allok(lo, Zz) == True{} : Bool}) -> X.WinB<h, o, bits, o2, rest>:
  blocks.back(1n+Z.bsz(List.append(&2, U32, h, o), bits, o2, rest, kd), h, o, List.append(&2, U32, h, o), {==}, bits, o2, rest, kd, lo, hJ, o2, Zz, eW, hz, Pe.grow.refl(o2, o2, {==}), Rn.lt.self(Z.bsz(List.append(&2, U32, h, o), bits, o2, rest, kd)))

def run.back0(+h: List<&2, U32>, +o: List<&2, U32>, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +r: X.Run<List.append(&2, U32, h, o), bits, o2, rest>, +lo: U32, +hJ: {X.allbad(lo, h) == True{} : Bool}, +Zz: List<&2, U32>, +eW: {o2 == List.append(&2, U32, h, Zz) : List<&2, U32>}, +hz: {X.allok(lo, Zz) == True{} : Bool}) -> X.WinR<h, o, bits, o2, rest>:
  run.back(1n+X.rlen(List.append(&2, U32, h, o), bits, o2, rest, r), h, o, List.append(&2, U32, h, o), {==}, bits, o2, rest, r, lo, hJ, o2, Zz, eW, hz, Pe.grow.refl(o2, o2, {==}), Rn.lt.self(X.rlen(List.append(&2, U32, h, o), bits, o2, rest, r)))
