# tar create's fill, the stream: a fill takes its bytes off the front of
# what is still to come (ST), whatever it stops at.
import Base
import ../../deflate/proof/array.bend as Arr
import ../../deflate/proof/packed.bend as Pk
import ../../deflate/proof/link.bend as Lk
import ../../deflate/proof/tar1.bend as T1
import ../../deflate/proof/tar2.bend as T2
import ../../deflate/proof/tar3.bend as T3
import ../../deflate/tar.bend as T
import ../../ustar/ustar.bend as Ustar
import ../core.bend as Tar
import ./fm.bend as M

# Small facts
# -----------

def andl(a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      Arr.C1.Bool.clash.ft({False{} == True{} : Bool}, h)

def andr(a: Bool, +b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      Arr.C1.Bool.clash.ft({b == True{} : Bool}, h)

def drop0(xs: List<&2, U32>) -> {List.drop(&2, U32, xs, 0n) == xs : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{h, t}:
      {==}

# a list is its first t, then the rest
def td(ys: List<&2, U32>, t: Nat) -> {ys == T.app(List.take(&2, U32, ys, t), List.drop(&2, U32, ys, t)) : List<&2, U32>}:
  match ys, t:
    case Nil{}, t:
      {==}
    case Con{h, tl}, 0n:
      {==}
    case Con{+h, +tl}, 1n+p:
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{h, z}, tl, T.app(List.take(&2, U32, tl, p), List.drop(&2, U32, tl, p)), td(tl, p))

def dd(xs: List<&2, U32>, a: Nat, +t: Nat) -> {List.drop(&2, U32, List.drop(&2, U32, xs, a), t) == List.drop(&2, U32, xs, Nat.add(a, t)) : List<&2, U32>}:
  match xs, a:
    case Nil{}, a:
      {==}
    case Con{h, tl}, 0n:
      {==}
    case Con{h, tl}, 1n+p:
      dd(tl, p, t)

def dlen(xs: List<&2, U32>) -> {List.drop(&2, U32, xs, Pk.lenn(xs)) == [] : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{h, t}:
      dlen(t)

def zsplit(a: Nat, +b: Nat) -> {T.zeros(Nat.add(a, b)) == T.app(T.zeros(a), T.zeros(b)) : List<&2, U32>}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{0, z}, T.zeros(Nat.add(p, b)), T.app(T.zeros(p), T.zeros(b)), zsplit(p, b))

# drop a, then a + t: the chunk between
def dchunk(+X: List<&2, U32>, +A: Nat, +Tt: Nat, +Y: List<&2, U32>) -> {T.app(List.drop(&2, U32, X, A), Y) == T.app(List.take(&2, U32, List.drop(&2, U32, X, A), Tt), T.app(List.drop(&2, U32, X, Nat.add(A, Tt)), Y)) : List<&2, U32>}:
  -L = List<&2, U32>
  +DX = List.drop(&2, U32, X, A)
  +C = List.take(&2, U32, DX, Tt)
  +e1 = Equal.cong(L, L, z => T.app(z, Y), DX, T.app(C, List.drop(&2, U32, DX, Tt)), td(DX, Tt))
  +e2 = T1.app.assoc(C, List.drop(&2, U32, DX, Tt), Y)
  +e3 = Equal.cong(L, L, z => T.app(C, T.app(z, Y)), List.drop(&2, U32, DX, Tt), List.drop(&2, U32, X, Nat.add(A, Tt)), dd(X, A, Tt))
  Equal.trans(L, T.app(DX, Y), T.app(T.app(C, List.drop(&2, U32, DX, Tt)), Y), T.app(C, T.app(List.drop(&2, U32, X, Nat.add(A, Tt)), Y)), e1,
    Equal.trans(L, T.app(T.app(C, List.drop(&2, U32, DX, Tt)), Y), T.app(C, T.app(List.drop(&2, U32, DX, Tt), Y)), T.app(C, T.app(List.drop(&2, U32, X, Nat.add(A, Tt)), Y)), e2, e3))

# The steps
# ---------

# a data step: its chunk, then the rest
def DS.f(+W: List<&2, Tar.Wf>, +n: String, +s: U32, +at: U32, +rest: List<&2, M.TmD>, +take: U32, +nx: U32, +hn: {Nat.is_eq(U32.to_nat(nx), Nat.add(U32.to_nat(at), U32.to_nat(take))) == True{} : Bool})
    -> {M.gs(W, M.DData{n, s, at, rest}) == T.app(M.chunk(W, n, at, take), M.gs(W, M.DData{n, s, nx, rest})) : List<&2, U32>}:
  -L = List<&2, U32>
  +X = Tar.look(W, n)
  +A = U32.to_nat(at)
  +Tt = U32.to_nat(take)
  +Y = T.app(T.zeros(U32.to_nat(Ustar.padding(s))), M.ms(W, rest))
  +C = M.chunk(W, n, at, take)
  +e0 = dchunk(X, A, Tt, Y)
  +en = Pk.eq.true(U32.to_nat(nx), Nat.add(A, Tt), hn)
  Equal.trans(L, T.app(List.drop(&2, U32, X, A), Y), T.app(C, T.app(List.drop(&2, U32, X, Nat.add(A, Tt)), Y)), T.app(C, T.app(List.drop(&2, U32, X, U32.to_nat(nx)), Y)), e0,
    Equal.cong(Nat, L, z => T.app(C, T.app(List.drop(&2, U32, X, z), Y)), Nat.add(A, Tt), U32.to_nat(nx), Equal.sym(Nat, U32.to_nat(nx), Nat.add(A, Tt), en)))

def DS.t(+W: List<&2, Tar.Wf>, +n: String, +s: U32, +at: U32, +rest: List<&2, M.TmD>, +take: U32, +nx: U32, +eb: {U32.is_eq(nx, s) == True{} : Bool}, +hn: {Nat.is_eq(U32.to_nat(nx), Nat.add(U32.to_nat(at), U32.to_nat(take))) == True{} : Bool}, +hs: {Nat.is_eq(U32.to_nat(s), Pk.lenn(Tar.look(W, n))) == True{} : Bool})
    -> {M.gs(W, M.DData{n, s, at, rest}) == T.app(M.chunk(W, n, at, take), M.gs(W, M.DPad{rest, Ustar.padding(s)})) : List<&2, U32>}:
  -L = List<&2, U32>
  +X = Tar.look(W, n)
  +A = U32.to_nat(at)
  +Tt = U32.to_nat(take)
  +Y = T.app(T.zeros(U32.to_nat(Ustar.padding(s))), M.ms(W, rest))
  +C = M.chunk(W, n, at, take)
  +e0 = dchunk(X, A, Tt, Y)
  +en = Pk.eq.true(U32.to_nat(nx), Nat.add(A, Tt), hn)
  +es = T2.ueq(nx, s, eb)
  +e1 = Equal.trans(Nat, Nat.add(A, Tt), U32.to_nat(nx), Pk.lenn(X), Equal.sym(Nat, U32.to_nat(nx), Nat.add(A, Tt), en),
    Equal.trans(Nat, U32.to_nat(nx), U32.to_nat(s), Pk.lenn(X), Equal.cong(U32, Nat, z => U32.to_nat(z), nx, s, es), Pk.eq.true(U32.to_nat(s), Pk.lenn(X), hs)))
  +e2 = Equal.trans(L, List.drop(&2, U32, X, Nat.add(A, Tt)), List.drop(&2, U32, X, Pk.lenn(X)), [], Equal.cong(Nat, L, z => List.drop(&2, U32, X, z), Nat.add(A, Tt), Pk.lenn(X), e1), dlen(X))
  Equal.trans(L, T.app(List.drop(&2, U32, X, A), Y), T.app(C, T.app(List.drop(&2, U32, X, Nat.add(A, Tt)), Y)), T.app(C, Y), e0,
    Equal.cong(L, L, z => T.app(C, T.app(z, Y)), List.drop(&2, U32, X, Nat.add(A, Tt)), [], e2))

def DS(b: Bool, +W: List<&2, Tar.Wf>, +n: String, +s: U32, +at: U32, +rest: List<&2, M.TmD>, +take: U32, +nx: U32, +eb: {U32.is_eq(nx, s) == b : Bool}, +hn: {Nat.is_eq(U32.to_nat(nx), Nat.add(U32.to_nat(at), U32.to_nat(take))) == True{} : Bool}, +hs: {Nat.is_eq(U32.to_nat(s), Pk.lenn(Tar.look(W, n))) == True{} : Bool})
    -> {M.gs(W, M.DData{n, s, at, rest}) == T.app(M.chunk(W, n, at, take), M.gs(W, M.dnext(n, s, nx, rest, b))) : List<&2, U32>}:
  match b:
    case False{}:
      DS.f(W, n, s, at, rest, take, nx, hn)
    case True{}:
      DS.t(W, n, s, at, rest, take, nx, eb, hn, hs)

# a pad step: its zeros, then the rest
def PZ(+ll: U32, +take: U32, +nl: U32, +hl: {Nat.is_eq(U32.to_nat(ll), Nat.add(U32.to_nat(take), U32.to_nat(nl))) == True{} : Bool}) -> {T.zeros(U32.to_nat(ll)) == T.app(T.zeros(U32.to_nat(take)), T.zeros(U32.to_nat(nl))) : List<&2, U32>}:
  -L = List<&2, U32>
  +Tt = U32.to_nat(take)
  +NL = U32.to_nat(nl)
  +el = Pk.eq.true(U32.to_nat(ll), Nat.add(Tt, NL), hl)
  Equal.trans(L, T.zeros(U32.to_nat(ll)), T.zeros(Nat.add(Tt, NL)), T.app(T.zeros(Tt), T.zeros(NL)), Equal.cong(Nat, L, z => T.zeros(z), U32.to_nat(ll), Nat.add(Tt, NL), el), zsplit(Tt, NL))

def PS.f(+W: List<&2, Tar.Wf>, +rest: List<&2, M.TmD>, +ll: U32, +take: U32, +nl: U32, +hl: {Nat.is_eq(U32.to_nat(ll), Nat.add(U32.to_nat(take), U32.to_nat(nl))) == True{} : Bool})
    -> {M.gs(W, M.DPad{rest, ll}) == T.app(T.zeros(U32.to_nat(take)), M.gs(W, M.DPad{rest, nl})) : List<&2, U32>}:
  -L = List<&2, U32>
  +Z = M.ms(W, rest)
  +Zt = T.zeros(U32.to_nat(take))
  +Zn = T.zeros(U32.to_nat(nl))
  Equal.trans(L, T.app(T.zeros(U32.to_nat(ll)), Z), T.app(T.app(Zt, Zn), Z), T.app(Zt, T.app(Zn, Z)), Equal.cong(L, L, z => T.app(z, Z), T.zeros(U32.to_nat(ll)), T.app(Zt, Zn), PZ(ll, take, nl, hl)), T1.app.assoc(Zt, Zn, Z))

def PS.t(+W: List<&2, Tar.Wf>, +rest: List<&2, M.TmD>, +ll: U32, +take: U32, +nl: U32, +eb: {U32.is_eq(nl, 0) == True{} : Bool}, +hl: {Nat.is_eq(U32.to_nat(ll), Nat.add(U32.to_nat(take), U32.to_nat(nl))) == True{} : Bool})
    -> {M.gs(W, M.DPad{rest, ll}) == T.app(T.zeros(U32.to_nat(take)), M.gs(W, M.DFiles{rest})) : List<&2, U32>}:
  -L = List<&2, U32>
  +Z = M.ms(W, rest)
  +Zt = T.zeros(U32.to_nat(take))
  +Zn = T.zeros(U32.to_nat(nl))
  +e2 = Equal.cong(U32, L, z => T.app(Zt, T.app(T.zeros(U32.to_nat(z)), Z)), nl, 0, T2.ueq(nl, 0, eb))
  Equal.trans(L, M.gs(W, M.DPad{rest, ll}), T.app(Zt, T.app(Zn, Z)), T.app(Zt, Z), PS.f(W, rest, ll, take, nl, hl), e2)

def PS(b: Bool, +W: List<&2, Tar.Wf>, +rest: List<&2, M.TmD>, +ll: U32, +take: U32, +nl: U32, +eb: {U32.is_eq(nl, 0) == b : Bool}, +hl: {Nat.is_eq(U32.to_nat(ll), Nat.add(U32.to_nat(take), U32.to_nat(nl))) == True{} : Bool})
    -> {M.gs(W, M.DPad{rest, ll}) == T.app(T.zeros(U32.to_nat(take)), M.gs(W, M.pnext(rest, nl, b))) : List<&2, U32>}:
  match b:
    case False{}:
      PS.f(W, rest, ll, take, nl, hl)
    case True{}:
      PS.t(W, rest, ll, take, nl, eb, hl)

# a zero step: its zeros, then the rest
def ZS.t(+W: List<&2, Tar.Wf>, +ll: U32, +take: U32, +nl: U32, +eb: {U32.is_eq(nl, 0) == True{} : Bool}, +hl: {Nat.is_eq(U32.to_nat(ll), Nat.add(U32.to_nat(take), U32.to_nat(nl))) == True{} : Bool})
    -> {M.gs(W, M.DZero{ll}) == T.app(T.zeros(U32.to_nat(take)), M.gs(W, M.DDone{})) : List<&2, U32>}:
  -L = List<&2, U32>
  +Zt = T.zeros(U32.to_nat(take))
  +e2 = Equal.cong(U32, L, z => T.app(Zt, T.zeros(U32.to_nat(z))), nl, 0, T2.ueq(nl, 0, eb))
  Equal.trans(L, T.zeros(U32.to_nat(ll)), T.app(Zt, T.zeros(U32.to_nat(nl))), T.app(Zt, []), PZ(ll, take, nl, hl), e2)

def ZS(b: Bool, +W: List<&2, Tar.Wf>, +ll: U32, +take: U32, +nl: U32, +eb: {U32.is_eq(nl, 0) == b : Bool}, +hl: {Nat.is_eq(U32.to_nat(ll), Nat.add(U32.to_nat(take), U32.to_nat(nl))) == True{} : Bool})
    -> {M.gs(W, M.DZero{ll}) == T.app(T.zeros(U32.to_nat(take)), M.gs(W, M.znext(nl, b))) : List<&2, U32>}:
  match b:
    case False{}:
      PZ(ll, take, nl, hl)
    case True{}:
      ZS.t(W, ll, take, nl, eb, hl)

# The stream
# ----------

def pkr(+W: List<&2, Tar.Wf>, r: M.PfR) -> {Lk.rev_onto(M.gs(W, M.pf.g(M.pk(r))), M.pf.acc(M.pk(r))) == Lk.rev_onto(M.gs(W, M.pf.g(r)), M.pf.acc(r)) : List<&2, U32>}:
  match r:
    case M.PfR{g, a, p, d, k}:
      {==}

# a head step keeps the stream, written or not
def ST.h(ft: Bool, +W: List<&2, Tar.Wf>, +nm: String, +sz: U32, +rest: List<&2, M.TmD>, +acc: List<&2, U32>) -> {Lk.rev_onto(M.gs(W, M.DFiles{Con{M.TmD{nm, sz}, rest}}), acc) == Lk.rev_onto(M.gs(W, M.hsrc(ft, nm, sz, rest)), M.hacc(ft, nm, sz, acc)) : List<&2, U32>}:
  match ft:
    case True{}:
      +hb = M.hbytes(nm, sz)
      +X = Tar.look(W, nm)
      +Y = T.app(T.zeros(U32.to_nat(Ustar.padding(sz))), M.ms(W, rest))
      +a1 = Lk.rev_onto(hb, acc)
      +e1 = T3.ro.app(hb, T.app(X, Y), acc)
      +e2 = Equal.cong(List<&2, U32>, List<&2, U32>, z => Lk.rev_onto(T.app(z, Y), a1), X, List.drop(&2, U32, X, 0n), Equal.sym(List<&2, U32>, List.drop(&2, U32, X, 0n), X, drop0(X)))
      Equal.trans(List<&2, U32>, Lk.rev_onto(T.app(hb, T.app(X, Y)), acc), Lk.rev_onto(T.app(X, Y), a1), Lk.rev_onto(T.app(List.drop(&2, U32, X, 0n), Y), a1), e1, e2)
    case False{}:
      {==}

def ST(+f: Nat, +more: Bool, +g: M.GsD, +acc: List<&2, U32>, +pos: U32, +lim: U32, +W: List<&2, Tar.Wf>, +D: Nat, +h: {M.pok(f, more, g, acc, pos, lim, W, D) == True{} : Bool})
    -> {Lk.rev_onto(M.gs(W, g), acc) == Lk.rev_onto(M.gs(W, M.pf.g(M.pf(f, more, g, acc, pos, lim, W))), M.pf.acc(M.pf(f, more, g, acc, pos, lim, W))) : List<&2, U32>}:
  match f, more, g:
    case 0n, True{}, M.DFiles{Nil{}}:
      {==}
    case 0n, True{}, M.DFiles{Con{M.TmD{name, size}, rest}}:
      {==}
    case 0n, True{}, M.DData{name, size, at, rest}:
      {==}
    case 0n, True{}, M.DPad{rest, left}:
      {==}
    case 0n, True{}, M.DZero{left}:
      {==}
    case 0n, True{}, M.DDone{}:
      {==}
    case 0n, False{}, M.DFiles{Nil{}}:
      {==}
    case 0n, False{}, M.DFiles{Con{M.TmD{name, size}, rest}}:
      {==}
    case 0n, False{}, M.DData{name, size, at, rest}:
      {==}
    case 0n, False{}, M.DPad{rest, left}:
      {==}
    case 0n, False{}, M.DZero{left}:
      {==}
    case 0n, False{}, M.DDone{}:
      {==}
    case 1n+p, False{}, M.DFiles{Nil{}}:
      {==}
    case 1n+p, False{}, M.DFiles{Con{M.TmD{name, size}, rest}}:
      {==}
    case 1n+p, False{}, M.DData{name, size, at, rest}:
      {==}
    case 1n+p, False{}, M.DPad{rest, left}:
      {==}
    case 1n+p, False{}, M.DZero{left}:
      {==}
    case 1n+p, False{}, M.DDone{}:
      {==}
    case 1n+p, True{}, M.DDone{}:
      {==}
    case 1n+p, True{}, M.DFiles{Nil{}}:
      ST(p, True{}, M.DZero{1024}, acc, pos, lim, W, D, h)
    case 1n+p, True{}, M.DFiles{Con{M.TmD{name, size}, +rest}}:
      +nm = name
      +sz = size
      +ft = M.hfits(nm, pos, lim)
      +more1 = Bool.and(ft, U32.is_lt(M.hnext(nm, pos), lim))
      +g1 = M.hsrc(ft, nm, sz, rest)
      +a1 = M.hacc(ft, nm, sz, acc)
      +np = M.hpos(ft, nm, sz, pos)
      +R = M.pf(p, more1, g1, a1, np, lim, W)
      +ih = ST(p, more1, g1, a1, np, lim, W, D, andr(M.hroomf(ft, D, nm, sz, acc), M.pok(p, more1, g1, a1, np, lim, W, D), andr(M.at0(pos, acc), Bool.and(M.hroomf(ft, D, nm, sz, acc), M.pok(p, more1, g1, a1, np, lim, W, D)), h)))
      Equal.trans(List<&2, U32>, Lk.rev_onto(M.gs(W, M.DFiles{Con{M.TmD{nm, sz}, rest}}), acc), Lk.rev_onto(M.gs(W, g1), a1), Lk.rev_onto(M.gs(W, M.pf.g(R)), M.pf.acc(R)), ST.h(ft, W, nm, sz, rest, acc), ih)
    case 1n+p, True{}, M.DData{name, size, at, +rest}:
      +nm = name
      +sz = size
      +aa = at
      +take = M.dtake(sz, aa, pos, lim)
      +nx = (aa + take : U32)
      +np = (pos + take : U32)
      +C = M.chunk(W, nm, aa, take)
      +a1 = Lk.rev_onto(C, acc)
      +g1 = M.dnext(nm, sz, nx, rest, U32.is_eq(nx, sz))
      +more1 = U32.is_lt(np, lim)
      +R = M.pf(p, more1, g1, a1, np, lim, W)
      +P1 = M.at0(pos, acc)
      +P2 = M.room(D, C, acc)
      +P3 = Nat.is_eq(U32.to_nat(sz), Pk.lenn(Tar.look(W, nm)))
      +P4 = Nat.is_eq(U32.to_nat(nx), Nat.add(U32.to_nat(aa), U32.to_nat(take)))
      +P5 = M.pok(p, more1, g1, a1, np, lim, W, D)
      +h2 = andr(P1, Bool.and(P2, Bool.and(P3, Bool.and(P4, P5))), h)
      +h3 = andr(P2, Bool.and(P3, Bool.and(P4, P5)), h2)
      +h4 = andr(P3, Bool.and(P4, P5), h3)
      +ih = ST(p, more1, g1, a1, np, lim, W, D, andr(P4, P5, h4))
      +ds = DS(U32.is_eq(nx, sz), W, nm, sz, aa, rest, take, nx, {==}, andl(P4, P5, h4), andl(P3, Bool.and(P4, P5), h3))
      +e1 = Equal.cong(List<&2, U32>, List<&2, U32>, z => Lk.rev_onto(z, acc), M.gs(W, M.DData{nm, sz, aa, rest}), T.app(C, M.gs(W, g1)), ds)
      +e2 = T3.ro.app(C, M.gs(W, g1), acc)
      +e4 = Equal.sym(List<&2, U32>, Lk.rev_onto(M.gs(W, M.pf.g(M.pk(R))), M.pf.acc(M.pk(R))), Lk.rev_onto(M.gs(W, M.pf.g(R)), M.pf.acc(R)), pkr(W, R))
      Equal.trans(List<&2, U32>, Lk.rev_onto(M.gs(W, M.DData{nm, sz, aa, rest}), acc), Lk.rev_onto(T.app(C, M.gs(W, g1)), acc), Lk.rev_onto(M.gs(W, M.pf.g(M.pk(R))), M.pf.acc(M.pk(R))), e1,
        Equal.trans(List<&2, U32>, Lk.rev_onto(T.app(C, M.gs(W, g1)), acc), Lk.rev_onto(M.gs(W, g1), a1), Lk.rev_onto(M.gs(W, M.pf.g(M.pk(R))), M.pf.acc(M.pk(R))), e2,
          Equal.trans(List<&2, U32>, Lk.rev_onto(M.gs(W, g1), a1), Lk.rev_onto(M.gs(W, M.pf.g(R)), M.pf.acc(R)), Lk.rev_onto(M.gs(W, M.pf.g(M.pk(R))), M.pf.acc(M.pk(R))), ih, e4)))
    case 1n+p, True{}, M.DPad{+rest, left}:
      +ll = left
      +take = M.ptake(ll, pos, lim)
      +nl = (ll - take : U32)
      +np = (pos + take : U32)
      +Zt = T.zeros(U32.to_nat(take))
      +a1 = Lk.rev_onto(Zt, acc)
      +g1 = M.pnext(rest, nl, U32.is_eq(nl, 0))
      +more1 = U32.is_le((np + 512 : U32), lim)
      +P1 = Nat.is_eq(U32.to_nat(ll), Nat.add(U32.to_nat(take), U32.to_nat(nl)))
      +P2 = M.pok(p, more1, g1, a1, np, lim, W, D)
      +R = M.pf(p, more1, g1, a1, np, lim, W)
      +ih = ST(p, more1, g1, a1, np, lim, W, D, andr(P1, P2, h))
      +ps = PS(U32.is_eq(nl, 0), W, rest, ll, take, nl, {==}, andl(P1, P2, h))
      +e1 = Equal.cong(List<&2, U32>, List<&2, U32>, z => Lk.rev_onto(z, acc), M.gs(W, M.DPad{rest, ll}), T.app(Zt, M.gs(W, g1)), ps)
      +e2 = T3.ro.app(Zt, M.gs(W, g1), acc)
      Equal.trans(List<&2, U32>, Lk.rev_onto(M.gs(W, M.DPad{rest, ll}), acc), Lk.rev_onto(T.app(Zt, M.gs(W, g1)), acc), Lk.rev_onto(M.gs(W, M.pf.g(R)), M.pf.acc(R)), e1,
        Equal.trans(List<&2, U32>, Lk.rev_onto(T.app(Zt, M.gs(W, g1)), acc), Lk.rev_onto(M.gs(W, g1), a1), Lk.rev_onto(M.gs(W, M.pf.g(R)), M.pf.acc(R)), e2, ih))
    case 1n+p, True{}, M.DZero{left}:
      +ll = left
      +take = M.ptake(ll, pos, lim)
      +nl = (ll - take : U32)
      +np = (pos + take : U32)
      +Zt = T.zeros(U32.to_nat(take))
      +a1 = Lk.rev_onto(Zt, acc)
      +g1 = M.znext(nl, U32.is_eq(nl, 0))
      +more1 = U32.is_lt(np, lim)
      +P1 = Nat.is_eq(U32.to_nat(ll), Nat.add(U32.to_nat(take), U32.to_nat(nl)))
      +P2 = M.pok(p, more1, g1, a1, np, lim, W, D)
      +R = M.pf(p, more1, g1, a1, np, lim, W)
      +ih = ST(p, more1, g1, a1, np, lim, W, D, andr(P1, P2, h))
      +zs = ZS(U32.is_eq(nl, 0), W, ll, take, nl, {==}, andl(P1, P2, h))
      +e1 = Equal.cong(List<&2, U32>, List<&2, U32>, z => Lk.rev_onto(z, acc), M.gs(W, M.DZero{ll}), T.app(Zt, M.gs(W, g1)), zs)
      +e2 = T3.ro.app(Zt, M.gs(W, g1), acc)
      Equal.trans(List<&2, U32>, Lk.rev_onto(M.gs(W, M.DZero{ll}), acc), Lk.rev_onto(T.app(Zt, M.gs(W, g1)), acc), Lk.rev_onto(M.gs(W, M.pf.g(R)), M.pf.acc(R)), e1,
        Equal.trans(List<&2, U32>, Lk.rev_onto(T.app(Zt, M.gs(W, g1)), acc), Lk.rev_onto(M.gs(W, g1), a1), Lk.rev_onto(M.gs(W, M.pf.g(R)), M.pf.acc(R)), e2, ih))
