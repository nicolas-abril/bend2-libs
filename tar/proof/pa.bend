# A fill's steps do not look at what the batch already holds: run from any
# acc, it is the run from [] with acc behind (PFA).
import Base
import ../../deflate/proof/link.bend as Lk
import ../../deflate/proof/tar1.bend as T1
import ../../deflate/tar.bend as T
import ../core.bend as Tar
import ./fm.bend as M
import ./pl2.bend as PL2

def pfx(r: M.PfR, +acc: List<&2, U32>) -> M.PfR:
  match r:
    case M.PfR{g, a, p, d, k}:
      M.PfR{g, T.app(a, acc), p, d, k}

def PX(r: M.PfR, +acc: List<&2, U32>) -> {M.pk(pfx(r, acc)) == pfx(M.pk(r), acc) : M.PfR}:
  match r:
    case M.PfR{g, a, p, d, k}:
      {==}

def PXX(r: M.PfR, +x: List<&2, U32>, +y: List<&2, U32>) -> {pfx(pfx(r, x), y) == pfx(r, T.app(x, y)) : M.PfR}:
  match r:
    case M.PfR{+g, +a, +p, +d, +k}:
      Equal.cong(List<&2, U32>, M.PfR, z => M.PfR{g, z, p, d, k}, T.app(T.app(a, x), y), T.app(a, T.app(x, y)), T1.app.assoc(a, x, y))

# a step that puts xs: from acc, as from [] with acc behind
def SA(+xs: List<&2, U32>, +acc: List<&2, U32>, +A: M.PfR, +B: M.PfR, +C: M.PfR,
    +e1: {A == pfx(B, Lk.rev_onto(xs, acc)) : M.PfR},
    +e2: {C == pfx(B, Lk.rev_onto(xs, [])) : M.PfR})
    -> {A == pfx(C, acc) : M.PfR}:
  Equal.trans(M.PfR, A, pfx(B, Lk.rev_onto(xs, acc)), pfx(C, acc), e1,
    Equal.trans(M.PfR, pfx(B, Lk.rev_onto(xs, acc)), pfx(B, T.app(Lk.rev_onto(xs, []), acc)), pfx(C, acc),
      Equal.cong(List<&2, U32>, M.PfR, z => pfx(B, z), Lk.rev_onto(xs, acc), T.app(Lk.rev_onto(xs, []), acc), PL2.ro.app2(xs, [], acc)),
      Equal.trans(M.PfR, pfx(B, T.app(Lk.rev_onto(xs, []), acc)), pfx(pfx(B, Lk.rev_onto(xs, [])), acc), pfx(C, acc),
        Equal.sym(M.PfR, pfx(pfx(B, Lk.rev_onto(xs, [])), acc), pfx(B, T.app(Lk.rev_onto(xs, []), acc)), PXX(B, Lk.rev_onto(xs, []), acc)),
        Equal.cong(M.PfR, M.PfR, z => pfx(z, acc), pfx(B, Lk.rev_onto(xs, [])), C, Equal.sym(M.PfR, C, pfx(B, Lk.rev_onto(xs, [])), e2)))))

# a head step, written or not
def PFA.h(ft: Bool, +nm: String, +sz: U32, +acc: List<&2, U32>, +p: Nat, +mo: Bool, +g: M.GsD, +np: U32, +lim: U32, +W: List<&2, Tar.Wf>,
    +eA: {M.pf(p, mo, g, M.hacc(ft, nm, sz, acc), np, lim, W) == pfx(M.pf(p, mo, g, [], np, lim, W), M.hacc(ft, nm, sz, acc)) : M.PfR},
    +eC: {M.pf(p, mo, g, M.hacc(ft, nm, sz, []), np, lim, W) == pfx(M.pf(p, mo, g, [], np, lim, W), M.hacc(ft, nm, sz, [])) : M.PfR})
    -> {M.pf(p, mo, g, M.hacc(ft, nm, sz, acc), np, lim, W) == pfx(M.pf(p, mo, g, M.hacc(ft, nm, sz, []), np, lim, W), acc) : M.PfR}:
  match ft:
    case True{}:
      +hb = M.hbytes(nm, sz)
      SA(hb, acc, M.pf(p, mo, g, Lk.rev_onto(hb, acc), np, lim, W), M.pf(p, mo, g, [], np, lim, W), M.pf(p, mo, g, Lk.rev_onto(hb, []), np, lim, W), eA, eC)
    case False{}:
      eA

def PFA(+f: Nat, +more: Bool, +g: M.GsD, +acc: List<&2, U32>, +pos: U32, +lim: U32, +W: List<&2, Tar.Wf>)
    -> {M.pf(f, more, g, acc, pos, lim, W) == pfx(M.pf(f, more, g, [], pos, lim, W), acc) : M.PfR}:
  match f, more, g:
    case 0n, True{}, M.DFiles{Nil{}}:
      {==}
    case 0n, True{}, M.DFiles{Con{M.TmD{nm, sz}, rest}}:
      {==}
    case 0n, True{}, M.DData{nm, sz, aa, rest}:
      {==}
    case 0n, True{}, M.DPad{rest, ll}:
      {==}
    case 0n, True{}, M.DZero{ll}:
      {==}
    case 0n, True{}, M.DDone{}:
      {==}
    case 0n, False{}, M.DFiles{Nil{}}:
      {==}
    case 0n, False{}, M.DFiles{Con{M.TmD{nm, sz}, rest}}:
      {==}
    case 0n, False{}, M.DData{nm, sz, aa, rest}:
      {==}
    case 0n, False{}, M.DPad{rest, ll}:
      {==}
    case 0n, False{}, M.DZero{ll}:
      {==}
    case 0n, False{}, M.DDone{}:
      {==}
    case 1n+p, False{}, M.DFiles{Nil{}}:
      {==}
    case 1n+p, False{}, M.DFiles{Con{M.TmD{nm, sz}, rest}}:
      {==}
    case 1n+p, False{}, M.DData{nm, sz, aa, rest}:
      {==}
    case 1n+p, False{}, M.DPad{rest, ll}:
      {==}
    case 1n+p, False{}, M.DZero{ll}:
      {==}
    case 1n+p, False{}, M.DDone{}:
      {==}
    case 1n+p, True{}, M.DDone{}:
      {==}
    case 1n+p, True{}, M.DFiles{Nil{}}:
      PFA(p, True{}, M.DZero{1024}, acc, pos, lim, W)
    case 1n+p, True{}, M.DFiles{Con{M.TmD{+nm, +sz}, +rest}}:
      +ft = M.hfits(nm, pos, lim)
      +mo = Bool.and(ft, U32.is_lt(M.hnext(nm, pos), lim))
      +g1 = M.hsrc(ft, nm, sz, rest)
      +np = M.hpos(ft, nm, sz, pos)
      PFA.h(ft, nm, sz, acc, p, mo, g1, np, lim, W, PFA(p, mo, g1, M.hacc(ft, nm, sz, acc), np, lim, W), PFA(p, mo, g1, M.hacc(ft, nm, sz, []), np, lim, W))
    case 1n+p, True{}, M.DData{+nm, +sz, +aa, +rest}:
      -P = M.PfR
      +take = M.dtake(sz, aa, pos, lim)
      +nx = (aa + take : U32)
      +npos = (pos + take : U32)
      +mo = U32.is_lt(npos, lim)
      +ch = M.chunk(W, nm, aa, take)
      +e = SA(ch, acc, M.pf(p, mo, M.dnext(nm, sz, nx, rest, U32.is_eq(nx, sz)), Lk.rev_onto(ch, acc), npos, lim, W), M.pf(p, mo, M.dnext(nm, sz, nx, rest, U32.is_eq(nx, sz)), [], npos, lim, W), M.pf(p, mo, M.dnext(nm, sz, nx, rest, U32.is_eq(nx, sz)), Lk.rev_onto(ch, []), npos, lim, W),
        PFA(p, mo, M.dnext(nm, sz, nx, rest, U32.is_eq(nx, sz)), Lk.rev_onto(ch, acc), npos, lim, W),
        PFA(p, mo, M.dnext(nm, sz, nx, rest, U32.is_eq(nx, sz)), Lk.rev_onto(ch, []), npos, lim, W))
      +R1 = M.pf(p, mo, M.dnext(nm, sz, nx, rest, U32.is_eq(nx, sz)), Lk.rev_onto(ch, []), npos, lim, W)
      Equal.trans(P, M.pk(M.pf(p, mo, M.dnext(nm, sz, nx, rest, U32.is_eq(nx, sz)), Lk.rev_onto(ch, acc), npos, lim, W)), M.pk(pfx(R1, acc)), pfx(M.pk(R1), acc),
        Equal.cong(P, P, z => M.pk(z), M.pf(p, mo, M.dnext(nm, sz, nx, rest, U32.is_eq(nx, sz)), Lk.rev_onto(ch, acc), npos, lim, W), pfx(R1, acc), e),
        PX(R1, acc))
    case 1n+p, True{}, M.DPad{+rest, +ll}:
      +take = M.ptake(ll, pos, lim)
      +nl = (ll - take : U32)
      +npos = (pos + take : U32)
      +mo = U32.is_le((npos + 512 : U32), lim)
      +zs = T.zeros(U32.to_nat(take))
      SA(zs, acc, M.pf(p, mo, M.pnext(rest, nl, U32.is_eq(nl, 0)), Lk.rev_onto(zs, acc), npos, lim, W), M.pf(p, mo, M.pnext(rest, nl, U32.is_eq(nl, 0)), [], npos, lim, W), M.pf(p, mo, M.pnext(rest, nl, U32.is_eq(nl, 0)), Lk.rev_onto(zs, []), npos, lim, W),
        PFA(p, mo, M.pnext(rest, nl, U32.is_eq(nl, 0)), Lk.rev_onto(zs, acc), npos, lim, W),
        PFA(p, mo, M.pnext(rest, nl, U32.is_eq(nl, 0)), Lk.rev_onto(zs, []), npos, lim, W))
    case 1n+p, True{}, M.DZero{+ll}:
      +take = M.ptake(ll, pos, lim)
      +nl = (ll - take : U32)
      +npos = (pos + take : U32)
      +mo = U32.is_lt(npos, lim)
      +zs = T.zeros(U32.to_nat(take))
      SA(zs, acc, M.pf(p, mo, M.znext(nl, U32.is_eq(nl, 0)), Lk.rev_onto(zs, acc), npos, lim, W), M.pf(p, mo, M.znext(nl, U32.is_eq(nl, 0)), [], npos, lim, W), M.pf(p, mo, M.znext(nl, U32.is_eq(nl, 0)), Lk.rev_onto(zs, []), npos, lim, W),
        PFA(p, mo, M.znext(nl, U32.is_eq(nl, 0)), Lk.rev_onto(zs, acc), npos, lim, W),
        PFA(p, mo, M.znext(nl, U32.is_eq(nl, 0)), Lk.rev_onto(zs, []), npos, lim, W))
