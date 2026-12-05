# tar create's fill, its arithmetic (3): progress. A batch that is not
# the last fills up to its size or uses all of its fuel (PR). With the
# potential phi (fi.bend) and 3 bytes per byte written, every step that
# keeps more True pays 512 (a header writes 512 to 10240 bytes and
# raises phi by 2; a data or pad step that finishes its part lowers phi
# by 1, files Nil -> zero too); a step that does not finish its part
# fills to lim, and a head that does not fit is left for the next batch,
# so more turns False and the batch is full (fewer than 10240 bytes of
# room left).
import Base
import ../../deflate/proof/array.bend as Arr
import ../../deflate/proof/packed.bend as Pk
import ../../deflate/proof/link.bend as Lk
import ../../deflate/proof/tar2.bend as T2
import ../../deflate/tar.bend as T
import ../../ustar/ustar.bend as Ustar
import ../core.bend as Tar
import ./fm.bend as M
import ./fi.bend as I

# the budget along the steps, for any more (hm: more False only where
# the batch is full)
def PRG(+f: Nat, +more: Bool, +g: M.GsD, +acc: List<&2, U32>, +pos: U32, +lim: U32, +W: List<&2, Tar.Wf>, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hP: {U32.to_nat(pos) == Pk.lenn(acc) : Nat}, +hPL: {Nat.is_lt(U32.to_nat(lim), Pk.lenn(acc)) == False{} : Bool}, +hR: {Nat.is_lt(Nat.add(U32.to_nat(lim), 10256n), Lk.Bd(D)) == True{} : Bool}, +hg: {I.gok(W, g) == True{} : Bool}, +hh: {I.hok(more, g, pos, lim) == True{} : Bool}, +hm: {Bool.or(more, Nat.is_lt(U32.to_nat(lim), Nat.add(Pk.lenn(acc), 10240n))) == True{} : Bool})
    -> {I.Q(M.pf(f, more, g, acc, pos, lim, W), U32.to_nat(lim), I.pot(g), Pk.lenn(acc), f) == True{} : Bool}:
  match f, more, g:
    case 0n, True{}, M.DFiles{Nil{}}:
      I.QZERO(M.DFiles{Nil{}}, acc, pos, U32.to_nat(lim), 512n)
    case 0n, True{}, M.DFiles{Con{M.TmD{name, size}, rest}}:
      I.QZERO(M.DFiles{Con{M.TmD{name, size}, rest}}, acc, pos, U32.to_nat(lim), 512n)
    case 0n, True{}, M.DData{name, size, at, rest}:
      I.QZERO(M.DData{name, size, at, rest}, acc, pos, U32.to_nat(lim), 1536n)
    case 0n, True{}, M.DPad{rest, left}:
      I.QZERO(M.DPad{rest, left}, acc, pos, U32.to_nat(lim), 1024n)
    case 0n, True{}, M.DZero{left}:
      I.QZERO(M.DZero{left}, acc, pos, U32.to_nat(lim), 0n)
    case 0n, True{}, M.DDone{}:
      {==}
    case 0n, False{}, M.DFiles{Nil{}}:
      I.QBASE(M.DFiles{Nil{}}, acc, pos, U32.to_nat(lim), 512n, 0n, hm)
    case 0n, False{}, M.DFiles{Con{M.TmD{name, size}, rest}}:
      I.QBASE(M.DFiles{Con{M.TmD{name, size}, rest}}, acc, pos, U32.to_nat(lim), 512n, 0n, hm)
    case 0n, False{}, M.DData{name, size, at, rest}:
      I.QBASE(M.DData{name, size, at, rest}, acc, pos, U32.to_nat(lim), 1536n, 0n, hm)
    case 0n, False{}, M.DPad{rest, left}:
      I.QBASE(M.DPad{rest, left}, acc, pos, U32.to_nat(lim), 1024n, 0n, hm)
    case 0n, False{}, M.DZero{left}:
      I.QBASE(M.DZero{left}, acc, pos, U32.to_nat(lim), 0n, 0n, hm)
    case 0n, False{}, M.DDone{}:
      {==}
    case 1n+p, False{}, M.DFiles{Nil{}}:
      I.QBASE(M.DFiles{Nil{}}, acc, pos, U32.to_nat(lim), 512n, 1n+p, hm)
    case 1n+p, False{}, M.DFiles{Con{M.TmD{name, size}, rest}}:
      I.QBASE(M.DFiles{Con{M.TmD{name, size}, rest}}, acc, pos, U32.to_nat(lim), 512n, 1n+p, hm)
    case 1n+p, False{}, M.DData{name, size, at, rest}:
      I.QBASE(M.DData{name, size, at, rest}, acc, pos, U32.to_nat(lim), 1536n, 1n+p, hm)
    case 1n+p, False{}, M.DPad{rest, left}:
      I.QBASE(M.DPad{rest, left}, acc, pos, U32.to_nat(lim), 1024n, 1n+p, hm)
    case 1n+p, False{}, M.DZero{left}:
      I.QBASE(M.DZero{left}, acc, pos, U32.to_nat(lim), 0n, 1n+p, hm)
    case 1n+p, False{}, M.DDone{}:
      {==}
    case 1n+p, True{}, M.DDone{}:
      {==}
    case 1n+p, True{}, M.DFiles{Nil{}}:
      I.QT.T(M.pf(p, True{}, M.DZero{1024}, acc, pos, lim, W), U32.to_nat(lim), 0n, 0n, Pk.lenn(acc), Pk.lenn(acc), p, {==}, PRG(p, True{}, M.DZero{1024}, acc, pos, lim, W, D, h2, hP, hPL, hR, {==}, {==}, {==}))
    case 1n+p, True{}, M.DFiles{Con{M.TmD{name, size}, +rest}}:
      +nm = name
      +sz = size
      +ft = M.hfits(nm, pos, lim)
      +mx = U32.is_lt(M.hnext(nm, pos), lim)
      +m1 = Bool.and(ft, mx)
      +g1 = M.hsrc(ft, nm, sz, rest)
      +a1 = M.hacc(ft, nm, sz, acc)
      +np = M.hpos(ft, nm, sz, pos)
      +B1 = Nat.is_eq(U32.to_nat(sz), Pk.lenn(Tar.look(W, nm)))
      +B2 = I.hlok(nm, sz)
      +B3 = T2.cok(Ustar.entry_head(nm, sz))
      +B4 = I.mok(W, rest)
      +hs = I.andl(B1, Bool.and(B2, Bool.and(B3, B4)), hg)
      +g2 = I.andr(B1, Bool.and(B2, Bool.and(B3, B4)), hg)
      +hk = I.andl(B2, Bool.and(B3, B4), g2)
      +g3 = I.andr(B2, Bool.and(B3, B4), g2)
      +hmr = I.andr(B3, B4, g3)
      +he = I.HK.e(nm, sz, hk)
      +hE = I.HK.u(nm, sz, hk)
      +hP1 = I.HS.hP(ft, nm, sz, acc, pos, lim, D, h2, hP, hPL, hR, he, hE, {==})
      +hPL1 = I.HS.hPL(ft, nm, sz, acc, pos, lim, D, h2, hP, hPL, hR, he, hE, {==})
      +hm1 = I.HS.hm(ft, nm, sz, acc, pos, lim, D, h2, hP, hPL, hR, he, hE, {==})
      +ih = PRG(p, m1, g1, a1, np, lim, W, D, h2, hP1, hPL1, hR, I.HS.hg(ft, W, nm, sz, rest, hs, hmr, hg), I.HS.hh(ft, nm, sz, rest, mx, np, lim), hm1)
      I.QHS(ft, p, nm, sz, rest, acc, pos, lim, W, D, h2, hP, hPL, hR, he, hE, I.HK.l(nm, sz, hk), {==}, ih)
    case 1n+p, True{}, M.DData{name, size, at, +rest}:
      +nm = name
      +sz = size
      +aa = at
      +take = M.dtake(sz, aa, pos, lim)
      +nx = (aa + take : U32)
      +np = (pos + take : U32)
      +a1 = Lk.rev_onto(M.chunk(W, nm, aa, take), acc)
      +b = U32.is_eq(nx, sz)
      +m1 = U32.is_lt(np, lim)
      +g1 = M.dnext(nm, sz, nx, rest, b)
      +B1 = Nat.is_eq(U32.to_nat(sz), Pk.lenn(Tar.look(W, nm)))
      +B2 = Nat.is_lt(U32.to_nat(aa), 1n+U32.to_nat(sz))
      +B3 = I.mok(W, rest)
      +hs = I.andl(B1, Bool.and(B2, B3), hg)
      +g2 = I.andr(B1, Bool.and(B2, B3), hg)
      +ha = I.andl(B2, B3, g2)
      +hmr = I.andr(B2, B3, g2)
      +hP1 = I.D.hP(W, nm, sz, aa, acc, pos, lim, hP, hPL, hs, ha)
      +hPL1 = I.D.hPL(W, nm, sz, aa, acc, pos, lim, hP, hPL, hs, ha)
      +eA = I.D.el(W, nm, sz, aa, take, acc, hs, I.D.ts(sz, aa, pos, lim, ha))
      +hm1 = I.HM.lt(m1, np, lim, Pk.lenn(a1), hP1, {==})
      +ih = PRG(p, m1, g1, a1, np, lim, W, D, h2, hP1, hPL1, hR, I.D.hg(b, W, nm, sz, aa, rest, pos, lim, hs, ha, hmr), I.D.hok(b, nm, sz, nx, rest, m1, np, lim), hm1)
      +hab = Arr.BP.lt.succ.flip(U32.to_nat(aa), U32.to_nat(sz), ha)
      +hLP = I.GLP(U32.to_nat(lim), U32.to_nat(pos), Pk.lenn(acc), hP, hPL)
      I.QPK(M.pf(p, m1, g1, a1, np, lim, W), U32.to_nat(lim), 1536n, Pk.lenn(acc), 1n+p, I.C.D(b, m1, p, nm, sz, aa, rest, acc, pos, lim, W, hab, hLP, eA, {==}, {==}, hm1, ih))
    case 1n+p, True{}, M.DPad{+rest, left}:
      +ll = left
      +take = M.ptake(ll, pos, lim)
      +nl = (ll - take : U32)
      +np = (pos + take : U32)
      +a1 = Lk.rev_onto(T.zeros(U32.to_nat(take)), acc)
      +b = U32.is_eq(nl, 0)
      +m1 = U32.is_le((np + 512 : U32), lim)
      +g1 = M.pnext(rest, nl, b)
      +hP1 = I.Z.hP(ll, acc, pos, lim, hP, hPL)
      +hPL1 = I.Z.hPL(ll, acc, pos, lim, hP, hPL)
      +eA = I.Z.el(take, acc)
      +hx = I.ltR(U32.to_nat(lim), Pk.lenn(a1), U32.to_nat(np), False{}, I.sy(U32.to_nat(np), Pk.lenn(a1), hP1), hPL1)
      +hm1 = I.HM.le(m1, np, lim, Pk.lenn(a1), D, h2, hR, hP1, hx, {==})
      +ih = PRG(p, m1, g1, a1, np, lim, W, D, h2, hP1, hPL1, hR, I.P.gok(b, W, rest, nl, hg), I.P.hok(b, rest, nl, m1, np, lim, {==}), hm1)
      +hLP = I.GLP(U32.to_nat(lim), U32.to_nat(pos), Pk.lenn(acc), hP, hPL)
      I.C.P(b, m1, p, rest, ll, acc, pos, lim, W, D, h2, hR, hLP, eA, {==}, {==}, hm1, ih)
    case 1n+p, True{}, M.DZero{left}:
      +ll = left
      +take = M.ptake(ll, pos, lim)
      +nl = (ll - take : U32)
      +np = (pos + take : U32)
      +a1 = Lk.rev_onto(T.zeros(U32.to_nat(take)), acc)
      +b = U32.is_eq(nl, 0)
      +m1 = U32.is_lt(np, lim)
      +hP1 = I.Z.hP(ll, acc, pos, lim, hP, hPL)
      +hm1 = I.HM.lt(m1, np, lim, Pk.lenn(a1), hP1, {==})
      +hLP = I.GLP(U32.to_nat(lim), U32.to_nat(pos), Pk.lenn(acc), hP, hPL)
      I.C.Z(b, m1, p, ll, acc, pos, lim, W, hLP, {==}, {==}, hm1)

# progress: a batch with more = True ends done, full (fewer than 10240
# bytes of room left), or having written 512 f <= 3 (bytes) + 1536
def PR(+f: Nat, +g: M.GsD, +acc: List<&2, U32>, +pos: U32, +lim: U32, +W: List<&2, Tar.Wf>, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hP: {U32.to_nat(pos) == Pk.lenn(acc) : Nat}, +hPL: {Nat.is_lt(U32.to_nat(lim), Pk.lenn(acc)) == False{} : Bool}, +hR: {Nat.is_lt(Nat.add(U32.to_nat(lim), 10256n), Lk.Bd(D)) == True{} : Bool}, +hg: {I.gok(W, g) == True{} : Bool}, +hh: {I.hok(True{}, g, pos, lim) == True{} : Bool})
    -> {Bool.or(M.pf.done(M.pf(f, True{}, g, acc, pos, lim, W)), Bool.or(Nat.is_lt(U32.to_nat(lim), Nat.add(Pk.lenn(M.pf.acc(M.pf(f, True{}, g, acc, pos, lim, W))), 10240n)), Nat.is_lt(Nat.add(Nat.mul(f, 512n), Nat.mul(3n, Pk.lenn(acc))), Nat.add(Nat.mul(3n, Pk.lenn(M.pf.acc(M.pf(f, True{}, g, acc, pos, lim, W)))), 1537n)))) == True{} : Bool}:
  +R = M.pf(f, True{}, g, acc, pos, lim, W)
  +AR = Pk.lenn(M.pf.acc(R))
  I.FIN3(M.pf.done(R), Nat.is_lt(U32.to_nat(lim), Nat.add(AR, 10240n)), AR, I.pot(g), Pk.lenn(acc), f, I.potle(g), PRG(f, True{}, g, acc, pos, lim, W, D, h2, hP, hPL, hR, hg, hh, {==}))
