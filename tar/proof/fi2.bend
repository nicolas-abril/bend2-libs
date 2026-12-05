# tar create's fill, its arithmetic (2): from the invariants at the start
# of a batch (fi.bend's gok, hok, pos = |acc| <= lim, lim + 528 < 4 2^D),
# every step's needs hold (PI), the end state keeps the invariants and
# is done exactly at the stream's end (PO.*), and the fill takes at most
# its fuel in fill requests (PK).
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

# every step's needs
def PI(+f: Nat, +more: Bool, +g: M.GsD, +acc: List<&2, U32>, +pos: U32, +lim: U32, +W: List<&2, Tar.Wf>, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hP: {U32.to_nat(pos) == Pk.lenn(acc) : Nat}, +hPL: {Nat.is_lt(U32.to_nat(lim), Pk.lenn(acc)) == False{} : Bool}, +hR: {Nat.is_lt(Nat.add(U32.to_nat(lim), 10256n), Lk.Bd(D)) == True{} : Bool}, +hg: {I.gok(W, g) == True{} : Bool}, +hh: {I.hok(more, g, pos, lim) == True{} : Bool})
    -> {M.pok(f, more, g, acc, pos, lim, W, D) == True{} : Bool}:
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
      PI(p, True{}, M.DZero{1024}, acc, pos, lim, W, D, h2, hP, hPL, hR, {==}, {==})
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
      +he = I.HK.e(nm, sz, hk)
      +hE = I.HK.u(nm, sz, hk)
      +hc = I.andl(B3, B4, g3)
      +hmr = I.andr(B3, B4, g3)
      +hP1 = I.HS.hP(ft, nm, sz, acc, pos, lim, D, h2, hP, hPL, hR, he, hE, {==})
      +hPL1 = I.HS.hPL(ft, nm, sz, acc, pos, lim, D, h2, hP, hPL, hR, he, hE, {==})
      +ih = PI(p, m1, g1, a1, np, lim, W, D, h2, hP1, hPL1, hR, I.HS.hg(ft, W, nm, sz, rest, hs, hmr, hg), I.HS.hh(ft, nm, sz, rest, mx, np, lim))
      I.PI.H(p, nm, sz, rest, acc, pos, lim, W, D, hP, I.HS.room(ft, nm, sz, acc, pos, lim, D, h2, hP, hPL, hR, he, hE, hc, {==}), ih)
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
      +ih = PI(p, m1, g1, a1, np, lim, W, D, h2, hP1, hPL1, hR, I.D.hg(b, W, nm, sz, aa, rest, pos, lim, hs, ha, hmr), I.D.hok(b, nm, sz, nx, rest, m1, np, lim))
      I.PI.D(p, nm, sz, aa, rest, acc, pos, lim, W, D, hP, hPL, hR, hs, ha, ih)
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
      +ih = PI(p, m1, g1, a1, np, lim, W, D, h2, hP1, hPL1, hR, I.P.gok(b, W, rest, nl, hg), I.P.hok(b, rest, nl, m1, np, lim, {==}))
      I.andI(Nat.is_eq(U32.to_nat(ll), Nat.add(U32.to_nat(take), U32.to_nat(nl))), M.pok(p, m1, g1, a1, np, lim, W, D), I.Z.split(ll, take, I.Z.tx(ll, pos, lim)), ih)
    case 1n+p, True{}, M.DZero{left}:
      +ll = left
      +take = M.ptake(ll, pos, lim)
      +nl = (ll - take : U32)
      +np = (pos + take : U32)
      +a1 = Lk.rev_onto(T.zeros(U32.to_nat(take)), acc)
      +b = U32.is_eq(nl, 0)
      +m1 = U32.is_lt(np, lim)
      +g1 = M.znext(nl, b)
      +hP1 = I.Z.hP(ll, acc, pos, lim, hP, hPL)
      +hPL1 = I.Z.hPL(ll, acc, pos, lim, hP, hPL)
      +ih = PI(p, m1, g1, a1, np, lim, W, D, h2, hP1, hPL1, hR, I.Z.gok(b, W, nl), I.Z.hok(b, nl, m1, np, lim))
      I.andI(Nat.is_eq(U32.to_nat(ll), Nat.add(U32.to_nat(take), U32.to_nat(nl))), M.pok(p, m1, g1, a1, np, lim, W, D), I.Z.split(ll, take, I.Z.tx(ll, pos, lim)), ih)

# the end state keeps the invariants, done exactly at the end
def PO.J(+f: Nat, +more: Bool, +g: M.GsD, +acc: List<&2, U32>, +pos: U32, +lim: U32, +W: List<&2, Tar.Wf>, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hP: {U32.to_nat(pos) == Pk.lenn(acc) : Nat}, +hPL: {Nat.is_lt(U32.to_nat(lim), Pk.lenn(acc)) == False{} : Bool}, +hR: {Nat.is_lt(Nat.add(U32.to_nat(lim), 10256n), Lk.Bd(D)) == True{} : Bool}, +hg: {I.gok(W, g) == True{} : Bool}, +hh: {I.hok(more, g, pos, lim) == True{} : Bool})
    -> {I.J(M.pf(f, more, g, acc, pos, lim, W), lim, W) == True{} : Bool}:
  match f, more, g:
    case 0n, True{}, M.DFiles{Nil{}}:
      I.JB(M.DFiles{Nil{}}, False{}, acc, pos, lim, W, hP, hPL, hg, {==})
    case 0n, True{}, M.DFiles{Con{M.TmD{name, size}, rest}}:
      I.JB(M.DFiles{Con{M.TmD{name, size}, rest}}, False{}, acc, pos, lim, W, hP, hPL, hg, {==})
    case 0n, True{}, M.DData{name, size, at, rest}:
      I.JB(M.DData{name, size, at, rest}, False{}, acc, pos, lim, W, hP, hPL, hg, {==})
    case 0n, True{}, M.DPad{rest, left}:
      I.JB(M.DPad{rest, left}, False{}, acc, pos, lim, W, hP, hPL, hg, {==})
    case 0n, True{}, M.DZero{left}:
      I.JB(M.DZero{left}, False{}, acc, pos, lim, W, hP, hPL, hg, {==})
    case 0n, True{}, M.DDone{}:
      I.JB(M.DDone{}, True{}, acc, pos, lim, W, hP, hPL, hg, {==})
    case 0n, False{}, M.DFiles{Nil{}}:
      I.JB(M.DFiles{Nil{}}, False{}, acc, pos, lim, W, hP, hPL, hg, {==})
    case 0n, False{}, M.DFiles{Con{M.TmD{name, size}, rest}}:
      I.JB(M.DFiles{Con{M.TmD{name, size}, rest}}, False{}, acc, pos, lim, W, hP, hPL, hg, {==})
    case 0n, False{}, M.DData{name, size, at, rest}:
      I.JB(M.DData{name, size, at, rest}, False{}, acc, pos, lim, W, hP, hPL, hg, {==})
    case 0n, False{}, M.DPad{rest, left}:
      I.JB(M.DPad{rest, left}, False{}, acc, pos, lim, W, hP, hPL, hg, {==})
    case 0n, False{}, M.DZero{left}:
      I.JB(M.DZero{left}, False{}, acc, pos, lim, W, hP, hPL, hg, {==})
    case 0n, False{}, M.DDone{}:
      I.JB(M.DDone{}, True{}, acc, pos, lim, W, hP, hPL, hg, {==})
    case 1n+p, False{}, M.DFiles{Nil{}}:
      I.JB(M.DFiles{Nil{}}, False{}, acc, pos, lim, W, hP, hPL, hg, {==})
    case 1n+p, False{}, M.DFiles{Con{M.TmD{name, size}, rest}}:
      I.JB(M.DFiles{Con{M.TmD{name, size}, rest}}, False{}, acc, pos, lim, W, hP, hPL, hg, {==})
    case 1n+p, False{}, M.DData{name, size, at, rest}:
      I.JB(M.DData{name, size, at, rest}, False{}, acc, pos, lim, W, hP, hPL, hg, {==})
    case 1n+p, False{}, M.DPad{rest, left}:
      I.JB(M.DPad{rest, left}, False{}, acc, pos, lim, W, hP, hPL, hg, {==})
    case 1n+p, False{}, M.DZero{left}:
      I.JB(M.DZero{left}, False{}, acc, pos, lim, W, hP, hPL, hg, {==})
    case 1n+p, False{}, M.DDone{}:
      I.JB(M.DDone{}, True{}, acc, pos, lim, W, hP, hPL, hg, {==})
    case 1n+p, True{}, M.DDone{}:
      I.JB(M.DDone{}, True{}, acc, pos, lim, W, hP, hPL, hg, {==})
    case 1n+p, True{}, M.DFiles{Nil{}}:
      PO.J(p, True{}, M.DZero{1024}, acc, pos, lim, W, D, h2, hP, hPL, hR, {==}, {==})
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
      +he = I.HK.e(nm, sz, hk)
      +hE = I.HK.u(nm, sz, hk)
      +hmr = I.andr(B3, B4, g3)
      +hP1 = I.HS.hP(ft, nm, sz, acc, pos, lim, D, h2, hP, hPL, hR, he, hE, {==})
      +hPL1 = I.HS.hPL(ft, nm, sz, acc, pos, lim, D, h2, hP, hPL, hR, he, hE, {==})
      PO.J(p, m1, g1, a1, np, lim, W, D, h2, hP1, hPL1, hR, I.HS.hg(ft, W, nm, sz, rest, hs, hmr, hg), I.HS.hh(ft, nm, sz, rest, mx, np, lim))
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
      I.JPK(M.pf(p, m1, g1, a1, np, lim, W), lim, W, PO.J(p, m1, g1, a1, np, lim, W, D, h2, hP1, hPL1, hR, I.D.hg(b, W, nm, sz, aa, rest, pos, lim, hs, ha, hmr), I.D.hok(b, nm, sz, nx, rest, m1, np, lim)))
    case 1n+p, True{}, M.DPad{+rest, left}:
      +ll = left
      +take = M.ptake(ll, pos, lim)
      +nl = (ll - take : U32)
      +np = (pos + take : U32)
      +a1 = Lk.rev_onto(T.zeros(U32.to_nat(take)), acc)
      +b = U32.is_eq(nl, 0)
      +m1 = U32.is_le((np + 512 : U32), lim)
      +g1 = M.pnext(rest, nl, b)
      PO.J(p, m1, g1, a1, np, lim, W, D, h2, I.Z.hP(ll, acc, pos, lim, hP, hPL), I.Z.hPL(ll, acc, pos, lim, hP, hPL), hR, I.P.gok(b, W, rest, nl, hg), I.P.hok(b, rest, nl, m1, np, lim, {==}))
    case 1n+p, True{}, M.DZero{left}:
      +ll = left
      +take = M.ptake(ll, pos, lim)
      +nl = (ll - take : U32)
      +np = (pos + take : U32)
      +a1 = Lk.rev_onto(T.zeros(U32.to_nat(take)), acc)
      +b = U32.is_eq(nl, 0)
      +m1 = U32.is_lt(np, lim)
      +g1 = M.znext(nl, b)
      PO.J(p, m1, g1, a1, np, lim, W, D, h2, I.Z.hP(ll, acc, pos, lim, hP, hPL), I.Z.hPL(ll, acc, pos, lim, hP, hPL), hR, I.Z.gok(b, W, nl), I.Z.hok(b, nl, m1, np, lim))

# the end position is the bytes so far
def PO.pos(+f: Nat, +more: Bool, +g: M.GsD, +acc: List<&2, U32>, +pos: U32, +lim: U32, +W: List<&2, Tar.Wf>, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hP: {U32.to_nat(pos) == Pk.lenn(acc) : Nat}, +hPL: {Nat.is_lt(U32.to_nat(lim), Pk.lenn(acc)) == False{} : Bool}, +hR: {Nat.is_lt(Nat.add(U32.to_nat(lim), 10256n), Lk.Bd(D)) == True{} : Bool}, +hg: {I.gok(W, g) == True{} : Bool}, +hh: {I.hok(more, g, pos, lim) == True{} : Bool})
    -> {U32.to_nat(M.pf.pos(M.pf(f, more, g, acc, pos, lim, W))) == Pk.lenn(M.pf.acc(M.pf(f, more, g, acc, pos, lim, W))) : Nat}:
  +R = M.pf(f, more, g, acc, pos, lim, W)
  +a0 = M.at0(M.pf.pos(R), M.pf.acc(R))
  +a1 = Bool.not(Nat.is_lt(U32.to_nat(lim), Pk.lenn(M.pf.acc(R))))
  +a2 = I.gok(W, M.pf.g(R))
  +a3 = I.dk(M.pf.done(R), M.pf.g(R))
  Pk.eq.true(U32.to_nat(M.pf.pos(R)), Pk.lenn(M.pf.acc(R)), I.andl(a0, Bool.and(a1, Bool.and(a2, a3)), PO.J(f, more, g, acc, pos, lim, W, D, h2, hP, hPL, hR, hg, hh)))

# the end is within lim
def PO.le(+f: Nat, +more: Bool, +g: M.GsD, +acc: List<&2, U32>, +pos: U32, +lim: U32, +W: List<&2, Tar.Wf>, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hP: {U32.to_nat(pos) == Pk.lenn(acc) : Nat}, +hPL: {Nat.is_lt(U32.to_nat(lim), Pk.lenn(acc)) == False{} : Bool}, +hR: {Nat.is_lt(Nat.add(U32.to_nat(lim), 10256n), Lk.Bd(D)) == True{} : Bool}, +hg: {I.gok(W, g) == True{} : Bool}, +hh: {I.hok(more, g, pos, lim) == True{} : Bool})
    -> {Nat.is_lt(U32.to_nat(lim), Pk.lenn(M.pf.acc(M.pf(f, more, g, acc, pos, lim, W)))) == False{} : Bool}:
  +R = M.pf(f, more, g, acc, pos, lim, W)
  +a0 = M.at0(M.pf.pos(R), M.pf.acc(R))
  +a1 = Bool.not(Nat.is_lt(U32.to_nat(lim), Pk.lenn(M.pf.acc(R))))
  +a2 = I.gok(W, M.pf.g(R))
  +a3 = I.dk(M.pf.done(R), M.pf.g(R))
  +h = PO.J(f, more, g, acc, pos, lim, W, D, h2, hP, hPL, hR, hg, hh)
  I.notT(Nat.is_lt(U32.to_nat(lim), Pk.lenn(M.pf.acc(R))), I.andl(a1, Bool.and(a2, a3), I.andr(a0, Bool.and(a1, Bool.and(a2, a3)), h)))

# the end stream keeps its facts
def PO.g(+f: Nat, +more: Bool, +g: M.GsD, +acc: List<&2, U32>, +pos: U32, +lim: U32, +W: List<&2, Tar.Wf>, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hP: {U32.to_nat(pos) == Pk.lenn(acc) : Nat}, +hPL: {Nat.is_lt(U32.to_nat(lim), Pk.lenn(acc)) == False{} : Bool}, +hR: {Nat.is_lt(Nat.add(U32.to_nat(lim), 10256n), Lk.Bd(D)) == True{} : Bool}, +hg: {I.gok(W, g) == True{} : Bool}, +hh: {I.hok(more, g, pos, lim) == True{} : Bool})
    -> {I.gok(W, M.pf.g(M.pf(f, more, g, acc, pos, lim, W))) == True{} : Bool}:
  +R = M.pf(f, more, g, acc, pos, lim, W)
  +a0 = M.at0(M.pf.pos(R), M.pf.acc(R))
  +a1 = Bool.not(Nat.is_lt(U32.to_nat(lim), Pk.lenn(M.pf.acc(R))))
  +a2 = I.gok(W, M.pf.g(R))
  +a3 = I.dk(M.pf.done(R), M.pf.g(R))
  +h = PO.J(f, more, g, acc, pos, lim, W, D, h2, hP, hPL, hR, hg, hh)
  I.andl(a2, a3, I.andr(a1, Bool.and(a2, a3), I.andr(a0, Bool.and(a1, Bool.and(a2, a3)), h)))

# done: the stream ended
def PO.done(+f: Nat, +more: Bool, +g: M.GsD, +acc: List<&2, U32>, +pos: U32, +lim: U32, +W: List<&2, Tar.Wf>, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hP: {U32.to_nat(pos) == Pk.lenn(acc) : Nat}, +hPL: {Nat.is_lt(U32.to_nat(lim), Pk.lenn(acc)) == False{} : Bool}, +hR: {Nat.is_lt(Nat.add(U32.to_nat(lim), 10256n), Lk.Bd(D)) == True{} : Bool}, +hg: {I.gok(W, g) == True{} : Bool}, +hh: {I.hok(more, g, pos, lim) == True{} : Bool}, +hd: {M.pf.done(M.pf(f, more, g, acc, pos, lim, W)) == True{} : Bool})
    -> {M.pf.g(M.pf(f, more, g, acc, pos, lim, W)) == M.DDone{} : M.GsD}:
  +R = M.pf(f, more, g, acc, pos, lim, W)
  +a0 = M.at0(M.pf.pos(R), M.pf.acc(R))
  +a1 = Bool.not(Nat.is_lt(U32.to_nat(lim), Pk.lenn(M.pf.acc(R))))
  +a2 = I.gok(W, M.pf.g(R))
  +a3 = I.dk(M.pf.done(R), M.pf.g(R))
  +h = PO.J(f, more, g, acc, pos, lim, W, D, h2, hP, hPL, hR, hg, hh)
  I.dkd(M.pf.done(R), M.pf.g(R), hd, I.andr(a2, a3, I.andr(a1, Bool.and(a2, a3), I.andr(a0, Bool.and(a1, Bool.and(a2, a3)), h))))

# not done: the stream has not ended
def PO.live(+f: Nat, +more: Bool, +g: M.GsD, +acc: List<&2, U32>, +pos: U32, +lim: U32, +W: List<&2, Tar.Wf>, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hP: {U32.to_nat(pos) == Pk.lenn(acc) : Nat}, +hPL: {Nat.is_lt(U32.to_nat(lim), Pk.lenn(acc)) == False{} : Bool}, +hR: {Nat.is_lt(Nat.add(U32.to_nat(lim), 10256n), Lk.Bd(D)) == True{} : Bool}, +hg: {I.gok(W, g) == True{} : Bool}, +hh: {I.hok(more, g, pos, lim) == True{} : Bool}, +hd: {M.pf.done(M.pf(f, more, g, acc, pos, lim, W)) == False{} : Bool})
    -> {I.isdone(M.pf.g(M.pf(f, more, g, acc, pos, lim, W))) == False{} : Bool}:
  +R = M.pf(f, more, g, acc, pos, lim, W)
  +a0 = M.at0(M.pf.pos(R), M.pf.acc(R))
  +a1 = Bool.not(Nat.is_lt(U32.to_nat(lim), Pk.lenn(M.pf.acc(R))))
  +a2 = I.gok(W, M.pf.g(R))
  +a3 = I.dk(M.pf.done(R), M.pf.g(R))
  +h = PO.J(f, more, g, acc, pos, lim, W, D, h2, hP, hPL, hR, hg, hh)
  I.dkl(M.pf.done(R), M.pf.g(R), hd, I.andr(a2, a3, I.andr(a1, Bool.and(a2, a3), I.andr(a0, Bool.and(a1, Bool.and(a2, a3)), h))))

# k <= f: one fill request per data step
def PK(+f: Nat, +more: Bool, +g: M.GsD, +acc: List<&2, U32>, +pos: U32, +lim: U32, +W: List<&2, Tar.Wf>) -> {Nat.is_lt(f, M.pf.k(M.pf(f, more, g, acc, pos, lim, W))) == False{} : Bool}:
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
    case 1n+(+p), True{}, M.DFiles{Nil{}}:
      +R = M.pf(p, True{}, M.DZero{1024}, acc, pos, lim, W)
      I.ge.trans(1n+p, p, M.pf.k(R), I.ge.succ(p), PK(p, True{}, M.DZero{1024}, acc, pos, lim, W))
    case 1n+(+p), True{}, M.DFiles{Con{M.TmD{name, size}, +rest}}:
      +nm = name
      +sz = size
      +ft = M.hfits(nm, pos, lim)
      +m1 = Bool.and(ft, U32.is_lt(M.hnext(nm, pos), lim))
      +R = M.pf(p, m1, M.hsrc(ft, nm, sz, rest), M.hacc(ft, nm, sz, acc), M.hpos(ft, nm, sz, pos), lim, W)
      I.ge.trans(1n+p, p, M.pf.k(R), I.ge.succ(p), PK(p, m1, M.hsrc(ft, nm, sz, rest), M.hacc(ft, nm, sz, acc), M.hpos(ft, nm, sz, pos), lim, W))
    case 1n+(+p), True{}, M.DData{name, size, at, +rest}:
      +nm = name
      +sz = size
      +aa = at
      +take = M.dtake(sz, aa, pos, lim)
      +nx = (aa + take : U32)
      +np = (pos + take : U32)
      +a1 = Lk.rev_onto(M.chunk(W, nm, aa, take), acc)
      +m1 = U32.is_lt(np, lim)
      +g1 = M.dnext(nm, sz, nx, rest, U32.is_eq(nx, sz))
      +R = M.pf(p, m1, g1, a1, np, lim, W)
      I.ltR(1n+p, 1n+M.pf.k(R), M.pf.k(M.pk(R)), False{}, I.sy(M.pf.k(M.pk(R)), 1n+M.pf.k(R), M.pk.k(R)), PK(p, m1, g1, a1, np, lim, W))
    case 1n+(+p), True{}, M.DPad{+rest, left}:
      +ll = left
      +take = M.ptake(ll, pos, lim)
      +nl = (ll - take : U32)
      +np = (pos + take : U32)
      +a1 = Lk.rev_onto(T.zeros(U32.to_nat(take)), acc)
      +m1 = U32.is_le((np + 512 : U32), lim)
      +g1 = M.pnext(rest, nl, U32.is_eq(nl, 0))
      +R = M.pf(p, m1, g1, a1, np, lim, W)
      I.ge.trans(1n+p, p, M.pf.k(R), I.ge.succ(p), PK(p, m1, g1, a1, np, lim, W))
    case 1n+(+p), True{}, M.DZero{left}:
      +ll = left
      +take = M.ptake(ll, pos, lim)
      +nl = (ll - take : U32)
      +np = (pos + take : U32)
      +a1 = Lk.rev_onto(T.zeros(U32.to_nat(take)), acc)
      +m1 = U32.is_lt(np, lim)
      +g1 = M.znext(nl, U32.is_eq(nl, 0))
      +R = M.pf(p, m1, g1, a1, np, lim, W)
      I.ge.trans(1n+p, p, M.pf.k(R), I.ge.succ(p), PK(p, m1, g1, a1, np, lim, W))
