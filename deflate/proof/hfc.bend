# The code-length counts (PROOF-PLAN.md, Header layer): the counts array
# re_loop builds is the symbol frequencies of its run-length tokens, so
# every symbol it sends is live for huff_lens.
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ./header.bend as H
import ../deflate.bend as D

# fc after the tokens' bumps (tokens newest first, as Rt keeps them)
def bmpT(+F: Arr.D.BT, +s: U32) -> Arr.D.BT:
  Arr.AR.A.put(5n, F, U32.to_nat(s), (Arr.AR.A.at(5n, F, U32.to_nat(s)) + 1 : U32))

def FT(+toks: List<&2, D.Tok>) -> Arr.D.BT:
  match toks:
    case Nil{}:
      Pk.Zt(5n)
    case Con{+t, +r}:
      match t:
        case D.Tok{+s, +ex, +eb, +ds, +dx, +db}:
          bmpT(FT(r), s)

def FT.perf(+toks: List<&2, D.Tok>) -> {Arr.AR.perf(5n, FT(toks)) == True{} : Bool}:
  match toks:
    case Nil{}:
      Pk.Zt.perf(5n)
    case Con{+t, +r}:
      match t:
        case D.Tok{+s, +ex, +eb, +ds, +dx, +db}:
          Arr.AR.perf.put(5n, FT(r), U32.to_nat(s), (Arr.AR.A.at(5n, FT(r), U32.to_nat(s)) + 1 : U32), FT.perf(r))

def rr(+toks: List<&2, D.Tok>) -> D.Rt:
  D.Rt{toks, Arr.AR.toArr(FT(toks))}

# the counts of the state after an operation on rr(T) are its tokens'
# frequencies: G(st) says st is rr of its own tokens
def G(-st: D.Rt) -> Type:
  {st == rr(H.rtt(st)) : D.Rt}

def rp.rr(+toks: List<&2, D.Tok>, +s: U32, +ex: U32, +eb: U32, +hs: {Nat.is_lt(U32.to_nat(s), Arr.AR.P2(5n)) == True{} : Bool}) -> {D.rpush(rr(toks), s, ex, eb) == rr(Con{D.Tok{s, ex, eb, 0, 0, 0}, toks}) : D.Rt}:
  +F = FT(toks)
  +hp = FT.perf(toks)
  +v = Arr.AR.A.at(5n, F, U32.to_nat(s))
  +tk : List<&2, D.Tok> = Con{D.Tok{s, ex, eb, 0, 0, 0}, toks}
  Equal.trans(D.Rt, D.Rt{tk, D.bump_put(Array.get(U32, Arr.AR.toArr(F), s), s)}, D.Rt{tk, Array.set(U32, Arr.AR.toArr(F), s, (v + 1 : U32))}, rr(tk),
    Equal.cong(Array<U32> & U32, D.Rt, r => D.Rt{tk, D.bump_put(r, s)}, Array.get(U32, Arr.AR.toArr(F), s), (Arr.AR.toArr(F), v), Arr.AR.get.ok(5n, Arr.AR.toArr(F), F, {==}, hp, {==}, s, hs)),
    Equal.cong(Array<U32>, D.Rt, x => D.Rt{tk, x}, Array.set(U32, Arr.AR.toArr(F), s, (v + 1 : U32)), Arr.AR.toArr(bmpT(F, s)), Arr.AR.set.ok(5n, Arr.AR.toArr(F), F, {==}, hp, {==}, s, (v + 1 : U32), hs)))

def zrun.G(n: Nat, +T: List<&2, D.Tok>, +r: U32, b11: Bool, b3: Bool, b1: Bool) -> G(D.zrun(n, rr(T), r, b11, b3, b1)):
  match n, b11, b3, b1:
    case 0n, k1, k2, k3:
      {==}
    case 1n+(+p), True{}, k2, k3:
      +m = D.pick(U32.is_gt(r, 138), 138, r)
      +r2 = (r - m : U32)
      +T2 : List<&2, D.Tok> = Con{D.Tok{18, (m - 11 : U32), 7, 0, 0, 0}, T}
      %Equal.sym(D.Rt, D.rpush(rr(T), 18, (m - 11 : U32), 7), rr(T2), rp.rr(T, 18, (m - 11 : U32), 7, {==})) : {D.zrun(p, _, r2, U32.is_ge(r2, 11), U32.is_ge(r2, 3), U32.is_ge(r2, 1)) == rr(H.rtt(D.zrun(p, _, r2, U32.is_ge(r2, 11), U32.is_ge(r2, 3), U32.is_ge(r2, 1)))) : D.Rt}
      zrun.G(p, T2, r2, U32.is_ge(r2, 11), U32.is_ge(r2, 3), U32.is_ge(r2, 1))
    case 1n+(+p), False{}, True{}, k3:
      +T2 : List<&2, D.Tok> = Con{D.Tok{17, (r - 3 : U32), 3, 0, 0, 0}, T}
      %Equal.sym(D.Rt, D.rpush(rr(T), 17, (r - 3 : U32), 3), rr(T2), rp.rr(T, 17, (r - 3 : U32), 3, {==})) : {D.zrun(p, _, 0, False{}, False{}, False{}) == rr(H.rtt(D.zrun(p, _, 0, False{}, False{}, False{}))) : D.Rt}
      zrun.G(p, T2, 0, False{}, False{}, False{})
    case 1n+(+p), False{}, False{}, True{}:
      +r2 = (r - 1 : U32)
      +T2 : List<&2, D.Tok> = Con{D.Tok{0, 0, 0, 0, 0, 0}, T}
      %Equal.sym(D.Rt, D.rpush(rr(T), 0, 0, 0), rr(T2), rp.rr(T, 0, 0, 0, {==})) : {D.zrun(p, _, r2, U32.is_ge(r2, 11), U32.is_ge(r2, 3), U32.is_ge(r2, 1)) == rr(H.rtt(D.zrun(p, _, r2, U32.is_ge(r2, 11), U32.is_ge(r2, 3), U32.is_ge(r2, 1)))) : D.Rt}
      zrun.G(p, T2, r2, U32.is_ge(r2, 11), U32.is_ge(r2, 3), U32.is_ge(r2, 1))
    case 1n+(+p), False{}, False{}, False{}:
      {==}

def lrun.G(n: Nat, +T: List<&2, D.Tok>, +l: U32, +r: U32, b3: Bool, b1: Bool, +hl: {Nat.is_lt(U32.to_nat(l), Arr.AR.P2(5n)) == True{} : Bool}) -> G(D.lrun(n, rr(T), l, r, b3, b1)):
  match n, b3, b1:
    case 0n, k1, k2:
      {==}
    case 1n+(+p), True{}, k2:
      +m = D.pick(U32.is_gt(r, 6), 6, r)
      +r2 = (r - m : U32)
      +T2 : List<&2, D.Tok> = Con{D.Tok{16, (m - 3 : U32), 2, 0, 0, 0}, T}
      %Equal.sym(D.Rt, D.rpush(rr(T), 16, (m - 3 : U32), 2), rr(T2), rp.rr(T, 16, (m - 3 : U32), 2, {==})) : {D.lrun(p, _, l, r2, U32.is_ge(r2, 3), U32.is_ge(r2, 1)) == rr(H.rtt(D.lrun(p, _, l, r2, U32.is_ge(r2, 3), U32.is_ge(r2, 1)))) : D.Rt}
      lrun.G(p, T2, l, r2, U32.is_ge(r2, 3), U32.is_ge(r2, 1), hl)
    case 1n+(+p), False{}, True{}:
      +r2 = (r - 1 : U32)
      +T2 : List<&2, D.Tok> = Con{D.Tok{l, 0, 0, 0, 0, 0}, T}
      %Equal.sym(D.Rt, D.rpush(rr(T), l, 0, 0), rr(T2), rp.rr(T, l, 0, 0, hl)) : {D.lrun(p, _, l, r2, U32.is_ge(r2, 3), U32.is_ge(r2, 1)) == rr(H.rtt(D.lrun(p, _, l, r2, U32.is_ge(r2, 3), U32.is_ge(r2, 1)))) : D.Rt}
      lrun.G(p, T2, l, r2, U32.is_ge(r2, 3), U32.is_ge(r2, 1), hl)
    case 1n+(+p), False{}, False{}:
      {==}

def rungo.G(+T: List<&2, D.Tok>, +l: U32, +r: U32, zero: Bool, +hl: {Nat.is_lt(U32.to_nat(l), Arr.AR.P2(5n)) == True{} : Bool}) -> G(D.run_go(rr(T), l, r, zero)):
  match zero:
    case True{}:
      zrun.G(U32.to_nat((r + 1 : U32)), T, r, U32.is_ge(r, 11), U32.is_ge(r, 3), U32.is_ge(r, 1))
    case False{}:
      +T2 : List<&2, D.Tok> = Con{D.Tok{l, 0, 0, 0, 0, 0}, T}
      +n = U32.to_nat((r + 1 : U32))
      +r1 = (r - 1 : U32)
      %Equal.sym(D.Rt, D.rpush(rr(T), l, 0, 0), rr(T2), rp.rr(T, l, 0, 0, hl)) : {D.lrun(n, _, l, r1, U32.is_ge(r1, 3), U32.is_ge(r1, 1)) == rr(H.rtt(D.lrun(n, _, l, r1, U32.is_ge(r1, 3), U32.is_ge(r1, 1)))) : D.Rt}
      lrun.G(n, T2, l, r1, U32.is_ge(r1, 3), U32.is_ge(r1, 1), hl)

# a length below 16 indexes the counts
def l16(+l: U32, +h: {U32.is_lt(l, 16) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(l), Arr.AR.P2(5n)) == True{} : Bool}:
  Arr.BP.lt.trans(U32.to_nat(l), 16n, Arr.AR.P2(5n), H.lt.t(l, 16, h), {==})

# re_loop
# -------

def refc(st: D.Re) -> Array<U32>:
  match st:
    case D.Re{a, toks, fc, i, more}:
      fc

# the state's counts are its tokens' frequencies
def Q(-X: D.Re) -> Type:
  {refc(X) == Arr.AR.toArr(FT(H.retoks(X))) : Array<U32>}

def REG(n: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hall: {H.allt(t) == True{} : Bool}, more: Bool, +T: List<&2, D.Tok>, +i: U32, +total: U32, +htot: {Nat.is_lt(U32.to_nat(total), 1n+Arr.AR.P2(d)) == True{} : Bool}, +hm: {U32.is_lt(i, total) == more : Bool}) -> Q(D.re_loop(n, D.re_of(Arr.AR.toArr(t), rr(T), i, total), total)):
  match n, more:
    case 0n, m:
      {==}
    case 1n+(+p), False{}:
      %Equal.sym(Bool, U32.is_lt(i, total), False{}, hm) : Q(D.re_loop(1n+p, D.Re{Arr.AR.toArr(t), T, Arr.AR.toArr(FT(T)), i, _}, total))
      {==}
    case 1n+(+p), True{}:
      %Equal.sym(Bool, U32.is_lt(i, total), True{}, hm) : Q(D.re_loop(1n+p, D.Re{Arr.AR.toArr(t), T, Arr.AR.toArr(FT(T)), i, _}, total))
      +I = U32.to_nat(i)
      +hit = H.lt.t(i, total, hm)
      +l = Arr.AR.A.at(d, t, I)
      +g = Arr.AR.get.ok(d, Arr.AR.toArr(t), t, {==}, h, hd, i, H.lt.lt1(I, U32.to_nat(total), Arr.AR.P2(d), hit, htot))
      +S = H.rnm(U32.to_nat(total), d, t, 1, U32.is_lt((i + 1 : U32), total), i, l, total)
      +rn = H.rnr(S)
      +z = U32.is_eq(l, 0)
      +rnl = H.RNL(U32.to_nat(total), d, hd, t, h, 1, U32.is_lt((i + 1 : U32), total), i, l, total, htot, H.rinv0(d, hd, i, total, htot, hit))
      +hl = l16(l, H.at.allt(d, t, I, hall))
      +T2 = H.rtt(D.run_go(rr(T), l, rn, z))
      %Equal.sym(Array<U32> & U32, Array.get(U32, Arr.AR.toArr(t), i), (Arr.AR.toArr(t), l), g) : Q(D.re_loop(p, D.re_at(_, T, Arr.AR.toArr(FT(T)), i, total), total))
      %Equal.sym(D.Rn, D.rn_loop(U32.to_nat(total), D.Rn{Arr.AR.toArr(t), 1, U32.is_lt((i + 1 : U32), total)}, i, l, total), H.rnreal(t, S), rnl) : Q(D.re_loop(p, D.re_run(_, T, Arr.AR.toArr(FT(T)), i, l, total), total))
      %Equal.sym(H.RnD, S, H.RnD{rn, H.rnmo(S)}, H.rnd.eta(S)) : Q(D.re_loop(p, D.re_run(H.rnreal(t, _), T, Arr.AR.toArr(FT(T)), i, l, total), total))
      %Equal.sym(D.Rt, D.run_go(rr(T), l, rn, z), rr(T2), rungo.G(T, l, rn, z, hl)) : Q(D.re_loop(p, D.re_of(Arr.AR.toArr(t), _, (i + rn : U32), total), total))
      REG(p, d, hd, t, h, hall, U32.is_lt((i + rn : U32), total), T2, (i + rn : U32), total, htot, {==})

# Every sent symbol is live
# -------------------------

def ws(c1: Bool, c2: Bool, c3: Bool, +s: U32, +e: U32, +eb: U32, +e1: {U32.is_lt(s, 16) == c1 : Bool}, +e2: {U32.is_eq(s, 16) == c2 : Bool}, +e3: {U32.is_eq(s, 17) == c3 : Bool}, h: {Bool.pick(Bool, c1, Bool.and(U32.is_eq(e, 0), U32.is_eq(eb, 0)), Bool.pick(Bool, c2, Bool.and(U32.is_eq(eb, 2), U32.is_lt(e, 4)), Bool.pick(Bool, c3, Bool.and(U32.is_eq(eb, 3), U32.is_lt(e, 8)), Bool.and(U32.is_eq(s, 18), Bool.and(U32.is_eq(eb, 7), U32.is_lt(e, 128)))))) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(s), Arr.AR.P2(5n)) == True{} : Bool}:
  match c1 c2 c3:
    case True{} c2 c3:
      l16(s, e1)
    case False{} True{} c3:
      %Equal.sym(U32, s, 16, H.ueq(s, 16, e2)) : {Nat.is_lt(U32.to_nat(_), Arr.AR.P2(5n)) == True{} : Bool}
      {==}
    case False{} False{} True{}:
      %Equal.sym(U32, s, 17, H.ueq(s, 17, e3)) : {Nat.is_lt(U32.to_nat(_), Arr.AR.P2(5n)) == True{} : Bool}
      {==}
    case False{} False{} False{}:
      %Equal.sym(U32, s, 18, H.ueq(s, 18, Arr.BP.and.l(U32.is_eq(s, 18), Bool.and(U32.is_eq(eb, 7), U32.is_lt(e, 128)), h))) : {Nat.is_lt(U32.to_nat(_), Arr.AR.P2(5n)) == True{} : Bool}
      {==}

# a well-formed token's symbol indexes the counts
def wf.sym(+s: U32, +e: U32, +eb: U32, +ds: U32, +dx: U32, +db: U32, h: {H.wf1(D.Tok{s, e, eb, ds, dx, db}) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(s), Arr.AR.P2(5n)) == True{} : Bool}:
  ws(U32.is_lt(s, 16), U32.is_eq(s, 16), U32.is_eq(s, 17), s, e, eb, {==}, {==}, {==}, h)

# well-formedness of a reversal is that of both parts
def allwf.trev(+x: List<&2, D.Tok>, +y: List<&2, D.Tok>, +h: {H.allwf(D.trev(x, y)) == True{} : Bool}) -> {Bool.and(H.allwf(x), H.allwf(y)) == True{} : Bool}:
  match x:
    case Nil{}:
      h
    case Con{+a, +t}:
      +ih = allwf.trev(t, Con{a, y}, h)
      +ht = Arr.BP.and.l(H.allwf(t), H.allwf(Con{a, y}), ih)
      +hay = Arr.BP.and.r(H.allwf(t), H.allwf(Con{a, y}), ih)
      +ha = Arr.BP.and.l(H.wf1(a), H.allwf(y), hay)
      +hy = Arr.BP.and.r(H.wf1(a), H.allwf(y), hay)
      Arr.BP.and.mk(Bool.and(H.wf1(a), H.allwf(t)), H.allwf(y), Arr.BP.and.mk(H.wf1(a), H.allwf(t), ha, ht), hy)

def lent(+T: List<&2, D.Tok>) -> Nat:
  match T:
    case Nil{}:
      0n
    case Con{+h, +r}:
      1n+lent(r)

def lt.pred(+n: Nat, +Y: Nat, h: {Nat.is_lt(1n+n, Y) == True{} : Bool}) -> {Nat.is_lt(n, Y) == True{} : Bool}:
  Arr.V.Lt.mono(n, 1n, Y, Equal.trans(Bool, Nat.is_lt(Nat.add(n, 1n), Y), Nat.is_lt(1n+n, Y), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Y), Nat.add(n, 1n), 1n+n, Arr.BP.add.one(n)), h))

# a U32 whose value is a successor is not zero
def nz.succ(+x: U32, +n: Nat, +hx: {U32.to_nat(x) == 1n+n : Nat}) -> {U32.is_ne(x, 0) == True{} : Bool}:
  +ec = Equal.trans(Cmp, U32.cmp(x, 0), Nat.cmp(U32.to_nat(x), U32.to_nat(0)), Nat.cmp(1n+n, U32.to_nat(0)), Equal.sym(Cmp, Nat.cmp(U32.to_nat(x), U32.to_nat(0)), U32.cmp(x, 0), Arr.BP.U.cmp(x, 0)), Equal.cong(Nat, Cmp, z => Nat.cmp(z, U32.to_nat(0)), U32.to_nat(x), 1n+n, hx))
  Equal.trans(Bool, U32.is_ne(x, 0), Bool.not(Cmp.is_eq(Nat.cmp(1n+n, U32.to_nat(0)))), True{}, Equal.cong(Cmp, Bool, c => Bool.not(Cmp.is_eq(c)), U32.cmp(x, 0), Nat.cmp(1n+n, U32.to_nat(0)), ec), {==})

# one bump: the count at k grows by at most one
def cl.k(b: Bool, +F: Arr.D.BT, +hF: {Arr.AR.perf(5n, F) == True{} : Bool}, +S: Nat, +hS: {Nat.is_lt(S, Arr.AR.P2(5n)) == True{} : Bool}, +k: Nat, +hk: {Nat.is_lt(k, Arr.AR.P2(5n)) == True{} : Bool}, +L: Nat, +eb: {Nat.is_eq(k, S) == b : Bool}, +ih: {Nat.is_lt(U32.to_nat(Arr.AR.A.at(5n, F, k)), 1n+L) == True{} : Bool}, +hv: {Nat.is_lt(1n+L, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(Arr.AR.A.at(5n, Arr.AR.A.put(5n, F, S, (Arr.AR.A.at(5n, F, S) + 1 : U32)), k)), 2n+L) == True{} : Bool}:
  match b:
    case True{}:
      +e = Pk.eq.true(k, S, eb)
      %e : {Nat.is_lt(U32.to_nat(Arr.AR.A.at(5n, Arr.AR.A.put(5n, F, _, (Arr.AR.A.at(5n, F, _) + 1 : U32)), k)), 2n+L) == True{} : Bool}
      +v = Arr.AR.A.at(5n, F, k)
      +hb = H.lt.sle(U32.to_nat(v), 1n+L, Arr.C4.Nat.up(32n, 1n), ih, hv)
      +ei = H.tn.inc(v, U32.to_nat(v), {==}, hb)
      %Equal.sym(U32, Arr.AR.A.at(5n, Arr.AR.A.put(5n, F, k, (v + 1 : U32)), k), (v + 1 : U32), Arr.AR.at.put.same(5n, F, k, (v + 1 : U32), hF)) : {Nat.is_lt(U32.to_nat(_), 2n+L) == True{} : Bool}
      %Equal.sym(Nat, U32.to_nat((v + 1 : U32)), 1n+U32.to_nat(v), ei) : {Nat.is_lt(_, 2n+L) == True{} : Bool}
      ih
    case False{}:
      %Equal.sym(U32, Arr.AR.A.at(5n, Arr.AR.A.put(5n, F, S, (Arr.AR.A.at(5n, F, S) + 1 : U32)), k), Arr.AR.A.at(5n, F, k), Arr.AR.at.put.other(5n, F, S, k, (Arr.AR.A.at(5n, F, S) + 1 : U32), hF, hS, hk, eb)) : {Nat.is_lt(U32.to_nat(_), 2n+L) == True{} : Bool}
      Arr.V.Lt.succ(U32.to_nat(Arr.AR.A.at(5n, F, k)), 1n+L, ih)

# a count is at most the number of tokens
def cnt.le(+T: List<&2, D.Tok>, +hw: {H.allwf(T) == True{} : Bool}, +k: Nat, +hk: {Nat.is_lt(k, Arr.AR.P2(5n)) == True{} : Bool}, +P: Nat, +hP: {Nat.is_lt(P, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +hb: {Nat.is_lt(lent(T), P) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(Arr.AR.A.at(5n, FT(T), k)), 1n+lent(T)) == True{} : Bool}:
  match T:
    case Nil{}:
      %Equal.sym(U32, Arr.AR.A.at(5n, Pk.Zt(5n), k), 0, Pk.Zt.at(5n, k)) : {Nat.is_lt(U32.to_nat(_), 1n) == True{} : Bool}
      {==}
    case Con{+tk, +r}:
      match tk:
        case D.Tok{+s, +e, +eb, +ds, +dx, +db}:
          +hw1 = Arr.BP.and.l(H.wf1(D.Tok{s, e, eb, ds, dx, db}), H.allwf(r), hw)
          +hwr = Arr.BP.and.r(H.wf1(D.Tok{s, e, eb, ds, dx, db}), H.allwf(r), hw)
          +hs = wf.sym(s, e, eb, ds, dx, db, hw1)
          +ih = cnt.le(r, hwr, k, hk, P, hP, lt.pred(lent(r), P, hb))
          +hv = Arr.BP.lt.trans(1n+lent(r), P, Arr.C4.Nat.up(32n, 1n), hb, hP)
          cl.k(Nat.is_eq(k, U32.to_nat(s)), FT(r), FT.perf(r), U32.to_nat(s), hs, k, hk, lent(r), {==}, ih, hv)

# every token's symbol has a nonzero count in F
def apos(+F: Arr.D.BT, +T: List<&2, D.Tok>) -> Bool:
  match T:
    case Nil{}:
      True{}
    case Con{+tk, +r}:
      match tk:
        case D.Tok{+s, +e, +eb, +ds, +dx, +db}:
          Bool.and(U32.is_ne(Arr.AR.A.at(5n, F, U32.to_nat(s)), 0), apos(F, r))

def ab.k(b: Bool, +F: Arr.D.BT, +hF: {Arr.AR.perf(5n, F) == True{} : Bool}, +S: Nat, +hS: {Nat.is_lt(S, Arr.AR.P2(5n)) == True{} : Bool}, +k: Nat, +hk: {Nat.is_lt(k, Arr.AR.P2(5n)) == True{} : Bool}, +eb: {Nat.is_eq(k, S) == b : Bool}, +ne1: {U32.is_ne((Arr.AR.A.at(5n, F, S) + 1 : U32), 0) == True{} : Bool}, +hh: {U32.is_ne(Arr.AR.A.at(5n, F, k), 0) == True{} : Bool}) -> {U32.is_ne(Arr.AR.A.at(5n, Arr.AR.A.put(5n, F, S, (Arr.AR.A.at(5n, F, S) + 1 : U32)), k), 0) == True{} : Bool}:
  match b:
    case True{}:
      +e = Pk.eq.true(k, S, eb)
      %Equal.sym(Nat, k, S, e) : {U32.is_ne(Arr.AR.A.at(5n, Arr.AR.A.put(5n, F, S, (Arr.AR.A.at(5n, F, S) + 1 : U32)), _), 0) == True{} : Bool}
      %Equal.sym(U32, Arr.AR.A.at(5n, Arr.AR.A.put(5n, F, S, (Arr.AR.A.at(5n, F, S) + 1 : U32)), S), (Arr.AR.A.at(5n, F, S) + 1 : U32), Arr.AR.at.put.same(5n, F, S, (Arr.AR.A.at(5n, F, S) + 1 : U32), hF)) : {U32.is_ne(_, 0) == True{} : Bool}
      ne1
    case False{}:
      %Equal.sym(U32, Arr.AR.A.at(5n, Arr.AR.A.put(5n, F, S, (Arr.AR.A.at(5n, F, S) + 1 : U32)), k), Arr.AR.A.at(5n, F, k), Arr.AR.at.put.other(5n, F, S, k, (Arr.AR.A.at(5n, F, S) + 1 : U32), hF, hS, hk, eb)) : {U32.is_ne(_, 0) == True{} : Bool}
      hh

# a bump keeps every live count live
def ap.bump(+F: Arr.D.BT, +hF: {Arr.AR.perf(5n, F) == True{} : Bool}, +S: Nat, +hS: {Nat.is_lt(S, Arr.AR.P2(5n)) == True{} : Bool}, +T: List<&2, D.Tok>, +hT: {apos(F, T) == True{} : Bool}, +hw: {H.allwf(T) == True{} : Bool}, +ne1: {U32.is_ne((Arr.AR.A.at(5n, F, S) + 1 : U32), 0) == True{} : Bool}) -> {apos(Arr.AR.A.put(5n, F, S, (Arr.AR.A.at(5n, F, S) + 1 : U32)), T) == True{} : Bool}:
  match T:
    case Nil{}:
      {==}
    case Con{+tk, +r}:
      match tk:
        case D.Tok{+s, +e, +eb, +ds, +dx, +db}:
          +hw1 = Arr.BP.and.l(H.wf1(D.Tok{s, e, eb, ds, dx, db}), H.allwf(r), hw)
          +hwr = Arr.BP.and.r(H.wf1(D.Tok{s, e, eb, ds, dx, db}), H.allwf(r), hw)
          +hh = Arr.BP.and.l(U32.is_ne(Arr.AR.A.at(5n, F, U32.to_nat(s)), 0), apos(F, r), hT)
          +ht = Arr.BP.and.r(U32.is_ne(Arr.AR.A.at(5n, F, U32.to_nat(s)), 0), apos(F, r), hT)
          +F2 = Arr.AR.A.put(5n, F, S, (Arr.AR.A.at(5n, F, S) + 1 : U32))
          Arr.BP.and.mk(U32.is_ne(Arr.AR.A.at(5n, F2, U32.to_nat(s)), 0), apos(F2, r),
            ab.k(Nat.is_eq(U32.to_nat(s), S), F, hF, S, hS, U32.to_nat(s), wf.sym(s, e, eb, ds, dx, db, hw1), {==}, ne1, hh),
            ap.bump(F, hF, S, hS, r, ht, hwr, ne1))

# every symbol of well-formed tokens is live in their counts
def APOS(+T: List<&2, D.Tok>, +hw: {H.allwf(T) == True{} : Bool}, +P: Nat, +hP: {Nat.is_lt(P, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +hb: {Nat.is_lt(lent(T), P) == True{} : Bool}) -> {apos(FT(T), T) == True{} : Bool}:
  match T:
    case Nil{}:
      {==}
    case Con{+tk, +r}:
      match tk:
        case D.Tok{+s, +e, +eb, +ds, +dx, +db}:
          +hw1 = Arr.BP.and.l(H.wf1(D.Tok{s, e, eb, ds, dx, db}), H.allwf(r), hw)
          +hwr = Arr.BP.and.r(H.wf1(D.Tok{s, e, eb, ds, dx, db}), H.allwf(r), hw)
          +hs = wf.sym(s, e, eb, ds, dx, db, hw1)
          +S = U32.to_nat(s)
          +F = FT(r)
          +hbr = lt.pred(lent(r), P, hb)
          +v = Arr.AR.A.at(5n, F, S)
          +hv = Arr.BP.lt.trans(1n+lent(r), P, Arr.C4.Nat.up(32n, 1n), hb, hP)
          +hb1 = H.lt.sle(U32.to_nat(v), 1n+lent(r), Arr.C4.Nat.up(32n, 1n), cnt.le(r, hwr, S, hs, P, hP, hbr), hv)
          +ne1 = nz.succ((v + 1 : U32), U32.to_nat(v), H.tn.inc(v, U32.to_nat(v), {==}, hb1))
          +hd = Equal.trans(Bool, U32.is_ne(Arr.AR.A.at(5n, Arr.AR.A.put(5n, F, S, (v + 1 : U32)), S), 0), U32.is_ne((v + 1 : U32), 0), True{}, Equal.cong(U32, Bool, x => U32.is_ne(x, 0), Arr.AR.A.at(5n, Arr.AR.A.put(5n, F, S, (v + 1 : U32)), S), (v + 1 : U32), Arr.AR.at.put.same(5n, F, S, (v + 1 : U32), FT.perf(r))), ne1)
          Arr.BP.and.mk(U32.is_ne(Arr.AR.A.at(5n, bmpT(F, s), S), 0), apos(bmpT(F, s), r), hd, ap.bump(F, FT.perf(r), S, hs, r, APOS(r, hwr, P, hP, hbr), hwr, ne1))

# two_live
# --------
# two_live counts the live entries and, when fewer than two, bumps 0 and 1:
# live counts stay live

def bump.ok(+F: Arr.D.BT, +hF: {Arr.AR.perf(5n, F) == True{} : Bool}, +s: U32, +hs: {Nat.is_lt(U32.to_nat(s), Arr.AR.P2(5n)) == True{} : Bool}) -> {D.bump(Arr.AR.toArr(F), s) == Arr.AR.toArr(bmpT(F, s)) : Array<U32>}:
  +v = Arr.AR.A.at(5n, F, U32.to_nat(s))
  Equal.trans(Array<U32>, D.bump_put(Array.get(U32, Arr.AR.toArr(F), s), s), Array.set(U32, Arr.AR.toArr(F), s, (v + 1 : U32)), Arr.AR.toArr(bmpT(F, s)),
    Equal.cong(Array<U32> & U32, Array<U32>, r => D.bump_put(r, s), Array.get(U32, Arr.AR.toArr(F), s), (Arr.AR.toArr(F), v), Arr.AR.get.ok(5n, Arr.AR.toArr(F), F, {==}, hF, {==}, s, hs)),
    Arr.AR.set.ok(5n, Arr.AR.toArr(F), F, {==}, hF, {==}, s, (v + 1 : U32), hs))

def nzm(n: Nat, +F: Arr.D.BT, +c: U32, +i: U32) -> U32:
  match n:
    case 0n:
      c
    case 1n+(+p):
      nzm(p, F, (c + D.b2u(U32.is_ne(Arr.AR.A.at(5n, F, U32.to_nat(i)), 0)) : U32), (i + 1 : U32))

# i .. i + n - 1 index F (a closed check over the 19 entries two_live reads)
def nzb(n: Nat, +i: U32) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+(+p):
      Bool.and(U32.is_lt(i, 32), nzb(p, (i + 1 : U32)))

def nzb19() -> {nzb(19n, 0) == True{} : Bool}:
  {==}

def NZL(n: Nat, +F: Arr.D.BT, +hF: {Arr.AR.perf(5n, F) == True{} : Bool}, +c: U32, +i: U32, +hb: {nzb(n, i) == True{} : Bool}) -> {D.nz_loop(n, D.Nz{Arr.AR.toArr(F), c}, i) == D.Nz{Arr.AR.toArr(F), nzm(n, F, c, i)} : D.Nz}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +h1 = Arr.BP.and.l(U32.is_lt(i, 32), nzb(p, (i + 1 : U32)), hb)
      +h2 = Arr.BP.and.r(U32.is_lt(i, 32), nzb(p, (i + 1 : U32)), hb)
      +hi = H.lt.t(i, 32, h1)
      +v = Arr.AR.A.at(5n, F, U32.to_nat(i))
      +c2 = (c + D.b2u(U32.is_ne(v, 0)) : U32)
      Equal.trans(D.Nz, D.nz_loop(p, D.nz_at(Array.get(U32, Arr.AR.toArr(F), i), c), (i + 1 : U32)), D.nz_loop(p, D.Nz{Arr.AR.toArr(F), c2}, (i + 1 : U32)), D.Nz{Arr.AR.toArr(F), nzm(p, F, c2, (i + 1 : U32))},
        Equal.cong(Array<U32> & U32, D.Nz, r => D.nz_loop(p, D.nz_at(r, c), (i + 1 : U32)), Array.get(U32, Arr.AR.toArr(F), i), (Arr.AR.toArr(F), v), Arr.AR.get.ok(5n, Arr.AR.toArr(F), F, {==}, hF, {==}, i, hi)),
        NZL(p, F, hF, c2, (i + 1 : U32), h2))

# the counts two_live leaves
def TLT(+F: Arr.D.BT, few: Bool) -> Arr.D.BT:
  match few:
    case True{}:
      bmpT(bmpT(F, 0), 1)
    case False{}:
      F

def nzgo(+F: Arr.D.BT, +hF: {Arr.AR.perf(5n, F) == True{} : Bool}, few: Bool) -> {D.nz_go(Arr.AR.toArr(F), few) == Arr.AR.toArr(TLT(F, few)) : Array<U32>}:
  match few:
    case False{}:
      {==}
    case True{}:
      +F0 = bmpT(F, 0)
      +hF0 = Arr.AR.perf.put(5n, F, 0n, (Arr.AR.A.at(5n, F, 0n) + 1 : U32), hF)
      Equal.trans(Array<U32>, D.bump(D.bump(Arr.AR.toArr(F), 0), 1), D.bump(Arr.AR.toArr(F0), 1), Arr.AR.toArr(bmpT(F0, 1)),
        Equal.cong(Array<U32>, Array<U32>, a => D.bump(a, 1), D.bump(Arr.AR.toArr(F), 0), Arr.AR.toArr(F0), bump.ok(F, hF, 0, {==})),
        bump.ok(F0, hF0, 1, {==}))

# two_live on the counts F of the 19 code-length symbols
def TWO(+F: Arr.D.BT, +hF: {Arr.AR.perf(5n, F) == True{} : Bool}) -> {D.two_live(Arr.AR.toArr(F), 19) == Arr.AR.toArr(TLT(F, U32.is_lt(nzm(19n, F, 0, 0), 2))) : Array<U32>}:
  Equal.trans(Array<U32>, D.nz_fix(D.nz_loop(19n, D.Nz{Arr.AR.toArr(F), 0}, 0)), D.nz_fix(D.Nz{Arr.AR.toArr(F), nzm(19n, F, 0, 0)}), Arr.AR.toArr(TLT(F, U32.is_lt(nzm(19n, F, 0, 0), 2))),
    Equal.cong(D.Nz, Array<U32>, s => D.nz_fix(s), D.nz_loop(19n, D.Nz{Arr.AR.toArr(F), 0}, 0), D.Nz{Arr.AR.toArr(F), nzm(19n, F, 0, 0)}, NZL(19n, F, hF, 0, 0, nzb19())),
    nzgo(F, hF, U32.is_lt(nzm(19n, F, 0, 0), 2)))

# a count below the bound bumps to a live one
def ne.of(+F: Arr.D.BT, +S: Nat, +L: Nat, +h: {Nat.is_lt(U32.to_nat(Arr.AR.A.at(5n, F, S)), 1n+L) == True{} : Bool}, +hv: {Nat.is_lt(1n+L, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {U32.is_ne((Arr.AR.A.at(5n, F, S) + 1 : U32), 0) == True{} : Bool}:
  +v = Arr.AR.A.at(5n, F, S)
  nz.succ((v + 1 : U32), U32.to_nat(v), H.tn.inc(v, U32.to_nat(v), {==}, H.lt.sle(U32.to_nat(v), 1n+L, Arr.C4.Nat.up(32n, 1n), h, hv)))

# two_live keeps every sent symbol live
def TLPOS(+T: List<&2, D.Tok>, +hw: {H.allwf(T) == True{} : Bool}, +P: Nat, +hP: {Nat.is_lt(P, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +hb: {Nat.is_lt(lent(T), P) == True{} : Bool}, few: Bool) -> {apos(TLT(FT(T), few), T) == True{} : Bool}:
  match few:
    case False{}:
      APOS(T, hw, P, hP, hb)
    case True{}:
      +F = FT(T)
      +hF = FT.perf(T)
      +L = lent(T)
      +hv = H.lt.sle(L, P, Arr.C4.Nat.up(32n, 1n), hb, hP)
      +F0 = Arr.AR.A.put(5n, F, 0n, (Arr.AR.A.at(5n, F, 0n) + 1 : U32))
      +hF0 = Arr.AR.perf.put(5n, F, 0n, (Arr.AR.A.at(5n, F, 0n) + 1 : U32), hF)
      +a0 = ap.bump(F, hF, 0n, {==}, T, APOS(T, hw, P, hP, hb), hw, ne.of(F, 0n, L, cnt.le(T, hw, 0n, {==}, P, hP, hb), hv))
      +e1 = Arr.AR.at.put.other(5n, F, 0n, 1n, (Arr.AR.A.at(5n, F, 0n) + 1 : U32), hF, {==}, {==}, {==})
      +c1 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(Arr.AR.A.at(5n, F0, 1n)), 1n+L), Nat.is_lt(U32.to_nat(Arr.AR.A.at(5n, F, 1n)), 1n+L), True{}, Equal.cong(U32, Bool, x => Nat.is_lt(U32.to_nat(x), 1n+L), Arr.AR.A.at(5n, F0, 1n), Arr.AR.A.at(5n, F, 1n), e1), cnt.le(T, hw, 1n, {==}, P, hP, hb))
      ap.bump(F0, hF0, 1n, {==}, T, a0, hw, ne.of(F0, 1n, L, c1, hv))
