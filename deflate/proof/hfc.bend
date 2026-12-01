# The code-length counts (PROOF-PLAN.md, Header layer): the counts array
# re_loop builds is the symbol frequencies of its run-length tokens, so
# every symbol it sends is live for huff_lens.
import Base
import ./array.bend as Arr
import ./packed.bend as Pk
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
