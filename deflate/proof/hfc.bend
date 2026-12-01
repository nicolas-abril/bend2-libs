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
