# inflate's output array: a packed byte list, Pk.packr(d, os) with os the
# bytes last first and to_nat(pos) == lenn(os). Writes append bytes; a copy
# of len bytes from dist back appends them one at a time (cpy), so an
# overlapping copy repeats the run.
import Base
import ./spec.bend as S
import ./rbits.bend as RB
import ./array.bend as Arr
import ./packed.bend as Pk
import ./link.bend as Lk
import ./reader.bend as Rd
import ../deflate.bend as D
import gralha-byte-words@0.1.0.0/words.bend as Words

# A byte
# ------

def and255(+b: U32, +h: {U32.shrn(b, 8n) == 0 : U32}) -> {U32.and(b, 255) == b : U32}:
  +e1 = Equal.trans(List<&2, Bool>, S.bitsn(32n, U32.and(b, 255)), S.bitsn(32n, U32.and(b, Rd.mask(8n))), S.app(S.bitsn(8n, b), S.zeros(24n)),
    Equal.cong(U32, List<&2, Bool>, m => S.bitsn(32n, U32.and(b, m)), 255, Rd.mask(8n), {==}), Rd.tk.bits(8n, b, {==}))
  +e2 = RB.hi(8n, 24n, b, h)
  RB.inj32(U32.and(b, 255), b, Equal.trans(List<&2, Bool>, S.bitsn(32n, U32.and(b, 255)), S.app(S.bitsn(8n, b), S.zeros(24n)), S.bitsn(32n, b), e1, Equal.sym(List<&2, Bool>, S.bitsn(32n, b), S.app(S.bitsn(8n, b), S.zeros(24n)), e2)))

# inf_put on an array mirrored by t is M.put
def put.ok(+d: Nat, -a: Array<U32>, +t: Arr.D.BT, +ea: {a == Arr.AR.toArr(t) : Array<U32>}, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +p: U32, +b: U32, +hi: {Nat.is_lt(U32.to_nat(U32.shrn(p, 2n)), Arr.AR.P2(d)) == True{} : Bool}) -> {D.inf_put(a, p, b) == Arr.AR.toArr(Pk.M.put(d, t, U32.to_nat(p), b)) : Array<U32>}:
  +Q = U32.shrn(p, 2n)
  +W = Arr.AR.A.at(d, t, U32.to_nat(Q))
  +V = U32.or(W, U32.shln(b, U32.to_nat(U32.shln(U32.and(p, 3), 3n))))
  %Pk.idx.q(p) : {D.inf_put(a, p, b) == Arr.AR.toArr(Arr.AR.A.put(d, t, _, U32.or(Arr.AR.A.at(d, t, _), U32.shln(b, U32.to_nat(U32.shln(Pk.c4(Pk.r4(U32.to_nat(p))), 3n)))))) : Array<U32>}
  %Pk.idx.r(p) : {D.inf_put(a, p, b) == Arr.AR.toArr(Arr.AR.A.put(d, t, U32.to_nat(Q), U32.or(W, U32.shln(b, U32.to_nat(U32.shln(_, 3n)))))) : Array<U32>}
  e2 = Equal.cong(Array<U32> & U32, Array<U32>, r => D.inf_put_got(r, p, b), Array.get(U32, a, Q), (a, W), Arr.AR.get.ok(d, a, t, ea, h, hd, Q, hi))
  e3 = Arr.AR.set.ok(d, a, t, ea, h, hd, Q, V, hi)
  Equal.trans(Array<U32>, D.inf_put_got(Array.get(U32, a, Q), p, b), Array.set(U32, a, Q, V), Arr.AR.toArr(Arr.AR.A.put(d, t, U32.to_nat(Q), V)), e2, e3)

# appending a byte to the packed list
def app.ok(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +os: List<&2, U32>, +at: U32, +b: U32, +hP: {U32.to_nat(at) == Pk.lenn(os) : Nat}, +hb: {Nat.is_lt(Pk.lenn(os), Lk.Bd(d)) == True{} : Bool}, +h8: {U32.shrn(b, 8n) == 0 : U32}) -> {D.inf_put(Arr.AR.toArr(Pk.packr(d, os)), at, b) == Arr.AR.toArr(Pk.packr(d, Con{b, os})) : Array<U32>}:
  +T = Pk.packr(d, os)
  +e1 = put.ok(d, Arr.AR.toArr(T), T, {==}, Pk.packr.perf(d, os), hd, at, b, Lk.hi.of(d, at, Pk.lenn(os), hP, hb))
  +e2 = Equal.cong(Nat, Array<U32>, k => Arr.AR.toArr(Pk.M.put(d, T, k, b)), U32.to_nat(at), Pk.lenn(os), hP)
  +e3 = Equal.cong(U32, Array<U32>, x => Arr.AR.toArr(Pk.M.put(d, T, Pk.lenn(os), x)), b, U32.and(b, 255), Equal.sym(U32, U32.and(b, 255), b, and255(b, h8)))
  Equal.trans(Array<U32>, D.inf_put(Arr.AR.toArr(T), at, b), Arr.AR.toArr(Pk.M.put(d, T, U32.to_nat(at), b)), Arr.AR.toArr(Pk.packr(d, Con{b, os})), e1,
    Equal.trans(Array<U32>, Arr.AR.toArr(Pk.M.put(d, T, U32.to_nat(at), b)), Arr.AR.toArr(Pk.M.put(d, T, Pk.lenn(os), b)), Arr.AR.toArr(Pk.packr(d, Con{b, os})), e2, e3))

# Copies
# ------

# n bytes, each the byte D back of the list so far
def cpy(n: Nat, +os: List<&2, U32>, +D: Nat) -> List<&2, U32>:
  match n:
    case 0n:
      os
    case 1n+(+p):
      cpy(p, Con{Pk.Sp(os, Nat.sub(Pk.lenn(os), D)), os}, D)

# reading D back
def back.ok(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +os: List<&2, U32>, +pos: U32, +dist: U32, +Dd: Nat, +hP: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hD: {U32.to_nat(dist) == Dd : Nat}, +hDl: {Nat.is_lt(Pk.lenn(os), Dd) == False{} : Bool}, +hb: {Nat.is_lt(Pk.lenn(os), Lk.Bd(d)) == True{} : Bool}) -> {Words.byte_at(Arr.AR.toArr(Pk.packr(d, os)), (pos - dist : U32)) == (Arr.AR.toArr(Pk.packr(d, os)), Pk.Sp(os, Nat.sub(Pk.lenn(os), Dd))) : Array<U32> & U32}:
  +T = Pk.packr(d, os)
  +j = Nat.sub(Pk.lenn(os), Dd)
  +hj = Rd.tk.cnt(pos, dist, Pk.lenn(os), Dd, hP, hD, hDl)
  +hjb = Rd.sub.lt(Pk.lenn(os), Dd, Lk.Bd(d), hb)
  Equal.trans(Array<U32> & U32, Words.byte_at(Arr.AR.toArr(T), (pos - dist : U32)), (Arr.AR.toArr(T), Pk.M.byte(d, T, j)), (Arr.AR.toArr(T), Pk.Sp(os, j)),
    Lk.bt(d, hd, T, Pk.packr.perf(d, os), (pos - dist : U32), j, hj, hjb),
    Equal.cong(U32, Array<U32> & U32, z => (Arr.AR.toArr(T), z), Pk.M.byte(d, T, j), Pk.Sp(os, j), Pk.Read(d, os, j, Pk.q4.lt(j, Arr.AR.P2(d), hjb), hb)))

def le.succ(+a: Nat, +b: Nat, +h: {Nat.is_lt(a, b) == False{} : Bool}) -> {Nat.is_lt(1n+a, b) == False{} : Bool}:
  match a b:
    case a 0n:
      {==}
    case 0n 1n+(+k):
      Arr.C1.Bool.clash.tf({Nat.is_lt(1n, 1n+k) == False{} : Bool}, h)
    case 1n+(+x) 1n+(+k):
      le.succ(x, k, h)

# copy_loop appends cpy's bytes
def cl.ok(n: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +os: List<&2, U32>, +pos: U32, +dist: U32, +Dd: Nat, +hP: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hD: {U32.to_nat(dist) == Dd : Nat}, +hDl: {Nat.is_lt(Pk.lenn(os), Dd) == False{} : Bool}, +hb: {Nat.is_lt(Nat.add(n, Pk.lenn(os)), Lk.Bd(d)) == True{} : Bool}) -> {D.copy_loop(n, D.Cp{Arr.AR.toArr(Pk.packr(d, os))}, pos, dist) == D.Cp{Arr.AR.toArr(Pk.packr(d, cpy(n, os, Dd)))} : D.Cp}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +T = Pk.packr(d, os)
      +b = Pk.Sp(os, Nat.sub(Pk.lenn(os), Dd))
      +os2 : List<&2, U32> = Con{b, os}
      +hb2 = Equal.trans(Bool, Nat.is_lt(Nat.add(p, 1n+Pk.lenn(os)), Lk.Bd(d)), Nat.is_lt(1n+Nat.add(p, Pk.lenn(os)), Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(d)), Nat.add(p, 1n+Pk.lenn(os)), 1n+Nat.add(p, Pk.lenn(os)), Arr.C4.Nat.add_succ(p, Pk.lenn(os))), hb)
      +h1 = Rd.lt.addr(p, 1n+Pk.lenn(os), Lk.Bd(d), hb2)
      +h0 = Pk.lt.pred(Pk.lenn(os), Lk.Bd(d), h1)
      +e1 = Equal.cong(Array<U32> & U32, D.Cp, r => D.copy_put(r, pos), Words.byte_at(Arr.AR.toArr(T), (pos - dist : U32)), (Arr.AR.toArr(T), b), back.ok(d, hd, os, pos, dist, Dd, hP, hD, hDl, h0))
      +e2 = Equal.cong(Array<U32>, D.Cp, x => D.Cp{x}, D.inf_put(Arr.AR.toArr(T), pos, b), Arr.AR.toArr(Pk.packr(d, os2)), app.ok(d, hd, os, pos, b, hP, h0, Rd.Sp.hi(os, Nat.sub(Pk.lenn(os), Dd))))
      +ih = cl.ok(p, d, hd, h2, os2, (pos + 1 : U32), dist, Dd, Lk.succ.ok(d, h2, pos, Pk.lenn(os), hP, h1), hD, le.succ(Pk.lenn(os), Dd, hDl), hb2)
      Equal.trans(D.Cp, D.copy_loop(p, D.copy_put(Words.byte_at(Arr.AR.toArr(T), (pos - dist : U32)), pos), (pos + 1 : U32), dist), D.copy_loop(p, D.Cp{Arr.AR.toArr(Pk.packr(d, os2))}, (pos + 1 : U32), dist), D.Cp{Arr.AR.toArr(Pk.packr(d, cpy(p, os2, Dd)))},
        Equal.cong(D.Cp, D.Cp, c => D.copy_loop(p, c, (pos + 1 : U32), dist), D.copy_put(Words.byte_at(Arr.AR.toArr(T), (pos - dist : U32)), pos), D.Cp{Arr.AR.toArr(Pk.packr(d, os2))}, Equal.trans(D.Cp, D.copy_put(Words.byte_at(Arr.AR.toArr(T), (pos - dist : U32)), pos), D.copy_put((Arr.AR.toArr(T), b), pos), D.Cp{Arr.AR.toArr(Pk.packr(d, os2))}, e1, e2)),
        ih)
