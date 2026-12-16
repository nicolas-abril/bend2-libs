# Huffman layer, the decoder's fast table (hfast_of): its next
# codes, toward hf_loop / hfast_fill and huf_decode.
import Base
import ./spec.bend as S
import ../../proof-kit/array.bend as Arr
import ./hmath.bend as H
import ./hcnt.bend as K
import ./henc.bend as E
import ./htab.bend as T
import ../../proof-kit/packed.bend as Pk
import ../deflate.bend as D

# The next codes
# --------------

# clearing entry 0 of Cz again changes no entry
def czeq(+l: List<&2, Nat>, +x: Nat, +hx: {Nat.is_lt(x, 16n) == True{} : Bool}) -> {Arr.AR.A.at(4n, Arr.AR.A.put(4n, K.Cz(l), 0n, 0), x) == Arr.AR.A.at(4n, K.Cz(l), x) : U32}:
  match x:
    case 0n:
      Equal.trans(U32, Arr.AR.A.at(4n, Arr.AR.A.put(4n, K.Cz(l), 0n, 0), 0n), 0, Arr.AR.A.at(4n, K.Cz(l), 0n), Arr.AR.at.put.same(4n, K.Cz(l), 0n, 0, K.Cz.perf(l)),
        Equal.sym(U32, Arr.AR.A.at(4n, K.Cz(l), 0n), 0, Arr.AR.at.put.same(4n, K.cgl(l, Pk.Zt(4n)), 0n, 0, K.cgl.perf(l, Pk.Zt(4n), Pk.Zt.perf(4n)))))
    case 1n+(+y):
      Arr.AR.at.put.other(4n, K.Cz(l), 0n, 1n+y, 0, K.Cz.perf(l), {==}, hx, {==})

# so the next codes over it are henc's
def nxg.cz(+m: Nat, +L: Nat, +code: U32, +l: List<&2, Nat>, +N: Arr.D.BT, +hb: {Nat.is_lt(Nat.add(L, m), 17n) == True{} : Bool}) -> {E.nxg(m, L, code, Arr.AR.A.put(4n, K.Cz(l), 0n, 0), N) == E.nxg(m, L, code, K.Cz(l), N) : Arr.D.BT}:
  match m:
    case 0n:
      {==}
    case 1n+(+p):
      +C2 = Arr.AR.A.put(4n, K.Cz(l), 0n, 0)
      +hL = Arr.V.Lt.mono(L, p, 16n, K.lt.of.add(L, p, 16n, hb))
      +e = czeq(l, L, hL)
      +c1 = U32.shln((code + Arr.AR.A.at(4n, K.Cz(l), L) : U32), 1n)
      +hb2 = E.add.s(L, p, 17n, hb)
      Equal.trans(Arr.D.BT, E.nxg(p, 1n+L, U32.shln((code + Arr.AR.A.at(4n, C2, L) : U32), 1n), C2, Arr.AR.A.put(4n, N, 1n+L, U32.shln((code + Arr.AR.A.at(4n, C2, L) : U32), 1n))), E.nxg(p, 1n+L, c1, C2, Arr.AR.A.put(4n, N, 1n+L, c1)), E.nxg(p, 1n+L, c1, K.Cz(l), Arr.AR.A.put(4n, N, 1n+L, c1)),
        Equal.cong(U32, Arr.D.BT, z => E.nxg(p, 1n+L, U32.shln((code + z : U32), 1n), C2, Arr.AR.A.put(4n, N, 1n+L, U32.shln((code + z : U32), 1n))), Arr.AR.A.at(4n, C2, L), Arr.AR.A.at(4n, K.Cz(l), L), e),
        nxg.cz(p, 1n+L, c1, l, Arr.AR.A.put(4n, N, 1n+L, c1), hb2))

# hfast_of starts hf_loop from henc's next codes NXT(l) and a table of misses
def HFO(-lens: Array<U32>, +l: List<&2, Nat>, +n: U32, +kd: D.Tk) -> {D.hfast_of(lens, Arr.AR.toArr(K.Cz(l)), n, kd) == D.hf_fast(D.hf_loop(U32.to_nat(n), D.Hf{lens, Arr.AR.toArr(E.NXT(l)), Array.new(U32, U32.to_nat(D.tk_root(kd)), D.tk_miss(kd))}, 0, kd)) : Array<U32>}:
  +C2 = Arr.AR.A.put(4n, K.Cz(l), 0n, 0)
  +sz = Arr.AR.set.ok(4n, Arr.AR.toArr(K.Cz(l)), K.Cz(l), {==}, K.Cz.perf(l), {==}, 0, 0, {==})
  +hn = E.HNR(15n, 0n, 0, {==}, {==}, 0, C2, Arr.AR.perf.put(4n, K.Cz(l), 0n, 0, K.Cz.perf(l)), Pk.Zt(4n), Pk.Zt.perf(4n))
  +ez = nxg.cz(15n, 0n, 0, l, Pk.Zt(4n), {==})
  Equal.trans(Array<U32>, D.hf_fast(D.hf_loop(U32.to_nat(n), D.Hf{lens, D.hn_next(D.hn_loop(15n, (D.Hn{Array.set(U32, Arr.AR.toArr(K.Cz(l)), 0, 0), Array.new(U32, 4n, 0)}, 0), 0)), Array.new(U32, U32.to_nat(D.tk_root(kd)), D.tk_miss(kd))}, 0, kd)), D.hf_fast(D.hf_loop(U32.to_nat(n), D.Hf{lens, D.hn_next(D.hn_loop(15n, (D.Hn{Arr.AR.toArr(C2), Arr.AR.toArr(Pk.Zt(4n))}, 0), 0)), Array.new(U32, U32.to_nat(D.tk_root(kd)), D.tk_miss(kd))}, 0, kd)), D.hf_fast(D.hf_loop(U32.to_nat(n), D.Hf{lens, Arr.AR.toArr(E.NXT(l)), Array.new(U32, U32.to_nat(D.tk_root(kd)), D.tk_miss(kd))}, 0, kd)),
    Equal.trans(Array<U32>, D.hf_fast(D.hf_loop(U32.to_nat(n), D.Hf{lens, D.hn_next(D.hn_loop(15n, (D.Hn{Array.set(U32, Arr.AR.toArr(K.Cz(l)), 0, 0), Array.new(U32, 4n, 0)}, 0), 0)), Array.new(U32, U32.to_nat(D.tk_root(kd)), D.tk_miss(kd))}, 0, kd)), D.hf_fast(D.hf_loop(U32.to_nat(n), D.Hf{lens, D.hn_next(D.hn_loop(15n, (D.Hn{Arr.AR.toArr(C2), Array.new(U32, 4n, 0)}, 0), 0)), Array.new(U32, U32.to_nat(D.tk_root(kd)), D.tk_miss(kd))}, 0, kd)), D.hf_fast(D.hf_loop(U32.to_nat(n), D.Hf{lens, D.hn_next(D.hn_loop(15n, (D.Hn{Arr.AR.toArr(C2), Arr.AR.toArr(Pk.Zt(4n))}, 0), 0)), Array.new(U32, U32.to_nat(D.tk_root(kd)), D.tk_miss(kd))}, 0, kd)),
      Equal.cong(Array<U32>, Array<U32>, a => D.hf_fast(D.hf_loop(U32.to_nat(n), D.Hf{lens, D.hn_next(D.hn_loop(15n, (D.Hn{a, Array.new(U32, 4n, 0)}, 0), 0)), Array.new(U32, U32.to_nat(D.tk_root(kd)), D.tk_miss(kd))}, 0, kd)), Array.set(U32, Arr.AR.toArr(K.Cz(l)), 0, 0), Arr.AR.toArr(C2), sz),
      Equal.cong(Array<U32>, Array<U32>, a => D.hf_fast(D.hf_loop(U32.to_nat(n), D.Hf{lens, D.hn_next(D.hn_loop(15n, (D.Hn{Arr.AR.toArr(C2), a}, 0), 0)), Array.new(U32, U32.to_nat(D.tk_root(kd)), D.tk_miss(kd))}, 0, kd)), Array.new(U32, 4n, 0), Arr.AR.toArr(Pk.Zt(4n)), Pk.Zt.new(4n))),
    Equal.trans(Array<U32>, D.hf_fast(D.hf_loop(U32.to_nat(n), D.Hf{lens, D.hn_next(D.hn_loop(15n, (D.Hn{Arr.AR.toArr(C2), Arr.AR.toArr(Pk.Zt(4n))}, 0), 0)), Array.new(U32, U32.to_nat(D.tk_root(kd)), D.tk_miss(kd))}, 0, kd)), D.hf_fast(D.hf_loop(U32.to_nat(n), D.Hf{lens, Arr.AR.toArr(E.nxg(15n, 0n, 0, C2, Pk.Zt(4n))), Array.new(U32, U32.to_nat(D.tk_root(kd)), D.tk_miss(kd))}, 0, kd)), D.hf_fast(D.hf_loop(U32.to_nat(n), D.Hf{lens, Arr.AR.toArr(E.NXT(l)), Array.new(U32, U32.to_nat(D.tk_root(kd)), D.tk_miss(kd))}, 0, kd)),
      Equal.cong(D.Hn, Array<U32>, h => D.hf_fast(D.hf_loop(U32.to_nat(n), D.Hf{lens, D.hn_next(h), Array.new(U32, U32.to_nat(D.tk_root(kd)), D.tk_miss(kd))}, 0, kd)), D.hn_loop(15n, (D.Hn{Arr.AR.toArr(C2), Arr.AR.toArr(Pk.Zt(4n))}, 0), 0), D.Hn{Arr.AR.toArr(C2), Arr.AR.toArr(E.nxg(15n, 0n, 0, C2, Pk.Zt(4n)))}, hn),
      Equal.cong(Arr.D.BT, Array<U32>, x => D.hf_fast(D.hf_loop(U32.to_nat(n), D.Hf{lens, Arr.AR.toArr(x), Array.new(U32, U32.to_nat(D.tk_root(kd)), D.tk_miss(kd))}, 0, kd)), E.nxg(15n, 0n, 0, C2, Pk.Zt(4n)), E.NXT(l), ez)))
