# The CRC-32 a worker takes of a piece of its resolved region: whatever the
# array holds past the region's end (lres.bend's BA), crc32's fast from the
# piece's start on is the CRC of the piece's bytes (CRC). crc32's own law
# (segment_any) asks for an array that is the packed bytes and zeros.
import Base
import ../../../crc32/crc32.bend as Crc32
import ../../../crc32/PROOF.bend as Cp
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../../../deflate/proof/fout.bend as Fo
import ../../../deflate/proof/hb3.bend as Hb3
import ./lrep.bend as R
import ./lres.bend as Rs
import ./ltab.bend as Tb

def le.app(A: List<&2, U32>, +B: List<&2, U32>) -> {Nat.is_lt(Pk.lenn(B), 1n+Pk.lenn(Lk.lapp(A, B))) == True{} : Bool}:
  match A:
    case Nil{}:
      Nt.le.refl(Pk.lenn(B))
    case Con{+b, +t}:
      Nt.lt.le1(Pk.lenn(B), 1n+Pk.lenn(Lk.lapp(t, B)), le.app(t, B))

# the older bytes of a list, under any newer ones
def Sp.low(A: List<&2, U32>, +B: List<&2, U32>, +j: Nat, +hj: {Nat.is_lt(j, Pk.lenn(B)) == True{} : Bool}) -> {Pk.Sp(Lk.lapp(A, B), j) == Pk.Sp(B, j) : U32}:
  match A:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      +lt = Nt.lt.le2(j, Pk.lenn(B), Pk.lenn(Lk.lapp(t, B)), hj, le.app(t, B))
      %Equal.sym(Bool, Nat.is_eq(j, Pk.lenn(Lk.lapp(t, B))), False{}, Lk.lt.ne(j, Pk.lenn(Lk.lapp(t, B)), lt)) : {Bool.pick(U32, _, U32.and(b, 255), Pk.Sp(Lk.lapp(t, B), j)) == Pk.Sp(B, j) : U32}
      Sp.low(t, B, j, hj)

# the byte at j
def GB(+e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +y: Arr.D.BT, +hy: {Arr.AR.perf(e, y) == True{} : Bool}, +c: U32, +j: U32, +J: Nat, +hj: {U32.to_nat(j) == J : Nat}, +hJ: {Nat.is_lt(Pk.q4(J), Arr.AR.P2(e)) == True{} : Bool}) -> {Crc32.pure_at(Array.get(U32, Arr.AR.toArr(y), (j >> 2n : U32)), c, ((j .&. 3) << 3n : U32)) == Crc32.St{Arr.AR.toArr(y), Crc32.byte(c, Pk.M.byte(e, y, J))} : Crc32.St}:
  %hj : {Crc32.pure_at(Array.get(U32, Arr.AR.toArr(y), (j >> 2n : U32)), c, ((j .&. 3) << 3n : U32)) == Crc32.St{Arr.AR.toArr(y), Crc32.byte(c, Pk.M.byte(e, y, _))} : Crc32.St}
  +K = Pk.q4(U32.to_nat(j))
  +he = Rs.lttr(e, 2n+e, 32n, Nt.lt.le1(e, 1n+e, Nt.le.refl(e)), h2)
  +hK = Nt.lt.rw(K, Pk.q4(J), Arr.AR.P2(e), Equal.cong(Nat, Nat, z => Pk.q4(z), U32.to_nat(j), J, hj), hJ)
  Equal.trans(Crc32.St, Crc32.pure_at(Array.get(U32, Arr.AR.toArr(y), (j >> 2n : U32)), c, ((j .&. 3) << 3n : U32)), Crc32.pure_at((Arr.AR.toArr(y), Arr.AR.A.at(e, y, K)), c, ((j .&. 3) << 3n : U32)), Crc32.St{Arr.AR.toArr(y), Crc32.byte(c, Pk.M.byte(e, y, U32.to_nat(j)))},
    Equal.cong(Array<U32> & U32, Crc32.St, z => Crc32.pure_at(z, c, ((j .&. 3) << 3n : U32)), Array.get(U32, Arr.AR.toArr(y), (j >> 2n : U32)), (Arr.AR.toArr(y), Arr.AR.A.at(e, y, K)), Fo.GET(e, he, y, hy, (j >> 2n : U32), K, Pk.idx.q(j), hK)),
    Equal.cong(U32, Crc32.St, z => Crc32.St{Arr.AR.toArr(y), Crc32.byte(c, U32.and(U32.shrn(Arr.AR.A.at(e, y, K), U32.to_nat(U32.shln(z, 3n))), 255))}, U32.and(j, 3), Pk.c4(Pk.r4(U32.to_nat(j))), Pk.idx.r(j)))

def ro.le(xs: List<&2, U32>, +acc: List<&2, U32>) -> {Nat.is_lt(Pk.lenn(acc), 1n+Pk.lenn(Lk.rev_onto(xs, acc))) == True{} : Bool}:
  match xs:
    case Nil{}:
      Nt.le.refl(Pk.lenn(acc))
    case Con{+b, +t}:
      Nt.lt.le1(Pk.lenn(acc), Pk.lenn(Lk.rev_onto(t, Con{b, acc})), ro.le(t, Con{b, acc}))

def Sp.top(+b: U32, +r: List<&2, U32>) -> {Pk.Sp(Con{b, r}, Pk.lenn(r)) == U32.and(b, 255) : U32}:
  %Equal.sym(Bool, Nat.is_eq(Pk.lenn(r), Pk.lenn(r)), True{}, Pk.eq.refl(Pk.lenn(r))) : {Bool.pick(U32, _, U32.and(b, 255), Pk.Sp(r, Pk.lenn(r))) == U32.and(b, 255) : U32}
  {==}

# the bytes xs between acc's and top's
def LOOP(xs: List<&2, U32>, +e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +y: Arr.D.BT, +hy: {Arr.AR.perf(e, y) == True{} : Bool}, +top: List<&2, U32>, +acc: List<&2, U32>, +h: {Rs.BA(e, y, Lk.lapp(top, Lk.rev_onto(xs, acc))) == True{} : Bool}, +hb: {Nat.is_lt(Pk.lenn(Lk.lapp(top, Lk.rev_onto(xs, acc))), Lk.Bd(e)) == True{} : Bool}, +c: U32, +j: U32, +hj: {U32.to_nat(j) == Pk.lenn(acc) : Nat}) -> {Crc32.pure_go(Pk.lenn(xs), Crc32.St{Arr.AR.toArr(y), c}, j) == Crc32.St{Arr.AR.toArr(y), Crc32.list_go(xs, c)} : Crc32.St}:
  match xs:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      +J = Pk.lenn(acc)
      +os = Lk.lapp(top, Lk.rev_onto(t, Con{b, acc}))
      +in1 = Nt.ltB(1n+J, Pk.lenn(Lk.rev_onto(t, Con{b, acc})), 1n+Pk.lenn(os), ro.le(t, Con{b, acc}), le.app(top, Lk.rev_onto(t, Con{b, acc})))
      +hJB = Rs.lttr(J, Pk.lenn(os), Lk.Bd(e), in1, hb)
      +byte = Equal.trans(U32, Pk.M.byte(e, y, J), Pk.Sp(os, J), U32.and(b, 255), Tb.BA.at(e, y, os, h, J, in1),
        Equal.trans(U32, Pk.Sp(os, J), Pk.Sp(Lk.rev_onto(t, Con{b, acc}), J), U32.and(b, 255), Sp.low(top, Lk.rev_onto(t, Con{b, acc}), J, ro.le(t, Con{b, acc})),
          Equal.trans(U32, Pk.Sp(Lk.rev_onto(t, Con{b, acc}), J), Pk.Sp(Con{b, acc}, J), U32.and(b, 255), Lk.sp.ro(t, Con{b, acc}, J, Nt.le.refl(J)), Sp.top(b, acc))))
      +c2 = Crc32.byte(c, U32.and(b, 255))
      Equal.trans(Crc32.St, Crc32.pure_go(Pk.lenn(t), Crc32.pure_at(Array.get(U32, Arr.AR.toArr(y), (j >> 2n : U32)), c, ((j .&. 3) << 3n : U32)), (j + 1 : U32)), Crc32.pure_go(Pk.lenn(t), Crc32.St{Arr.AR.toArr(y), c2}, (j + 1 : U32)), Crc32.St{Arr.AR.toArr(y), Crc32.list_go(t, c2)},
        Equal.cong(Crc32.St, Crc32.St, z => Crc32.pure_go(Pk.lenn(t), z, (j + 1 : U32)), Crc32.pure_at(Array.get(U32, Arr.AR.toArr(y), (j >> 2n : U32)), c, ((j .&. 3) << 3n : U32)), Crc32.St{Arr.AR.toArr(y), c2},
          Equal.trans(Crc32.St, Crc32.pure_at(Array.get(U32, Arr.AR.toArr(y), (j >> 2n : U32)), c, ((j .&. 3) << 3n : U32)), Crc32.St{Arr.AR.toArr(y), Crc32.byte(c, Pk.M.byte(e, y, J))}, Crc32.St{Arr.AR.toArr(y), c2},
            GB(e, h2, y, hy, c, j, J, hj, Pk.q4.lt(J, Arr.AR.P2(e), hJB)),
            Equal.cong(U32, Crc32.St, z => Crc32.St{Arr.AR.toArr(y), Crc32.byte(c, z)}, Pk.M.byte(e, y, J), U32.and(b, 255), byte))),
        LOOP(t, e, h2, y, hy, top, Con{b, acc}, h, hb, c2, (j + 1 : U32), Lk.succ.ok(e, h2, j, J, hj, Nt.ltB(1n+J, Pk.lenn(os), Lk.Bd(e), in1, hb))))

# Exported: the CRC of the bytes xs, from lane |acc| on
def CRC(+e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +y: Arr.D.BT, +hy: {Arr.AR.perf(e, y) == True{} : Bool}, +top: List<&2, U32>, +xs: List<&2, U32>, +acc: List<&2, U32>, +h: {Rs.BA(e, y, Lk.lapp(top, Lk.rev_onto(xs, acc))) == True{} : Bool}, +hb: {Nat.is_lt(Pk.lenn(Lk.lapp(top, Lk.rev_onto(xs, acc))), Lk.Bd(e)) == True{} : Bool}, +start: U32, +hs: {U32.to_nat(start) == Pk.lenn(acc) : Nat}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +prior: U32) -> {Crc32.fast(Arr.AR.toArr(y), start, n, prior) == (Arr.AR.toArr(y), Crc32.list(prior, xs)) : Array<U32> & U32}:
  Equal.trans(Array<U32> & U32, Crc32.fast(Arr.AR.toArr(y), start, n, prior), Crc32.pure(Arr.AR.toArr(y), start, n, prior), (Arr.AR.toArr(y), Crc32.list(prior, xs)), Cp.FY(Arr.AR.toArr(y), start, n, prior, (y, {==})),
    Equal.cong(Crc32.St, Array<U32> & U32, z => Crc32.pure_fin(z), Crc32.pure_go(U32.to_nat(n), Crc32.St{Arr.AR.toArr(y), (prior .^. 4294967295 : U32)}, start), Crc32.St{Arr.AR.toArr(y), Crc32.list_go(xs, (prior .^. 4294967295 : U32))},
      Equal.trans(Crc32.St, Crc32.pure_go(U32.to_nat(n), Crc32.St{Arr.AR.toArr(y), (prior .^. 4294967295 : U32)}, start), Crc32.pure_go(Pk.lenn(xs), Crc32.St{Arr.AR.toArr(y), (prior .^. 4294967295 : U32)}, start), Crc32.St{Arr.AR.toArr(y), Crc32.list_go(xs, (prior .^. 4294967295 : U32))},
        Equal.cong(Nat, Crc32.St, z => Crc32.pure_go(z, Crc32.St{Arr.AR.toArr(y), (prior .^. 4294967295 : U32)}, start), U32.to_nat(n), Pk.lenn(xs), hn),
        LOOP(xs, e, h2, y, hy, top, acc, h, hb, (prior .^. 4294967295 : U32), start, hs))))
