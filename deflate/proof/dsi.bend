# pack_sized as the packed model and the decoder on it (PROOF-PLAN.md,
# "Decoder at size"): IST is inflate_stream on a well-formed stream.
import Base
import ./spec.bend as S
import ./stream.bend as St
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ./link.bend as Lk
import ./reader.bend as Rd
import ./decoder.bend as Dc
import ./topa.bend as Ta
import ./dsz.bend as Z
import ./dts.bend as Ds
import ../roundtrip.bend as R
import ../deflate.bend as D
import ../../byte-words/words.bend as Words

# the depth pack_sized gives z
def DZ(+z: List<&2, U32>) -> Nat:
  Words.depth_for(((R.len(z) >> 2n) + 5 : U32))

# L + 20 <= Bd(K) gives L < Bd(K)
def lb.lt(+L: Nat, +K: Nat, +hB: {Nat.is_lt(Nat.add(L, 20n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {Nat.is_lt(L, Lk.Bd(K)) == True{} : Bool}:
  Rd.lt.le(Nat.add(L, 20n), L, Lk.Bd(K), Ta.lt.addk(L, 19n), hB)

def lb.ro(+z: List<&2, U32>, +K: Nat, +hB: {Nat.is_lt(Nat.add(Pk.lenn(z), 20n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), 20n), 1n+Lk.Bd(K)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), 20n), 1n+Lk.Bd(K)), Nat.is_lt(Nat.add(Pk.lenn(z), 20n), 1n+Lk.Bd(K)), True{},
    Equal.cong(Nat, Bool, w => Nat.is_lt(Nat.add(w, 20n), 1n+Lk.Bd(K)), Pk.lenn(Lk.rev_onto(z, [])), Pk.lenn(z), Ta.ro.len0(z)), hB)

# R.len(z) is z's length
def len.v(+z: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(Pk.lenn(z), 20n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {U32.to_nat(R.len(z)) == Pk.lenn(Lk.rev_onto(z, [])) : Nat}:
  Equal.trans(Nat, U32.to_nat(R.len_go(z, 0)), U32.to_nat(Lk.posn(z, 0)), Pk.lenn(Lk.rev_onto(z, [])), Equal.cong(U32, Nat, w => U32.to_nat(w), R.len_go(z, 0), Lk.posn(z, 0), Z.lg.eq(z, 0)),
    Lk.posn.ok(K, hK, z, [], 0, {==}, lb.lt(Pk.lenn(Lk.rev_onto(z, [])), K, lb.ro(z, K, hB))))

def DZ.e(+z: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(Pk.lenn(z), 20n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {Nat.is_lt(DZ(z), 32n) == True{} : Bool}:
  Z.IN.e(R.len(z), Pk.lenn(Lk.rev_onto(z, [])), len.v(z, K, hK, hB), K, hK, lb.ro(z, K, hB))

def DZ.e2(+z: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(Pk.lenn(z), 20n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {Nat.is_lt(2n+DZ(z), 32n) == True{} : Bool}:
  Z.IN.e2(R.len(z), Pk.lenn(Lk.rev_onto(z, [])), len.v(z, K, hK, hB), K, hK, lb.ro(z, K, hB))

# z and 16 bytes of zeros fit
def DZ.room(+z: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(Pk.lenn(z), 20n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), 16n), Lk.Bd(DZ(z))) == True{} : Bool}:
  Z.IN.room(R.len(z), Pk.lenn(Lk.rev_onto(z, [])), len.v(z, K, hK, hB), K, hK, lb.ro(z, K, hB))

def PS.z(+z: List<&2, U32>) -> {R.pack_sized(z) == R.pack_go(z, Words.Sink{Arr.AR.toArr(Pk.Zt(DZ(z))), U32.shln(1, DZ(z)), 0}) : Words.Sink}:
  Equal.cong(Array<U32>, Words.Sink, a => R.pack_go(z, Words.Sink{a, U32.shln(1, DZ(z)), 0}), Array.new(U32, DZ(z), 0), Arr.AR.toArr(Pk.Zt(DZ(z))), Pk.Zt.new(DZ(z)))

# pack_sized(z) is the packed model at depth DZ(z)
def PS.eq(+z: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(Pk.lenn(z), 20n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {R.pack_sized(z) == Words.Sink{Arr.AR.toArr(Pk.packr(DZ(z), Lk.rev_onto(z, []))), U32.shln(1, DZ(z)), Lk.posn(z, 0)} : Words.Sink}:
  Equal.trans(Words.Sink, R.pack_sized(z), R.pack_go(z, Words.Sink{Arr.AR.toArr(Pk.Zt(DZ(z))), U32.shln(1, DZ(z)), 0}), Words.Sink{Arr.AR.toArr(Pk.packr(DZ(z), Lk.rev_onto(z, []))), U32.shln(1, DZ(z)), Lk.posn(z, 0)}, PS.z(z),
    Lk.PG(DZ(z), DZ.e(z, K, hK, hB), DZ.e2(z, K, hK, hB), U32.shln(1, DZ(z)), z, [], 0, {==}, Arr.V.Lt.mono(Pk.lenn(Lk.rev_onto(z, [])), 16n, Lk.Bd(DZ(z)), DZ.room(z, K, hK, hB))))

def isk(+t: Arr.D.BT, +c: U32, +p: U32, +n: U32) -> {R.inflate_sink(Words.Sink{Arr.AR.toArr(t), c, p}, n) == R.inf_list(D.inflate(Arr.AR.toArr(t), 0, p, n)) : List<&2, U32>}:
  {==}

def ISd(+z: List<&2, U32>, +fs: List<&2, St.Fb>, +P: List<&2, Bool>, +hz: {S.bbits(z) == S.app(St.enc(fs, 0n), P) : List<&2, Bool>}, +hne: {Dc.isnilF(fs) == False{} : Bool}, +hw: {Dc.wfg(fs, [], S.p2(15n)) == True{} : Bool}, +Ki: Nat, +hKi: {Nat.is_lt(2n+Ki, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(Pk.lenn(z), 20n), 1n+Lk.Bd(Ki)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(St.sem(fs, [])) : Nat}, +Ko: Nat, +hKo: {Nat.is_lt(2n+Ko, 32n) == True{} : Bool}, +hN: {Nat.is_lt(Nat.add(Pk.lenn(St.sem(fs, [])), 1024n), 1n+Lk.Bd(Ko)) == True{} : Bool}) -> {R.inf_list(D.inflate(Arr.AR.toArr(Pk.packr(DZ(z), Lk.rev_onto(z, []))), 0, Lk.posn(z, 0), n)) == Lk.RM(St.sem(fs, []), []) : List<&2, U32>}:
  Ds.DTS(DZ(z), DZ.e(z, Ki, hKi, hB), DZ.e2(z, Ki, hKi, hB), z, 0, 0n, {==}, [], {==}, fs, P, hz, hne, hw, DZ.room(z, Ki, hKi, hB), n, hn, Ko, hKo, hN)

def ISc(+z: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(Pk.lenn(z), 20n), 1n+Lk.Bd(K)) == True{} : Bool}, +n: U32) -> {R.inflate_sink(R.pack_sized(z), n) == R.inflate_sink(Words.Sink{Arr.AR.toArr(Pk.packr(DZ(z), Lk.rev_onto(z, []))), U32.shln(1, DZ(z)), Lk.posn(z, 0)}, n) : List<&2, U32>}:
  Equal.cong(Words.Sink, List<&2, U32>, s => R.inflate_sink(s, n), R.pack_sized(z), Words.Sink{Arr.AR.toArr(Pk.packr(DZ(z), Lk.rev_onto(z, []))), U32.shln(1, DZ(z)), Lk.posn(z, 0)}, PS.eq(z, K, hK, hB))

def ISs(+z: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(Pk.lenn(z), 20n), 1n+Lk.Bd(K)) == True{} : Bool}, +n: U32) -> {R.inflate_stream(z, n) == R.inflate_sink(R.pack_sized(z), n) : List<&2, U32>}:
  {==}

# inflate_stream on bytes whose bits are a well-formed stream then anything:
# z + 20 <= Bd(Ki) bytes, its output n + 1024 <= Bd(Ko) bytes, 2 + K < 32
def IST(+z: List<&2, U32>, +fs: List<&2, St.Fb>, +P: List<&2, Bool>, +hz: {S.bbits(z) == S.app(St.enc(fs, 0n), P) : List<&2, Bool>}, +hne: {Dc.isnilF(fs) == False{} : Bool}, +hw: {Dc.wfg(fs, [], S.p2(15n)) == True{} : Bool}, +Ki: Nat, +hKi: {Nat.is_lt(2n+Ki, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(Pk.lenn(z), 20n), 1n+Lk.Bd(Ki)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(St.sem(fs, [])) : Nat}, +Ko: Nat, +hKo: {Nat.is_lt(2n+Ko, 32n) == True{} : Bool}, +hN: {Nat.is_lt(Nat.add(Pk.lenn(St.sem(fs, [])), 1024n), 1n+Lk.Bd(Ko)) == True{} : Bool}) -> {R.inflate_stream(z, n) == Lk.RM(St.sem(fs, []), []) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, R.inflate_stream(z, n), R.inflate_sink(R.pack_sized(z), n), Lk.RM(St.sem(fs, []), []), ISs(z, Ki, hKi, hB, n),
    Equal.trans(List<&2, U32>, R.inflate_sink(R.pack_sized(z), n), R.inflate_sink(Words.Sink{Arr.AR.toArr(Pk.packr(DZ(z), Lk.rev_onto(z, []))), U32.shln(1, DZ(z)), Lk.posn(z, 0)}, n), Lk.RM(St.sem(fs, []), []), ISc(z, Ki, hKi, hB, n),
      Equal.trans(List<&2, U32>, R.inflate_sink(Words.Sink{Arr.AR.toArr(Pk.packr(DZ(z), Lk.rev_onto(z, []))), U32.shln(1, DZ(z)), Lk.posn(z, 0)}, n), R.inf_list(D.inflate(Arr.AR.toArr(Pk.packr(DZ(z), Lk.rev_onto(z, []))), 0, Lk.posn(z, 0), n)), Lk.RM(St.sem(fs, []), []), isk(Pk.packr(DZ(z), Lk.rev_onto(z, [])), U32.shln(1, DZ(z)), Lk.posn(z, 0), n),
        ISd(z, fs, P, hz, hne, hw, Ki, hKi, hB, n, hn, Ko, hKo, hN))))
