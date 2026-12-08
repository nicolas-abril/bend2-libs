# pack_sized as the packed model and the decoder on it (PROOF-PLAN.md,
# "Decoder at size"): IST is inflate_stream on a well-formed stream.
import Base
import ./spec.bend as S
import ./stream.bend as St
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ./reader.bend as Rd
import ./decoder.bend as Dc
import ./topa.bend as Ta
import ./dsz.bend as Z
import ./dts.bend as Ds
import ../roundtrip.bend as R
import ../deflate.bend as D
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL

def isk(+t: Arr.D.BT, +c: U32, +p: U32, +n: U32) -> {R.inflate_sink(Words.Sink{Arr.AR.toArr(t), c, p}, n) == R.inf_list(D.inflate(Arr.AR.toArr(t), 0, p, n)) : List<&2, U32>}:
  {==}

def ISd(+z: List<&2, U32>, +fs: List<&2, St.Fb>, +P: List<&2, Bool>, +hz: {S.bbits(z) == S.app(St.enc(fs, 0n), P) : List<&2, Bool>}, +hne: {Dc.isnilF(fs) == False{} : Bool}, +hw: {Dc.wfg(fs, [], S.p2(15n)) == True{} : Bool}, +Ki: Nat, +hKi: {Nat.is_lt(2n+Ki, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(Pk.lenn(z), 20n), 1n+Lk.Bd(Ki)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(St.sem(fs, [])) : Nat}, +Ko: Nat, +hKo: {Nat.is_lt(2n+Ko, 32n) == True{} : Bool}, +hN: {Nat.is_lt(Nat.add(Pk.lenn(St.sem(fs, [])), 1024n), 1n+Lk.Bd(Ko)) == True{} : Bool}) -> {R.inf_list(D.inflate(Arr.AR.toArr(Pk.packr(Lk.DZ(z), Lk.rev_onto(z, []))), 0, Lk.posn(z, 0), n)) == Lk.RM(St.sem(fs, []), []) : List<&2, U32>}:
  Ds.DTS(Lk.DZ(z), Lk.DZ.e(z, Ki, hKi, hB), Lk.DZ.e2(z, Ki, hKi, hB), z, 0, 0n, {==}, [], {==}, fs, P, hz, hne, hw, Lk.DZ.room(z, Ki, hKi, hB), n, hn, Ko, hKo, hN)

def ISc(+z: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(Pk.lenn(z), 20n), 1n+Lk.Bd(K)) == True{} : Bool}, +n: U32) -> {R.inflate_sink(BL.pack_sized(z), n) == R.inflate_sink(Words.Sink{Arr.AR.toArr(Pk.packr(Lk.DZ(z), Lk.rev_onto(z, []))), U32.shln(1, Lk.DZ(z)), Lk.posn(z, 0)}, n) : List<&2, U32>}:
  Equal.cong(Words.Sink, List<&2, U32>, s => R.inflate_sink(s, n), BL.pack_sized(z), Words.Sink{Arr.AR.toArr(Pk.packr(Lk.DZ(z), Lk.rev_onto(z, []))), U32.shln(1, Lk.DZ(z)), Lk.posn(z, 0)}, Lk.PS.eq(z, K, hK, hB))

def ISs(+z: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(Pk.lenn(z), 20n), 1n+Lk.Bd(K)) == True{} : Bool}, +n: U32) -> {R.inflate_stream(z, n) == R.inflate_sink(BL.pack_sized(z), n) : List<&2, U32>}:
  {==}

# inflate_stream on bytes whose bits are a well-formed stream then anything:
# z + 20 <= Bd(Ki) bytes, its output n + 1024 <= Bd(Ko) bytes, 2 + K < 32
def IST(+z: List<&2, U32>, +fs: List<&2, St.Fb>, +P: List<&2, Bool>, +hz: {S.bbits(z) == S.app(St.enc(fs, 0n), P) : List<&2, Bool>}, +hne: {Dc.isnilF(fs) == False{} : Bool}, +hw: {Dc.wfg(fs, [], S.p2(15n)) == True{} : Bool}, +Ki: Nat, +hKi: {Nat.is_lt(2n+Ki, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(Pk.lenn(z), 20n), 1n+Lk.Bd(Ki)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(St.sem(fs, [])) : Nat}, +Ko: Nat, +hKo: {Nat.is_lt(2n+Ko, 32n) == True{} : Bool}, +hN: {Nat.is_lt(Nat.add(Pk.lenn(St.sem(fs, [])), 1024n), 1n+Lk.Bd(Ko)) == True{} : Bool}) -> {R.inflate_stream(z, n) == Lk.RM(St.sem(fs, []), []) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, R.inflate_stream(z, n), R.inflate_sink(BL.pack_sized(z), n), Lk.RM(St.sem(fs, []), []), ISs(z, Ki, hKi, hB, n),
    Equal.trans(List<&2, U32>, R.inflate_sink(BL.pack_sized(z), n), R.inflate_sink(Words.Sink{Arr.AR.toArr(Pk.packr(Lk.DZ(z), Lk.rev_onto(z, []))), U32.shln(1, Lk.DZ(z)), Lk.posn(z, 0)}, n), Lk.RM(St.sem(fs, []), []), ISc(z, Ki, hKi, hB, n),
      Equal.trans(List<&2, U32>, R.inflate_sink(Words.Sink{Arr.AR.toArr(Pk.packr(Lk.DZ(z), Lk.rev_onto(z, []))), U32.shln(1, Lk.DZ(z)), Lk.posn(z, 0)}, n), R.inf_list(D.inflate(Arr.AR.toArr(Pk.packr(Lk.DZ(z), Lk.rev_onto(z, []))), 0, Lk.posn(z, 0), n)), Lk.RM(St.sem(fs, []), []), isk(Pk.packr(Lk.DZ(z), Lk.rev_onto(z, [])), U32.shln(1, Lk.DZ(z)), Lk.posn(z, 0), n),
        ISd(z, fs, P, hz, hne, hw, Ki, hKi, hB, n, hn, Ko, hKo, hN))))
