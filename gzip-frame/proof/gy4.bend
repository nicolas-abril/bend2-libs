# decode_verified's start (gzip.bend's dv_start, dv_begin) against
# drive.bend's run of the same file with no drop requests, its input in
# windows of 2^20 bytes (cin = 2^20, d = din = 18): the first input window
# is filled with the file's first k0 bytes as run fills it (gy1 CPY, gy2
# FILLZ), the run's fuel is 4 |z| + 2^20 (source_complete and
# source_rejected's), the output array is Array.new's tree.
import Base
import ../gzip.bend as Gz
import ../reader.bend as Rr
import ../drive.bend as Dr
import ../../u64/u64.bend as U64
import ../../u64/PROOF.bend as UP
import ../../deflate/proof/wu64.bend as Wu
import ../../deflate/proof/wfill.bend as Wf
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL
import ./gy0.bend as Y0
import ./gy3.bend as Y3
import ./gy2.bend as Y2
import ../../proof-kit/gget.bend as Gg
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt

def l32v(r: Array<U32> & U32) -> U32:
  (a, v) = r
  v

# le32_at hands its array back
def L32K(+t: Arr.D.BT, +j: U32) -> {Words.le32_at(Arr.AR.toArr(t), j) == (Arr.AR.toArr(t), l32v(Words.le32_at(Arr.AR.toArr(t), j))) : Array<U32> & U32}:
  -A = Arr.AR.toArr(t)
  +q = (j >> 2n : U32)
  +sh = ((j .&. 3) << 3n : U32)
  -W = Words.w4_hi((A, Arr.D.bt.get(t, (q + 1 : U32))), U32.shrn(Arr.D.bt.get(t, q), U32.to_nat(sh)), sh)
  +E = Equal.trans(Array<U32> & U32, Words.le32_at(A, j), Words.w4_lo((A, Arr.D.bt.get(t, q)), q, sh), W,
    Equal.cong(Array<U32> & U32, Array<U32> & U32, r => Words.w4_lo(r, q, sh), Array.get(U32, A, q), (A, Arr.D.bt.get(t, q)), Gg.gget(t, q)),
    Equal.cong(Array<U32> & U32, Array<U32> & U32, r => Words.w4_hi(r, U32.shrn(Arr.D.bt.get(t, q), U32.to_nat(sh)), sh), Array.get(U32, A, (q + 1 : U32)), (A, Arr.D.bt.get(t, (q + 1 : U32))), Gg.gget(t, (q + 1 : U32))))
  Equal.trans(Array<U32> & U32, Words.le32_at(A, j), W, (A, l32v(Words.le32_at(A, j))), E,
    Equal.cong(Array<U32> & U32, Array<U32> & U32, r => (A, l32v(r)), W, Words.le32_at(A, j), Equal.sym(Array<U32> & U32, Words.le32_at(A, j), W, E)))

def DROP0(+z: List<&2, U32>) -> {List.drop(&2, U32, z, 0n) == z : List<&2, U32>}:
  match z:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      {==}

def P2E(+k: Nat) -> {Arr.AR.P2(k) == Gz.p2(k) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, x => Nat.double(x), Arr.C4.Nat.up(p, 1n), Gz.p2(p), P2E(p))

def LER(+x: Nat) -> {Nat.is_le(x, x) == True{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+(+p):
      LER(p)

def ORT(b: Bool) -> {Bool.or(b, True{}) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# the file's size as run takes it
def NZ(+z: List<&2, U32>, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat}) -> {U64.from_nat(List.length(&2, U32, z)) == U64.from_u32(n) : U64.U64}:
  +L = List.length(&2, U32, z)
  +h32 = Equal.trans(Nat, U64.to_nat(U64.from_u32(n)), U32.to_nat(n), L, Wu.FROM32(n), Equal.trans(Nat, U32.to_nat(n), Pk.lenn(z), L, hn, Equal.sym(Nat, L, Pk.lenn(z), Wu.LENL(z))))
  +hz = Equal.trans(Bool, Nat.is_lt(L, U64.up(64n, 1n)), Nat.is_lt(U64.to_nat(U64.from_u32(n)), U64.up(64n, 1n)), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, U64.up(64n, 1n)), L, U64.to_nat(U64.from_u32(n)), Equal.sym(Nat, U64.to_nat(U64.from_u32(n)), L, h32)), UP.VAL(U64.from_u32(n)))
  UP.INJ(U64.from_nat(L), U64.from_u32(n), Equal.trans(Nat, U64.to_nat(U64.from_nat(L)), L, U64.to_nat(U64.from_u32(n)), UP.FROMNAT(L, hz), Equal.sym(Nat, U64.to_nat(U64.from_u32(n)), L, h32)))

# |z| < 2^64
def HZ(+z: List<&2, U32>, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat}) -> {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}:
  +e = Equal.trans(Nat, Pk.lenn(z), U32.to_nat(n), U64.to_nat(U64.from_u32(n)), Equal.sym(Nat, U32.to_nat(n), Pk.lenn(z), hn), Equal.sym(Nat, U64.to_nat(U64.from_u32(n)), U32.to_nat(n), Wu.FROM32(n)))
  Equal.trans(Bool, Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)), Nat.is_lt(U64.to_nat(U64.from_u32(n)), U64.up(64n, 1n)), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, U64.up(64n, 1n)), Pk.lenn(z), U64.to_nat(U64.from_u32(n)), e), UP.VAL(U64.from_u32(n)))

# 4x + 2^k bounds the run's fuel
def HG(+x: Nat, +k: Nat) -> {Nat.is_le(Nat.add(Nat.mul(4n, x), Gz.p2(k)), Gz.dv_fuel_at(x, k)) == True{} : Bool}:
  match x:
    case 0n:
      LER(Gz.p2(k))
    case 1n+(+p):
      LER(Nat.add(Nat.mul(4n, 1n+p), Gz.p2(k)))

# the run's fuel is decode_verified's
def HF(+z: List<&2, U32>, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat}) -> {Nat.is_le(Nat.add(Nat.mul(4n, Pk.lenn(z)), Gz.p2(20n)), Gz.dv_fuel(n)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_le(Nat.add(Nat.mul(4n, Pk.lenn(z)), Gz.p2(20n)), Gz.dv_fuel(n)), Nat.is_le(Nat.add(Nat.mul(4n, Pk.lenn(z)), Gz.p2(20n)), Gz.dv_fuel_at(U32.to_nat(n), 20n)), True{},
    Equal.cong(Nat, Bool, f => Nat.is_le(Nat.add(Nat.mul(4n, Pk.lenn(z)), Gz.p2(20n)), f), Gz.dv_fuel(n), Gz.dv_fuel_at(U32.to_nat(n), 20n), {==}),
    Equal.trans(Bool, Nat.is_le(Nat.add(Nat.mul(4n, Pk.lenn(z)), Gz.p2(20n)), Gz.dv_fuel_at(U32.to_nat(n), 20n)), Nat.is_le(Nat.add(Nat.mul(4n, U32.to_nat(n)), Gz.p2(20n)), Gz.dv_fuel_at(U32.to_nat(n), 20n)), True{},
      Equal.cong(Nat, Bool, x => Nat.is_le(Nat.add(Nat.mul(4n, x), Gz.p2(20n)), Gz.dv_fuel_at(U32.to_nat(n), 20n)), Pk.lenn(z), U32.to_nat(n), Equal.sym(Nat, U32.to_nat(n), Pk.lenn(z), hn)),
      HG(U32.to_nat(n), 20n)))

def INP(+z: List<&2, U32>) -> {Dr.inputs_ok(z, 18n, 1048576, 18n) == True{} : Bool}:
  ORT(Bool.and(U64.lt(U64.from_nat(List.length(&2, U32, z)), U64.from_u32((1048576 - 16 : U32))), Bool.and(Nat.is_lt(18n, 29n), U64.le(U64.add_u32(U64.from_nat(List.length(&2, U32, z)), 16), U64.from_u32(U32.shln(4, 18n))))))

# k <= |z| (gdt's KZ)
def KZ(+z: List<&2, U32>, +zn: U64.U64, +cin: U32, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}) -> {Nat.is_lt(Pk.lenn(z), U32.to_nat(U64.clamp(zn, (cin - 16 : U32)))) == False{} : Bool}:
  +L = Pk.lenn(z)
  +Rn = U32.to_nat((cin - 16 : U32))
  Wf.RWR(L, U32.to_nat(U64.clamp(zn, (cin - 16 : U32))), Nat.min(L, Rn), False{}, Wu.CLAMP(zn, (cin - 16 : U32), L, hzn), Nt.le.nlt(Nat.min(L, Rn), L, Wu.MINA(L, Rn)))

# the first input window's byte count, request and output depth
def k0(+n: U32) -> U32:
  U64.clamp(U64.from_u32(n), (1048576 - 16 : U32))

def w0(+z: List<&2, U32>, +n: U32) -> Array<U32>:
  Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(k0(n))), Array.new(U32, 18n, 0), 0)

def q0(+z: List<&2, U32>, +n: U32) -> Rr.Gq:
  Rr.gs_start(w0(z, n), k0(n), U64.from_u32(n), 1048576)

def d0(+s: U32, +n: U32) -> Nat:
  +cap = Gz.pick(U32.is_lt(n, 1040000), ((n * 1032) + 258 : U32), 1073741824)
  Words.depth_for(((Gz.pick(U32.is_le(s, 1073741824) && U32.is_le(s, cap), s, 0) >> 2n) + 3 : U32))

# Exported: decode_verified is its run from the first request, with the
# last ISIZE s
def ST(+Din: Nat, +hd: {Nat.is_lt(Din, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+Din, 32n) == True{} : Bool}, +z: List<&2, U32>, +room: {Nat.is_lt(Pk.lenn(z), Lk.Bd(Din)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat}, +s: U32, +he: {Words.le32_at(Y2.AZ(Din, z), (n - 4 : U32)) == (Y2.AZ(Din, z), s) : Array<U32> & U32}) -> {Gz.decode_verified(Y2.AZ(Din, z), n) == Gz.dv_go(Gz.dv_fuel(n), Gz.DvQ{q0(z, n), Y2.AZ(Din, z), Arr.AR.toArr(Pk.Zt(d0(s, n))), d0(s, n), U64.zero(), 0}, n) : Gz.Gv}:
  -A = Y2.AZ(Din, z)
  +K = k0(n)
  +D = d0(s, n)
  -N18 = Array.new(U32, 18n, 0)
  -PG = Dr.put_bytes(Y0.gbl(Dr.get_bytes(U32.to_nat(K), Dr.Gb{A, []}, 0)), N18, 0)
  +hzn = Equal.trans(Nat, U64.to_nat(U64.from_u32(n)), U32.to_nat(n), Pk.lenn(z), Wu.FROM32(n), hn)
  +hk = KZ(z, U64.from_u32(n), 1048576, hzn)
  +e2 = Equal.trans(Array<U32>, PG, Dr.put_bytes(List.take(&2, U32, List.drop(&2, U32, z, 0n), U32.to_nat(K)), N18, 0), w0(z, n),
    Y2.FILLZ(Din, hd, h2, z, room, 0, U32.to_nat(K), hk, Array.new(U32, 18n, 0), 0),
    Equal.cong(List<&2, U32>, Array<U32>, l => Dr.put_bytes(List.take(&2, U32, l, U32.to_nat(K)), N18, 0), List.drop(&2, U32, z, 0n), z, DROP0(z)))
  Equal.trans(Gz.Gv, Gz.dv_start(Words.le32_at(A, (n - 4 : U32)), n), Gz.dv_start((A, s), n), Gz.dv_go(Gz.dv_fuel(n), Gz.DvQ{q0(z, n), A, Arr.AR.toArr(Pk.Zt(D)), D, U64.zero(), 0}, n),
    Equal.cong(Array<U32> & U32, Gz.Gv, r => Gz.dv_start(r, n), Words.le32_at(A, (n - 4 : U32)), (A, s), he),
    Equal.trans(Gz.Gv, Gz.dv_begin(Gz.copy(Gz.Cp{A, N18}, 0, 0, K), n, K, D), Gz.dv_begin(Gz.Cp{A, w0(z, n)}, n, K, D), Gz.dv_go(Gz.dv_fuel(n), Gz.DvQ{q0(z, n), A, Arr.AR.toArr(Pk.Zt(D)), D, U64.zero(), 0}, n),
      Equal.trans(Gz.Gv, Gz.dv_begin(Gz.copy(Gz.Cp{A, N18}, 0, 0, K), n, K, D), Gz.dv_begin(Gz.Cp{A, PG}, n, K, D), Gz.dv_begin(Gz.Cp{A, w0(z, n)}, n, K, D),
        Equal.cong(Gz.Cp, Gz.Gv, c => Gz.dv_begin(c, n, K, D), Gz.copy(Gz.Cp{A, N18}, 0, 0, K), Gz.Cp{A, PG}, Y3.CPA(Y2.AZ(Din, z), Array.new(U32, 18n, 0), 0, 0, K)),
        Equal.cong(Array<U32>, Gz.Gv, a => Gz.dv_begin(Gz.Cp{A, a}, n, K, D), PG, w0(z, n), e2)),
      Equal.cong(Array<U32>, Gz.Gv, a => Gz.dv_go(Gz.dv_fuel(n), Gz.DvQ{q0(z, n), A, a, D, U64.zero(), 0}, n), Array.new(U32, D, 0), Arr.AR.toArr(Pk.Zt(D)), Pk.Zt.new(D))))

# decode_verified's first request is run's
def RQ(+fuel: Nat, +z: List<&2, U32>, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat}) -> {Dr.run(fuel, z, [], 18n, 1048576, 18n) == Dr.drive(fuel, Dr.DQ{q0(z, n), [], U64.zero(), []}, z, Rr.out_lim()) : Dr.Dv}:
  Equal.cong(U64.U64, Dr.Dv, N => Dr.drive(fuel, Dr.DQ{Rr.gs_start_l(Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(U64.clamp(N, (1048576 - 16 : U32)))), Array.new(U32, 18n, 0), 0), U64.clamp(N, (1048576 - 16 : U32)), N, 1048576, Rr.out_lim()), [], U64.zero(), []}, z, Rr.out_lim()), U64.from_nat(List.length(&2, U32, z)), U64.from_u32(n), NZ(z, n, hn))
