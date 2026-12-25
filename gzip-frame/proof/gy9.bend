# Number facts for decode_verified's run on a file that decodes to out
# (out large: at most 2^30 bytes): a window ending at e <= |out| passes the
# 2^30 check, its end and base fit a U32, its depth depth_for(e / 4 + 3)
# is at most out's (TT) and holds e bytes; drop_for drops at most the
# window; pe + k as Nats.
import Base
import ../gzip.bend as Gz
import ../reader.bend as Rr
import ../../u64/u64.bend as U64
import ../../u64/PROOF.bend as UP
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL
import ./gy2.bend as Y2
import ./gsg.bend as Gsg
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt
import ../../deflate/proof/wu64.bend as Wu

# Nats
# ----

def LEF(+a: Nat, +b: Nat, +h: {Nat.is_lt(b, a) == False{} : Bool}) -> {Nat.is_le(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+(+q):
      {==}
    case 1n+(+p) 0n:
      Arr.C1.Bool.clash.tf({Nat.is_le(1n+p, 0n) == True{} : Bool}, h)
    case 1n+(+p) 1n+(+q):
      LEF(p, q, h)

def NOTT(+b: Bool, +h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Equal.sym(Bool, False{}, True{}, h)
    case False{}:
      {==}

def SUB0(+b: Nat) -> {Nat.sub(b, 0n) == b : Nat}:
  match b:
    case 0n:
      {==}
    case 1n+(+q):
      {==}

# a + (b - a) = b for a <= b
def ADS(+a: Nat, +b: Nat, +h: {Nat.is_lt(b, a) == False{} : Bool}) -> {Nat.add(a, Nat.sub(b, a)) == b : Nat}:
  match a b:
    case 0n b:
      SUB0(b)
    case 1n+(+p) 0n:
      Arr.C1.Bool.clash.tf({Nat.add(1n+p, Nat.sub(0n, 1n+p)) == 0n : Nat}, h)
    case 1n+(+p) 1n+(+q):
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, Nat.sub(q, p)), q, ADS(p, q, h))

def UPE(+k: Nat, +v: Nat) -> {U64.up(k, v) == Arr.C4.Nat.up(k, v) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, x => Nat.double(x), U64.up(p, v), Arr.C4.Nat.up(p, v), UPE(p, v))

# q4 is monotone
def Q4M(+E: Nat, +L: Nat, +h: {Nat.is_lt(L, E) == False{} : Bool}) -> {Nat.is_lt(Pk.q4(L), Pk.q4(E)) == False{} : Bool}:
  match E L:
    case 0n L:
      Pk.lt0(Pk.q4(L))
    case 1n L:
      Pk.lt0(Pk.q4(L))
    case 2n L:
      Pk.lt0(Pk.q4(L))
    case 3n L:
      Pk.lt0(Pk.q4(L))
    case 4n+(+e) 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(Pk.q4(0n), Pk.q4(4n+e)) == False{} : Bool}, h)
    case 4n+(+e) 1n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(Pk.q4(1n), Pk.q4(4n+e)) == False{} : Bool}, h)
    case 4n+(+e) 2n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(Pk.q4(2n), Pk.q4(4n+e)) == False{} : Bool}, h)
    case 4n+(+e) 3n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(Pk.q4(3n), Pk.q4(4n+e)) == False{} : Bool}, h)
    case 4n+(+e) 4n+(+l):
      Q4M(e, l, h)

# 2^a >= 2^b for a >= b
def P2M(+a: Nat, +b: Nat, +h: {Nat.is_lt(a, b) == False{} : Bool}) -> {Nat.is_lt(Arr.AR.P2(a), Arr.AR.P2(b)) == False{} : Bool}:
  match a b:
    case a 0n:
      Equal.trans(Bool, Nat.is_lt(Arr.AR.P2(a), 1n), Nat.is_lt(1n+Arr.AR.M(a), 1n), False{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, 1n), Arr.AR.P2(a), 1n+Arr.AR.M(a), Arr.AR.p2m(a)), Pk.lt0(Arr.AR.M(a)))
    case 0n 1n+(+q):
      Arr.C1.Bool.clash.tf({Nat.is_lt(Arr.AR.P2(0n), Arr.AR.P2(1n+q)) == False{} : Bool}, h)
    case 1n+(+p) 1n+(+q):
      Equal.trans(Bool, Nat.is_lt(Nat.double(Arr.AR.P2(p)), Nat.double(Arr.AR.P2(q))), Nat.is_lt(Arr.AR.P2(p), Arr.AR.P2(q)), False{}, Arr.BP.dbl.lt(Arr.AR.P2(p), Arr.AR.P2(q)), P2M(p, q, h))

# Bd(a) >= Bd(b) for a >= b
def BDM(+a: Nat, +b: Nat, +h: {Nat.is_lt(a, b) == False{} : Bool}) -> {Nat.is_lt(Lk.Bd(a), Lk.Bd(b)) == False{} : Bool}:
  Lk.dd.le(Arr.AR.P2(a), Arr.AR.P2(b), P2M(a, b, h))

# U32s
# ----

def PW(k: Nat) -> {BL.pow2(k) == U32.shln(1, k) : U32}:
  match k:
    case 0n:
      {==}
    case 1n+(+i):
      Equal.cong(U32, U32, w => U32.shl(w), BL.pow2(i), U32.shln(1, i), PW(i))

def PWV(+k: Nat, +hk: {Nat.is_lt(k, 32n) == True{} : Bool}) -> {U32.to_nat(BL.pow2(k)) == Arr.AR.P2(k) : Nat}:
  Equal.trans(Nat, U32.to_nat(BL.pow2(k)), U32.to_nat(Arr.AR.A.pow(k)), Arr.AR.P2(k),
    Equal.cong(U32, Nat, u => U32.to_nat(u), BL.pow2(k), Arr.AR.A.pow(k), Equal.trans(U32, BL.pow2(k), U32.shln(1, k), Arr.AR.A.pow(k), PW(k), Nt.shln1(k))),
    Arr.AR.pow.val(k, hk))

def KV(+pe: U32, +e: U32, +h: {U32.is_le(pe, e) == True{} : Bool}) -> {U32.to_nat((e - pe : U32)) == Nat.sub(U32.to_nat(e), U32.to_nat(pe)) : Nat}:
  Arr.BP.U.sub(e, pe, NOTT(Nat.is_lt(U32.to_nat(e), U32.to_nat(pe)), Equal.trans(Bool, Bool.not(Nat.is_lt(U32.to_nat(e), U32.to_nat(pe))), U32.is_le(pe, e), True{}, Equal.sym(Bool, U32.is_le(pe, e), Bool.not(Nat.is_lt(U32.to_nat(e), U32.to_nat(pe))), Arr.BP.U.le(pe, e)), h)))

def DRLE(+m: U32, +s: U32) -> {Nat.is_lt(U32.to_nat(m), U32.to_nat(Rr.drop_for(m, s))) == False{} : Bool}:
  Arr.BP.lt.succ.flip(U32.to_nat(Rr.drop_for(m, s)), U32.to_nat(m), Gsg.DLE(m, s))

# out's bounds
# ------------

def LN(+out: List<&2, U32>, +ok: {BL.large(out) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(out), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Pk.lenn(out), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(U32.to_nat(BL.len(out)), Arr.C4.Nat.up(32n, 1n)), True{},
    Equal.cong(Nat, Bool, x => Nat.is_lt(x, Arr.C4.Nat.up(32n, 1n)), Pk.lenn(out), U32.to_nat(BL.len(out)), Equal.sym(Nat, U32.to_nat(BL.len(out)), Pk.lenn(out), Lk.OUT.n(out, ok))),
    Nt.u.val(BL.len(out)))

def LN64(+out: List<&2, U32>, +ok: {BL.large(out) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(out), U64.up(64n, 1n)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Pk.lenn(out), U64.up(64n, 1n)), Nat.is_lt(U64.to_nat(U64.from_u32(BL.len(out))), U64.up(64n, 1n)), True{},
    Equal.cong(Nat, Bool, x => Nat.is_lt(x, U64.up(64n, 1n)), Pk.lenn(out), U64.to_nat(U64.from_u32(BL.len(out))), Equal.trans(Nat, Pk.lenn(out), U32.to_nat(BL.len(out)), U64.to_nat(U64.from_u32(BL.len(out))), Equal.sym(Nat, U32.to_nat(BL.len(out)), Pk.lenn(out), Lk.OUT.n(out, ok)), {==})),
    UP.VAL(U64.from_u32(BL.len(out))))

# x <= |out|, so x < 2^32
def LX(+out: List<&2, U32>, +ok: {BL.large(out) == True{} : Bool}, +x: Nat, +h: {Nat.is_lt(Pk.lenn(out), x) == False{} : Bool}) -> {Nat.is_lt(x, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  Arr.BP.le.lt.trans(x, Pk.lenn(out), Arr.C4.Nat.up(32n, 1n), h, LN(out, ok))

# B <= B + M
def BLE(+B: Nat, +M: Nat) -> {Nat.is_lt(Nat.add(B, M), B) == False{} : Bool}:
  Nt.le.nlt(B, Nat.add(B, M), Nt.le.addr(B, M))

# E + 1024 < 1 + Bd(29) for E <= |out|
def HN(+out: List<&2, U32>, +ok: {BL.large(out) == True{} : Bool}, +E: Nat, +h: {Nat.is_lt(Pk.lenn(out), E) == False{} : Bool}) -> {Nat.is_lt(Nat.add(E, 1024n), 1n+Lk.Bd(29n)) == True{} : Bool}:
  Arr.BP.le.lt.trans(Nat.add(E, 1024n), Nat.add(Pk.lenn(out), 1024n), 1n+Lk.Bd(29n), Lk.ge.add2(Pk.lenn(out), 1024n, E, 1024n, h, Pk.lt.irrefl(1024n)), Lk.OX.M(29n, {==}, {==}, {==}, Nt.H1023(13n, 29n, 10n, {==}, {==}), out, ok))

# |out| <= 2^30
def L30(+out: List<&2, U32>, +ok: {BL.large(out) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(BL.pow2(1n+29n)), Pk.lenn(out)) == False{} : Bool}:
  +P = Arr.AR.P2(1n+29n)
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(BL.pow2(1n+29n)), Pk.lenn(out)), Nat.is_lt(P, Pk.lenn(out)), False{},
    Equal.cong(Nat, Bool, x => Nat.is_lt(x, Pk.lenn(out)), U32.to_nat(BL.pow2(1n+29n)), P, PWV(1n+29n, {==})),
    Arr.BP.lt.succ.flip(Pk.lenn(out), P, Lk.large.bd(29n, {==}, {==}, {==}, out, ok)))

# Exported
# --------

def BASE2(+out: List<&2, U32>, +ok: {BL.large(out) == True{} : Bool}, +base: U64.U64, +x: U32, +hE: {Nat.is_lt(Pk.lenn(out), Nat.add(U64.to_nat(base), U32.to_nat(x))) == False{} : Bool}) -> {U64.to_nat(U64.add_u32(base, x)) == Nat.add(U64.to_nat(base), U32.to_nat(x)) : Nat}:
  UP.ADDU32FIT(base, x, Arr.BP.le.lt.trans(Nat.add(U64.to_nat(base), U32.to_nat(x)), Pk.lenn(out), U64.up(64n, 1n), hE, LN64(out, ok)))

def CK30(+out: List<&2, U32>, +ok: {BL.large(out) == True{} : Bool}, +base: U64.U64, +m: U32, +hE: {Nat.is_lt(Pk.lenn(out), Nat.add(U64.to_nat(base), U32.to_nat(m))) == False{} : Bool}) -> {U64.le(U64.add_u32(base, m), U64.from_u32(1073741824)) == True{} : Bool}:
  +S = Nat.add(U64.to_nat(base), U32.to_nat(m))
  +W = BL.pow2(1n+29n)
  +T = U32.to_nat(W)
  +A = U64.add_u32(base, m)
  +e0 = Equal.cong(U32, Bool, u => U64.le(A, U64.from_u32(u)), 1073741824, W, {==})
  Equal.trans(Bool, U64.le(A, U64.from_u32(1073741824)), U64.le(A, U64.from_u32(W)), True{}, e0,
    Equal.trans(Bool, U64.le(A, U64.from_u32(W)), Nat.is_le(U64.to_nat(A), U64.to_nat(U64.from_u32(W))), True{},
      UP.LE(A, U64.from_u32(W)),
      Equal.trans(Bool, Nat.is_le(U64.to_nat(A), U64.to_nat(U64.from_u32(W))), Nat.is_le(S, T), True{},
        Equal.trans(Bool, Nat.is_le(U64.to_nat(A), U64.to_nat(U64.from_u32(W))), Nat.is_le(S, U64.to_nat(U64.from_u32(W))), Nat.is_le(S, T),
          Equal.cong(Nat, Bool, x => Nat.is_le(x, U64.to_nat(U64.from_u32(W))), U64.to_nat(A), S, BASE2(out, ok, base, m, hE)),
          Equal.cong(Nat, Bool, x => Nat.is_le(S, x), U64.to_nat(U64.from_u32(W)), T, Wu.FROM32(W))),
        LEF(S, T, Lk.ge.trans(T, Pk.lenn(out), S, L30(out, ok), hE)))))

def BV(+out: List<&2, U32>, +ok: {BL.large(out) == True{} : Bool}, +base: U64.U64, +m: U32, +hE: {Nat.is_lt(Pk.lenn(out), Nat.add(U64.to_nat(base), U32.to_nat(m))) == False{} : Bool}) -> {U32.to_nat(U64.low(base)) == U64.to_nat(base) : Nat}:
  +B = U64.to_nat(base)
  +hB = LX(out, ok, B, Lk.ge.trans(Pk.lenn(out), Nat.add(B, U32.to_nat(m)), B, hE, BLE(B, U32.to_nat(m))))
  Y2.LOW(base, Equal.trans(Bool, Nat.is_lt(B, U64.up(32n, 1n)), Nat.is_lt(B, Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(B, x), U64.up(32n, 1n), Arr.C4.Nat.up(32n, 1n), UPE(32n, 1n)), hB))

def EV(+out: List<&2, U32>, +ok: {BL.large(out) == True{} : Bool}, +base: U64.U64, +m: U32, +hE: {Nat.is_lt(Pk.lenn(out), Nat.add(U64.to_nat(base), U32.to_nat(m))) == False{} : Bool}) -> {U32.to_nat((U64.low(base) + m : U32)) == Nat.add(U64.to_nat(base), U32.to_nat(m)) : Nat}:
  +B = U64.to_nat(base)
  +M = U32.to_nat(m)
  +eb = BV(out, ok, base, m, hE)
  +h = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(U64.low(base)), M), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(Nat.add(B, M), Arr.C4.Nat.up(32n, 1n)), True{},
    Equal.cong(Nat, Bool, x => Nat.is_lt(Nat.add(x, M), Arr.C4.Nat.up(32n, 1n)), U32.to_nat(U64.low(base)), B, eb), LX(out, ok, Nat.add(B, M), hE))
  Equal.trans(Nat, U32.to_nat((U64.low(base) + m : U32)), Nat.add(U32.to_nat(U64.low(base)), M), Nat.add(B, M), Arr.BP.U.add(U64.low(base), m, h),
    Equal.cong(Nat, Nat, x => Nat.add(x, M), U32.to_nat(U64.low(base)), B, eb))

def DTT(+out: List<&2, U32>, +ok: {BL.large(out) == True{} : Bool}, +e: U32, +hE: {Nat.is_lt(Pk.lenn(out), U32.to_nat(e)) == False{} : Bool}) -> {Nat.is_lt(Words.depth_for(((BL.len(out) >> 2n) + 3 : U32)), Words.depth_for(((e >> 2n) + 3 : U32))) == False{} : Bool}:
  +L = Pk.lenn(out)
  +E = U32.to_nat(e)
  +TT = Words.depth_for(((BL.len(out) >> 2n) + 3 : U32))
  +GL = Nat.add(Pk.q4(L), 3n)
  +GE = Nat.add(Pk.q4(E), 3n)
  +hNL = HN(out, ok, L, Pk.lt.irrefl(L))
  +hNE = HN(out, ok, E, hE)
  +gL = Lk.DFB.ge(((BL.len(out) >> 2n) + 3 : U32), GL, Lk.OB.v(BL.len(out), L, Lk.OUT.n(out, ok), 29n, {==}, hNL), 29n, {==}, Lk.OB.G(L, 29n, hNL))
  +gLE = Lk.ge.add2(Pk.q4(L), 3n, Pk.q4(E), 3n, Q4M(E, L, hE), Pk.lt.irrefl(3n))
  Lk.DFB.le(((e >> 2n) + 3 : U32), GE, Lk.OB.v(e, E, {==}, 29n, {==}, hNE), TT, Lk.OUT.e(out, ok), Lk.ge.trans(Arr.AR.P2(TT), GL, GE, gL, gLE))

def DBD(+out: List<&2, U32>, +ok: {BL.large(out) == True{} : Bool}, +e: U32, +hE: {Nat.is_lt(Pk.lenn(out), U32.to_nat(e)) == False{} : Bool}) -> {Nat.is_lt(U32.to_nat(e), Lk.Bd(Words.depth_for(((e >> 2n) + 3 : U32)))) == True{} : Bool}:
  Nt.lt.addr(1n, U32.to_nat(e), Lk.Bd(Words.depth_for(((e >> 2n) + 3 : U32))), Lk.OB.O1(e, U32.to_nat(e), {==}, 29n, {==}, HN(out, ok, U32.to_nat(e), hE)))

def D2B(+out: List<&2, U32>, +ok: {BL.large(out) == True{} : Bool}, +e: U32, +hE: {Nat.is_lt(Pk.lenn(out), U32.to_nat(e)) == False{} : Bool}) -> {Nat.is_lt(2n+Words.depth_for(((e >> 2n) + 3 : U32)), 32n) == True{} : Bool}:
  Lk.OB.e2(e, U32.to_nat(e), {==}, 29n, {==}, HN(out, ok, U32.to_nat(e), hE))

def TTE(+out: List<&2, U32>, +ok: {BL.large(out) == True{} : Bool}, +e: U32, +he: {U32.to_nat(e) == Pk.lenn(out) : Nat}) -> {e == BL.len(out) : U32}:
  Nt.uinj(e, BL.len(out), Equal.trans(Nat, U32.to_nat(e), Pk.lenn(out), U32.to_nat(BL.len(out)), he, Equal.sym(Nat, U32.to_nat(BL.len(out)), Pk.lenn(out), Lk.OUT.n(out, ok))))

def PEK(+out: List<&2, U32>, +ok: {BL.large(out) == True{} : Bool}, +pe: U32, +e: U32, +hp: {Nat.is_lt(Pk.lenn(out), U32.to_nat(pe)) == False{} : Bool}, +he: {Nat.is_lt(Pk.lenn(out), U32.to_nat(e)) == False{} : Bool}, c: Bool, +hc: {U32.is_le(pe, e) == c : Bool}) -> {U32.to_nat((pe + Gz.pick(c, (e - pe : U32), 0) : U32)) == Nat.add(U32.to_nat(pe), U32.to_nat(Gz.pick(c, (e - pe : U32), 0))) : Nat}:
  match c:
    case True{}:
      +P = U32.to_nat(pe)
      +E = U32.to_nat(e)
      +kv = KV(pe, e, hc)
      +hle = NOTT(Nat.is_lt(E, P), Equal.trans(Bool, Bool.not(Nat.is_lt(E, P)), U32.is_le(pe, e), True{}, Equal.sym(Bool, U32.is_le(pe, e), Bool.not(Nat.is_lt(E, P)), Arr.BP.U.le(pe, e)), hc))
      +s = Equal.trans(Nat, Nat.add(P, U32.to_nat((e - pe : U32))), Nat.add(P, Nat.sub(E, P)), E, Equal.cong(Nat, Nat, x => Nat.add(P, x), U32.to_nat((e - pe : U32)), Nat.sub(E, P), kv), ADS(P, E, hle))
      Arr.BP.U.add(pe, (e - pe : U32), Equal.trans(Bool, Nat.is_lt(Nat.add(P, U32.to_nat((e - pe : U32))), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(E, Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, Arr.C4.Nat.up(32n, 1n)), Nat.add(P, U32.to_nat((e - pe : U32))), E, s), Nt.u.val(e)))
    case False{}:
      +P = U32.to_nat(pe)
      +ez = Equal.trans(Nat, Nat.add(P, U32.to_nat(0)), Nat.add(P, 0n), P, Equal.cong(Nat, Nat, k => Nat.add(P, k), U32.to_nat(0), 0n, Arr.BP.U.zero()), Arr.C4.Nat.add_zero(P))
      Arr.BP.U.add(pe, 0, Equal.trans(Bool, Nat.is_lt(Nat.add(P, U32.to_nat(0)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(P, Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, Arr.C4.Nat.up(32n, 1n)), Nat.add(P, U32.to_nat(0)), P, ez), Nt.u.val(pe)))
