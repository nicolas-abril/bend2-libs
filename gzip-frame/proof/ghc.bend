# A member's header CRC16 (FHCRC), as gzip.bend's hcrc_at checks it (laws
# complete / rejected / source_complete / source_rejected). SEGP: crc32's
# fast over bytes A that have more bytes B after them (crcp's PMA over A
# ++ B, |A| of them: SUBA) is list(prior, A). CHK2: hc_chk over the CRC16's
# two bytes b0 b1 leaves the CRC and flags a byte that is not le16's.
# HCV: hcrc_at at a member's start w (FLG at w + 3), the header Hd, then
# c0 c1, packed (gch2's AZ): the CRC is SPEC's crc32(Hd), each CRC16 byte
# read masked; HC.on / HC.bad: with SPEC's hcrc_ok true it passes, false
# (c0, c1 bytes) it fails; HC.off: FHCRC clear, it passes.
import Base
import ../../deflate/SPEC.bend as Sp
import ../SPEC.bend as G
import ../head.bend as Gzh
import ./gch1.bend as H1
import ./gch2.bend as H2
import ./gcf1.bend as Gc1
import ./gzm.bend as Gm
import ../../deflate/proof/cs12.bend as C12
import ../../crc32/crc32.bend as Crc32
import ../../crc32/proof/crc.bend as Crc
import ../../crc32/proof/crcj.bend as Cj
import ../../crc32/proof/crcl.bend as L
import ../../crc32/proof/crcf.bend as F
import ../../crc32/proof/crcp.bend as Cp
import ../../crc32/proof/crcu.bend as Cu
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt

# The CRC over bytes with more after them
# ---------------------------------------

# |A| bytes of A ++ B from its first: A's bytes
def SUBA(A: List<&2, U32>, +B: List<&2, U32>) -> {Cp.sub(BL.app(A, B), 0n, Pk.lenn(A)) == BL.bytes(A) : List<&2, U32>}:
  match A:
    case Nil{}:
      {==}
    case Con{+a, +t}:
      Equal.trans(List<&2, U32>, Con{U32.and(a, 255), Cp.sub(Con{a, BL.app(t, B)}, 1n, Pk.lenn(t))}, Con{U32.and(a, 255), Cp.sub(BL.app(t, B), 0n, Pk.lenn(t))}, Con{U32.and(a, 255), BL.bytes(t)},
        Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{U32.and(a, 255), l}, Cp.sub(Con{a, BL.app(t, B)}, 1n, Pk.lenn(t)), Cp.sub(BL.app(t, B), 0n, Pk.lenn(t)), Cp.SUBC(Pk.lenn(t), a, BL.app(t, B), 0n)),
        Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{U32.and(a, 255), l}, Cp.sub(BL.app(t, B), 0n, Pk.lenn(t)), BL.bytes(t), SUBA(t, B)))

# crcu's SEGX with bytes B after A: fast from |acc|, |A| bytes
def SEGP(+E: Nat, +hd: {Nat.is_lt(E, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+E, 32n) == True{} : Bool}, +acc: List<&2, U32>, +A: List<&2, U32>, +B: List<&2, U32>, +hb: {Nat.is_lt(Nat.add(Pk.lenn(acc), Pk.lenn(A)), Lk.Bd(E)) == True{} : Bool}, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(BL.app(A, B), acc)), Lk.Bd(E)) == True{} : Bool}, +s: U32, +hs: {U32.to_nat(s) == Pk.lenn(acc) : Nat}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(A) : Nat}, +prior: U32)
    -> {Crc32.fast(Arr.AR.toArr(Pk.packr(E, Lk.rev_onto(BL.app(A, B), acc))), s, n, prior) == (Arr.AR.toArr(Pk.packr(E, Lk.rev_onto(BL.app(A, B), acc))), Crc32.list(prior, A)) : Array<U32> & U32}:
  -P = Array<U32> & U32
  +AB = BL.app(A, B)
  +t = Pk.packr(E, Lk.rev_onto(AB, acc))
  +cc = U32.xor(prior, 4294967295)
  +S = s
  +pma = Cp.PMA(Pk.lenn(A), E, hd, h2, AB, acc, cc, S, 0n, Pk.lenn(acc), F.ADD0(Pk.lenn(acc)), hs, hb, hl)
  +V0 = U32.xor(Crc.m2.c(L.pm(U32.to_nat(n), t, Crc.mm(cc, S))), 4294967295)
  +V1 = U32.xor(Crc.m2.c(L.pm(Pk.lenn(A), t, Crc.mm(cc, S))), 4294967295)
  +V2 = U32.xor(Cp.cl(cc, Cp.sub(AB, 0n, Pk.lenn(A))), 4294967295)
  +V3 = U32.xor(Cp.cl(cc, BL.bytes(A)), 4294967295)
  +V4 = U32.xor(Cp.clm(cc, A), 4294967295)
  +ev = Equal.trans(U32, Crc.CV(t, S, n, prior), V0, V4, Cu.FASTX(t, S, n, prior),
    Equal.trans(U32, V0, V1, V4, Equal.cong(Nat, U32, z => U32.xor(Crc.m2.c(L.pm(z, t, Crc.mm(cc, S))), 4294967295), U32.to_nat(n), Pk.lenn(A), hn),
      Equal.trans(U32, V1, V2, V4, Equal.cong(U32, U32, z => U32.xor(z, 4294967295), Crc.m2.c(L.pm(Pk.lenn(A), t, Crc.mm(cc, S))), Cp.cl(cc, Cp.sub(AB, 0n, Pk.lenn(A))), pma),
        Equal.trans(U32, V2, V3, V4, Equal.cong(List<&2, U32>, U32, z => U32.xor(Cp.cl(cc, z), 4294967295), Cp.sub(AB, 0n, Pk.lenn(A)), BL.bytes(A), SUBA(A, B)),
          Equal.cong(U32, U32, z => U32.xor(z, 4294967295), Cp.cl(cc, BL.bytes(A)), Cp.clm(cc, A), Cp.CLB(A, cc))))))
  +V5 = Crc32.list(prior, A)
  Equal.trans(P, Crc32.fast(Arr.AR.toArr(t), S, n, prior), (Arr.AR.toArr(t), V4), (Arr.AR.toArr(t), V5),
    Equal.trans(P, Crc32.fast(Arr.AR.toArr(t), S, n, prior), (Arr.AR.toArr(t), Crc.CV(t, S, n, prior)), (Arr.AR.toArr(t), V4), Cj.fast.ok(t, S, n, prior), Equal.cong(U32, P, z => (Arr.AR.toArr(t), z), Crc.CV(t, S, n, prior), V4, ev)),
    Equal.cong(U32, P, z => (Arr.AR.toArr(t), z), V4, V5, Cp.LST(prior, A)))

# The CRC16's two bytes
# ---------------------

# hc_chk over b0 at s and b1 at s + 1
def CHK2(-A: Array<U32>, +s: U32, +C: U32, +bad: U32, +b0: U32, +b1: U32, +r0: {Words.byte_at(A, s) == (A, b0) : Array<U32> & U32}, +r1: {Words.byte_at(A, (s + 1 : U32)) == (A, b1) : Array<U32> & U32})
    -> {Gzh.hc_chk(2n, Gzh.Hc{A, C, bad}, s, 0) == Gzh.Hc{A, C, Gzh.pick(Gzh.hc_ne(b1, 1, C), 1, Gzh.pick(Gzh.hc_ne(b0, 0, C), 1, bad))} : Gzh.Hc}:
  -T = Gzh.Hc
  +X = Gzh.pick(Gzh.hc_ne(b0, 0, C), 1, bad)
  Equal.trans(T, Gzh.hc_chk(1n, Gzh.hc_byte(Words.byte_at(A, s), 0, C, bad), (s + 1 : U32), 1), Gzh.hc_chk(1n, Gzh.hc_byte((A, b0), 0, C, bad), (s + 1 : U32), 1), Gzh.Hc{A, C, Gzh.pick(Gzh.hc_ne(b1, 1, C), 1, X)},
    Equal.cong(Array<U32> & U32, T, r => Gzh.hc_chk(1n, Gzh.hc_byte(r, 0, C, bad), (s + 1 : U32), 1), Words.byte_at(A, s), (A, b0), r0),
    Equal.cong(Array<U32> & U32, T, r => Gzh.hc_chk(0n, Gzh.hc_byte(r, 1, C, X), ((s + 1 : U32) + 1 : U32), 2), Words.byte_at(A, (s + 1 : U32)), (A, b1), r1))

# pick(c, 1, 1) is 1
def PK1(c: Bool) -> {Gzh.pick(c, 1, 1) == 1 : U32}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

# A member's CRC16
# ----------------

# hcrc_at at w, FLG (read at w + 3) with FHCRC set, over Z = W ++ Hd ++ c0
# c1 ++ R packed (K: the header's byte count Hd, S2 its end, as U32s)
def HCV(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +Z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(Z), 8n), Lk.Bd(d)) == True{} : Bool}, +W: List<&2, U32>, +Hd: List<&2, U32>, +c0: U32, +c1: U32, +R: List<&2, U32>, +hz: {Z == BL.app(W, BL.app(Hd, Con{c0, Con{c1, R}})) : List<&2, U32>}, +w: U32, +hw: {U32.to_nat(w) == Pk.lenn(W) : Nat}, +q: U32, +hK: {U32.to_nat(((q - 2 : U32) - w : U32)) == Pk.lenn(Hd) : Nat}, +hS: {U32.to_nat((w + ((q - 2 : U32) - w : U32) : U32)) == Nat.add(Pk.lenn(W), Pk.lenn(Hd)) : Nat}, +flg: U32, +hf3: {Words.byte_at(H2.AZ(d, Z), (w + 3 : U32)) == (H2.AZ(d, Z), flg) : Array<U32> & U32}, +hs: {G.flag(flg, 1n) == True{} : Bool}, +hby: {Sp.is_bytes(Hd) == True{} : Bool})
    -> {Gzh.hcrc_at(H2.AZ(d, Z), w, q) == Gzh.hc_ok(Gzh.Hc{H2.AZ(d, Z), G.crc32(Hd), Gzh.pick(Gzh.hc_ne(U32.and(c1, 255), 1, G.crc32(Hd)), 1, Gzh.pick(Gzh.hc_ne(U32.and(c0, 255), 0, G.crc32(Hd)), 1, 0))}) : Array<U32> & Bool}:
  -P = Array<U32> & U32
  -Q = Array<U32> & Bool
  -A = H2.AZ(d, Z)
  +Y = BL.app(Hd, Con{c0, Con{c1, R}})
  +acc = Lk.rev_onto(W, [])
  -A2 = Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(Y, acc)))
  +K = ((q - 2 : U32) - w : U32)
  +S2 = (w + K : U32)
  +C = G.crc32(Hd)
  +Bd = Lk.Bd(d)
  +WH = BL.app(W, Hd)
  +eL = Equal.trans(List<&2, U32>, Lk.rev_onto(Z, []), Lk.rev_onto(BL.app(W, Y), []), Lk.rev_onto(Y, acc), Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.rev_onto(l, []), Z, BL.app(W, Y), hz), Lk.ro.app(W, Y, []))
  +eA = Equal.cong(List<&2, U32>, Array<U32>, l => Arr.AR.toArr(Pk.packr(d, l)), Lk.rev_onto(Z, []), Lk.rev_onto(Y, acc), eL)
  +hl = Equal.trans(Bool, Nat.is_lt(Pk.lenn(Lk.rev_onto(Y, acc)), Bd), Nat.is_lt(Pk.lenn(Lk.rev_onto(Z, [])), Bd), True{}, Equal.cong(List<&2, U32>, Bool, l => Nat.is_lt(Pk.lenn(l), Bd), Lk.rev_onto(Y, acc), Lk.rev_onto(Z, []), Equal.sym(List<&2, U32>, Lk.rev_onto(Z, []), Lk.rev_onto(Y, acc), eL)), H2.RL(d, Z, hL))
  +hz2 = Equal.trans(List<&2, U32>, Z, BL.app(W, Y), BL.app(WH, Con{c0, Con{c1, R}}), hz, Equal.sym(List<&2, U32>, BL.app(WH, Con{c0, Con{c1, R}}), BL.app(W, Y), Lk.app.assoc(W, Hd, Con{c0, Con{c1, R}})))
  +eWH = Lk.lenn.app(W, Hd)
  +eacc = Lk.ro.len0(W)
  +hb = Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(acc), Pk.lenn(Hd)), Bd), Nat.is_lt(Pk.lenn(WH), Bd), True{},
    Equal.cong(Nat, Bool, x => Nat.is_lt(x, Bd), Nat.add(Pk.lenn(acc), Pk.lenn(Hd)), Pk.lenn(WH),
      Equal.trans(Nat, Nat.add(Pk.lenn(acc), Pk.lenn(Hd)), Nat.add(Pk.lenn(W), Pk.lenn(Hd)), Pk.lenn(WH), Equal.cong(Nat, Nat, x => Nat.add(x, Pk.lenn(Hd)), Pk.lenn(acc), Pk.lenn(W), eacc), Equal.sym(Nat, Pk.lenn(WH), Nat.add(Pk.lenn(W), Pk.lenn(Hd)), eWH))),
    H2.PL(d, Z, WH, Con{c0, Con{c1, R}}, hz2, hL))
  +hsw = Equal.trans(Nat, U32.to_nat(w), Pk.lenn(W), Pk.lenn(acc), hw, Equal.sym(Nat, Pk.lenn(acc), Pk.lenn(W), eacc))
  +seg = SEGP(d, hd, h2, acc, Hd, Con{c0, Con{c1, R}}, hb, hl, w, hsw, K, hK, 0)
  +eC = Equal.trans(U32, Crc32.list(0, Hd), G.crc32(BL.bytes(Hd)), C, Equal.sym(U32, G.crc32(BL.bytes(Hd)), Crc32.list(0, Hd), Gc1.CRC(Hd)), Equal.cong(List<&2, U32>, U32, l => G.crc32(l), BL.bytes(Hd), Hd, C12.bytes.id(Hd, hby)))
  +eF = Equal.trans(P, Crc32.fast(A, w, K, 0), Crc32.fast(A2, w, K, 0), (A, C),
    Equal.cong(Array<U32>, P, a => Crc32.fast(a, w, K, 0), A, A2, eA),
    Equal.trans(P, Crc32.fast(A2, w, K, 0), (A2, Crc32.list(0, Hd)), (A, C), seg,
      Equal.trans(P, (A2, Crc32.list(0, Hd)), (A, Crc32.list(0, Hd)), (A, C),
        Equal.cong(Array<U32>, P, a => (a, Crc32.list(0, Hd)), A2, A, Equal.sym(Array<U32>, A, A2, eA)),
        Equal.cong(U32, P, c => (A, c), Crc32.list(0, Hd), C, eC))))
  +hS2 = Equal.trans(Nat, U32.to_nat(S2), Nat.add(Pk.lenn(W), Pk.lenn(Hd)), Pk.lenn(WH), hS, Equal.sym(Nat, Pk.lenn(WH), Nat.add(Pk.lenn(W), Pk.lenn(Hd)), eWH))
  +r0 = H2.RD(d, hd, h2, Z, hL, WH, Con{c0, Con{c1, R}}, hz2, S2, hS2)
  +W1 = BL.app(WH, [c0])
  +hz3 = Equal.trans(List<&2, U32>, Z, BL.app(WH, Con{c0, Con{c1, R}}), BL.app(W1, Con{c1, R}), hz2, Equal.sym(List<&2, U32>, BL.app(W1, Con{c1, R}), BL.app(WH, Con{c0, Con{c1, R}}), Lk.app.assoc(WH, [c0], Con{c1, R})))
  +eW1 = Equal.trans(Nat, Pk.lenn(W1), Nat.add(Pk.lenn(WH), 1n), 1n+Pk.lenn(WH), Lk.lenn.app(WH, [c0]), Equal.trans(Nat, Nat.add(Pk.lenn(WH), 1n), 1n+Nat.add(Pk.lenn(WH), 0n), 1n+Pk.lenn(WH), F.ADDS(Pk.lenn(WH), 0n), Equal.cong(Nat, Nat, x => 1n+x, Nat.add(Pk.lenn(WH), 0n), Pk.lenn(WH), F.ADD0(Pk.lenn(WH)))))
  +h1b = Equal.trans(Bool, Nat.is_lt(1n+Pk.lenn(WH), Bd), Nat.is_lt(Pk.lenn(W1), Bd), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, Bd), 1n+Pk.lenn(WH), Pk.lenn(W1), Equal.sym(Nat, Pk.lenn(W1), 1n+Pk.lenn(WH), eW1)), H2.PL(d, Z, W1, Con{c1, R}, hz3, hL))
  +hS3 = Equal.trans(Nat, U32.to_nat((S2 + 1 : U32)), 1n+Pk.lenn(WH), Pk.lenn(W1), Lk.succ.ok(d, h2, S2, Pk.lenn(WH), hS2, h1b), Equal.sym(Nat, Pk.lenn(W1), 1n+Pk.lenn(WH), eW1))
  +r1 = H2.RD(d, hd, h2, Z, hL, W1, Con{c1, R}, hz3, (S2 + 1 : U32), hS3)
  +eflg = Equal.trans(Bool, U32.is_ne(U32.and(flg, 2), 0), G.flag(flg, 1n), True{}, H1.FL1(flg), hs)
  Equal.trans(Q, Gzh.hcrc_at(A, w, q), Gzh.hc_flg((A, flg), w, q), Gzh.hc_ok(Gzh.Hc{A, C, Gzh.pick(Gzh.hc_ne(U32.and(c1, 255), 1, C), 1, Gzh.pick(Gzh.hc_ne(U32.and(c0, 255), 0, C), 1, 0))}),
    Equal.cong(P, Q, r => Gzh.hc_flg(r, w, q), Words.byte_at(A, (w + 3 : U32)), (A, flg), hf3),
    Equal.trans(Q, Gzh.hc_if(U32.is_ne(U32.and(flg, 2), 0), A, w, q), Gzh.hc_if(True{}, A, w, q), Gzh.hc_ok(Gzh.Hc{A, C, Gzh.pick(Gzh.hc_ne(U32.and(c1, 255), 1, C), 1, Gzh.pick(Gzh.hc_ne(U32.and(c0, 255), 0, C), 1, 0))}),
      Equal.cong(Bool, Q, b => Gzh.hc_if(b, A, w, q), U32.is_ne(U32.and(flg, 2), 0), True{}, eflg),
      Equal.trans(Q, Gzh.hc_ok(Gzh.hc_crc(Crc32.fast(A, w, K, 0), S2, 0, 2, 0)), Gzh.hc_ok(Gzh.hc_crc((A, C), S2, 0, 2, 0)), Gzh.hc_ok(Gzh.Hc{A, C, Gzh.pick(Gzh.hc_ne(U32.and(c1, 255), 1, C), 1, Gzh.pick(Gzh.hc_ne(U32.and(c0, 255), 0, C), 1, 0))}),
        Equal.cong(P, Q, r => Gzh.hc_ok(Gzh.hc_crc(r, S2, 0, 2, 0)), Crc32.fast(A, w, K, 0), (A, C), eF),
        Equal.cong(Gzh.Hc, Q, h => Gzh.hc_ok(h), Gzh.hc_chk(2n, Gzh.Hc{A, C, 0}, S2, 0), Gzh.Hc{A, C, Gzh.pick(Gzh.hc_ne(U32.and(c1, 255), 1, C), 1, Gzh.pick(Gzh.hc_ne(U32.and(c0, 255), 0, C), 1, 0))}, CHK2(A, S2, C, 0, U32.and(c0, 255), U32.and(c1, 255), r0, r1)))))

# FHCRC clear: hcrc_at passes, wherever q is
def HC.off(-A: Array<U32>, +w: U32, +q: U32, +flg: U32, +hf3: {Words.byte_at(A, (w + 3 : U32)) == (A, flg) : Array<U32> & U32}, +hs: {G.flag(flg, 1n) == False{} : Bool}) -> {Gzh.hcrc_at(A, w, q) == (A, True{}) : Array<U32> & Bool}:
  -Q = Array<U32> & Bool
  Equal.trans(Q, Gzh.hcrc_at(A, w, q), Gzh.hc_flg((A, flg), w, q), (A, True{}),
    Equal.cong(Array<U32> & U32, Q, r => Gzh.hc_flg(r, w, q), Words.byte_at(A, (w + 3 : U32)), (A, flg), hf3),
    Equal.cong(Bool, Q, b => Gzh.hc_if(b, A, w, q), U32.is_ne(U32.and(flg, 2), 0), False{}, Equal.trans(Bool, U32.is_ne(U32.and(flg, 2), 0), G.flag(flg, 1n), False{}, H1.FL1(flg), hs)))

# a CRC16 byte that is le16's: hc_ne is False
def NE0(+c: U32, +x: U32, +e: {U32.is_eq(c, x) == True{} : Bool}, +hi: {U32.and(x, 255) == x : U32}) -> {Bool.not(U32.is_eq(U32.and(c, 255), x)) == False{} : Bool}:
  +ex = Equal.trans(U32, U32.and(c, 255), U32.and(x, 255), x, Equal.cong(U32, U32, v => U32.and(v, 255), c, x, Nt.ueq(c, x, e)), hi)
  Equal.trans(Bool, Bool.not(U32.is_eq(U32.and(c, 255), x)), Bool.not(U32.is_eq(x, x)), False{}, Equal.cong(U32, Bool, v => Bool.not(U32.is_eq(v, x)), U32.and(c, 255), x, ex), Equal.cong(Bool, Bool, b => Bool.not(b), U32.is_eq(x, x), True{}, Nt.ueqr(x)))

# SPEC's hcrc_ok with FHCRC set, as hc_ne's two tests
def HOK(+flg: U32, +Hd: List<&2, U32>, +c0: U32, +c1: U32, +hs: {G.flag(flg, 1n) == True{} : Bool}, +v: Bool, +h: {G.hcrc_ok(flg, Hd, [c0, c1]) == v : Bool}) -> {Bool.and(U32.is_eq(c0, U32.and(U32.and(G.crc32(Hd), 65535), 255)), Bool.and(U32.is_eq(c1, U32.and(U32.shrn(U32.and(G.crc32(Hd), 65535), 8n), 255)), True{})) == v : Bool}:
  Equal.trans(Bool, G.hcrc_ok.if(Hd, [c0, c1], True{}), G.hcrc_ok.if(Hd, [c0, c1], G.flag(flg, 1n)), v, Equal.cong(Bool, Bool, b => G.hcrc_ok.if(Hd, [c0, c1], b), True{}, G.flag(flg, 1n), Equal.sym(Bool, G.flag(flg, 1n), True{}, hs)), h)

# FHCRC set and the CRC16 SPEC's: hcrc_at passes
def HC.on(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +Z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(Z), 8n), Lk.Bd(d)) == True{} : Bool}, +W: List<&2, U32>, +Hd: List<&2, U32>, +c0: U32, +c1: U32, +R: List<&2, U32>, +hz: {Z == BL.app(W, BL.app(Hd, Con{c0, Con{c1, R}})) : List<&2, U32>}, +w: U32, +hw: {U32.to_nat(w) == Pk.lenn(W) : Nat}, +q: U32, +hK: {U32.to_nat(((q - 2 : U32) - w : U32)) == Pk.lenn(Hd) : Nat}, +hS: {U32.to_nat((w + ((q - 2 : U32) - w : U32) : U32)) == Nat.add(Pk.lenn(W), Pk.lenn(Hd)) : Nat}, +flg: U32, +hf3: {Words.byte_at(H2.AZ(d, Z), (w + 3 : U32)) == (H2.AZ(d, Z), flg) : Array<U32> & U32}, +hs: {G.flag(flg, 1n) == True{} : Bool}, +hby: {Sp.is_bytes(Hd) == True{} : Bool}, +hok: {G.hcrc_ok(flg, Hd, [c0, c1]) == True{} : Bool})
    -> {Gzh.hcrc_at(H2.AZ(d, Z), w, q) == (H2.AZ(d, Z), True{}) : Array<U32> & Bool}:
  -Q = Array<U32> & Bool
  -A = H2.AZ(d, Z)
  +C = G.crc32(Hd)
  +E = U32.and(C, 65535)
  +x0 = U32.and(E, 255)
  +x1 = U32.and(U32.shrn(E, 8n), 255)
  +hbe = HOK(flg, Hd, c0, c1, hs, True{}, hok)
  +e0 = Arr.BP.and.l(U32.is_eq(c0, x0), Bool.and(U32.is_eq(c1, x1), True{}), hbe)
  +e1 = Arr.BP.and.l(U32.is_eq(c1, x1), True{}, Arr.BP.and.r(U32.is_eq(c0, x0), Bool.and(U32.is_eq(c1, x1), True{}), hbe))
  +n0 = NE0(c0, x0, e0, Gm.UAI(E, 255))
  +n1 = NE0(c1, x1, e1, Gm.UAI(U32.shrn(E, 8n), 255))
  Equal.trans(Q, Gzh.hcrc_at(A, w, q), Gzh.hc_ok(Gzh.Hc{A, C, Gzh.pick(Gzh.hc_ne(U32.and(c1, 255), 1, C), 1, Gzh.pick(Gzh.hc_ne(U32.and(c0, 255), 0, C), 1, 0))}), (A, True{}),
    HCV(d, hd, h2, Z, hL, W, Hd, c0, c1, R, hz, w, hw, q, hK, hS, flg, hf3, hs, hby),
    Equal.trans(Q, Gzh.hc_ok(Gzh.Hc{A, C, Gzh.pick(Gzh.hc_ne(U32.and(c1, 255), 1, C), 1, Gzh.pick(Gzh.hc_ne(U32.and(c0, 255), 0, C), 1, 0))}), Gzh.hc_ok(Gzh.Hc{A, C, Gzh.pick(Gzh.hc_ne(U32.and(c1, 255), 1, C), 1, Gzh.pick(False{}, 1, 0))}), (A, True{}),
      Equal.cong(Bool, Q, b => Gzh.hc_ok(Gzh.Hc{A, C, Gzh.pick(Gzh.hc_ne(U32.and(c1, 255), 1, C), 1, Gzh.pick(b, 1, 0))}), Gzh.hc_ne(U32.and(c0, 255), 0, C), False{}, n0),
      Equal.cong(Bool, Q, b => Gzh.hc_ok(Gzh.Hc{A, C, Gzh.pick(b, 1, 0)}), Gzh.hc_ne(U32.and(c1, 255), 1, C), False{}, n1)))

# two tests, not both true: a flag
def BADV(p: Bool, q: Bool, h: {Bool.and(p, Bool.and(q, True{})) == False{} : Bool}) -> {U32.is_eq(Gzh.pick(Bool.not(q), 1, Gzh.pick(Bool.not(p), 1, 0)), 0) == False{} : Bool}:
  match p, q:
    case True{}, True{}:
      Arr.C1.Bool.clash.ft({U32.is_eq(Gzh.pick(Bool.not(True{}), 1, Gzh.pick(Bool.not(True{}), 1, 0)), 0) == False{} : Bool}, Equal.sym(Bool, True{}, False{}, h))
    case True{}, False{}:
      {==}
    case False{}, True{}:
      {==}
    case False{}, False{}:
      {==}

# FHCRC set, c0 c1 bytes, and the CRC16 not SPEC's: hcrc_at fails
def HC.bad(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +Z: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(Z), 8n), Lk.Bd(d)) == True{} : Bool}, +W: List<&2, U32>, +Hd: List<&2, U32>, +c0: U32, +c1: U32, +R: List<&2, U32>, +hz: {Z == BL.app(W, BL.app(Hd, Con{c0, Con{c1, R}})) : List<&2, U32>}, +w: U32, +hw: {U32.to_nat(w) == Pk.lenn(W) : Nat}, +q: U32, +hK: {U32.to_nat(((q - 2 : U32) - w : U32)) == Pk.lenn(Hd) : Nat}, +hS: {U32.to_nat((w + ((q - 2 : U32) - w : U32) : U32)) == Nat.add(Pk.lenn(W), Pk.lenn(Hd)) : Nat}, +flg: U32, +hf3: {Words.byte_at(H2.AZ(d, Z), (w + 3 : U32)) == (H2.AZ(d, Z), flg) : Array<U32> & U32}, +hs: {G.flag(flg, 1n) == True{} : Bool}, +hby: {Sp.is_bytes(Hd) == True{} : Bool}, +hb0: {U32.is_lt(c0, 256) == True{} : Bool}, +hb1: {U32.is_lt(c1, 256) == True{} : Bool}, +hbad: {G.hcrc_ok(flg, Hd, [c0, c1]) == False{} : Bool})
    -> {Gzh.hcrc_at(H2.AZ(d, Z), w, q) == (H2.AZ(d, Z), False{}) : Array<U32> & Bool}:
  -Q = Array<U32> & Bool
  -A = H2.AZ(d, Z)
  +C = G.crc32(Hd)
  +E = U32.and(C, 65535)
  +x0 = U32.and(E, 255)
  +x1 = U32.and(U32.shrn(E, 8n), 255)
  +hbe = HOK(flg, Hd, c0, c1, hs, False{}, hbad)
  Equal.trans(Q, Gzh.hcrc_at(A, w, q), Gzh.hc_ok(Gzh.Hc{A, C, Gzh.pick(Gzh.hc_ne(U32.and(c1, 255), 1, C), 1, Gzh.pick(Gzh.hc_ne(U32.and(c0, 255), 0, C), 1, 0))}), (A, False{}),
    HCV(d, hd, h2, Z, hL, W, Hd, c0, c1, R, hz, w, hw, q, hK, hS, flg, hf3, hs, hby),
    Equal.trans(Q, Gzh.hc_ok(Gzh.Hc{A, C, Gzh.pick(Gzh.hc_ne(U32.and(c1, 255), 1, C), 1, Gzh.pick(Gzh.hc_ne(U32.and(c0, 255), 0, C), 1, 0))}), Gzh.hc_ok(Gzh.Hc{A, C, Gzh.pick(Gzh.hc_ne(c1, 1, C), 1, Gzh.pick(Gzh.hc_ne(c0, 0, C), 1, 0))}), (A, False{}),
      Equal.trans(Q, Gzh.hc_ok(Gzh.Hc{A, C, Gzh.pick(Gzh.hc_ne(U32.and(c1, 255), 1, C), 1, Gzh.pick(Gzh.hc_ne(U32.and(c0, 255), 0, C), 1, 0))}), Gzh.hc_ok(Gzh.Hc{A, C, Gzh.pick(Gzh.hc_ne(U32.and(c1, 255), 1, C), 1, Gzh.pick(Gzh.hc_ne(c0, 0, C), 1, 0))}), Gzh.hc_ok(Gzh.Hc{A, C, Gzh.pick(Gzh.hc_ne(c1, 1, C), 1, Gzh.pick(Gzh.hc_ne(c0, 0, C), 1, 0))}),
        Equal.cong(U32, Q, v => Gzh.hc_ok(Gzh.Hc{A, C, Gzh.pick(Gzh.hc_ne(U32.and(c1, 255), 1, C), 1, Gzh.pick(Gzh.hc_ne(v, 0, C), 1, 0))}), U32.and(c0, 255), c0, Nt.M255(c0, hb0)),
        Equal.cong(U32, Q, v => Gzh.hc_ok(Gzh.Hc{A, C, Gzh.pick(Gzh.hc_ne(v, 1, C), 1, Gzh.pick(Gzh.hc_ne(c0, 0, C), 1, 0))}), U32.and(c1, 255), c1, Nt.M255(c1, hb1))),
      Equal.cong(Bool, Q, b => (A, b), U32.is_eq(Gzh.pick(Bool.not(U32.is_eq(c1, x1)), 1, Gzh.pick(Bool.not(U32.is_eq(c0, x0)), 1, 0)), 0), False{}, BADV(U32.is_eq(c0, x0), U32.is_eq(c1, x1), hbe))))
