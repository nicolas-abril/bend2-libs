# Multi-member gzip: a member's CRC-32 from inside the output array, at any
# byte (PROOF-PLAN.md in gralha-deflate, "Multi-member gzip"). Pass 2 of
# the walk checks each member with Crc32.fast from the count before it,
# which need not be a word boundary; gralha-crc32's laws fast and segment
# take word-aligned starts. UFA: from any start, Crc32.fast's model (Crc.CV)
# is pure's fold (L.pm): the start's two low bits split four ways; with
# h = 1, 2 or 3 bytes to the next word, those bytes go one at a time (their
# positions computed, the third from the start a word boundary) and the
# rest is crcf's FBT2 from there; with h >= n, all bytes one at a time
# (UFBF, crcf's FBF from any start). USEG: crcp's SEG from any start.
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt
import ../../byte-words/lists.bend as BL
import ../../deflate/proof/dsz.bend as Z
import ../../crc32/crc32.bend as Crc32
import ../../crc32/proof/crc.bend as Crc
import ../../crc32/proof/crcj.bend as Cj
import ../../crc32/proof/crcl.bend as L
import ../../crc32/proof/crcf.bend as F
import ../../crc32/proof/crcp.bend as Cp

# a U32 from its two low bits and the rest
def u2(+b0: Bool, +b1: Bool, +u: Word(30n)) -> U32:
  U32{WCon{b0, WCon{b1, u}}}

# pm over a + b bytes is pm over b after pm over a
def PMADD(H: Nat, +K: Nat, +a: Arr.D.BT, m: Crc.M2) -> {L.pm(Nat.add(H, K), a, m) == L.pm(K, a, L.pm(H, a, m)) : Crc.M2}:
  match H m:
    case 0n Crc.M2{c, j}:
      {==}
    case 1n+p Crc.M2{+c, +j}:
      PMADD(p, K, a, Crc.mm(Crc32.byte(c, L.pB(a, j)), (j + 1 : U32)))

# crcf's FBT2 for a U32 count
def FBT2u(+t: Arr.D.BT, +u: Word(30n), k: U32, +prior: U32) -> {U32.xor(Crc.m2.c(Crc.m_bytes(U32.to_nat(U32.and(k, 7)), t, Crc.TT(), Crc.m_pairs(U32.to_nat(U32.shrn(k, 3n)), t, Crc.TT(), Crc.M2{U32.xor(prior, 4294967295), U32{WCon{False{}, WCon{False{}, u}}}}))), 4294967295) == U32.xor(Crc.m2.c(L.pm(U32.to_nat(k), t, Crc.mm(U32.xor(prior, 4294967295), U32{WCon{False{}, WCon{False{}, u}}}))), 4294967295) : U32}:
  match k:
    case U32{+w}:
      F.FBT2(t, u, w, prior)

# h >= n: all n bytes one at a time, from any start (crcf's FBF)
def UFBF(+t: Arr.D.BT, +S: U32, n: U32, +prior: U32) -> {Crc.m_fg(t, Crc.TT(), S, n, n, prior) == U32.xor(Crc.m2.c(L.pm(U32.to_nat(n), t, Crc.mm(U32.xor(prior, 4294967295), S))), 4294967295) : U32}:
  match n:
    case U32{+w}:
      +M0 = Crc.mm(U32.xor(prior, 4294967295), S)
      +MB = Crc.m_bytes(U32.to_nat(U32{w}), t, Crc.TT(), M0)
      Equal.trans(U32, Crc.m_fg(t, Crc.TT(), S, U32{w}, U32{w}, prior), U32.xor(Crc.m2.c(Crc.m_bytes(U32.to_nat(U32.and(U32{Word.zero(32n)}, 7)), t, Crc.TT(), Crc.m_pairs(U32.to_nat(U32.shrn(U32{Word.zero(32n)}, 3n)), t, Crc.TT(), MB))), 4294967295), U32.xor(Crc.m2.c(L.pm(U32.to_nat(U32{w}), t, Crc.mm(U32.xor(prior, 4294967295), S))), 4294967295),
        Equal.cong(Word(32n), U32, z => U32.xor(Crc.m2.c(Crc.m_bytes(U32.to_nat(U32.and(U32{z}, 7)), t, Crc.TT(), Crc.m_pairs(U32.to_nat(U32.shrn(U32{z}, 3n)), t, Crc.TT(), MB))), 4294967295), Word.adc(32n, w, w, True{}, True{}), Word.zero(32n), F.SUBS(32n, w)),
        Equal.trans(U32, U32.xor(Crc.m2.c(Crc.m_bytes(U32.to_nat(U32.and(U32{Word.zero(32n)}, 7)), t, Crc.TT(), Crc.m_pairs(U32.to_nat(U32.shrn(U32{Word.zero(32n)}, 3n)), t, Crc.TT(), MB))), 4294967295), U32.xor(Crc.m2.c(MB), 4294967295), U32.xor(Crc.m2.c(L.pm(U32.to_nat(U32{w}), t, Crc.mm(U32.xor(prior, 4294967295), S))), 4294967295),
          Equal.cong(Crc.M2, U32, z => U32.xor(Crc.m2.c(z), 4294967295), Crc.m_bytes(0n, t, Crc.TT(), Crc.m_pairs(0n, t, Crc.TT(), MB)), MB, F.MB0(t, Crc.TT(), MB)),
          Equal.cong(Crc.M2, U32, z => U32.xor(Crc.m2.c(z), 4294967295), MB, L.pm(U32.to_nat(U32{w}), t, M0), Equal.sym(Crc.M2, L.pm(U32.to_nat(U32{w}), t, M0), MB, L.PF(U32.to_nat(U32{w}), t, M0)))))

# h < n bytes to the next word boundary: H = h of them one at a time, after
# which the position is the boundary al(X), then the pairs and the last
# bytes (FBT2u)
def UFM(+t: Arr.D.BT, +S: U32, +h: U32, +H: Nat, +hH: {U32.to_nat(h) == H : Nat}, +X: Word(30n), +n: U32, +prior: U32, +hX: {Crc.m_bytes(H, t, Crc.TT(), Crc.M2{U32.xor(prior, 4294967295), S}) == Crc.M2{Crc.m2.c(Crc.m_bytes(H, t, Crc.TT(), Crc.M2{U32.xor(prior, 4294967295), S})), U32{WCon{False{}, WCon{False{}, X}}}} : Crc.M2}, +hn: {U32.is_lt(h, n) == True{} : Bool}) -> {Crc.m_fg(t, Crc.TT(), S, h, n, prior) == U32.xor(Crc.m2.c(L.pm(U32.to_nat(n), t, Crc.mm(U32.xor(prior, 4294967295), S))), 4294967295) : U32}:
  +cc = U32.xor(prior, 4294967295)
  +M0 = Crc.mm(cc, S)
  +MH = Crc.m_bytes(H, t, Crc.TT(), M0)
  +c1 = Crc.m2.c(MH)
  +p1 = U32.xor(c1, 4294967295)
  +A = Cp.al(X)
  +k = (n - h : U32)
  +N = U32.to_nat(n)
  +K = U32.to_nat(k)
  +eM = Equal.trans(Crc.M2, MH, Crc.M2{c1, A}, Crc.M2{U32.xor(p1, 4294967295), A}, hX,
    Equal.cong(U32, Crc.M2, c => Crc.M2{c, A}, c1, U32.xor(p1, 4294967295), Equal.sym(U32, U32.xor(p1, 4294967295), c1, Cp.XX(c1))))
  +e1 = Equal.trans(U32, Crc.m_fg(t, Crc.TT(), S, h, n, prior), U32.xor(Crc.m2.c(Crc.m_bytes(U32.to_nat(U32.and(k, 7)), t, Crc.TT(), Crc.m_pairs(U32.to_nat(U32.shrn(k, 3n)), t, Crc.TT(), Crc.m_bytes(U32.to_nat(h), t, Crc.TT(), M0)))), 4294967295), U32.xor(Crc.m2.c(Crc.m_bytes(U32.to_nat(U32.and(k, 7)), t, Crc.TT(), Crc.m_pairs(U32.to_nat(U32.shrn(k, 3n)), t, Crc.TT(), MH))), 4294967295), {==},
    Equal.cong(Nat, U32, q => U32.xor(Crc.m2.c(Crc.m_bytes(U32.to_nat(U32.and(k, 7)), t, Crc.TT(), Crc.m_pairs(U32.to_nat(U32.shrn(k, 3n)), t, Crc.TT(), Crc.m_bytes(q, t, Crc.TT(), M0)))), 4294967295), U32.to_nat(h), H, hH))
  +e2 = Equal.trans(U32, U32.xor(Crc.m2.c(Crc.m_bytes(U32.to_nat(U32.and(k, 7)), t, Crc.TT(), Crc.m_pairs(U32.to_nat(U32.shrn(k, 3n)), t, Crc.TT(), MH))), 4294967295), U32.xor(Crc.m2.c(Crc.m_bytes(U32.to_nat(U32.and(k, 7)), t, Crc.TT(), Crc.m_pairs(U32.to_nat(U32.shrn(k, 3n)), t, Crc.TT(), Crc.M2{U32.xor(p1, 4294967295), A}))), 4294967295), U32.xor(Crc.m2.c(L.pm(K, t, Crc.mm(U32.xor(p1, 4294967295), A))), 4294967295),
    Equal.cong(Crc.M2, U32, m => U32.xor(Crc.m2.c(Crc.m_bytes(U32.to_nat(U32.and(k, 7)), t, Crc.TT(), Crc.m_pairs(U32.to_nat(U32.shrn(k, 3n)), t, Crc.TT(), m))), 4294967295), MH, Crc.M2{U32.xor(p1, 4294967295), A}, eM), FBT2u(t, X, k, p1))
  +eP = Equal.trans(Crc.M2, Crc.mm(U32.xor(p1, 4294967295), A), MH, L.pm(H, t, M0), Equal.sym(Crc.M2, MH, Crc.mm(U32.xor(p1, 4294967295), A), eM), Equal.sym(Crc.M2, L.pm(H, t, M0), MH, L.PF(H, t, M0)))
  +hl = Equal.trans(Bool, Nat.is_lt(U32.to_nat(h), N), U32.is_lt(h, n), True{}, Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Nat.cmp(U32.to_nat(h), N), U32.cmp(h, n), Arr.BP.U.cmp(h, n)), hn)
  +hge = Nt.le.flip(U32.to_nat(h), N, Nt.lt.succ(U32.to_nat(h), N, hl))
  +eK = Equal.trans(Nat, Nat.add(H, K), Nat.add(U32.to_nat(h), K), N, Equal.cong(Nat, Nat, q => Nat.add(q, K), H, U32.to_nat(h), Equal.sym(Nat, U32.to_nat(h), H, hH)),
    Equal.trans(Nat, Nat.add(U32.to_nat(h), K), Nat.add(U32.to_nat(h), Nat.sub(N, U32.to_nat(h))), N, Equal.cong(Nat, Nat, q => Nat.add(U32.to_nat(h), q), K, Nat.sub(N, U32.to_nat(h)), Arr.BP.U.sub(n, h, hge)), Z.add.sub(U32.to_nat(h), N, hge)))
  +e3 = Equal.trans(Crc.M2, L.pm(K, t, Crc.mm(U32.xor(p1, 4294967295), A)), L.pm(K, t, L.pm(H, t, M0)), L.pm(N, t, M0), Equal.cong(Crc.M2, Crc.M2, m => L.pm(K, t, m), Crc.mm(U32.xor(p1, 4294967295), A), L.pm(H, t, M0), eP),
    Equal.trans(Crc.M2, L.pm(K, t, L.pm(H, t, M0)), L.pm(Nat.add(H, K), t, M0), L.pm(N, t, M0), Equal.sym(Crc.M2, L.pm(Nat.add(H, K), t, M0), L.pm(K, t, L.pm(H, t, M0)), PMADD(H, K, t, M0)),
      Equal.cong(Nat, Crc.M2, q => L.pm(q, t, M0), Nat.add(H, K), N, eK)))
  Equal.trans(U32, Crc.m_fg(t, Crc.TT(), S, h, n, prior), U32.xor(Crc.m2.c(L.pm(K, t, Crc.mm(U32.xor(p1, 4294967295), A))), 4294967295), U32.xor(Crc.m2.c(L.pm(N, t, M0)), 4294967295),
    Equal.trans(U32, Crc.m_fg(t, Crc.TT(), S, h, n, prior), U32.xor(Crc.m2.c(Crc.m_bytes(U32.to_nat(U32.and(k, 7)), t, Crc.TT(), Crc.m_pairs(U32.to_nat(U32.shrn(k, 3n)), t, Crc.TT(), MH))), 4294967295), U32.xor(Crc.m2.c(L.pm(K, t, Crc.mm(U32.xor(p1, 4294967295), A))), 4294967295), e1, e2),
    Equal.cong(Crc.M2, U32, m => U32.xor(Crc.m2.c(m), 4294967295), L.pm(K, t, Crc.mm(U32.xor(p1, 4294967295), A)), L.pm(N, t, M0), e3))

# h < n or not
def UFH(B: Bool, +t: Arr.D.BT, +S: U32, +h: U32, +H: Nat, +hH: {U32.to_nat(h) == H : Nat}, +X: Word(30n), +n: U32, +prior: U32, +hX: {Crc.m_bytes(H, t, Crc.TT(), Crc.M2{U32.xor(prior, 4294967295), S}) == Crc.M2{Crc.m2.c(Crc.m_bytes(H, t, Crc.TT(), Crc.M2{U32.xor(prior, 4294967295), S})), U32{WCon{False{}, WCon{False{}, X}}}} : Crc.M2}, +hB: {U32.is_lt(h, n) == B : Bool}) -> {Crc.m_fg(t, Crc.TT(), S, Crc32.pick(B, h, n), n, prior) == U32.xor(Crc.m2.c(L.pm(U32.to_nat(n), t, Crc.mm(U32.xor(prior, 4294967295), S))), 4294967295) : U32}:
  match B:
    case True{}:
      UFM(t, S, h, H, hH, X, n, prior, hX, hB)
    case False{}:
      UFBF(t, S, n, prior)

# the four alignments; the low bits b0 b1, the rest u. CV's h: S & 3 has
# u & 0 in it (crcl's w.a0)
def UF1(+t: Arr.D.BT, +u: Word(30n), +n: U32, +prior: U32) -> {Crc.CV(t, U32{WCon{True{}, WCon{False{}, u}}}, n, prior) == U32.xor(Crc.m2.c(L.pm(U32.to_nat(n), t, Crc.mm(U32.xor(prior, 4294967295), U32{WCon{True{}, WCon{False{}, u}}}))), 4294967295) : U32}:
  +S = u2(True{}, False{}, u)
  +X = Word.adc(30n, Word.adc(30n, Word.adc(30n, u, Word.zero(30n), False{}, False{}), Word.zero(30n), False{}, False{}), Word.zero(30n), False{}, True{})
  Equal.trans(U32, Crc.CV(t, S, n, prior), Crc.m_fg(t, Crc.TT(), S, Crc32.pick(U32.is_lt(3, n), 3, n), n, prior), U32.xor(Crc.m2.c(L.pm(U32.to_nat(n), t, Crc.mm(U32.xor(prior, 4294967295), S))), 4294967295),
    Equal.cong(Word(30n), U32, z => Crc.m_fg(t, Crc.TT(), S, Crc32.pick(U32.is_lt(U32.and(U32.sub(4, U32{WCon{True{}, WCon{False{}, z}}}), 3), n), U32.and(U32.sub(4, U32{WCon{True{}, WCon{False{}, z}}}), 3), n), n, prior), Word.and(30n, u, Word.zero(30n)), Word.zero(30n), L.w.a0(30n, u)),
    UFH(U32.is_lt(3, n), t, S, 3, 3n, {==}, X, n, prior, {==}, {==}))

def UF2(+t: Arr.D.BT, +u: Word(30n), +n: U32, +prior: U32) -> {Crc.CV(t, U32{WCon{False{}, WCon{True{}, u}}}, n, prior) == U32.xor(Crc.m2.c(L.pm(U32.to_nat(n), t, Crc.mm(U32.xor(prior, 4294967295), U32{WCon{False{}, WCon{True{}, u}}}))), 4294967295) : U32}:
  +S = u2(False{}, True{}, u)
  +X = Word.adc(30n, Word.adc(30n, u, Word.zero(30n), False{}, False{}), Word.zero(30n), False{}, True{})
  Equal.trans(U32, Crc.CV(t, S, n, prior), Crc.m_fg(t, Crc.TT(), S, Crc32.pick(U32.is_lt(2, n), 2, n), n, prior), U32.xor(Crc.m2.c(L.pm(U32.to_nat(n), t, Crc.mm(U32.xor(prior, 4294967295), S))), 4294967295),
    Equal.cong(Word(30n), U32, z => Crc.m_fg(t, Crc.TT(), S, Crc32.pick(U32.is_lt(U32.and(U32.sub(4, U32{WCon{False{}, WCon{True{}, z}}}), 3), n), U32.and(U32.sub(4, U32{WCon{False{}, WCon{True{}, z}}}), 3), n), n, prior), Word.and(30n, u, Word.zero(30n)), Word.zero(30n), L.w.a0(30n, u)),
    UFH(U32.is_lt(2, n), t, S, 2, 2n, {==}, X, n, prior, {==}, {==}))

def UF3(+t: Arr.D.BT, +u: Word(30n), +n: U32, +prior: U32) -> {Crc.CV(t, U32{WCon{True{}, WCon{True{}, u}}}, n, prior) == U32.xor(Crc.m2.c(L.pm(U32.to_nat(n), t, Crc.mm(U32.xor(prior, 4294967295), U32{WCon{True{}, WCon{True{}, u}}}))), 4294967295) : U32}:
  +S = u2(True{}, True{}, u)
  +X = Word.adc(30n, u, Word.zero(30n), False{}, True{})
  Equal.trans(U32, Crc.CV(t, S, n, prior), Crc.m_fg(t, Crc.TT(), S, Crc32.pick(U32.is_lt(1, n), 1, n), n, prior), U32.xor(Crc.m2.c(L.pm(U32.to_nat(n), t, Crc.mm(U32.xor(prior, 4294967295), S))), 4294967295),
    Equal.cong(Word(30n), U32, z => Crc.m_fg(t, Crc.TT(), S, Crc32.pick(U32.is_lt(U32.and(U32.sub(4, U32{WCon{True{}, WCon{True{}, z}}}), 3), n), U32.and(U32.sub(4, U32{WCon{True{}, WCon{True{}, z}}}), 3), n), n, prior), Word.and(30n, u, Word.zero(30n)), Word.zero(30n), L.w.a0(30n, u)),
    UFH(U32.is_lt(1, n), t, S, 1, 1n, {==}, X, n, prior, {==}, {==}))

def UF.f(b1: Bool, +t: Arr.D.BT, +u: Word(30n), +n: U32, +prior: U32) -> {Crc.CV(t, U32{WCon{False{}, WCon{b1, u}}}, n, prior) == U32.xor(Crc.m2.c(L.pm(U32.to_nat(n), t, Crc.mm(U32.xor(prior, 4294967295), U32{WCon{False{}, WCon{b1, u}}}))), 4294967295) : U32}:
  match b1:
    case False{}:
      F.FASTA(t, u, n, prior)
    case True{}:
      UF2(t, u, n, prior)

def UF.t(b1: Bool, +t: Arr.D.BT, +u: Word(30n), +n: U32, +prior: U32) -> {Crc.CV(t, U32{WCon{True{}, WCon{b1, u}}}, n, prior) == U32.xor(Crc.m2.c(L.pm(U32.to_nat(n), t, Crc.mm(U32.xor(prior, 4294967295), U32{WCon{True{}, WCon{b1, u}}}))), 4294967295) : U32}:
  match b1:
    case False{}:
      UF1(t, u, n, prior)
    case True{}:
      UF3(t, u, n, prior)

def UF.b(b0: Bool, +b1: Bool, +t: Arr.D.BT, +u: Word(30n), +n: U32, +prior: U32) -> {Crc.CV(t, U32{WCon{b0, WCon{b1, u}}}, n, prior) == U32.xor(Crc.m2.c(L.pm(U32.to_nat(n), t, Crc.mm(U32.xor(prior, 4294967295), U32{WCon{b0, WCon{b1, u}}}))), 4294967295) : U32}:
  match b0:
    case False{}:
      UF.f(b1, t, u, n, prior)
    case True{}:
      UF.t(b1, t, u, n, prior)

# Exported: Crc32.fast's model from any start is pure's fold
def UFA(+t: Arr.D.BT, S: U32, +n: U32, +prior: U32) -> {Crc.CV(t, S, n, prior) == U32.xor(Crc.m2.c(L.pm(U32.to_nat(n), t, Crc.mm(U32.xor(prior, 4294967295), S))), 4294967295) : U32}:
  match S:
    case U32{w}:
      match w:
        case WCon{b0, w1}:
          match w1:
            case WCon{b1, u}:
              UF.b(b0, b1, t, u, n, prior)

# Exported: crcp's SEG from any start s = |acc|: fast over the bytes A
# packed after acc, n = |A| of them, after prior, is list(prior, A)
def USEG(+E: Nat, +hd: {Nat.is_lt(E, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+E, 32n) == True{} : Bool}, +acc: List<&2, U32>, +A: List<&2, U32>, +hb: {Nat.is_lt(Nat.add(Pk.lenn(acc), Pk.lenn(A)), Lk.Bd(E)) == True{} : Bool}, +s: U32, +hs: {U32.to_nat(s) == Pk.lenn(acc) : Nat}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(A) : Nat}, +prior: U32)
    -> {Crc32.fast(Arr.AR.toArr(Pk.packr(E, Lk.rev_onto(A, acc))), s, n, prior) == (Arr.AR.toArr(Pk.packr(E, Lk.rev_onto(A, acc))), Crc32.list(prior, A)) : Array<U32> & U32}:
  -P = Array<U32> & U32
  +t = Pk.packr(E, Lk.rev_onto(A, acc))
  +cc = U32.xor(prior, 4294967295)
  +Bd = Lk.Bd(E)
  +hl = Equal.trans(Bool, Nat.is_lt(Pk.lenn(Lk.rev_onto(A, acc)), Bd), Nat.is_lt(Nat.add(Pk.lenn(acc), Pk.lenn(A)), Bd), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, Bd), Pk.lenn(Lk.rev_onto(A, acc)), Nat.add(Pk.lenn(acc), Pk.lenn(A)),
      Equal.trans(Nat, Pk.lenn(Lk.rev_onto(A, acc)), Nat.add(Pk.lenn(A), Pk.lenn(acc)), Nat.add(Pk.lenn(acc), Pk.lenn(A)), Lk.ro.len(A, acc), Arr.C4.Nat.add_comm(Pk.lenn(A), Pk.lenn(acc)))),
    hb)
  +pma = Cp.PMA(Pk.lenn(A), E, hd, h2, A, acc, cc, s, 0n, Pk.lenn(acc), F.ADD0(Pk.lenn(acc)), hs, hb, hl)
  +V0 = U32.xor(Crc.m2.c(L.pm(U32.to_nat(n), t, Crc.mm(cc, s))), 4294967295)
  +V1 = U32.xor(Crc.m2.c(L.pm(Pk.lenn(A), t, Crc.mm(cc, s))), 4294967295)
  +V2 = U32.xor(Cp.cl(cc, Cp.sub(A, 0n, Pk.lenn(A))), 4294967295)
  +V3 = U32.xor(Cp.cl(cc, BL.bytes(A)), 4294967295)
  +V4 = U32.xor(Cp.clm(cc, A), 4294967295)
  +ev = Equal.trans(U32, Crc.CV(t, s, n, prior), V0, V4, UFA(t, s, n, prior),
    Equal.trans(U32, V0, V1, V4, Equal.cong(Nat, U32, z => U32.xor(Crc.m2.c(L.pm(z, t, Crc.mm(cc, s))), 4294967295), U32.to_nat(n), Pk.lenn(A), hn),
      Equal.trans(U32, V1, V2, V4, Equal.cong(U32, U32, z => U32.xor(z, 4294967295), Crc.m2.c(L.pm(Pk.lenn(A), t, Crc.mm(cc, s))), Cp.cl(cc, Cp.sub(A, 0n, Pk.lenn(A))), pma),
        Equal.trans(U32, V2, V3, V4, Equal.cong(List<&2, U32>, U32, z => U32.xor(Cp.cl(cc, z), 4294967295), Cp.sub(A, 0n, Pk.lenn(A)), BL.bytes(A), Cp.SUBB(A)),
          Equal.cong(U32, U32, z => U32.xor(z, 4294967295), Cp.cl(cc, BL.bytes(A)), Cp.clm(cc, A), Cp.CLB(A, cc))))))
  +V5 = Crc32.list(prior, A)
  Equal.trans(P, Crc32.fast(Arr.AR.toArr(t), s, n, prior), (Arr.AR.toArr(t), V4), (Arr.AR.toArr(t), V5),
    Equal.trans(P, Crc32.fast(Arr.AR.toArr(t), s, n, prior), (Arr.AR.toArr(t), Crc.CV(t, s, n, prior)), (Arr.AR.toArr(t), V4), Cj.fast.ok(t, s, n, prior), Equal.cong(U32, P, z => (Arr.AR.toArr(t), z), Crc.CV(t, s, n, prior), V4, ev)),
    Equal.cong(U32, P, z => (Arr.AR.toArr(t), z), V4, V5, Cp.LST(prior, A)))
