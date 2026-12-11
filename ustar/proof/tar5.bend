# tar laws, part 5: header_at on the packed archive, the pieces others
# use: the trailer (HDR0: zero words WZ, HZ.t), a byte at an offset (BYT,
# SPXh), the checksum sums (sumP, sumI, SPE, SIA, HKL), range (RNG) and
# the padding's quarter (PADq).
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ./tar2.bend as T2
import ./tar3.bend as T3
import ./tar4.bend as T4
import ../tar.bend as T
import ../ustar.bend as Ustar
import ../../u64/u64.bend as U64
import ../../byte-words/words.bend as UW
import ../../byte-words/lists.bend as BL
import ../../proof-kit/nat.bend as Nt

# Members as Data
# ---------------

# Arithmetic
# ----------

def sh(k: Nat, +L: Nat, +i: Nat) -> {Nat.add(k, Nat.add(L, i)) == Nat.add(L, Nat.add(k, i)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+q):
      Equal.trans(Nat, 1n+Nat.add(q, Nat.add(L, i)), 1n+Nat.add(L, Nat.add(q, i)), Nat.add(L, 1n+Nat.add(q, i)),
        Equal.cong(Nat, Nat, z => 1n+z, Nat.add(q, Nat.add(L, i)), Nat.add(L, Nat.add(q, i)), sh(q, L, i)),
        Equal.sym(Nat, Nat.add(L, 1n+Nat.add(q, i)), 1n+Nat.add(L, Nat.add(q, i)), Arr.C4.Nat.add_succ(L, Nat.add(q, i))))

def dd.lt(+X: Nat, +Y: Nat, +h: {Nat.is_lt(Nat.double(Nat.double(X)), Nat.double(Nat.double(Y))) == True{} : Bool}) -> {Nat.is_lt(X, Y) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(X, Y), Nat.is_lt(Nat.double(Nat.double(X)), Nat.double(Nat.double(Y))), True{},
    Equal.sym(Bool, Nat.is_lt(Nat.double(Nat.double(X)), Nat.double(Nat.double(Y))), Nat.is_lt(X, Y),
      Equal.trans(Bool, Nat.is_lt(Nat.double(Nat.double(X)), Nat.double(Nat.double(Y))), Nat.is_lt(Nat.double(X), Nat.double(Y)), Nat.is_lt(X, Y), Arr.BP.dbl.lt(Nat.double(X), Nat.double(Y)), Arr.BP.dbl.lt(X, Y))),
    h)

def cge(c: Cmp, +h: {Cmp.is_lt(c) == True{} : Bool}) -> {Cmp.is_ge(c) == False{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      Arr.C1.Bool.clash.ft({Cmp.is_ge(EQ{}) == False{} : Bool}, h)
    case GT{}:
      Arr.C1.Bool.clash.ft({Cmp.is_ge(GT{}) == False{} : Bool}, h)

def uge(+a: U32, +b: U32, +h: {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}) -> {U32.is_ge(a, b) == False{} : Bool}:
  Equal.trans(Bool, Cmp.is_ge(U32.cmp(a, b)), Cmp.is_ge(Nat.cmp(U32.to_nat(a), U32.to_nat(b))), False{},
    Equal.cong(Cmp, Bool, x => Cmp.is_ge(x), U32.cmp(a, b), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), Equal.sym(Cmp, Nat.cmp(U32.to_nat(a), U32.to_nat(b)), U32.cmp(a, b), Arr.BP.U.cmp(a, b))),
    cge(Nat.cmp(U32.to_nat(a), U32.to_nat(b)), h))

# off + 512 is not past n
def geb(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +off: U32, +n: U32, +L: Nat, +N: Nat, +hoff: {U32.to_nat(off) == L : Nat}, +hn: {U32.to_nat(n) == N : Nat}, +hN: {Nat.is_lt(1n+N, Lk.Bd(d)) == True{} : Bool}, +hM: {Nat.is_lt(Nat.add(L, 512n), 1n+N) == True{} : Bool}) -> {U32.is_ge((off + 512 : U32), (n + 1 : U32)) == False{} : Bool}:
  uge((off + 512 : U32), (n + 1 : U32), Nt.lt.sub(U32.to_nat((off + 512 : U32)), Nat.add(L, 512n), U32.to_nat((n + 1 : U32)), Lk.uadd(d, h2, off, 512, L, 512n, hoff, {==}, Nt.ltB(Nat.add(L, 512n), N, Lk.Bd(d), hM, Pk.lt.pred(N, Lk.Bd(d), hN))),
    Nt.lt.sub2(Nat.add(L, 512n), U32.to_nat((n + 1 : U32)), 1n+N, Lk.succ.ok(d, h2, n, N, hn, hN), hM)))

# off >> 2 is the word index
def qoff(+off: U32, +L: Nat, +Q: Nat, +hoff: {U32.to_nat(off) == L : Nat}, +hQ: {Nat.double(Nat.double(Q)) == L : Nat}) -> {U32.to_nat((off >> 2n : U32)) == Q : Nat}:
  Equal.trans(Nat, U32.to_nat(U32.shrn(off, 2n)), Pk.q4(U32.to_nat(off)), Q, Pk.idx.q(off),
    Equal.trans(Nat, Pk.q4(U32.to_nat(off)), Pk.q4(Nat.double(Nat.double(Q))), Q, Equal.cong(Nat, Nat, z => Pk.q4(z), U32.to_nat(off), Nat.double(Nat.double(Q)), Equal.trans(Nat, U32.to_nat(off), L, Nat.double(Nat.double(Q)), hoff, Equal.sym(Nat, Nat.double(Nat.double(Q)), L, hQ))), Pk.q4.c0(Q)))

# the header's 128 words fit
def hzb(+d: Nat, +L: Nat, +Q: Nat, +hQ: {Nat.double(Nat.double(Q)) == L : Nat}, +hB: {Nat.is_lt(Nat.add(L, 512n), Lk.Bd(d)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Q, 128n), Arr.AR.P2(d)) == True{} : Bool}:
  dd.lt(Nat.add(Q, 128n), Arr.AR.P2(d), Nt.lt.sub(Nat.double(Nat.double(Nat.add(Q, 128n))), Nat.add(L, 512n), Lk.Bd(d),
    Equal.trans(Nat, Nat.double(Nat.double(Nat.add(Q, 128n))), Nat.add(Nat.double(Nat.double(Q)), 512n), Nat.add(L, 512n), Nt.DDA(Q, 128n), Equal.cong(Nat, Nat, z => Nat.add(z, 512n), Nat.double(Nat.double(Q)), L, hQ)), hB))

# Lists
# -----

# Reads at the list level
# -----------------------

def SPXh(+xs: List<&2, U32>, +pre: List<&2, U32>, +Z: List<&2, U32>, +hx: {xs == BL.app(pre, Z) : List<&2, U32>}, +i: Nat) -> {Pk.Sp(Lk.rev_onto(xs, []), Nat.add(Pk.lenn(pre), i)) == Lk.at(Z, i) : U32}:
  Equal.trans(U32, Pk.Sp(Lk.rev_onto(xs, []), Nat.add(Pk.lenn(pre), i)), Pk.Sp(Lk.rev_onto(BL.app(pre, Z), []), Nat.add(Pk.lenn(pre), i)), Lk.at(Z, i),
    Equal.cong(List<&2, U32>, U32, l => Pk.Sp(Lk.rev_onto(l, []), Nat.add(Pk.lenn(pre), i)), xs, BL.app(pre, Z), hx),
    Lk.SPX(pre, Z, i))

def BYT(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +Z: List<&2, U32>, +hx: {xs == BL.app(pre, Z) : List<&2, U32>}, +i: Nat, +hq: {Nat.is_lt(Pk.q4(Nat.add(Pk.lenn(pre), i)), Arr.AR.P2(d)) == True{} : Bool}) -> {Pk.M.byte(d, Pk.packr(d, Lk.rev_onto(xs, [])), Nat.add(Pk.lenn(pre), i)) == Lk.at(Z, i) : U32}:
  Equal.trans(U32, Pk.M.byte(d, Pk.packr(d, Lk.rev_onto(xs, [])), Nat.add(Pk.lenn(pre), i)), Pk.Sp(Lk.rev_onto(xs, []), Nat.add(Pk.lenn(pre), i)), Lk.at(Z, i), Pk.Read(d, Lk.rev_onto(xs, []), Nat.add(Pk.lenn(pre), i), hq, hl), SPXh(xs, pre, Z, hx, i))

# The trailer
# -----------

# byte r of a word in the zeros
def wzr(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +K: Nat, +hx: {xs == BL.app(pre, BL.zeros(K)) : List<&2, U32>}, +Q: Nat, +i: Nat, +hQ: {Nat.double(Nat.double(Q)) == Nat.add(Pk.lenn(pre), i) : Nat}, +hq: {Nat.is_lt(Q, Arr.AR.P2(d)) == True{} : Bool}, +r: Nat, +eq4: {Pk.q4(Nat.add(r, Nat.double(Nat.double(Q)))) == Q : Nat}, +er4: {Pk.r4(Nat.add(r, Nat.double(Nat.double(Q)))) == r : Nat}) -> {U32.and(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, Lk.rev_onto(xs, [])), Q), U32.to_nat(U32.shln(Pk.c4(r), 3n))), 255) == 0 : U32}:
  +k = Nat.add(r, Nat.double(Nat.double(Q)))
  +L = Pk.lenn(pre)
  +j = Nat.add(r, i)
  +pos = Equal.trans(Nat, k, Nat.add(r, Nat.add(L, i)), Nat.add(L, j), Equal.cong(Nat, Nat, z => Nat.add(r, z), Nat.double(Nat.double(Q)), Nat.add(L, i), hQ), sh(r, L, i))
  +hq4 = Nt.lt.sub(Pk.q4(Nat.add(L, j)), Q, Arr.AR.P2(d), Equal.trans(Nat, Pk.q4(Nat.add(L, j)), Pk.q4(k), Q, Equal.cong(Nat, Nat, z => Pk.q4(z), Nat.add(L, j), k, Equal.sym(Nat, k, Nat.add(L, j), pos)), eq4), hq)
  Equal.trans(U32, U32.and(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, Lk.rev_onto(xs, [])), Q), U32.to_nat(U32.shln(Pk.c4(r), 3n))), 255), Pk.M.byte(d, Pk.packr(d, Lk.rev_onto(xs, [])), k), 0, Equal.sym(U32, Pk.M.byte(d, Pk.packr(d, Lk.rev_onto(xs, [])), k), U32.and(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, Lk.rev_onto(xs, [])), Q), U32.to_nat(U32.shln(Pk.c4(r), 3n))), 255), T4.mb.eq(d, Pk.packr(d, Lk.rev_onto(xs, [])), k, Q, r, eq4, er4)),
    Equal.trans(U32, Pk.M.byte(d, Pk.packr(d, Lk.rev_onto(xs, [])), k), Pk.M.byte(d, Pk.packr(d, Lk.rev_onto(xs, [])), Nat.add(L, j)), 0, Equal.cong(Nat, U32, z => Pk.M.byte(d, Pk.packr(d, Lk.rev_onto(xs, [])), z), k, Nat.add(L, j), pos),
      Equal.trans(U32, Pk.M.byte(d, Pk.packr(d, Lk.rev_onto(xs, [])), Nat.add(L, j)), Lk.at(BL.zeros(K), j), 0, BYT(d, hd, h2, xs, hl, pre, BL.zeros(K), hx, j, hq4), T3.at.zeros(K, j))))

# a word in the zeros is zero
def WZ(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +K: Nat, +hx: {xs == BL.app(pre, BL.zeros(K)) : List<&2, U32>}, +Q: Nat, +i: Nat, +hQ: {Nat.double(Nat.double(Q)) == Nat.add(Pk.lenn(pre), i) : Nat}, +hq: {Nat.is_lt(Q, Arr.AR.P2(d)) == True{} : Bool}) -> {Arr.AR.A.at(d, Pk.packr(d, Lk.rev_onto(xs, [])), Q) == 0 : U32}:
  T4.WZ4(Arr.AR.A.at(d, Pk.packr(d, Lk.rev_onto(xs, [])), Q),
    wzr(d, hd, h2, xs, hl, pre, K, hx, Q, i, hQ, hq, 0n, Pk.q4.c0(Q), Pk.r4.c0(Q)),
    wzr(d, hd, h2, xs, hl, pre, K, hx, Q, i, hQ, hq, 1n, Pk.q4.c1(Q), Pk.r4.c1(Q)),
    wzr(d, hd, h2, xs, hl, pre, K, hx, Q, i, hQ, hq, 2n, Pk.q4.c2(Q), Pk.r4.c2(Q)),
    wzr(d, hd, h2, xs, hl, pre, K, hx, Q, i, hQ, hq, 3n, Pk.q4.c3(Q), Pk.r4.c3(Q)))

# hz_loop over zeros stays True
def HZ.t(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +K: Nat, +hx: {xs == BL.app(pre, BL.zeros(K)) : List<&2, U32>}, k: Nat, +Q: Nat, +i: Nat, +hQ: {Nat.double(Nat.double(Q)) == Nat.add(Pk.lenn(pre), i) : Nat}, +hb: {Nat.is_lt(Nat.add(Q, k), Arr.AR.P2(d)) == True{} : Bool}) -> {T4.HZm(d, Pk.packr(d, Lk.rev_onto(xs, [])), k, True{}, Q) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +hq = Nt.ab.p(Q, p, Arr.AR.P2(d), hb)
      +hQ2 = Equal.trans(Nat, Nat.double(Nat.double(1n+Q)), Nat.add(4n, Nat.add(Pk.lenn(pre), i)), Nat.add(Pk.lenn(pre), Nat.add(4n, i)), Equal.cong(Nat, Nat, z => Nat.add(4n, z), Nat.double(Nat.double(Q)), Nat.add(Pk.lenn(pre), i), hQ), sh(4n, Pk.lenn(pre), i))
      %Equal.sym(U32, Arr.AR.A.at(d, Pk.packr(d, Lk.rev_onto(xs, [])), Q), 0, WZ(d, hd, h2, xs, hl, pre, K, hx, Q, i, hQ, hq)) : {T4.HZm(d, Pk.packr(d, Lk.rev_onto(xs, [])), p, Bool.and(True{}, U32.is_eq(_, 0)), 1n+Q) == True{} : Bool}
      HZ.t(d, hd, h2, xs, hl, pre, K, hx, p, 1n+Q, Nat.add(4n, i), hQ2, Nt.ab.lt(Q, p, Arr.AR.P2(d), hb))

# the trailer reads as the end
def HDR0(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +hx: {xs == BL.app(pre, BL.zeros(1024n)) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +Q: Nat, +hQ: {Nat.double(Nat.double(Q)) == Pk.lenn(pre) : Nat}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}) -> {Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}, U64.zero(), 0, off, True{}} : Ustar.Hdr}:
  +L = Pk.lenn(pre)
  +e = Equal.trans(Nat, 1n+Pk.lenn(xs), 1n+Nat.add(L, 1024n), Nat.add(L, 1n+1024n),
    Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(xs), Nat.add(L, 1024n), Equal.trans(Nat, Pk.lenn(xs), Nat.add(L, Pk.lenn(BL.zeros(1024n))), Nat.add(L, 1024n), Lk.lenx(xs, pre, BL.zeros(1024n), hx), Equal.cong(Nat, Nat, z => Nat.add(L, z), Pk.lenn(BL.zeros(1024n)), 1024n, Lk.lenn.zeros(1024n)))),
    Equal.sym(Nat, Nat.add(L, 1n+1024n), 1n+Nat.add(L, 1024n), Arr.C4.Nat.add_succ(L, 1024n)))
  +hM = Nt.lt.sub2(Nat.add(L, 512n), 1n+Pk.lenn(xs), Nat.add(L, 1n+1024n), e, Nt.lt.addl(L, 512n, 1n+1024n, {==}))
  +hB = Nt.ltB(Nat.add(L, 512n), Pk.lenn(xs), Lk.Bd(d), hM, Pk.lt.pred(Pk.lenn(xs), Lk.Bd(d), hN))
  +hQ0 = Equal.trans(Nat, Nat.double(Nat.double(Q)), L, Nat.add(L, 0n), hQ, Equal.sym(Nat, Nat.add(L, 0n), L, Arr.C4.Nat.add_zero(L)))
  %Equal.sym(Bool, U32.is_ge((off + 512 : U32), (n + 1 : U32)), False{}, geb(d, h2, off, n, L, Pk.lenn(xs), hoff, hn, hN, hM)) : {Ustar.hdr_go(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, _) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}, U64.zero(), 0, off, True{}} : Ustar.Hdr}
  %Equal.sym(Ustar.Hz, Ustar.hz_loop(128n, Ustar.Hz{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), True{}}, (off >> 2n : U32)), Ustar.Hz{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), T4.HZm(d, Pk.packr(d, Lk.rev_onto(xs, [])), 128n, True{}, Q)}, T4.HZL(d, hd, h2, Lk.rev_onto(xs, []), 128n, True{}, (off >> 2n : U32), Q, qoff(off, L, Q, hoff, hQ), hzb(d, L, Q, hQ, hB))) : {Ustar.hdr_live(Ustar.hz_of(_), off) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}, U64.zero(), 0, off, True{}} : Ustar.Hdr}
  %Equal.sym(Bool, T4.HZm(d, Pk.packr(d, Lk.rev_onto(xs, [])), 128n, True{}, Q), True{}, HZ.t(d, hd, h2, xs, hl, pre, 1024n, hx, 128n, Q, 0n, hQ0, hzb(d, L, Q, hQ, hB))) : {Ustar.hdr_live(Ustar.hz_of(Ustar.Hz{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), _}), off) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}, U64.zero(), 0, off, True{}} : Ustar.Hdr}
  {==}

# A member's header
# -----------------

# The checksum
# ------------
# hdr_live sums the header's bytes but the checksum field's (hk_loop over
# 0..147 and 156..511, eight spaces for the field): on the packed archive
# that is sumP over the list (HKL), sumI over the member's bytes (SPE,
# SIA), and ssum over the header's strings (SUMc), which is the sum
# header_t writes in the field (ck.SUM). The field reads back as that
# octal (E.ck.t), so sum_ok holds.

def sumP(k: Nat, +rs: List<&2, U32>, +P: Nat, +s: U32) -> U32:
  match k:
    case 0n:
      s
    case 1n+p:
      sumP(p, rs, 1n+P, (s + Pk.Sp(rs, P) : U32))

def HKL(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, k: Nat, +P: Nat, +s: U32, +j: U32, +hj: {U32.to_nat(j) == P : Nat}, +hb: {Nat.is_lt(Nat.add(P, k), Lk.Bd(d)) == True{} : Bool}) -> {Ustar.hk_loop(k, Ustar.Hk{Arr.AR.toArr(Pk.packr(d, rs)), s}, j) == Ustar.Hk{Arr.AR.toArr(Pk.packr(d, rs)), sumP(k, rs, P, s)} : Ustar.Hk}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +B = Lk.Bd(d)
      +v = Pk.Sp(rs, P)
      Equal.trans(Ustar.Hk, Ustar.hk_loop(p, Ustar.hk_add(UW.byte_at(Arr.AR.toArr(Pk.packr(d, rs)), j), s), (j + 1 : U32)), Ustar.hk_loop(p, Ustar.hk_add((Arr.AR.toArr(Pk.packr(d, rs)), v), s), (j + 1 : U32)), Ustar.Hk{Arr.AR.toArr(Pk.packr(d, rs)), sumP(p, rs, 1n+P, (s + v : U32))},
        Equal.cong(Array<U32> & U32, Ustar.Hk, r => Ustar.hk_loop(p, Ustar.hk_add(r, s), (j + 1 : U32)), UW.byte_at(Arr.AR.toArr(Pk.packr(d, rs)), j), (Arr.AR.toArr(Pk.packr(d, rs)), v), T4.RDU(d, hd, rs, hl, j, P, hj, Nt.ab.p(P, p, B, hb))),
        HKL(d, hd, h2, rs, hl, p, 1n+P, (s + v : U32), (j + 1 : U32), Lk.succ.ok(d, h2, j, P, hj, Nt.ab.s(P, p, B, hb)), Nt.ab.lt(P, p, B, hb)))

def sumI(k: Nat, +zs: List<&2, U32>, +i: Nat, +s: U32) -> U32:
  match k:
    case 0n:
      s
    case 1n+p:
      sumI(p, zs, 1n+i, (s + Lk.at(zs, i) : U32))

def SPE(k: Nat, +pre: List<&2, U32>, +zs: List<&2, U32>, +i: Nat, +s: U32) -> {sumP(k, Lk.rev_onto(BL.app(pre, zs), []), Nat.add(Pk.lenn(pre), i), s) == sumI(k, zs, i, s) : U32}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +RS = Lk.rev_onto(BL.app(pre, zs), [])
      +X = Nat.add(Pk.lenn(pre), i)
      +v = Lk.at(zs, i)
      Equal.trans(U32, sumP(p, RS, 1n+X, (s + Pk.Sp(RS, X) : U32)), sumP(p, RS, 1n+X, (s + v : U32)), sumI(p, zs, 1n+i, (s + v : U32)),
        Equal.cong(U32, U32, z => sumP(p, RS, 1n+X, (s + z : U32)), Pk.Sp(RS, X), v, Lk.SPX(pre, zs, i)),
        Equal.trans(U32, sumP(p, RS, 1n+X, (s + v : U32)), sumP(p, RS, Nat.add(Pk.lenn(pre), 1n+i), (s + v : U32)), sumI(p, zs, 1n+i, (s + v : U32)),
          Equal.cong(Nat, U32, z => sumP(p, RS, z, (s + v : U32)), 1n+X, Nat.add(Pk.lenn(pre), 1n+i), Equal.sym(Nat, Nat.add(Pk.lenn(pre), 1n+i), 1n+X, Arr.C4.Nat.add_succ(Pk.lenn(pre), i))),
          SPE(p, pre, zs, 1n+i, (s + v : U32))))

def SIA(k: Nat, +X: List<&2, U32>, +Y: List<&2, U32>, +i: Nat, +s: U32) -> {sumI(k, BL.app(X, Y), Nat.add(Pk.lenn(X), i), s) == sumI(k, Y, i, s) : U32}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +Z = BL.app(X, Y)
      +X0 = Nat.add(Pk.lenn(X), i)
      +v = Lk.at(Y, i)
      Equal.trans(U32, sumI(p, Z, 1n+X0, (s + Lk.at(Z, X0) : U32)), sumI(p, Z, 1n+X0, (s + v : U32)), sumI(p, Y, 1n+i, (s + v : U32)),
        Equal.cong(U32, U32, z => sumI(p, Z, 1n+X0, (s + z : U32)), Lk.at(Z, X0), v, T3.at.app(X, Y, i)),
        Equal.trans(U32, sumI(p, Z, 1n+X0, (s + v : U32)), sumI(p, Z, Nat.add(Pk.lenn(X), 1n+i), (s + v : U32)), sumI(p, Y, 1n+i, (s + v : U32)),
          Equal.cong(Nat, U32, z => sumI(p, Z, z, (s + v : U32)), 1n+X0, Nat.add(Pk.lenn(X), 1n+i), Equal.sym(Nat, Nat.add(Pk.lenn(X), 1n+i), 1n+X0, Arr.C4.Nat.add_succ(Pk.lenn(X), i))),
          SIA(p, X, Y, 1n+i, (s + v : U32))))

# The checksum steps over variables: A..D stand for the header's pieces
# (C1, the size field, the first 12 bytes of C2t, the checksum field O, the
# rest of C2t), so no conversion here evaluates them; ck.* instantiate.

# A member's data
# ---------------

def rng.k(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre2: List<&2, U32>, +data: List<&2, U32>, +post: List<&2, U32>, +hx2: {xs == BL.app(pre2, BL.app(data, post)) : List<&2, U32>}, +start: U32, +hst: {U32.to_nat(start) == Pk.lenn(pre2) : Nat}, +sz: U32, +hsz: {U32.to_nat(sz) == Pk.lenn(data) : Nat}, +hbd: {BL.bytes_ok(data) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(Pk.lenn(pre2), Pk.lenn(data)), Lk.Bd(d)) == True{} : Bool}, K: Nat, +hK: {Pk.lenn(data) == K : Nat}) -> {T.range(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), start, sz) == (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), data) : Array<U32> & List<&2, U32>}:
  match K:
    case 0n:
      +ed = Equal.trans(List<&2, U32>, [], Lk.URz(BL.app(data, post), Pk.lenn(data), []), data, Equal.sym(List<&2, U32>, Lk.URz(BL.app(data, post), Pk.lenn(data), []), Lk.URz(BL.app(data, post), 0n, []), Equal.cong(Nat, List<&2, U32>, k => Lk.URz(BL.app(data, post), k, []), Pk.lenn(data), 0n, hK)), Lk.URD(data, post, hbd))
      Equal.trans(Array<U32> & List<&2, U32>, BL.unpack_go(U32.to_nat(sz), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), []), (start + sz - 1 : U32)), BL.unpack_go(0n, (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), []), (start + sz - 1 : U32)), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), data),
        Equal.cong(Nat, Array<U32> & List<&2, U32>, k => BL.unpack_go(k, (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), []), (start + sz - 1 : U32)), U32.to_nat(sz), 0n, Equal.trans(Nat, U32.to_nat(sz), Pk.lenn(data), 0n, hsz, hK)),
        Equal.cong(List<&2, U32>, Array<U32> & List<&2, U32>, l => (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), l), [], data, ed))
    case 1n+(+p):
      +P = Pk.lenn(pre2)
      +e1 = Equal.trans(Nat, U32.to_nat(sz), Pk.lenn(data), 1n+p, hsz, hK)
      +hb1 = Nt.lt.sub(Nat.add(P, 1n+p), Nat.add(P, Pk.lenn(data)), Lk.Bd(d), Equal.cong(Nat, Nat, z => Nat.add(P, z), 1n+p, Pk.lenn(data), Equal.sym(Nat, Pk.lenn(data), 1n+p, hK)), hb)
      +hs1 = Lk.uadd(d, h2, start, sz, P, 1n+p, hst, e1, hb1)
      +hj = Lk.dec.ok((start + sz : U32), Nat.add(P, p), Equal.trans(Nat, U32.to_nat((start + sz : U32)), Nat.add(P, 1n+p), 1n+Nat.add(P, p), hs1, Arr.C4.Nat.add_succ(P, p)))
      +R0 = Lk.rev_onto(BL.app(pre2, BL.app(data, post)), [])
      Equal.trans(Array<U32> & List<&2, U32>, BL.unpack_go(U32.to_nat(sz), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), []), (start + sz - 1 : U32)), BL.unpack_go(1n+p, (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), []), (start + sz - 1 : U32)), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), data),
        Equal.cong(Nat, Array<U32> & List<&2, U32>, k => BL.unpack_go(k, (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), []), (start + sz - 1 : U32)), U32.to_nat(sz), 1n+p, e1),
        Equal.trans(Array<U32> & List<&2, U32>, BL.unpack_go(1n+p, (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), []), (start + sz - 1 : U32)), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Lk.URp(Lk.rev_onto(xs, []), 1n+p, P, [])), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), data),
          T4.UGR(d, hd, Lk.rev_onto(xs, []), hl, P, p, [], (start + sz - 1 : U32), hj, Pk.lt.pred(Nat.add(P, p), Lk.Bd(d), Nt.ab.lt(P, p, Lk.Bd(d), hb1))),
          Equal.cong(List<&2, U32>, Array<U32> & List<&2, U32>, l => (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), l), Lk.URp(Lk.rev_onto(xs, []), 1n+p, P, []), data,
            Equal.trans(List<&2, U32>, Lk.URp(Lk.rev_onto(xs, []), 1n+p, P, []), Lk.URp(R0, 1n+p, P, []), data, Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.URp(Lk.rev_onto(l, []), 1n+p, P, []), xs, BL.app(pre2, BL.app(data, post)), hx2),
              Equal.trans(List<&2, U32>, Lk.URp(R0, 1n+p, P, []), Lk.URz(BL.app(data, post), 1n+p, []), data, Lk.URE(pre2, BL.app(data, post), 1n+p, []),
                Equal.trans(List<&2, U32>, Lk.URz(BL.app(data, post), 1n+p, []), Lk.URz(BL.app(data, post), Pk.lenn(data), []), data, Equal.cong(Nat, List<&2, U32>, k => Lk.URz(BL.app(data, post), k, []), 1n+p, Pk.lenn(data), Equal.sym(Nat, Pk.lenn(data), 1n+p, hK)), Lk.URD(data, post, hbd)))))))

def RNG(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre2: List<&2, U32>, +data: List<&2, U32>, +post: List<&2, U32>, +hx2: {xs == BL.app(pre2, BL.app(data, post)) : List<&2, U32>}, +start: U32, +hst: {U32.to_nat(start) == Pk.lenn(pre2) : Nat}, +sz: U32, +hsz: {U32.to_nat(sz) == Pk.lenn(data) : Nat}, +hbd: {BL.bytes_ok(data) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(Pk.lenn(pre2), Pk.lenn(data)), Lk.Bd(d)) == True{} : Bool}) -> {T.range(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), start, sz) == (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), data) : Array<U32> & List<&2, U32>}:
  rng.k(d, hd, h2, xs, hl, pre2, data, post, hx2, start, hst, sz, hsz, hbd, hb, Pk.lenn(data), {==})

# One member
# ----------

def padq.h(+n: U32, s: Sigma<&2, &2, Nat, z => {Nat.add(U32.to_nat(n), U32.to_nat(Ustar.pad32(n))) == T2.ddN(z) : Nat}>) -> {Nat.double(Nat.double(Pk.q4(Nat.add(U32.to_nat(n), U32.to_nat(Ustar.pad32(n)))))) == Nat.add(U32.to_nat(n), U32.to_nat(Ustar.pad32(n))) : Nat}:
  match s:
    case (+z, +e):
      +X = Nat.add(U32.to_nat(n), U32.to_nat(Ustar.pad32(n)))
      Equal.trans(Nat, Nat.double(Nat.double(Pk.q4(X))), Nat.double(Nat.double(Pk.q4(T2.ddN(z)))), X,
        Equal.cong(Nat, Nat, y => Nat.double(Nat.double(Pk.q4(y))), X, T2.ddN(z), e),
        Equal.trans(Nat, Nat.double(Nat.double(Pk.q4(T2.ddN(z)))), T2.ddN(z), X, Equal.cong(Nat, Nat, y => Nat.double(Nat.double(y)), Pk.q4(T2.ddN(z)), z, Pk.q4.c0(z)), Equal.sym(Nat, X, T2.ddN(z), e)))

# a size plus its padding, as a multiple of 4
def PADq(+n: U32) -> {Nat.double(Nat.double(Pk.q4(Nat.add(U32.to_nat(n), U32.to_nat(Ustar.pad32(n)))))) == Nat.add(U32.to_nat(n), U32.to_nat(Ustar.pad32(n))) : Nat}:
  padq.h(n, T2.PAD(n))

# The walk
# --------

# The laws
# --------
