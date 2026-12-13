# Reading in a window (LAWS.bend's read_end_at; read_head's pieces): over
# any array toArr(t) whose first |xs| bytes are xs (wb.bend), a run of
# characters (RDS) and the trailer (HDR0 over zero words WZ, HZ.t);
# READ_END is read_end_at's statement.
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL
import ../ustar.bend as Ustar
import ../../u64/u64.bend as U64
import ./tar3.bend as T3
import ./tar4.bend as T4
import ./tar5.bend as T5
import ./px.bend as PX
import ./head.bend as Hd
import ./wb.bend as WB



def in512(+L: Nat, +a: Nat, +X: Nat, +ha: {Nat.is_lt(a, 512n) == True{} : Bool}, +hM: {Nat.is_lt(Nat.add(L, 512n), 1n+X) == True{} : Bool}) -> {Nat.is_lt(Nat.add(L, a), X) == True{} : Bool}:
  Nt.ltB(1n+Nat.add(L, a), Nat.add(L, 512n), 1n+X, Nt.lt.addl(L, a, 512n, ha), hM)

def UEQ(+a: U32, +b: U32, +N: Nat, +ha: {U32.to_nat(a) == N : Nat}, +hb: {U32.to_nat(b) == N : Nat}) -> {a == b : U32}:
  Equal.trans(U32, a, U32.from_nat(N), b, Equal.sym(U32, U32.from_nat(N), a, Nt.hfl(a, N, ha)), Nt.hfl(b, N, hb))

def SUB512(+x: U32, +X: Nat, +hx: {U32.to_nat(x) == Nat.add(X, 512n) : Nat}) -> {U32.to_nat((x - 512 : U32)) == X : Nat}:
  +hl = Equal.trans(Bool, Nat.is_lt(U32.to_nat(x), U32.to_nat(512)), Nat.is_lt(Nat.add(X, 512n), 512n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(512)), U32.to_nat(x), Nat.add(X, 512n), hx), PX.nlt.add(X, 512n, 512n, {==}))
  Equal.trans(Nat, U32.to_nat((x - 512 : U32)), Nat.sub(U32.to_nat(x), U32.to_nat(512)), X, Arr.BP.U.sub(x, 512, hl),
    Equal.trans(Nat, Nat.sub(U32.to_nat(x), U32.to_nat(512)), Nat.sub(Nat.add(X, 512n), 512n), X, Equal.cong(Nat, Nat, z => Nat.sub(z, 512n), U32.to_nat(x), Nat.add(X, 512n), hx),
      Equal.trans(Nat, Nat.sub(Nat.add(X, 512n), 512n), Nat.sub(Nat.add(512n, X), 512n), X, Equal.cong(Nat, Nat, z => Nat.sub(z, 512n), Nat.add(X, 512n), Nat.add(512n, X), Arr.C4.Nat.add_comm(X, 512n)), Arr.V.Sub.add(512n, X))))

# A member's header
# -----------------

def RDS(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +t: Arr.D.BT, +ht: {WB.WL(t, Pk.lenn(xs), 0n) == xs : List<&2, U32>}, +hw: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +pre2: List<&2, U32>, +S: String, +post: List<&2, U32>, +hx2: {xs == BL.app(pre2, BL.app(BL.str_bytes(S), post)) : List<&2, U32>}, +j: U32, +hj: {U32.to_nat(j) == Pk.lenn(pre2) : Nat}, +k: U32, +hk: {U32.to_nat(k) == String.length(S) : Nat}, +hc: {BL.chars_ok(S) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(Pk.lenn(pre2), String.length(S)), 1n+Pk.lenn(xs)) == True{} : Bool}) -> {Ustar.bytes_str(Arr.AR.toArr(t), j, k) == (Arr.AR.toArr(t), S) : Array<U32> & String}:
  +L = Pk.lenn(pre2)
  +N = String.length(S)
  +Z = BL.app(BL.str_bytes(S), post)
  +e1 = WB.HSL(d, h2, xs, t, ht, hw, N, L, SNil{}, j, hj, hb)
  +e2 = Equal.trans(String, T3.RSp(Lk.rev_onto(xs, []), N, L, SNil{}), T3.RSp(Lk.rev_onto(BL.app(pre2, Z), []), N, L, SNil{}), Ustar.srev(S, SNil{}),
    Equal.cong(List<&2, U32>, String, l => T3.RSp(Lk.rev_onto(l, []), N, L, SNil{}), xs, BL.app(pre2, Z), hx2),
    Equal.trans(String, T3.RSp(Lk.rev_onto(BL.app(pre2, Z), []), N, L, SNil{}), T3.RSp(Lk.rev_onto(BL.app(pre2, Z), []), N, Nat.add(L, 0n), SNil{}), Ustar.srev(S, SNil{}),
      Equal.cong(Nat, String, P => T3.RSp(Lk.rev_onto(BL.app(pre2, Z), []), N, P, SNil{}), L, Nat.add(L, 0n), Equal.sym(Nat, Nat.add(L, 0n), L, Arr.C4.Nat.add_zero(L))),
      Equal.trans(String, T3.RSp(Lk.rev_onto(BL.app(pre2, Z), []), N, Nat.add(L, 0n), SNil{}), T3.RSi(Z, N, 0n, SNil{}), Ustar.srev(S, SNil{}), T3.RSE(pre2, Z, N, 0n, SNil{}), T3.RSs(S, post, SNil{}, hc))))
  +e3 = Equal.trans(Ustar.Hs2, Ustar.hs_loop(N, Ustar.Hs2{Arr.AR.toArr(t), SNil{}}, j), Ustar.Hs2{Arr.AR.toArr(t), T3.RSp(Lk.rev_onto(xs, []), N, L, SNil{})}, Ustar.Hs2{Arr.AR.toArr(t), Ustar.srev(S, SNil{})}, e1, Equal.cong(String, Ustar.Hs2, s => Ustar.Hs2{Arr.AR.toArr(t), s}, T3.RSp(Lk.rev_onto(xs, []), N, L, SNil{}), Ustar.srev(S, SNil{}), e2))
  Equal.trans(Array<U32> & String, Ustar.hs_of(Ustar.hs_loop(U32.to_nat(k), Ustar.Hs2{Arr.AR.toArr(t), SNil{}}, j)), Ustar.hs_of(Ustar.hs_loop(N, Ustar.Hs2{Arr.AR.toArr(t), SNil{}}, j)), (Arr.AR.toArr(t), S),
    Equal.cong(Nat, Array<U32> & String, z => Ustar.hs_of(Ustar.hs_loop(z, Ustar.Hs2{Arr.AR.toArr(t), SNil{}}, j)), U32.to_nat(k), N, hk),
    Equal.trans(Array<U32> & String, Ustar.hs_of(Ustar.hs_loop(N, Ustar.Hs2{Arr.AR.toArr(t), SNil{}}, j)), Ustar.hs_of(Ustar.Hs2{Arr.AR.toArr(t), Ustar.srev(S, SNil{})}), (Arr.AR.toArr(t), S),
      Equal.cong(Ustar.Hs2, Array<U32> & String, h => Ustar.hs_of(h), Ustar.hs_loop(N, Ustar.Hs2{Arr.AR.toArr(t), SNil{}}, j), Ustar.Hs2{Arr.AR.toArr(t), Ustar.srev(S, SNil{})}, e3),
      Equal.cong(String, Array<U32> & String, s => (Arr.AR.toArr(t), s), Ustar.srev(Ustar.srev(S, SNil{}), SNil{}), S, T3.srev2(S))))

# A zero block
# ------------

def at.zr(K: Nat, +R: List<&2, U32>, j: Nat, +hj: {Nat.is_lt(j, K) == True{} : Bool}) -> {Lk.at(BL.app(BL.zeros(K), R), j) == 0 : U32}:
  match K j:
    case 0n k:
      Arr.C1.Bool.clash.ft({Lk.at(BL.app(BL.zeros(0n), R), k) == 0 : U32}, Equal.trans(Bool, False{}, Nat.is_lt(k, 0n), True{}, Equal.sym(Bool, Nat.is_lt(k, 0n), False{}, Arr.V.Lt.no0(k)), hj))
    case 1n+(+p) 0n:
      {==}
    case 1n+(+p) 1n+(+q):
      at.zr(p, R, q, hj)

def inZ(+xs: List<&2, U32>, +pre: List<&2, U32>, +K: Nat, +R: List<&2, U32>, +hx: {xs == BL.app(pre, BL.app(BL.zeros(K), R)) : List<&2, U32>}, +j: Nat, +hj: {Nat.is_lt(j, K) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Pk.lenn(pre), j), Pk.lenn(xs)) == True{} : Bool}:
  +L = Pk.lenn(pre)
  +M = Pk.lenn(R)
  +Z = BL.app(BL.zeros(K), R)
  +e = Equal.trans(Nat, Pk.lenn(xs), Nat.add(L, Pk.lenn(Z)), Nat.add(L, Nat.add(K, M)), Lk.lenx(xs, pre, Z, hx),
    Equal.cong(Nat, Nat, z => Nat.add(L, z), Pk.lenn(Z), Nat.add(K, M), Equal.trans(Nat, Pk.lenn(Z), Nat.add(Pk.lenn(BL.zeros(K)), M), Nat.add(K, M), Lk.lenn.app(BL.zeros(K), R), Equal.cong(Nat, Nat, z => Nat.add(z, M), Pk.lenn(BL.zeros(K)), K, Lk.lenn.zeros(K)))))
  +hjk = Nt.ltB(1n+j, K, 1n+Nat.add(K, M), hj, Nt.le.addr(K, M))
  Nt.lt.sub2(Nat.add(L, j), Pk.lenn(xs), Nat.add(L, Nat.add(K, M)), e, Nt.lt.addl(L, j, Nat.add(K, M), hjk))

def wzr(+t: Arr.D.BT, +xs: List<&2, U32>, +ht: {WB.WL(t, Pk.lenn(xs), 0n) == xs : List<&2, U32>}, +pre: List<&2, U32>, +K: Nat, +R: List<&2, U32>, +hx: {xs == BL.app(pre, BL.app(BL.zeros(K), R)) : List<&2, U32>}, +Q: Nat, +i: Nat, +hQ: {Nat.double(Nat.double(Q)) == Nat.add(Pk.lenn(pre), i) : Nat}, +r: Nat, +eq4: {Pk.q4(Nat.add(r, Nat.double(Nat.double(Q)))) == Q : Nat}, +er4: {Pk.r4(Nat.add(r, Nat.double(Nat.double(Q)))) == r : Nat}, +hj: {Nat.is_lt(Nat.add(r, i), K) == True{} : Bool}) -> {U32.and(U32.shrn(WB.WT(t, Q), U32.to_nat(U32.shln(Pk.c4(r), 3n))), 255) == 0 : U32}:
  +k = Nat.add(r, Nat.double(Nat.double(Q)))
  +L = Pk.lenn(pre)
  +j = Nat.add(r, i)
  +Z = BL.app(BL.zeros(K), R)
  +V = U32.and(U32.shrn(WB.WT(t, Q), U32.to_nat(U32.shln(Pk.c4(r), 3n))), 255)
  +pos = Equal.trans(Nat, k, Nat.add(r, Nat.add(L, i)), Nat.add(L, j), Equal.cong(Nat, Nat, z => Nat.add(r, z), Nat.double(Nat.double(Q)), Nat.add(L, i), hQ), T5.sh(r, L, i))
  Equal.trans(U32, V, WB.MB(t, k), 0, Equal.sym(U32, WB.MB(t, k), V, WB.MBEQ(t, k, Q, r, eq4, er4)),
    Equal.trans(U32, WB.MB(t, k), WB.MB(t, Nat.add(L, j)), 0, Equal.cong(Nat, U32, z => WB.MB(t, z), k, Nat.add(L, j), pos),
      Equal.trans(U32, WB.MB(t, Nat.add(L, j)), Lk.at(Z, j), 0, WB.BYT(t, xs, ht, pre, Z, hx, j, inZ(xs, pre, K, R, hx, j, hj)), at.zr(K, R, j, hj))))

def WZ(+t: Arr.D.BT, +xs: List<&2, U32>, +ht: {WB.WL(t, Pk.lenn(xs), 0n) == xs : List<&2, U32>}, +pre: List<&2, U32>, +K: Nat, +R: List<&2, U32>, +hx: {xs == BL.app(pre, BL.app(BL.zeros(K), R)) : List<&2, U32>}, +Q: Nat, +i: Nat, +hQ: {Nat.double(Nat.double(Q)) == Nat.add(Pk.lenn(pre), i) : Nat}, +h3: {Nat.is_lt(3n+i, K) == True{} : Bool}) -> {WB.WT(t, Q) == 0 : U32}:
  +h2 = Pk.lt.pred(2n+i, K, h3)
  +h1 = Pk.lt.pred(1n+i, K, h2)
  +h0 = Pk.lt.pred(i, K, h1)
  T4.WZ4(WB.WT(t, Q),
    wzr(t, xs, ht, pre, K, R, hx, Q, i, hQ, 0n, Pk.q4.c0(Q), Pk.r4.c0(Q), h0),
    wzr(t, xs, ht, pre, K, R, hx, Q, i, hQ, 1n, Pk.q4.c1(Q), Pk.r4.c1(Q), h1),
    wzr(t, xs, ht, pre, K, R, hx, Q, i, hQ, 2n, Pk.q4.c2(Q), Pk.r4.c2(Q), h2),
    wzr(t, xs, ht, pre, K, R, hx, Q, i, hQ, 3n, Pk.q4.c3(Q), Pk.r4.c3(Q), h3))

def HZ.t(+t: Arr.D.BT, +xs: List<&2, U32>, +ht: {WB.WL(t, Pk.lenn(xs), 0n) == xs : List<&2, U32>}, +pre: List<&2, U32>, +K: Nat, +R: List<&2, U32>, +hx: {xs == BL.app(pre, BL.app(BL.zeros(K), R)) : List<&2, U32>}, k: Nat, +Q: Nat, +i: Nat, +hQ: {Nat.double(Nat.double(Q)) == Nat.add(Pk.lenn(pre), i) : Nat}, +hk: {Nat.is_lt(Nat.add(Nat.double(Nat.double(k)), i), 1n+K) == True{} : Bool}) -> {WB.HZm(t, k, True{}, Q) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +D = Nat.double(Nat.double(p))
      +h3 = Nt.lt.addr(D, Nat.add(3n, i), K, Nt.lt.sub(Nat.add(D, Nat.add(3n, i)), Nat.add(3n, Nat.add(D, i)), K, Equal.sym(Nat, Nat.add(3n, Nat.add(D, i)), Nat.add(D, Nat.add(3n, i)), T5.sh(3n, D, i)), hk))
      +hk2 = Nt.lt.sub(Nat.add(D, Nat.add(4n, i)), Nat.add(4n, Nat.add(D, i)), 1n+K, Equal.sym(Nat, Nat.add(4n, Nat.add(D, i)), Nat.add(D, Nat.add(4n, i)), T5.sh(4n, D, i)), hk)
      +hQ2 = Equal.trans(Nat, Nat.double(Nat.double(1n+Q)), Nat.add(4n, Nat.add(Pk.lenn(pre), i)), Nat.add(Pk.lenn(pre), Nat.add(4n, i)), Equal.cong(Nat, Nat, z => Nat.add(4n, z), Nat.double(Nat.double(Q)), Nat.add(Pk.lenn(pre), i), hQ), T5.sh(4n, Pk.lenn(pre), i))
      %Equal.sym(U32, WB.WT(t, Q), 0, WZ(t, xs, ht, pre, K, R, hx, Q, i, hQ, h3)) : {WB.HZm(t, p, Bool.and(True{}, U32.is_eq(_, 0)), 1n+Q) == True{} : Bool}
      HZ.t(t, xs, ht, pre, K, R, hx, p, 1n+Q, Nat.add(4n, i), hQ2, hk2)

def HDR0(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +t: Arr.D.BT, +ht: {WB.WL(t, Pk.lenn(xs), 0n) == xs : List<&2, U32>}, +hw: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +R: List<&2, U32>, +hx: {xs == BL.app(pre, BL.app(BL.zeros(512n), R)) : List<&2, U32>},
    +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +Q: Nat, +hQ: {Nat.double(Nat.double(Q)) == Pk.lenn(pre) : Nat}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool})
    -> {Ustar.header_at(Arr.AR.toArr(t), off, n) == Ustar.Hdr{Arr.AR.toArr(t), SNil{}, U64.zero(), 0, off, True{}} : Ustar.Hdr}:
  +L = Pk.lenn(pre)
  +hM = Equal.trans(Bool, Nat.is_lt(Nat.add(L, 512n), 1n+Pk.lenn(xs)), Nat.is_lt(Nat.add(L, Pk.lenn(BL.zeros(512n))), 1n+Pk.lenn(xs)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(L, z), 1n+Pk.lenn(xs)), 512n, Pk.lenn(BL.zeros(512n)), Equal.sym(Nat, Pk.lenn(BL.zeros(512n)), 512n, Lk.lenn.zeros(512n))), Hd.HEND(pre, BL.zeros(512n), R, xs, hx))
  +hB = WB.XB(d, xs, hw, Nat.add(L, 512n), hM)
  +hQ0 = Equal.trans(Nat, Nat.double(Nat.double(Q)), L, Nat.add(L, 0n), hQ, Equal.sym(Nat, Nat.add(L, 0n), L, Arr.C4.Nat.add_zero(L)))
  %Equal.sym(Bool, U32.is_ge((off + 512 : U32), (n + 1 : U32)), False{}, T5.geb(d, h2, off, n, L, Pk.lenn(xs), hoff, hn, hN, hM)) : {Ustar.hdr_go(Arr.AR.toArr(t), off, _) == Ustar.Hdr{Arr.AR.toArr(t), SNil{}, U64.zero(), 0, off, True{}} : Ustar.Hdr}
  %Equal.sym(Ustar.Hz, Ustar.hz_loop(128n, Ustar.Hz{Arr.AR.toArr(t), True{}}, (off >> 2n : U32)), Ustar.Hz{Arr.AR.toArr(t), WB.HZm(t, 128n, True{}, Q)}, WB.HZL(d, h2, t, 128n, True{}, (off >> 2n : U32), Q, T5.qoff(off, L, Q, hoff, hQ), T5.hzb(d, L, Q, hQ, hB))) : {Ustar.hdr_live(Ustar.hz_of(_), off) == Ustar.Hdr{Arr.AR.toArr(t), SNil{}, U64.zero(), 0, off, True{}} : Ustar.Hdr}
  %Equal.sym(Bool, WB.HZm(t, 128n, True{}, Q), True{}, HZ.t(t, xs, ht, pre, 512n, R, hx, 128n, Q, 0n, hQ0, {==})) : {Ustar.hdr_live(Ustar.hz_of(Ustar.Hz{Arr.AR.toArr(t), _}), off) == Ustar.Hdr{Arr.AR.toArr(t), SNil{}, U64.zero(), 0, off, True{}} : Ustar.Hdr}
  {==}

# A member's head
# ---------------

# The end
# -------

def RE.t(+t: Arr.D.BT, +n: U32, +pre: List<&2, U32>, +rest: List<&2, U32>, +hx: {BL.unpack(Arr.AR.toArr(t), n) == BL.app(pre, BL.app(BL.zeros(512n), rest)) : List<&2, U32>}, +big: {BL.large(BL.unpack(Arr.AR.toArr(t), n)) == True{} : Bool},
    +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +q: Nat, +hq: {Nat.double(Nat.double(q)) == Pk.lenn(pre) : Nat})
    -> {Ustar.header_at_x(Arr.AR.toArr(t), off, n) == Ustar.Hdr{Arr.AR.toArr(t), SNil{}, U64.zero(), 0, off, True{}} : Ustar.Hdr}:
  +N = U32.to_nat(n)
  +xs = WB.WL(t, N, 0n)
  +U = BL.unpack(Arr.AR.toArr(t), n)
  +eU = WB.UNW(t, n)
  +hxs = Equal.trans(List<&2, U32>, xs, U, BL.app(pre, BL.app(BL.zeros(512n), rest)), Equal.sym(List<&2, U32>, U, xs, eU), hx)
  +bigx = Equal.trans(Bool, BL.large(xs), BL.large(U), True{}, Equal.cong(List<&2, U32>, Bool, l => BL.large(l), xs, U, Equal.sym(List<&2, U32>, U, xs, eU)), big)
  +eL = WB.WL.len(t, N, 0n)
  +ht = Equal.cong(Nat, List<&2, U32>, z => WB.WL(t, z, 0n), Pk.lenn(xs), N, eL)
  +hN = Lk.OUT.room(xs, bigx)
  Equal.cong(Ustar.Hdr, Ustar.Hdr, h => Ustar.hx_go(h, n), Ustar.header_at(Arr.AR.toArr(t), off, n), Ustar.Hdr{Arr.AR.toArr(t), SNil{}, U64.zero(), 0, off, True{}},
    HDR0(Words.depth_for(((BL.len(xs) >> 2n) + 3 : U32)), Lk.OUT.e(xs, bigx), Lk.OUT.e2(xs, bigx), xs, t, ht, hN, pre, rest, hxs, off, hoff, q, hq, n, Equal.sym(Nat, Pk.lenn(xs), N, eL), hN))

def RE.m(-arr: Array<U32>, r: Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == arr : Array<U32>}>, +n: U32, +pre: List<&2, U32>, +rest: List<&2, U32>, +hx: {BL.unpack(arr, n) == BL.app(pre, BL.app(BL.zeros(512n), rest)) : List<&2, U32>}, +big: {BL.large(BL.unpack(arr, n)) == True{} : Bool},
    +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +q: Nat, +hq: {Nat.double(Nat.double(q)) == Pk.lenn(pre) : Nat})
    -> {Ustar.header_at_x(arr, off, n) == Ustar.Hdr{arr, SNil{}, U64.zero(), 0, off, True{}} : Ustar.Hdr}:
  match r:
    case (+t, +e):
      +eu = Equal.cong(Array<U32>, List<&2, U32>, a => BL.unpack(a, n), Arr.AR.toArr(t), arr, e)
      +hx2 = Equal.trans(List<&2, U32>, BL.unpack(Arr.AR.toArr(t), n), BL.unpack(arr, n), BL.app(pre, BL.app(BL.zeros(512n), rest)), eu, hx)
      +big2 = Equal.trans(Bool, BL.large(BL.unpack(Arr.AR.toArr(t), n)), BL.large(BL.unpack(arr, n)), True{}, Equal.cong(List<&2, U32>, Bool, l => BL.large(l), BL.unpack(Arr.AR.toArr(t), n), BL.unpack(arr, n), eu), big)
      %e : {Ustar.header_at_x(_, off, n) == Ustar.Hdr{_, SNil{}, U64.zero(), 0, off, True{}} : Ustar.Hdr}
      RE.t(t, n, pre, rest, hx2, big2, off, hoff, q, hq)

def READ_END(arr: Array<U32>, +n: U32, +pre: List<&2, U32>, +rest: List<&2, U32>, +hx: {BL.unpack(arr, n) == BL.app(pre, BL.app(BL.zeros(512n), rest)) : List<&2, U32>}, +big: {BL.large(BL.unpack(arr, n)) == True{} : Bool},
    +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +q: Nat, +hq: {Nat.double(Nat.double(q)) == Pk.lenn(pre) : Nat})
    -> {Ustar.header_at_x(arr, off, n) == Ustar.Hdr{arr, SNil{}, U64.zero(), 0, off, True{}} : Ustar.Hdr}:
  RE.m(arr, WB.MIR(arr), n, pre, rest, hx, big, off, hoff, q, hq)
