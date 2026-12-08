# L6, the greedy step: fa_step on mirrored state follows a model whose
# token is the byte at i or a match found by the chain walk; the model's
# token is valid and the tables stay below the new position. See
# PROOF-PLAN.md (LZ77 layer).
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ./lz77.bend as L
import ./lzc.bend as C
import ./lzg.bend as G
import ./lzr.bend as R
import ./lzt.bend as T
import ../../proof-kit/lists.bend as Lk
import ./lzb.bend as Lb
import ../../proof-kit/bytes.bend as By
import ./stream.bend as St
import ../deflate.bend as D
import ../../byte-words/words.bend as Words
import ../../proof-kit/nat.bend as Nt

# Model
# -----

# a token as the parse records it: a byte, or a copy (length, distance)
type TkM is Data:
  TML{b: U32}
  TMC{len: U32, dist: U32}

# a step's outcome: the token, the tables after it, the next position
type FT is Data:
  FT{tok: TkM, tb: T.MT, j: U32}

def mc4(r: T.MI) -> U32:
  match r:
    case T.MI{th, tp, c4, c3}:
      c4

def mc3(r: T.MI) -> U32:
  match r:
    case T.MI{th, tp, c4, c3}:
      c3

def flit(+t: Arr.D.BT, ts: D.Ts, +b: U32, +n: U32, +j: U32, tb: T.MT) -> D.Lz:
  match tb:
    case T.MT{th, tp}:
      D.lz_lit((Arr.AR.toArr(t), b), Arr.AR.toArr(th), Arr.AR.toArr(tp), ts, j, n)

# the code's state after a step with outcome r
def fout(+t: Arr.D.BT, ts: D.Ts, +n: U32, r: FT) -> D.Lz:
  match r:
    case FT{k, tb, j}:
      match k:
        case TML{b}:
          flit(t, ts, b, n, j, tb)
        case TMC{l, dd}:
          D.lz_match(T.mtr(t, tb), ts, j, n, l, dd)

# fa_ins: positions i + 1 .. i + cl - 1 into the tables when ins
def fins(+d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +i: U32, +n: U32, +cl: U32, ins: Bool) -> T.MT:
  match ins:
    case True{}:
      T.iloop(U32.to_nat((cl - 1 : U32)), d, t, th, tp, (i + 1 : U32), n)
    case False{}:
      T.MT{th, tp}

# fa_decide
def fcl(+d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +i: U32, +n: U32, +maxins: U32, +cl: U32, +cd: U32, hit: Bool) -> FT:
  match hit:
    case True{}:
      FT{TMC{cl, cd}, fins(d, t, th, tp, i, n, cl, U32.is_le(cl, maxins)), (i + cl : U32)}
    case False{}:
      FT{TML{Pk.M.byte(d, t, U32.to_nat(i))}, T.MT{th, tp}, (i + 1 : U32)}

# fa_found on the walk's result
def fdec(+d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +i: U32, +n: U32, +maxins: U32, r: C.ChR) -> FT:
  match r:
    case C.ChR{+bl, +bd, +tail, +cand, +more}:
      fcl(d, t, th, tp, i, n, maxins, D.too_far(bl, bd), bd, U32.is_ge(D.too_far(bl, bd), 3))

# the walk at i after inserting i
def fR(+d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +i: U32, +n: U32, +nice: U32, +chain: U32) -> C.ChR:
  C.mloop(U32.to_nat(chain), d, t, T.mtp(T.mix(d, t, th, tp, i)), L.V4(d, t, U32.to_nat(i)), G.mstart(d, t, L.V4(d, t, U32.to_nat(i)), L.V4(d, t, U32.to_nat(G.mj2(i, mc3(T.mix(d, t, th, tp, i))))), mc3(T.mix(d, t, th, tp, i)), mc4(T.mix(d, t, th, tp, i)), i, chain, nice, 0), i, G.mml(i, n), nice, chain)

def fst1(+d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +i: U32, +n: U32, +maxins: U32, +nice: U32, +chain: U32, ok: Bool) -> FT:
  match ok:
    case True{}:
      fdec(d, t, T.mth(T.mix(d, t, th, tp, i)), T.mtp(T.mix(d, t, th, tp, i)), i, n, maxins, fR(d, t, th, tp, i, n, nice, chain))
    case False{}:
      fdec(d, t, th, tp, i, n, maxins, C.ChR{0, 0, 0, 0, False{}})

# fa_step: a search when four bytes remain
def fstep(+d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +i: U32, +n: U32, +maxins: U32, +nice: U32, +chain: U32) -> FT:
  fst1(d, t, th, tp, i, n, maxins, nice, chain, U32.is_lt((i + 3 : U32), n))

# Reads in bounds (the inserts after a match)
# ------------------------------------------

def bins(+d: Nat, +i: U32, +n: U32, +cl: U32, ins: Bool) -> Bool:
  match ins:
    case True{}:
      T.ib(U32.to_nat((cl - 1 : U32)), d, (i + 1 : U32), n)
    case False{}:
      True{}

def fbc(+d: Nat, +i: U32, +n: U32, +cl: U32, +maxins: U32, hit: Bool) -> Bool:
  match hit:
    case True{}:
      bins(d, i, n, cl, U32.is_le(cl, maxins))
    case False{}:
      True{}

def fbd(+d: Nat, +i: U32, +n: U32, +maxins: U32, r: C.ChR) -> Bool:
  match r:
    case C.ChR{+bl, +bd, +tail, +cand, +more}:
      fbc(d, i, n, D.too_far(bl, bd), maxins, U32.is_ge(D.too_far(bl, bd), 3))

def fbo(+d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +i: U32, +n: U32, +maxins: U32, +nice: U32, +chain: U32, ok: Bool) -> Bool:
  match ok:
    case True{}:
      fbd(d, i, n, maxins, fR(d, t, th, tp, i, n, nice, chain))
    case False{}:
      True{}

# Refinement
# ----------

def FI(ins: Bool, +d: Nat, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +th: Arr.D.BT, +hth: {Arr.AR.perf(17n, th) == True{} : Bool}, +tp: Arr.D.BT, +htp: {Arr.AR.perf(15n, tp) == True{} : Bool}, +i: U32, +n: U32, +cl: U32, +hb: {bins(d, i, n, cl, ins) == True{} : Bool}) -> {D.fa_ins(D.In{Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp)}, i, n, cl, ins) == T.mtr(t, fins(d, t, th, tp, i, n, cl, ins)) : D.In}:
  match ins:
    case True{}:
      T.IL(U32.to_nat((cl - 1 : U32)), d, t, h, hd, th, hth, tp, htp, (i + 1 : U32), n, hb)
    case False{}:
      {==}

def FC(hit: Bool, +d: Nat, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +th: Arr.D.BT, +hth: {Arr.AR.perf(17n, th) == True{} : Bool}, +tp: Arr.D.BT, +htp: {Arr.AR.perf(15n, tp) == True{} : Bool}, -ts: D.Ts, +i: U32, +n: U32, +maxins: U32, +cl: U32, +cd: U32,
    +hi: {Nat.is_lt(U32.to_nat(U32.shrn(i, 2n)), Arr.AR.P2(d)) == True{} : Bool}, +hb: {fbc(d, i, n, cl, maxins, hit) == True{} : Bool}) -> {D.fa_decide(Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp), ts, i, n, cl, cd, maxins, hit) == fout(t, ts, n, fcl(d, t, th, tp, i, n, maxins, cl, cd, hit)) : D.Lz}:
  match hit:
    case True{}:
      Equal.cong(D.In, D.Lz, x => D.lz_match(x, ts, (i + cl : U32), n, cl, cd), D.fa_ins(D.In{Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp)}, i, n, cl, U32.is_le(cl, maxins)), T.mtr(t, fins(d, t, th, tp, i, n, cl, U32.is_le(cl, maxins))),
        FI(U32.is_le(cl, maxins), d, t, h, hd, th, hth, tp, htp, i, n, cl, hb))
    case False{}:
      Equal.cong(Array<U32> & U32, D.Lz, r => D.lz_lit(r, Arr.AR.toArr(th), Arr.AR.toArr(tp), ts, (i + 1 : U32), n), Words.byte_at(Arr.AR.toArr(t), i), (Arr.AR.toArr(t), Pk.M.byte(d, t, U32.to_nat(i))),
        Lk.byte_at.ok(d, Arr.AR.toArr(t), t, {==}, h, hd, i, hi))

def FD(r: C.ChR, +d: Nat, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +th: Arr.D.BT, +hth: {Arr.AR.perf(17n, th) == True{} : Bool}, +tp: Arr.D.BT, +htp: {Arr.AR.perf(15n, tp) == True{} : Bool}, -ts: D.Ts, +first: U32, +i: U32, +n: U32, +maxins: U32,
    +hi: {Nat.is_lt(U32.to_nat(U32.shrn(i, 2n)), Arr.AR.P2(d)) == True{} : Bool}, +hb: {fbd(d, i, n, maxins, r) == True{} : Bool}) -> {D.fa_found(C.chr(t, tp, first, r), Arr.AR.toArr(th), ts, i, n, maxins) == fout(t, ts, n, fdec(d, t, th, tp, i, n, maxins, r)) : D.Lz}:
  match r:
    case C.ChR{+bl, +bd, +tail, +cand, +more}:
      FC(U32.is_ge(D.too_far(bl, bd), 3), d, t, h, hd, th, hth, tp, htp, ts, i, n, maxins, D.too_far(bl, bd), bd, hi, hb)

# x + y without wrap
def add.ok(+Db: Nat, +hDb: {Nat.is_lt(Db, 32n) == True{} : Bool}, +x: U32, +y: U32, +X: Nat, +Y: Nat, +hx: {U32.to_nat(x) == X : Nat}, +hy: {U32.to_nat(y) == Y : Nat}, +h: {Nat.is_lt(Nat.add(X, Y), Arr.AR.P2(Db)) == True{} : Bool}) -> {U32.to_nat((x + y : U32)) == Nat.add(X, Y) : Nat}:
  +e1 = Equal.trans(Nat, Nat.add(U32.to_nat(x), U32.to_nat(y)), Nat.add(X, U32.to_nat(y)), Nat.add(X, Y), Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(y)), U32.to_nat(x), X, hx), Equal.cong(Nat, Nat, z => Nat.add(X, z), U32.to_nat(y), Y, hy))
  +h1 = Arr.BP.lt.trans(Nat.add(X, Y), Arr.AR.P2(Db), Arr.C4.Nat.up(32n, 1n), h, L.p2u32(Db, hDb))
  +hs = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(x), U32.to_nat(y)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(Nat.add(X, Y), Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(U32.to_nat(x), U32.to_nat(y)), Nat.add(X, Y), e1), h1)
  Equal.trans(Nat, U32.to_nat((x + y : U32)), Nat.add(U32.to_nat(x), U32.to_nat(y)), Nat.add(X, Y), Arr.BP.U.add(x, y, hs), e1)

def mok.c4(+I: Nat, +K: Nat, r: T.MI, +h: {T.mok(I, K, r) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(mc4(r)), 1n+I) == True{} : Bool}:
  match r:
    case T.MI{+th, +tp, +c4, +c3}:
      Arr.BP.and.l(Nat.is_lt(U32.to_nat(c4), 1n+I), Nat.is_lt(U32.to_nat(c3), 1n+I), Arr.BP.and.r(C.tle(K, tp), Bool.and(Nat.is_lt(U32.to_nat(c4), 1n+I), Nat.is_lt(U32.to_nat(c3), 1n+I)), Arr.BP.and.r(C.tle(K, th), Bool.and(C.tle(K, tp), Bool.and(Nat.is_lt(U32.to_nat(c4), 1n+I), Nat.is_lt(U32.to_nat(c3), 1n+I))), h)))

def mok.c3(+I: Nat, +K: Nat, r: T.MI, +h: {T.mok(I, K, r) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(mc3(r)), 1n+I) == True{} : Bool}:
  match r:
    case T.MI{+th, +tp, +c4, +c3}:
      Arr.BP.and.r(Nat.is_lt(U32.to_nat(c4), 1n+I), Nat.is_lt(U32.to_nat(c3), 1n+I), Arr.BP.and.r(C.tle(K, tp), Bool.and(Nat.is_lt(U32.to_nat(c4), 1n+I), Nat.is_lt(U32.to_nat(c3), 1n+I)), Arr.BP.and.r(C.tle(K, th), Bool.and(C.tle(K, tp), Bool.and(Nat.is_lt(U32.to_nat(c4), 1n+I), Nat.is_lt(U32.to_nat(c3), 1n+I))), h)))

# i + 3 < n as Nats (no wrap: N + 3 < 2^Db)
def hn.of(+i: U32, +n: U32, +I: Nat, +N: Nat, +Db: Nat, +hI: {U32.to_nat(i) == I : Nat}, +hN: {U32.to_nat(n) == N : Nat}, +hin: {Nat.is_lt(I, N) == True{} : Bool}, +hDb: {Nat.is_lt(Db, 32n) == True{} : Bool}, +hNb: {Nat.is_lt(Nat.add(N, 3n), Arr.AR.P2(Db)) == True{} : Bool}, +eok: {U32.is_lt((i + 3 : U32), n) == True{} : Bool}) -> {Nat.is_lt(Nat.add(I, 3n), N) == True{} : Bool}:
  +b3 = L.lt.trans(Nat.add(I, 3n), Nat.add(N, 3n), Arr.AR.P2(Db), Nt.lt.add2(I, N, 3n, 3n, hin, {==}), hNb)
  +a3 = add.ok(Db, hDb, i, 3, I, 3n, hI, {==}, b3)
  +eqA = Equal.trans(Bool, Nat.is_lt(Nat.add(I, 3n), N), Nat.is_lt(Nat.add(I, 3n), U32.to_nat(n)), Nat.is_lt(U32.to_nat((i + 3 : U32)), U32.to_nat(n)),
    Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(I, 3n), z), N, U32.to_nat(n), Equal.sym(Nat, U32.to_nat(n), N, hN)),
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(n)), Nat.add(I, 3n), U32.to_nat((i + 3 : U32)), Equal.sym(Nat, U32.to_nat((i + 3 : U32)), Nat.add(I, 3n), a3)))
  Equal.trans(Bool, Nat.is_lt(Nat.add(I, 3n), N), Nat.is_lt(U32.to_nat((i + 3 : U32)), U32.to_nat(n)), True{}, eqA,
    Equal.trans(Bool, Nat.is_lt(U32.to_nat((i + 3 : U32)), U32.to_nat(n)), U32.is_lt((i + 3 : U32), n), True{}, L.u.lt((i + 3 : U32), n), eok))

# 1 + I below 2^Db
def i1.lt(+I: Nat, +N: Nat, +Db: Nat, +hin: {Nat.is_lt(I, N) == True{} : Bool}, +hNb: {Nat.is_lt(Nat.add(N, 3n), Arr.AR.P2(Db)) == True{} : Bool}) -> {Nat.is_lt(1n+I, Arr.AR.P2(Db)) == True{} : Bool}:
  Nt.le.lt(1n+I, Nat.add(N, 3n), Arr.AR.P2(Db), Nt.le.lt(1n+I, N, 1n+Nat.add(N, 3n), hin, L.le.add(N, 3n)), hNb)

# after ins_at's lookup: fa_ins_at follows fst1
def FB(ok: Bool, +d: Nat, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool},
    +th: Arr.D.BT, +hth: {Arr.AR.perf(17n, th) == True{} : Bool}, +tp: Arr.D.BT, +htp: {Arr.AR.perf(15n, tp) == True{} : Bool}, -ts: D.Ts,
    +i: U32, +n: U32, +good: U32, +lazy: U32, +nice: U32, +chn: U32, +slow: Bool, +I: Nat, +N: Nat, +Db: Nat,
    +hI: {U32.to_nat(i) == I : Nat}, +hN: {U32.to_nat(n) == N : Nat}, +hin: {Nat.is_lt(I, N) == True{} : Bool},
    +hDb: {Nat.is_lt(Db, 32n) == True{} : Bool}, +hNb: {Nat.is_lt(Nat.add(N, 3n), Arr.AR.P2(Db)) == True{} : Bool},
    +hZ: {Nat.is_lt(1n+Pk.q4(4n+N), Arr.AR.P2(d)) == True{} : Bool},
    +ht: {C.tle(I, th) == True{} : Bool}, +hp: {C.tle(I, tp) == True{} : Bool},
    +hi: {Nat.is_lt(U32.to_nat(U32.shrn(i, 2n)), Arr.AR.P2(d)) == True{} : Bool},
    +eok: {U32.is_lt((i + 3 : U32), n) == ok : Bool},
    +hbo: {fbo(d, t, th, tp, i, n, lazy, nice, chn, ok) == True{} : Bool})
    -> {D.fa_ins_at(T.ixr(t, T.mins(d, t, th, tp, i, ok)), ts, i, n, D.Cf{good, lazy, nice, chn, slow}) == fout(t, ts, n, fst1(d, t, th, tp, i, n, lazy, nice, chn, ok)) : D.Lz}:
  match ok:
    case False{}:
      Equal.trans(D.Lz, D.fa_found(D.chain(Arr.AR.toArr(t), Arr.AR.toArr(tp), i, n, 0, 0, chn, nice, 0, True{}), Arr.AR.toArr(th), ts, i, n, lazy), D.fa_found(C.chr(t, tp, 0, C.ChR{0, 0, 0, 0, False{}}), Arr.AR.toArr(th), ts, i, n, lazy), fout(t, ts, n, fdec(d, t, th, tp, i, n, lazy, C.ChR{0, 0, 0, 0, False{}})),
        Equal.cong(D.Ch, D.Lz, c => D.fa_found(c, Arr.AR.toArr(th), ts, i, n, lazy), D.chain(Arr.AR.toArr(t), Arr.AR.toArr(tp), i, n, 0, 0, chn, nice, 0, True{}), C.chr(t, tp, 0, C.ChR{0, 0, 0, 0, False{}}),
          Equal.cong(Bool, D.Ch, z => D.ch_gate(Arr.AR.toArr(t), Arr.AR.toArr(tp), i, n, 0, 0, chn, nice, 0, z), U32.is_lt((i + 3 : U32), n), False{}, eok)),
        FD(C.ChR{0, 0, 0, 0, False{}}, d, t, h, hd, th, hth, tp, htp, ts, 0, i, n, lazy, hi, {==}))
    case True{}:
      +M = T.mix(d, t, th, tp, i)
      +th1 = T.mth(M)
      +tp1 = T.mtp(M)
      +c4 = mc4(M)
      +c3 = mc3(M)
      +F = L.V4(d, t, U32.to_nat(i))
      +RR = fR(d, t, th, tp, i, n, nice, chn)
      +ML = U32.to_nat(G.mml(i, n))
      +pf = T.INSf(True{}, d, t, th, tp, i, hth, htp)
      +hp1 = Arr.BP.and.r(Arr.AR.perf(17n, th1), Arr.AR.perf(15n, tp1), pf)
      +hth1 = Arr.BP.and.l(Arr.AR.perf(17n, th1), Arr.AR.perf(15n, tp1), pf)
      +ht1 = T.INSp(True{}, d, t, th, tp, i, I, ht, hp)
      +e1 = L.inc.ok(Db, hDb, i, I, hI, i1.lt(I, N, Db, hin, hNb))
      +hj = Equal.trans(Bool, Nat.is_lt(U32.to_nat((i + 1 : U32)), 1n+(1n+I)), Nat.is_lt(1n+I, 1n+(1n+I)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+(1n+I)), U32.to_nat((i + 1 : U32)), 1n+I, e1), Nt.lt.self2(1n+I))
      +mk = T.INS(True{}, d, t, th, tp, i, I, 1n+I, ht, hp, Nt.lt.succ(I, 1n+I, Nt.lt.self2(I)), hj)
      +hn = hn.of(i, n, I, N, Db, hI, hN, hin, hDb, hNb, eok)
      +mb = R.MLB(i, n, I, N, hI, hN, hn)
      +hm = Arr.BP.and.l(Nat.is_lt(3n, ML), Nat.is_lt(Nat.add(I, ML), 1n+N), mb)
      +hle = Arr.BP.and.r(Nat.is_lt(3n, ML), Nat.is_lt(Nat.add(I, ML), 1n+N), mb)
      +hZ1 = R.ZB(d, I, ML, N, hle, hZ)
      +en = R.ENT(d, t, h, hd, tp1, hp1, i, n, c4, c3, chn, nice, 0, I, hI, ht1, mok.c3(I, 1n+I, M, mk), mok.c4(I, 1n+I, M, mk), hm, h2, hZ1, {==})
      Equal.trans(D.Lz, D.fa_found(D.chain(Arr.AR.toArr(t), Arr.AR.toArr(tp1), i, n, c4, c3, chn, nice, 0, True{}), Arr.AR.toArr(th1), ts, i, n, lazy), D.fa_found(C.chr(t, tp1, F, RR), Arr.AR.toArr(th1), ts, i, n, lazy), fout(t, ts, n, fdec(d, t, th1, tp1, i, n, lazy, RR)),
        Equal.cong(D.Ch, D.Lz, c => D.fa_found(c, Arr.AR.toArr(th1), ts, i, n, lazy), D.chain(Arr.AR.toArr(t), Arr.AR.toArr(tp1), i, n, c4, c3, chn, nice, 0, True{}), C.chr(t, tp1, F, RR),
          Equal.trans(D.Ch, D.chain(Arr.AR.toArr(t), Arr.AR.toArr(tp1), i, n, c4, c3, chn, nice, 0, True{}), D.ch_gate(Arr.AR.toArr(t), Arr.AR.toArr(tp1), i, n, c4, c3, chn, nice, 0, True{}), C.chr(t, tp1, F, RR),
            Equal.cong(Bool, D.Ch, z => D.ch_gate(Arr.AR.toArr(t), Arr.AR.toArr(tp1), i, n, c4, c3, chn, nice, 0, z), U32.is_lt((i + 3 : U32), n), True{}, eok), en)),
        FD(RR, d, t, h, hd, th1, hth1, tp1, hp1, ts, F, i, n, lazy, hi, hbo))

# fa_step on mirrored state follows fstep
def FA(+d: Nat, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool},
    +th: Arr.D.BT, +hth: {Arr.AR.perf(17n, th) == True{} : Bool}, +tp: Arr.D.BT, +htp: {Arr.AR.perf(15n, tp) == True{} : Bool}, -ts: D.Ts,
    +i: U32, +n: U32, +ml: U32, +rc: U32, +bg: U32, +done: Bool, +stop: Bool, +good: U32, +lazy: U32, +nice: U32, +chn: U32, +slow: Bool, +I: Nat, +N: Nat, +Db: Nat,
    +hI: {U32.to_nat(i) == I : Nat}, +hN: {U32.to_nat(n) == N : Nat}, +hin: {Nat.is_lt(I, N) == True{} : Bool},
    +hDb: {Nat.is_lt(Db, 32n) == True{} : Bool}, +hNb: {Nat.is_lt(Nat.add(N, 3n), Arr.AR.P2(Db)) == True{} : Bool},
    +hZ: {Nat.is_lt(1n+Pk.q4(4n+N), Arr.AR.P2(d)) == True{} : Bool},
    +ht: {C.tle(I, th) == True{} : Bool}, +hp: {C.tle(I, tp) == True{} : Bool},
    +hbo: {fbo(d, t, th, tp, i, n, lazy, nice, chn, U32.is_lt((i + 3 : U32), n)) == True{} : Bool})
    -> {D.fa_step(D.Lz{Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp), ts, i, n, ml, rc, bg, done, stop}, D.Cf{good, lazy, nice, chn, slow}) == fout(t, ts, n, fstep(d, t, th, tp, i, n, lazy, nice, chn)) : D.Lz}:
  +OK = U32.is_lt((i + 3 : U32), n)
  +hJ = Equal.trans(Bool, Nat.is_lt(U32.to_nat(i), 1n+(4n+N)), Nat.is_lt(I, 1n+(4n+N)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+(4n+N)), U32.to_nat(i), I, hI), Nt.le.lt(I, N, 1n+(4n+N), Nt.lt.succ(I, N, hin), Nt.le.addl2(4n, N)))
  +wb = R.wbZ(d, i, 4n+N, hJ, hZ)
  +hi = Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32.shrn(i, 2n)), Arr.AR.P2(d)), Nat.is_lt(Pk.q4(U32.to_nat(i)), Arr.AR.P2(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(d)), U32.to_nat(U32.shrn(i, 2n)), Pk.q4(U32.to_nat(i)), Pk.idx.q(i)), L.lt.pred(Pk.q4(U32.to_nat(i)), Arr.AR.P2(d), wb))
  Equal.trans(D.Lz, D.fa_ins_at(D.ins_at(Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp), i, n), ts, i, n, D.Cf{good, lazy, nice, chn, slow}), D.fa_ins_at(T.ixr(t, T.mins(d, t, th, tp, i, OK)), ts, i, n, D.Cf{good, lazy, nice, chn, slow}), fout(t, ts, n, fstep(d, t, th, tp, i, n, lazy, nice, chn)),
    Equal.cong(D.Ix, D.Lz, x => D.fa_ins_at(x, ts, i, n, D.Cf{good, lazy, nice, chn, slow}), D.ins_at(Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp), i, n), T.ixr(t, T.mins(d, t, th, tp, i, OK)),
      T.IA(d, t, h, hd, th, hth, tp, htp, i, n, T.bin.of(OK, d, i, wb))),
    FB(OK, d, t, h, hd, h2, th, hth, tp, htp, ts, i, n, good, lazy, nice, chn, slow, I, N, Db, hI, hN, hin, hDb, hNb, hZ, ht, hp, hi, {==}, hbo))

# The step's token is valid
# -------------------------

# a token at I (ML the match limit) ending at J
def kok(+d: Nat, +t: Arr.D.BT, +I: Nat, +ML: Nat, +J: Nat, k: TkM) -> Bool:
  match k:
    case TML{+b}:
      Bool.and(U32.is_eq(b, Pk.M.byte(d, t, I)), Nat.is_eq(J, 1n+I))
    case TMC{+l, +dd}:
      Bool.and(Nat.is_lt(2n, U32.to_nat(l)), Bool.and(Nat.is_eq(J, Nat.add(I, U32.to_nat(l))), C.valid(d, t, I, ML, l, dd)))

# the token is valid and the tables hold positions below the next one
def fgood(+d: Nat, +t: Arr.D.BT, +I: Nat, +ML: Nat, r: FT) -> Bool:
  match r:
    case FT{+k, +tb, +j}:
      Bool.and(T.tle2(U32.to_nat(j), tb), kok(d, t, I, ML, U32.to_nat(j), k))

def eqn.refl(a: Nat) -> {Nat.is_eq(a, a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      eqn.refl(p)

def ge.n(+r: U32, +k: U32) -> {U32.is_ge(r, k) == Cmp.is_ge(Nat.cmp(U32.to_nat(r), U32.to_nat(k))) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_ge(c), U32.cmp(r, k), Nat.cmp(U32.to_nat(r), U32.to_nat(k)), Equal.sym(Cmp, Nat.cmp(U32.to_nat(r), U32.to_nat(k)), U32.cmp(r, k), Arr.BP.U.cmp(r, k)))

def ge3(B: Nat, h: {Cmp.is_ge(Nat.cmp(B, 3n)) == True{} : Bool}) -> {Nat.is_lt(2n, B) == True{} : Bool}:
  match B:
    case 0n:
      C.clash.ft({Nat.is_lt(2n, 0n) == True{} : Bool}, h)
    case 1n+b1:
      match b1:
        case 0n:
          C.clash.ft({Nat.is_lt(2n, 1n) == True{} : Bool}, h)
        case 1n+b2:
          match b2:
            case 0n:
              C.clash.ft({Nat.is_lt(2n, 2n) == True{} : Bool}, h)
            case 1n+b3:
              {==}

def uge3(+l: U32, +h: {U32.is_ge(l, 3) == True{} : Bool}) -> {Nat.is_lt(2n, U32.to_nat(l)) == True{} : Bool}:
  ge3(U32.to_nat(l), Equal.trans(Bool, Cmp.is_ge(Nat.cmp(U32.to_nat(l), U32.to_nat(3))), U32.is_ge(l, 3), True{}, Equal.sym(Bool, U32.is_ge(l, 3), Cmp.is_ge(Nat.cmp(U32.to_nat(l), U32.to_nat(3))), ge.n(l, 3)), h))

def VK3(e: Bool, +d: Nat, +t: Arr.D.BT, +I: Nat, +ML: Nat, +bl: U32, +bd: U32, +ee: {U32.is_eq(bl, 0) == e : Bool}, +hk: {Bool.or(e, Bool.and(U32.is_gt(bl, 0), C.valid(d, t, I, ML, bl, bd))) == True{} : Bool}, +hg: {U32.is_ge(bl, 3) == True{} : Bool}) -> {C.valid(d, t, I, ML, bl, bd) == True{} : Bool}:
  match e:
    case True{}:
      +z = L.ueq(bl, 0, ee)
      C.clash.ft({C.valid(d, t, I, ML, bl, bd) == True{} : Bool}, Equal.trans(Bool, False{}, U32.is_ge(bl, 3), True{}, Equal.cong(U32, Bool, x => U32.is_ge(x, 3), 0, bl, Equal.sym(U32, bl, 0, z)), hg))
    case False{}:
      Arr.BP.and.r(U32.is_gt(bl, 0), C.valid(d, t, I, ML, bl, bd), hk)

def VK2(g: Bool, +d: Nat, +t: Arr.D.BT, +I: Nat, +ML: Nat, +bl: U32, +bd: U32, +eg: {U32.is_ge(bl, 3) == g : Bool}, +hk: {C.keep(d, t, I, ML, 0, bl, bd) == True{} : Bool}) -> {Bool.pick(Bool, g, Bool.and(Nat.is_lt(2n, U32.to_nat(bl)), C.valid(d, t, I, ML, bl, bd)), True{}) == True{} : Bool}:
  match g:
    case True{}:
      Arr.BP.and.mk(Nat.is_lt(2n, U32.to_nat(bl)), C.valid(d, t, I, ML, bl, bd), uge3(bl, eg), VK3(U32.is_eq(bl, 0), d, t, I, ML, bl, bd, {==}, hk, eg))
    case False{}:
      {==}

def VK1(c: Bool, +d: Nat, +t: Arr.D.BT, +I: Nat, +ML: Nat, +bl: U32, +bd: U32, +hk: {C.keep(d, t, I, ML, 0, bl, bd) == True{} : Bool}) -> {Bool.pick(Bool, U32.is_ge(D.pick(c, 0, bl), 3), Bool.and(Nat.is_lt(2n, U32.to_nat(D.pick(c, 0, bl))), C.valid(d, t, I, ML, D.pick(c, 0, bl), bd)), True{}) == True{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      VK2(U32.is_ge(bl, 3), d, t, I, ML, bl, bd, {==}, hk)

# too_far keeps a match of at least 3 only when it is valid
def VK(+d: Nat, +t: Arr.D.BT, +I: Nat, +ML: Nat, +bl: U32, +bd: U32, +hk: {C.keep(d, t, I, ML, 0, bl, bd) == True{} : Bool}) -> {Bool.pick(Bool, U32.is_ge(D.too_far(bl, bd), 3), Bool.and(Nat.is_lt(2n, U32.to_nat(D.too_far(bl, bd))), C.valid(d, t, I, ML, D.too_far(bl, bd), bd)), True{}) == True{} : Bool}:
  VK1(Bool.and(U32.is_eq(bl, 3), U32.is_gt(bd, 4096)), d, t, I, ML, bl, bd, hk)

def pk.of(c: Bool, +X: Bool, +h: {X == True{} : Bool}) -> {Bool.pick(Bool, c, X, True{}) == True{} : Bool}:
  match c:
    case True{}:
      h
    case False{}:
      {==}

def lt1f(C: Nat, h: {Nat.is_lt(2n, C) == True{} : Bool}) -> {Nat.is_lt(C, 1n) == False{} : Bool}:
  match C:
    case 0n:
      C.clash.ft({Nat.is_lt(0n, 1n) == False{} : Bool}, h)
    case 1n+c:
      match c:
        case 0n:
          {==}
        case 1n+e:
          {==}

def ejn(I: Nat, C: Nat, h: {Nat.is_lt(2n, C) == True{} : Bool}) -> {Nat.add(1n+I, Nat.sub(C, 1n)) == Nat.add(I, C) : Nat}:
  match C:
    case 0n:
      C.clash.ft({Nat.add(1n+I, Nat.sub(0n, 1n)) == Nat.add(I, 0n) : Nat}, h)
    case 1n+c:
      Equal.trans(Nat, Nat.add(1n+I, Nat.sub(1n+c, 1n)), 1n+Nat.add(I, c), Nat.add(I, 1n+c), Equal.cong(Nat, Nat, z => 1n+Nat.add(I, z), Nat.sub(c, 0n), c, C.sub0(c)), Equal.sym(Nat, Nat.add(I, 1n+c), 1n+Nat.add(I, c), Arr.C4.Nat.add_succ(I, c)))

# (1 + I) + (cl - 1) == I + cl for cl > 2
def ejf(+I: Nat, +cl: U32, +h: {Nat.is_lt(2n, U32.to_nat(cl)) == True{} : Bool}) -> {Nat.add(1n+I, U32.to_nat((cl - 1 : U32))) == Nat.add(I, U32.to_nat(cl)) : Nat}:
  +e = Arr.BP.U.sub(cl, 1, lt1f(U32.to_nat(cl), h))
  Equal.trans(Nat, Nat.add(1n+I, U32.to_nat((cl - 1 : U32))), Nat.add(1n+I, Nat.sub(U32.to_nat(cl), 1n)), Nat.add(I, U32.to_nat(cl)), Equal.cong(Nat, Nat, z => Nat.add(1n+I, z), U32.to_nat((cl - 1 : U32)), Nat.sub(U32.to_nat(cl), 1n), e), ejn(I, U32.to_nat(cl), h))

# I + cl <= N for a valid match (cl <= ML, I + ML <= N)
def KB(+d: Nat, +t: Arr.D.BT, +I: Nat, +ML: Nat, +N: Nat, +cl: U32, +cd: U32, +hval: {C.valid(d, t, I, ML, cl, cd) == True{} : Bool}, +hle: {Nat.is_lt(Nat.add(I, ML), 1n+N) == True{} : Bool}) -> {Nat.is_lt(Nat.add(I, U32.to_nat(cl)), 1n+N) == True{} : Bool}:
  +CL = U32.to_nat(cl)
  +A0 = Nat.is_lt(0n, U32.to_nat(cd))
  +A1 = U32.is_le(cd, 32768)
  +A2 = Nat.is_lt(U32.to_nat(cd), 1n+I)
  +A3 = Nat.is_lt(CL, 1n+ML)
  +A4 = L.eqrun(CL, d, t, I, Nat.sub(I, U32.to_nat(cd)))
  +hcl = Arr.BP.and.l(A3, A4, Arr.BP.and.r(A2, Bool.and(A3, A4), Arr.BP.and.r(A1, Bool.and(A2, Bool.and(A3, A4)), Arr.BP.and.r(A0, Bool.and(A1, Bool.and(A2, Bool.and(A3, A4))), hval))))
  Nt.le.lt(Nat.add(I, CL), Nat.add(I, ML), 1n+N, R.addl.le(I, CL, ML, hcl), hle)

def TF(ins: Bool, +d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +i: U32, +n: U32, +cl: U32, +I: Nat, +K: Nat, +Db: Nat,
    +ht1: {C.tle(1n+I, th) == True{} : Bool}, +hp1: {C.tle(1n+I, tp) == True{} : Bool}, +hIK: {Nat.is_lt(1n+I, 1n+K) == True{} : Bool},
    +e1: {U32.to_nat((i + 1 : U32)) == 1n+I : Nat}, +hJ: {Nat.is_lt(Nat.add(1n+I, U32.to_nat((cl - 1 : U32))), 1n+K) == True{} : Bool},
    +hDb: {Nat.is_lt(Db, 32n) == True{} : Bool}, +hKb: {Nat.is_lt(K, Arr.AR.P2(Db)) == True{} : Bool}) -> {T.tle2(K, fins(d, t, th, tp, i, n, cl, ins)) == True{} : Bool}:
  match ins:
    case True{}:
      T.ILI(U32.to_nat((cl - 1 : U32)), d, t, th, tp, (i + 1 : U32), n, 1n+I, K, 1n+I, Db, ht1, hp1, hIK, e1, hJ, hDb, hKb)
    case False{}:
      Arr.BP.and.mk(C.tle(K, th), C.tle(K, tp), T.tle.mono(1n+I, K, th, ht1, hIK), T.tle.mono(1n+I, K, tp, hp1, hIK))

def VC(hit: Bool, +d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +i: U32, +n: U32, +maxins: U32, +cl: U32, +cd: U32, +I: Nat, +ML: Nat, +N: Nat, +Db: Nat,
    +hI: {U32.to_nat(i) == I : Nat}, +e1: {U32.to_nat((i + 1 : U32)) == 1n+I : Nat},
    +hDb: {Nat.is_lt(Db, 32n) == True{} : Bool}, +hNb: {Nat.is_lt(Nat.add(N, 3n), Arr.AR.P2(Db)) == True{} : Bool},
    +hle: {Bool.pick(Bool, hit, Nat.is_lt(Nat.add(I, ML), 1n+N), True{}) == True{} : Bool},
    +ht1: {C.tle(1n+I, th) == True{} : Bool}, +hp1: {C.tle(1n+I, tp) == True{} : Bool},
    +hv: {Bool.pick(Bool, hit, Bool.and(Nat.is_lt(2n, U32.to_nat(cl)), C.valid(d, t, I, ML, cl, cd)), True{}) == True{} : Bool})
    -> {fgood(d, t, I, ML, fcl(d, t, th, tp, i, n, maxins, cl, cd, hit)) == True{} : Bool}:
  match hit:
    case True{}:
      +CL = U32.to_nat(cl)
      +K = Nat.add(I, CL)
      +h2c = Arr.BP.and.l(Nat.is_lt(2n, CL), C.valid(d, t, I, ML, cl, cd), hv)
      +hval = Arr.BP.and.r(Nat.is_lt(2n, CL), C.valid(d, t, I, ML, cl, cd), hv)
      +hK = KB(d, t, I, ML, N, cl, cd, hval, hle)
      +hNP = Nt.le.lt(N, Nat.add(N, 3n), Arr.AR.P2(Db), L.le.add(N, 3n), hNb)
      +hKb = Nt.le.lt(K, N, Arr.AR.P2(Db), hK, hNP)
      +eK = add.ok(Db, hDb, i, cl, I, CL, hI, {==}, hKb)
      +X = U32.to_nat((cl - 1 : U32))
      +ej = ejf(I, cl, h2c)
      +hJ = Equal.trans(Bool, Nat.is_lt(Nat.add(1n+I, X), 1n+K), Nat.is_lt(K, 1n+K), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+K), Nat.add(1n+I, X), K, ej), Nt.lt.self2(K))
      +hIK = Equal.trans(Bool, Nat.is_lt(1n+I, 1n+K), Nat.is_lt(1n+I, 1n+Nat.add(1n+I, X)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(1n+I, 1n+z), K, Nat.add(1n+I, X), Equal.sym(Nat, Nat.add(1n+I, X), K, ej)), L.le.add(1n+I, X))
      +FI = fins(d, t, th, tp, i, n, cl, U32.is_le(cl, maxins))
      Equal.trans(Bool, Bool.and(T.tle2(U32.to_nat((i + cl : U32)), FI), Bool.and(Nat.is_lt(2n, CL), Bool.and(Nat.is_eq(U32.to_nat((i + cl : U32)), K), C.valid(d, t, I, ML, cl, cd)))), Bool.and(T.tle2(K, FI), Bool.and(Nat.is_lt(2n, CL), Bool.and(Nat.is_eq(K, K), C.valid(d, t, I, ML, cl, cd)))), True{},
        Equal.cong(Nat, Bool, z => Bool.and(T.tle2(z, FI), Bool.and(Nat.is_lt(2n, CL), Bool.and(Nat.is_eq(z, K), C.valid(d, t, I, ML, cl, cd)))), U32.to_nat((i + cl : U32)), K, eK),
        Arr.BP.and.mk(T.tle2(K, FI), Bool.and(Nat.is_lt(2n, CL), Bool.and(Nat.is_eq(K, K), C.valid(d, t, I, ML, cl, cd))), TF(U32.is_le(cl, maxins), d, t, th, tp, i, n, cl, I, K, Db, ht1, hp1, hIK, e1, hJ, hDb, hKb),
          Arr.BP.and.mk(Nat.is_lt(2n, CL), Bool.and(Nat.is_eq(K, K), C.valid(d, t, I, ML, cl, cd)), h2c, Arr.BP.and.mk(Nat.is_eq(K, K), C.valid(d, t, I, ML, cl, cd), eqn.refl(K), hval))))
    case False{}:
      +B = Pk.M.byte(d, t, U32.to_nat(i))
      +eb = Equal.trans(Bool, U32.is_eq(B, Pk.M.byte(d, t, I)), U32.is_eq(Pk.M.byte(d, t, I), Pk.M.byte(d, t, I)), True{}, Equal.cong(Nat, Bool, z => U32.is_eq(Pk.M.byte(d, t, z), Pk.M.byte(d, t, I)), U32.to_nat(i), I, hI), G.ueq.refl(Pk.M.byte(d, t, I)))
      Equal.trans(Bool, Bool.and(T.tle2(U32.to_nat((i + 1 : U32)), T.MT{th, tp}), Bool.and(U32.is_eq(B, Pk.M.byte(d, t, I)), Nat.is_eq(U32.to_nat((i + 1 : U32)), 1n+I))), Bool.and(T.tle2(1n+I, T.MT{th, tp}), Bool.and(U32.is_eq(B, Pk.M.byte(d, t, I)), Nat.is_eq(1n+I, 1n+I))), True{},
        Equal.cong(Nat, Bool, z => Bool.and(T.tle2(z, T.MT{th, tp}), Bool.and(U32.is_eq(B, Pk.M.byte(d, t, I)), Nat.is_eq(z, 1n+I))), U32.to_nat((i + 1 : U32)), 1n+I, e1),
        Arr.BP.and.mk(T.tle2(1n+I, T.MT{th, tp}), Bool.and(U32.is_eq(B, Pk.M.byte(d, t, I)), Nat.is_eq(1n+I, 1n+I)), Arr.BP.and.mk(C.tle(1n+I, th), C.tle(1n+I, tp), ht1, hp1),
          Arr.BP.and.mk(U32.is_eq(B, Pk.M.byte(d, t, I)), Nat.is_eq(1n+I, 1n+I), eb, eqn.refl(1n+I))))

def BI(ins: Bool, +d: Nat, +i: U32, +n: U32, +cl: U32, +I: Nat, +N: Nat, +Db: Nat, +e1: {U32.to_nat((i + 1 : U32)) == 1n+I : Nat},
    +hJ: {Nat.is_lt(Nat.add(1n+I, U32.to_nat((cl - 1 : U32))), 1n+N) == True{} : Bool}, +hDb: {Nat.is_lt(Db, 32n) == True{} : Bool},
    +hNP: {Nat.is_lt(N, Arr.AR.P2(Db)) == True{} : Bool}, +hZn: {Nat.is_lt(1n+Pk.q4(N), Arr.AR.P2(d)) == True{} : Bool}) -> {bins(d, i, n, cl, ins) == True{} : Bool}:
  match ins:
    case True{}:
      T.IB(U32.to_nat((cl - 1 : U32)), d, (i + 1 : U32), n, 1n+I, N, Db, e1, hJ, hDb, hNP, hZn)
    case False{}:
      {==}

def BC(hit: Bool, +d: Nat, +t: Arr.D.BT, +i: U32, +n: U32, +maxins: U32, +cl: U32, +cd: U32, +I: Nat, +ML: Nat, +N: Nat, +Db: Nat,
    +e1: {U32.to_nat((i + 1 : U32)) == 1n+I : Nat},
    +hDb: {Nat.is_lt(Db, 32n) == True{} : Bool}, +hNb: {Nat.is_lt(Nat.add(N, 3n), Arr.AR.P2(Db)) == True{} : Bool},
    +hZn: {Nat.is_lt(1n+Pk.q4(N), Arr.AR.P2(d)) == True{} : Bool},
    +hle: {Bool.pick(Bool, hit, Nat.is_lt(Nat.add(I, ML), 1n+N), True{}) == True{} : Bool},
    +hv: {Bool.pick(Bool, hit, Bool.and(Nat.is_lt(2n, U32.to_nat(cl)), C.valid(d, t, I, ML, cl, cd)), True{}) == True{} : Bool})
    -> {fbc(d, i, n, cl, maxins, hit) == True{} : Bool}:
  match hit:
    case True{}:
      +CL = U32.to_nat(cl)
      +h2c = Arr.BP.and.l(Nat.is_lt(2n, CL), C.valid(d, t, I, ML, cl, cd), hv)
      +hval = Arr.BP.and.r(Nat.is_lt(2n, CL), C.valid(d, t, I, ML, cl, cd), hv)
      +hK = KB(d, t, I, ML, N, cl, cd, hval, hle)
      +hNP = Nt.le.lt(N, Nat.add(N, 3n), Arr.AR.P2(Db), L.le.add(N, 3n), hNb)
      +X = U32.to_nat((cl - 1 : U32))
      +hJ = Equal.trans(Bool, Nat.is_lt(Nat.add(1n+I, X), 1n+N), Nat.is_lt(Nat.add(I, CL), 1n+N), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+N), Nat.add(1n+I, X), Nat.add(I, CL), ejf(I, cl, h2c)), hK)
      BI(U32.is_le(cl, maxins), d, i, n, cl, I, N, Db, e1, hJ, hDb, hNP, hZn)
    case False{}:
      {==}

# both facts at once on a walk's result whose invariant holds
def VD(r: C.ChR, +d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +i: U32, +n: U32, +maxins: U32, +I: Nat, +ML: Nat, +N: Nat, +Db: Nat,
    +hI: {U32.to_nat(i) == I : Nat}, +e1: {U32.to_nat((i + 1 : U32)) == 1n+I : Nat},
    +hDb: {Nat.is_lt(Db, 32n) == True{} : Bool}, +hNb: {Nat.is_lt(Nat.add(N, 3n), Arr.AR.P2(Db)) == True{} : Bool},
    +hZn: {Nat.is_lt(1n+Pk.q4(N), Arr.AR.P2(d)) == True{} : Bool},
    +hle: {Nat.is_lt(Nat.add(I, ML), 1n+N) == True{} : Bool},
    +ht1: {C.tle(1n+I, th) == True{} : Bool}, +hp1: {C.tle(1n+I, tp) == True{} : Bool},
    +hc: {C.cinv(d, t, I, ML, 0, i, r) == True{} : Bool})
    -> {Bool.and(fgood(d, t, I, ML, fdec(d, t, th, tp, i, n, maxins, r)), fbd(d, i, n, maxins, r)) == True{} : Bool}:
  match r:
    case C.ChR{+bl, +bd, +tail, +cand, +more}:
      +hk = Arr.BP.and.l(C.keep(d, t, I, ML, 0, bl, bd), Bool.pick(Bool, more, C.cok(I, i, cand), True{}), hc)
      +hit = U32.is_ge(D.too_far(bl, bd), 3)
      +cl = D.too_far(bl, bd)
      +hl = pk.of(hit, Nat.is_lt(Nat.add(I, ML), 1n+N), hle)
      +hv = VK(d, t, I, ML, bl, bd, hk)
      Arr.BP.and.mk(fgood(d, t, I, ML, fcl(d, t, th, tp, i, n, maxins, cl, bd, hit)), fbc(d, i, n, cl, maxins, hit),
        VC(hit, d, t, th, tp, i, n, maxins, cl, bd, I, ML, N, Db, hI, e1, hDb, hNb, hl, ht1, hp1, hv),
        BC(hit, d, t, i, n, maxins, cl, bd, I, ML, N, Db, e1, hDb, hNb, hZn, hl, hv))

def FVB1(ok: Bool, +d: Nat, +t: Arr.D.BT, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool},
    +th: Arr.D.BT, +tp: Arr.D.BT, +i: U32, +n: U32, +lazy: U32, +nice: U32, +chn: U32, +I: Nat, +N: Nat, +Db: Nat,
    +hI: {U32.to_nat(i) == I : Nat}, +hN: {U32.to_nat(n) == N : Nat}, +hin: {Nat.is_lt(I, N) == True{} : Bool},
    +hDb: {Nat.is_lt(Db, 32n) == True{} : Bool}, +hNb: {Nat.is_lt(Nat.add(N, 3n), Arr.AR.P2(Db)) == True{} : Bool},
    +hZ: {Nat.is_lt(1n+Pk.q4(4n+N), Arr.AR.P2(d)) == True{} : Bool},
    +ht: {C.tle(I, th) == True{} : Bool}, +hp: {C.tle(I, tp) == True{} : Bool},
    +eok: {U32.is_lt((i + 3 : U32), n) == ok : Bool})
    -> {Bool.and(fgood(d, t, I, U32.to_nat(G.mml(i, n)), fst1(d, t, th, tp, i, n, lazy, nice, chn, ok)), fbo(d, t, th, tp, i, n, lazy, nice, chn, ok)) == True{} : Bool}:
  match ok:
    case False{}:
      +ML = U32.to_nat(G.mml(i, n))
      +e1 = L.inc.ok(Db, hDb, i, I, hI, i1.lt(I, N, Db, hin, hNb))
      +hIs = Nt.lt.succ(I, 1n+I, Nt.lt.self2(I))
      Arr.BP.and.mk(fgood(d, t, I, ML, fst1(d, t, th, tp, i, n, lazy, nice, chn, False{})), True{},
        VC(False{}, d, t, th, tp, i, n, lazy, D.too_far(0, 0), 0, I, ML, N, Db, hI, e1, hDb, hNb, {==}, T.tle.mono(I, 1n+I, th, ht, hIs), T.tle.mono(I, 1n+I, tp, hp, hIs), {==}), {==})
    case True{}:
      +ML = U32.to_nat(G.mml(i, n))
      +e1 = L.inc.ok(Db, hDb, i, I, hI, i1.lt(I, N, Db, hin, hNb))
      +hIs = Nt.lt.succ(I, 1n+I, Nt.lt.self2(I))
      +M = T.mix(d, t, th, tp, i)
      +th1 = T.mth(M)
      +tp1 = T.mtp(M)
      +c4 = mc4(M)
      +c3 = mc3(M)
      +RR = fR(d, t, th, tp, i, n, nice, chn)
      +ht1 = T.INSp(True{}, d, t, th, tp, i, I, ht, hp)
      +hj = Equal.trans(Bool, Nat.is_lt(U32.to_nat((i + 1 : U32)), 1n+(1n+I)), Nat.is_lt(1n+I, 1n+(1n+I)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+(1n+I)), U32.to_nat((i + 1 : U32)), 1n+I, e1), Nt.lt.self2(1n+I))
      +mk = T.INS(True{}, d, t, th, tp, i, I, 1n+I, ht, hp, hIs, hj)
      +hn = hn.of(i, n, I, N, Db, hI, hN, hin, hDb, hNb, eok)
      +mb = R.MLB(i, n, I, N, hI, hN, hn)
      +hm = Arr.BP.and.l(Nat.is_lt(3n, ML), Nat.is_lt(Nat.add(I, ML), 1n+N), mb)
      +hle = Arr.BP.and.r(Nat.is_lt(3n, ML), Nat.is_lt(Nat.add(I, ML), 1n+N), mb)
      +hZ1 = R.ZB(d, I, ML, N, hle, hZ)
      +inv = R.ENT.inv(d, t, tp1, i, n, c4, c3, chn, nice, 0, I, hI, ht1, mok.c3(I, 1n+I, M, mk), mok.c4(I, 1n+I, M, mk), hm, h2, hZ1)
      VD(RR, d, t, th1, tp1, i, n, lazy, I, ML, N, Db, hI, e1, hDb, hNb, R.hXZ(d, N, hZ), hle, T.mok.th(I, 1n+I, M, mk), T.mok.tp(I, 1n+I, M, mk), inv)

# the greedy step's token is the byte at i or a valid match of at least 3
# (ending at most at n), and the tables stay at most the next position
def FV(+d: Nat, +t: Arr.D.BT, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool},
    +th: Arr.D.BT, +tp: Arr.D.BT, +i: U32, +n: U32, +lazy: U32, +nice: U32, +chn: U32, +I: Nat, +N: Nat, +Db: Nat,
    +hI: {U32.to_nat(i) == I : Nat}, +hN: {U32.to_nat(n) == N : Nat}, +hin: {Nat.is_lt(I, N) == True{} : Bool},
    +hDb: {Nat.is_lt(Db, 32n) == True{} : Bool}, +hNb: {Nat.is_lt(Nat.add(N, 3n), Arr.AR.P2(Db)) == True{} : Bool},
    +hZ: {Nat.is_lt(1n+Pk.q4(4n+N), Arr.AR.P2(d)) == True{} : Bool},
    +ht: {C.tle(I, th) == True{} : Bool}, +hp: {C.tle(I, tp) == True{} : Bool})
    -> {fgood(d, t, I, U32.to_nat(G.mml(i, n)), fstep(d, t, th, tp, i, n, lazy, nice, chn)) == True{} : Bool}:
  +OK = U32.is_lt((i + 3 : U32), n)
  Arr.BP.and.l(fgood(d, t, I, U32.to_nat(G.mml(i, n)), fst1(d, t, th, tp, i, n, lazy, nice, chn, OK)), fbo(d, t, th, tp, i, n, lazy, nice, chn, OK),
    FVB1(OK, d, t, h2, th, tp, i, n, lazy, nice, chn, I, N, Db, hI, hN, hin, hDb, hNb, hZ, ht, hp, {==}))

# FA's read bound
def FBO(+d: Nat, +t: Arr.D.BT, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool},
    +th: Arr.D.BT, +tp: Arr.D.BT, +i: U32, +n: U32, +lazy: U32, +nice: U32, +chn: U32, +I: Nat, +N: Nat, +Db: Nat,
    +hI: {U32.to_nat(i) == I : Nat}, +hN: {U32.to_nat(n) == N : Nat}, +hin: {Nat.is_lt(I, N) == True{} : Bool},
    +hDb: {Nat.is_lt(Db, 32n) == True{} : Bool}, +hNb: {Nat.is_lt(Nat.add(N, 3n), Arr.AR.P2(Db)) == True{} : Bool},
    +hZ: {Nat.is_lt(1n+Pk.q4(4n+N), Arr.AR.P2(d)) == True{} : Bool},
    +ht: {C.tle(I, th) == True{} : Bool}, +hp: {C.tle(I, tp) == True{} : Bool})
    -> {fbo(d, t, th, tp, i, n, lazy, nice, chn, U32.is_lt((i + 3 : U32), n)) == True{} : Bool}:
  +OK = U32.is_lt((i + 3 : U32), n)
  Arr.BP.and.r(fgood(d, t, I, U32.to_nat(G.mml(i, n)), fst1(d, t, th, tp, i, n, lazy, nice, chn, OK)), fbo(d, t, th, tp, i, n, lazy, nice, chn, OK),
    FVB1(OK, d, t, h2, th, tp, i, n, lazy, nice, chn, I, N, Db, hI, hN, hin, hDb, hNb, hZ, ht, hp, {==}))

# What a valid token decodes to
# -----------------------------

# bytes 0 .. J - 1 of the chunk tree, most recent first
def pre(+d: Nat, +t: Arr.D.BT, J: Nat) -> List<&2, U32>:
  match J:
    case 0n:
      []
    case 1n+(+p):
      Con{Pk.M.byte(d, t, p), pre(d, t, p)}

# a token after history h (stream.bend's copy semantics)
def ksem(k: TkM, +h: List<&2, U32>) -> List<&2, U32>:
  match k:
    case TML{+b}:
      Con{b, h}
    case TMC{+l, +dd}:
      St.rep(U32.to_nat(l), U32.to_nat(dd), h)

def xeq(n: Nat, x: Word(n), y: Word(n), h: {L.iszero(n, Word.xor(n, x, y)) == True{} : Bool}) -> {x == y : Word(n)}:
  match n x y:
    case 0n WNil{} WNil{}:
      {==}
    case 1n+(+p) WCon{True{}, +s} WCon{True{}, +r}:
      Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z}, s, r, xeq(p, s, r, h))
    case 1n+(+p) WCon{False{}, +s} WCon{False{}, +r}:
      Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, s, r, xeq(p, s, r, h))
    case 1n+(+p) WCon{True{}, +s} WCon{False{}, +r}:
      C.clash.ft({WCon{True{}, s} == WCon{False{}, r} : Word(1n+p)}, h)
    case 1n+(+p) WCon{False{}, +s} WCon{True{}, +r}:
      C.clash.ft({WCon{False{}, s} == WCon{True{}, r} : Word(1n+p)}, h)

# agreeing bytes are equal bytes
def BtE(+d: Nat, +t: Arr.D.BT, +a: Nat, +b: Nat, +h: {L.weq(Lb.Bt(d, t, a), Lb.Bt(d, t, b)) == True{} : Bool}) -> {Pk.M.byte(d, t, a) == Pk.M.byte(d, t, b) : U32}:
  +z = Word.zero(8n)
  Equal.trans(U32, Pk.M.byte(d, t, a), By.b4(Lb.Bt(d, t, a), z, z, z), Pk.M.byte(d, t, b), Lb.BtM(d, t, a),
    Equal.trans(U32, By.b4(Lb.Bt(d, t, a), z, z, z), By.b4(Lb.Bt(d, t, b), z, z, z), Pk.M.byte(d, t, b), Equal.cong(Word(8n), U32, w => By.b4(w, z, z, z), Lb.Bt(d, t, a), Lb.Bt(d, t, b), xeq(8n, Lb.Bt(d, t, a), Lb.Bt(d, t, b), h)),
      Equal.sym(U32, Pk.M.byte(d, t, b), By.b4(Lb.Bt(d, t, b), z, z, z), Lb.BtM(d, t, b))))

# the byte D back in pre(J) is byte J - D
def bpre(+d: Nat, +t: Arr.D.BT, J: Nat, D: Nat, h0: {Nat.is_lt(0n, D) == True{} : Bool}, h1: {Nat.is_lt(D, 1n+J) == True{} : Bool}) -> {St.back(pre(d, t, J), D) == Pk.M.byte(d, t, Nat.sub(J, D)) : U32}:
  match J D:
    case 0n 0n:
      C.clash.ft({St.back(pre(d, t, 0n), 0n) == Pk.M.byte(d, t, Nat.sub(0n, 0n)) : U32}, h0)
    case 0n 1n+(+e):
      Nt.lt0.no({St.back(pre(d, t, 0n), 1n+e) == Pk.M.byte(d, t, Nat.sub(0n, 1n+e)) : U32}, e, h1)
    case 1n+(+p) 0n:
      C.clash.ft({St.back(pre(d, t, 1n+p), 0n) == Pk.M.byte(d, t, Nat.sub(1n+p, 0n)) : U32}, h0)
    case 1n+(+p) 1n+e:
      match e:
        case 0n:
          Equal.cong(Nat, U32, z => Pk.M.byte(d, t, z), p, Nat.sub(p, 0n), Equal.sym(Nat, Nat.sub(p, 0n), p, C.sub0(p)))
        case 1n+(+f):
          bpre(d, t, p, 1n+f, {==}, h1)

# a valid copy of L bytes at distance D extends pre(I) to pre(L + I)
def REP(L: Nat, +d: Nat, +t: Arr.D.BT, +I: Nat, +D: Nat, +h0: {Nat.is_lt(0n, D) == True{} : Bool}, +h1: {Nat.is_lt(D, 1n+I) == True{} : Bool}, +he: {L.eqrun(L, d, t, I, Nat.sub(I, D)) == True{} : Bool}) -> {St.rep(L, D, pre(d, t, I)) == pre(d, t, Nat.add(L, I)) : List<&2, U32>}:
  match L:
    case 0n:
      {==}
    case 1n+(+p):
      +w = Arr.BP.and.l(L.weq(Lb.Bt(d, t, I), Lb.Bt(d, t, Nat.sub(I, D))), L.eqrun(p, d, t, 1n+I, 1n+Nat.sub(I, D)), he)
      +hr = Arr.BP.and.r(L.weq(Lb.Bt(d, t, I), Lb.Bt(d, t, Nat.sub(I, D))), L.eqrun(p, d, t, 1n+I, 1n+Nat.sub(I, D)), he)
      +eb = Equal.trans(U32, St.back(pre(d, t, I), D), Pk.M.byte(d, t, Nat.sub(I, D)), Pk.M.byte(d, t, I), bpre(d, t, I, D, h0, h1), Equal.sym(U32, Pk.M.byte(d, t, I), Pk.M.byte(d, t, Nat.sub(I, D)), BtE(d, t, I, Nat.sub(I, D), w)))
      +ec = Equal.cong(U32, List<&2, U32>, z => Con{z, pre(d, t, I)}, St.back(pre(d, t, I), D), Pk.M.byte(d, t, I), eb)
      +hr2 = Equal.trans(Bool, L.eqrun(p, d, t, 1n+I, Nat.sub(1n+I, D)), L.eqrun(p, d, t, 1n+I, 1n+Nat.sub(I, D)), True{}, Equal.cong(Nat, Bool, z => L.eqrun(p, d, t, 1n+I, z), Nat.sub(1n+I, D), 1n+Nat.sub(I, D), C.subsucc(I, D, h1)), hr)
      +ih = REP(p, d, t, 1n+I, D, h0, Nt.lt.succ(D, 1n+I, h1), hr2)
      Equal.trans(List<&2, U32>, St.rep(p, D, Con{St.back(pre(d, t, I), D), pre(d, t, I)}), St.rep(p, D, pre(d, t, 1n+I)), pre(d, t, 1n+Nat.add(p, I)),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => St.rep(p, D, z), Con{St.back(pre(d, t, I), D), pre(d, t, I)}, pre(d, t, 1n+I), ec),
        Equal.trans(List<&2, U32>, St.rep(p, D, pre(d, t, 1n+I)), pre(d, t, Nat.add(p, 1n+I)), pre(d, t, 1n+Nat.add(p, I)), ih,
          Equal.cong(Nat, List<&2, U32>, z => pre(d, t, z), Nat.add(p, 1n+I), 1n+Nat.add(p, I), Arr.C4.Nat.add_succ(p, I))))

# a token satisfying kok extends pre(I) to pre(J)
def KS(k: TkM, +d: Nat, +t: Arr.D.BT, +I: Nat, +ML: Nat, +J: Nat, +hk: {kok(d, t, I, ML, J, k) == True{} : Bool}) -> {ksem(k, pre(d, t, I)) == pre(d, t, J) : List<&2, U32>}:
  match k:
    case TML{+b}:
      +B = Pk.M.byte(d, t, I)
      +eb = L.ueq(b, B, Arr.BP.and.l(U32.is_eq(b, B), Nat.is_eq(J, 1n+I), hk))
      +eJ = Pk.eq.true(J, 1n+I, Arr.BP.and.r(U32.is_eq(b, B), Nat.is_eq(J, 1n+I), hk))
      Equal.trans(List<&2, U32>, Con{b, pre(d, t, I)}, pre(d, t, 1n+I), pre(d, t, J), Equal.cong(U32, List<&2, U32>, z => Con{z, pre(d, t, I)}, b, B, eb),
        Equal.cong(Nat, List<&2, U32>, z => pre(d, t, z), 1n+I, J, Equal.sym(Nat, J, 1n+I, eJ)))
    case TMC{+l, +dd}:
      +Lw = U32.to_nat(l)
      +D = U32.to_nat(dd)
      +A0 = Nat.is_lt(0n, D)
      +A1 = U32.is_le(dd, 32768)
      +A2 = Nat.is_lt(D, 1n+I)
      +A3 = Nat.is_lt(Lw, 1n+ML)
      +A4 = L.eqrun(Lw, d, t, I, Nat.sub(I, D))
      +r1 = Arr.BP.and.r(Nat.is_lt(2n, Lw), Bool.and(Nat.is_eq(J, Nat.add(I, Lw)), C.valid(d, t, I, ML, l, dd)), hk)
      +eJ = Pk.eq.true(J, Nat.add(I, Lw), Arr.BP.and.l(Nat.is_eq(J, Nat.add(I, Lw)), C.valid(d, t, I, ML, l, dd), r1))
      +hv = Arr.BP.and.r(Nat.is_eq(J, Nat.add(I, Lw)), C.valid(d, t, I, ML, l, dd), r1)
      +v1 = Arr.BP.and.r(A0, Bool.and(A1, Bool.and(A2, Bool.and(A3, A4))), hv)
      +v2 = Arr.BP.and.r(A1, Bool.and(A2, Bool.and(A3, A4)), v1)
      +h0 = Arr.BP.and.l(A0, Bool.and(A1, Bool.and(A2, Bool.and(A3, A4))), hv)
      +h1 = Arr.BP.and.l(A2, Bool.and(A3, A4), v2)
      +he = Arr.BP.and.r(A3, A4, Arr.BP.and.r(A2, Bool.and(A3, A4), v2))
      Equal.trans(List<&2, U32>, St.rep(Lw, D, pre(d, t, I)), pre(d, t, Nat.add(Lw, I)), pre(d, t, J), REP(Lw, d, t, I, D, h0, h1, he),
        Equal.cong(Nat, List<&2, U32>, z => pre(d, t, z), Nat.add(Lw, I), J, Equal.trans(Nat, Nat.add(Lw, I), Nat.add(I, Lw), J, Arr.C4.Nat.add_comm(Lw, I), Equal.sym(Nat, J, Nat.add(I, Lw), eJ))))

# The step keeps the tables perfect
# ---------------------------------

def mperf(r: T.MT) -> Bool:
  match r:
    case T.MT{+th, +tp}:
      Bool.and(Arr.AR.perf(17n, th), Arr.AR.perf(15n, tp))

def ftb(r: FT) -> T.MT:
  match r:
    case FT{+k, +tb, +j}:
      tb

def ILP(fuel: Nat, +d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +j: U32, +n: U32, +hth: {Arr.AR.perf(17n, th) == True{} : Bool}, +htp: {Arr.AR.perf(15n, tp) == True{} : Bool}) -> {mperf(T.iloop(fuel, d, t, th, tp, j, n)) == True{} : Bool}:
  match fuel:
    case 0n:
      Arr.BP.and.mk(Arr.AR.perf(17n, th), Arr.AR.perf(15n, tp), hth, htp)
    case 1n+(+p):
      +R = T.mins(d, t, th, tp, j, U32.is_lt((j + 3 : U32), n))
      +pf = T.INSf(U32.is_lt((j + 3 : U32), n), d, t, th, tp, j, hth, htp)
      ILP(p, d, t, T.mth(R), T.mtp(R), (j + 1 : U32), n, Arr.BP.and.l(Arr.AR.perf(17n, T.mth(R)), Arr.AR.perf(15n, T.mtp(R)), pf), Arr.BP.and.r(Arr.AR.perf(17n, T.mth(R)), Arr.AR.perf(15n, T.mtp(R)), pf))

def PI(ins: Bool, +d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +i: U32, +n: U32, +cl: U32, +hth: {Arr.AR.perf(17n, th) == True{} : Bool}, +htp: {Arr.AR.perf(15n, tp) == True{} : Bool}) -> {mperf(fins(d, t, th, tp, i, n, cl, ins)) == True{} : Bool}:
  match ins:
    case True{}:
      ILP(U32.to_nat((cl - 1 : U32)), d, t, th, tp, (i + 1 : U32), n, hth, htp)
    case False{}:
      Arr.BP.and.mk(Arr.AR.perf(17n, th), Arr.AR.perf(15n, tp), hth, htp)

def PC(hit: Bool, +d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +i: U32, +n: U32, +maxins: U32, +cl: U32, +cd: U32, +hth: {Arr.AR.perf(17n, th) == True{} : Bool}, +htp: {Arr.AR.perf(15n, tp) == True{} : Bool}) -> {mperf(ftb(fcl(d, t, th, tp, i, n, maxins, cl, cd, hit))) == True{} : Bool}:
  match hit:
    case True{}:
      PI(U32.is_le(cl, maxins), d, t, th, tp, i, n, cl, hth, htp)
    case False{}:
      Arr.BP.and.mk(Arr.AR.perf(17n, th), Arr.AR.perf(15n, tp), hth, htp)

def PD(r: C.ChR, +d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +i: U32, +n: U32, +maxins: U32, +hth: {Arr.AR.perf(17n, th) == True{} : Bool}, +htp: {Arr.AR.perf(15n, tp) == True{} : Bool}) -> {mperf(ftb(fdec(d, t, th, tp, i, n, maxins, r))) == True{} : Bool}:
  match r:
    case C.ChR{+bl, +bd, +tail, +cand, +more}:
      PC(U32.is_ge(D.too_far(bl, bd), 3), d, t, th, tp, i, n, maxins, D.too_far(bl, bd), bd, hth, htp)

def FP1(ok: Bool, +d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +i: U32, +n: U32, +maxins: U32, +nice: U32, +chn: U32, +hth: {Arr.AR.perf(17n, th) == True{} : Bool}, +htp: {Arr.AR.perf(15n, tp) == True{} : Bool}) -> {mperf(ftb(fst1(d, t, th, tp, i, n, maxins, nice, chn, ok))) == True{} : Bool}:
  match ok:
    case True{}:
      +M = T.mix(d, t, th, tp, i)
      +pf = T.INSf(True{}, d, t, th, tp, i, hth, htp)
      PD(fR(d, t, th, tp, i, n, nice, chn), d, t, T.mth(M), T.mtp(M), i, n, maxins, Arr.BP.and.l(Arr.AR.perf(17n, T.mth(M)), Arr.AR.perf(15n, T.mtp(M)), pf), Arr.BP.and.r(Arr.AR.perf(17n, T.mth(M)), Arr.AR.perf(15n, T.mtp(M)), pf))
    case False{}:
      PD(C.ChR{0, 0, 0, 0, False{}}, d, t, th, tp, i, n, maxins, hth, htp)

# the greedy step's tables stay perfect (hd depth 17, prev depth 15)
def FP(+d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +i: U32, +n: U32, +maxins: U32, +nice: U32, +chn: U32, +hth: {Arr.AR.perf(17n, th) == True{} : Bool}, +htp: {Arr.AR.perf(15n, tp) == True{} : Bool}) -> {mperf(ftb(fstep(d, t, th, tp, i, n, maxins, nice, chn))) == True{} : Bool}:
  FP1(U32.is_lt((i + 3 : U32), n), d, t, th, tp, i, n, maxins, nice, chn, hth, htp)
