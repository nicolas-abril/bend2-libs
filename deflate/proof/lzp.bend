# L6, the greedy step: fa_step on mirrored state follows a model whose
# token is the byte at i or a match found by the chain walk; the model's
# token is valid and the tables stay below the new position. See
# PROOF-PLAN.md (LZ77 layer).
import Base
import ./array.bend as Arr
import ./packed.bend as Pk
import ./lz77.bend as L
import ./lzc.bend as C
import ./lzg.bend as G
import ./lzr.bend as R
import ./lzt.bend as T
import ./link.bend as Lk
import ../deflate.bend as D
import gralha-byte-words@0.1.0.0/words.bend as Words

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
  +b3 = L.lt.trans(Nat.add(I, 3n), Nat.add(N, 3n), Arr.AR.P2(Db), L.lt.add2(I, N, 3n, 3n, hin, {==}), hNb)
  +a3 = add.ok(Db, hDb, i, 3, I, 3n, hI, {==}, b3)
  +eqA = Equal.trans(Bool, Nat.is_lt(Nat.add(I, 3n), N), Nat.is_lt(Nat.add(I, 3n), U32.to_nat(n)), Nat.is_lt(U32.to_nat((i + 3 : U32)), U32.to_nat(n)),
    Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(I, 3n), z), N, U32.to_nat(n), Equal.sym(Nat, U32.to_nat(n), N, hN)),
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(n)), Nat.add(I, 3n), U32.to_nat((i + 3 : U32)), Equal.sym(Nat, U32.to_nat((i + 3 : U32)), Nat.add(I, 3n), a3)))
  Equal.trans(Bool, Nat.is_lt(Nat.add(I, 3n), N), Nat.is_lt(U32.to_nat((i + 3 : U32)), U32.to_nat(n)), True{}, eqA,
    Equal.trans(Bool, Nat.is_lt(U32.to_nat((i + 3 : U32)), U32.to_nat(n)), U32.is_lt((i + 3 : U32), n), True{}, L.u.lt((i + 3 : U32), n), eok))

# 1 + I below 2^Db
def i1.lt(+I: Nat, +N: Nat, +Db: Nat, +hin: {Nat.is_lt(I, N) == True{} : Bool}, +hNb: {Nat.is_lt(Nat.add(N, 3n), Arr.AR.P2(Db)) == True{} : Bool}) -> {Nat.is_lt(1n+I, Arr.AR.P2(Db)) == True{} : Bool}:
  L.le.lt(1n+I, Nat.add(N, 3n), Arr.AR.P2(Db), L.le.lt(1n+I, N, 1n+Nat.add(N, 3n), hin, L.le.add(N, 3n)), hNb)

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
      +hj = Equal.trans(Bool, Nat.is_lt(U32.to_nat((i + 1 : U32)), 1n+(1n+I)), Nat.is_lt(1n+I, 1n+(1n+I)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+(1n+I)), U32.to_nat((i + 1 : U32)), 1n+I, e1), L.lt.self(1n+I))
      +mk = T.INS(True{}, d, t, th, tp, i, I, 1n+I, ht, hp, L.lt.succ(I, 1n+I, L.lt.self(I)), hj)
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
  +hJ = Equal.trans(Bool, Nat.is_lt(U32.to_nat(i), 1n+(4n+N)), Nat.is_lt(I, 1n+(4n+N)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+(4n+N)), U32.to_nat(i), I, hI), L.le.lt(I, N, 1n+(4n+N), L.lt.succ(I, N, hin), L.le.addl(4n, N)))
  +wb = R.wbZ(d, i, 4n+N, hJ, hZ)
  +hi = Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32.shrn(i, 2n)), Arr.AR.P2(d)), Nat.is_lt(Pk.q4(U32.to_nat(i)), Arr.AR.P2(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(d)), U32.to_nat(U32.shrn(i, 2n)), Pk.q4(U32.to_nat(i)), Pk.idx.q(i)), L.lt.pred(Pk.q4(U32.to_nat(i)), Arr.AR.P2(d), wb))
  Equal.trans(D.Lz, D.fa_ins_at(D.ins_at(Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp), i, n), ts, i, n, D.Cf{good, lazy, nice, chn, slow}), D.fa_ins_at(T.ixr(t, T.mins(d, t, th, tp, i, OK)), ts, i, n, D.Cf{good, lazy, nice, chn, slow}), fout(t, ts, n, fstep(d, t, th, tp, i, n, lazy, nice, chn)),
    Equal.cong(D.Ix, D.Lz, x => D.fa_ins_at(x, ts, i, n, D.Cf{good, lazy, nice, chn, slow}), D.ins_at(Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp), i, n), T.ixr(t, T.mins(d, t, th, tp, i, OK)),
      T.IA(d, t, h, hd, th, hth, tp, htp, i, n, T.bin.of(OK, d, i, wb))),
    FB(OK, d, t, h, hd, h2, th, hth, tp, htp, ts, i, n, good, lazy, nice, chn, slow, I, N, Db, hI, hN, hin, hDb, hNb, hZ, ht, hp, hi, {==}, hbo))
