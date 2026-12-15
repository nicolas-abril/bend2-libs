# The buffer check (chk.bend) is sound: when rd_check passes on a stopped
# reader (pos bp, cnt bits in buf) over the input window rs, the reader
# start_at builds at the key (byte b, bit j of q = 8 bp - cnt) has the same
# view of the input (reader.bend's VW: the buffered bits, then the bytes
# from pos on) as the stopped one. The refill is reader.bend's model loop
# (mlx) with the check's guard; each byte keeps the view (VW.step).
import Base
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/reader.bend as Rd
import ../../deflate/proof/rbits.bend as RB
import ../../deflate/deflate.bend as D
import ../../byte-words/words.bend as Words
import ../chk.bend as CK
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

# The refill, modelled
# --------------------

# the guard on the Nats: below K bits, at most 24, inside the window
def gd(+rs: List<&2, U32>, +K: Nat, +P: Nat, +C: Nat) -> Bool:
  Bool.and(Nat.is_lt(C, K), Bool.and(Nat.is_lt(C, 25n), Nat.is_lt(P, Pk.lenn(rs))))

def rfx(fuel: Nat, +rs: List<&2, U32>, +K: Nat, +pos: U32, +buf: U32, +cnt: U32, +P: Nat, +C: Nat) -> Rd.MB:
  match fuel:
    case 0n:
      Rd.MB{pos, buf, cnt, P, C}
    case 1n+(+p):
      Bool.pick(Rd.MB, gd(rs, K, P, C), rfx(p, rs, K, (pos + 1 : U32), U32.or(buf, U32.shln(Pk.Sp(rs, P), C)), (cnt + 8 : U32), 1n+P, Nat.add(C, 8n)), Rd.MB{pos, buf, cnt, P, C})

# the code's guard is the model's
def GO(+cnt: U32, +kk: U32, +pos: U32, +n: U32, +rs: List<&2, U32>, +K: Nat, +P: Nat, +C: Nat, +hC: {U32.to_nat(cnt) == C : Nat}, +hK: {U32.to_nat(kk) == K : Nat}, +hP: {U32.to_nat(pos) == P : Nat}, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}) -> {CK.rf_go(cnt, kk, pos, n) == gd(rs, K, P, C) : Bool}:
  +a = Rd.lt.pos(cnt, kk, C, K, hC, hK)
  +b = Rd.lt.pos(cnt, 25, C, 25n, hC, {==})
  +c = Rd.lt.pos(pos, n, P, Pk.lenn(rs), hP, hn)
  Equal.trans(Bool, Bool.and(U32.is_lt(cnt, kk), Bool.and(U32.is_lt(cnt, 25), U32.is_lt(pos, n))), Bool.and(Nat.is_lt(C, K), Bool.and(U32.is_lt(cnt, 25), U32.is_lt(pos, n))), gd(rs, K, P, C),
    Equal.cong(Bool, Bool, x => Bool.and(x, Bool.and(U32.is_lt(cnt, 25), U32.is_lt(pos, n))), U32.is_lt(cnt, kk), Nat.is_lt(C, K), a),
    Equal.trans(Bool, Bool.and(Nat.is_lt(C, K), Bool.and(U32.is_lt(cnt, 25), U32.is_lt(pos, n))), Bool.and(Nat.is_lt(C, K), Bool.and(Nat.is_lt(C, 25n), U32.is_lt(pos, n))), gd(rs, K, P, C),
      Equal.cong(Bool, Bool, x => Bool.and(Nat.is_lt(C, K), Bool.and(x, U32.is_lt(pos, n))), U32.is_lt(cnt, 25), Nat.is_lt(C, 25n), b),
      Equal.cong(Bool, Bool, x => Bool.and(Nat.is_lt(C, K), Bool.and(Nat.is_lt(C, 25n), x)), U32.is_lt(pos, n), Nat.is_lt(P, Pk.lenn(rs)), c)))

def gd.c(+rs: List<&2, U32>, +K: Nat, +P: Nat, +C: Nat, +h: {gd(rs, K, P, C) == True{} : Bool}) -> {Nat.is_lt(C, 25n) == True{} : Bool}:
  Arr.BP.and.l(Nat.is_lt(C, 25n), Nat.is_lt(P, Pk.lenn(rs)), Arr.BP.and.r(Nat.is_lt(C, K), Bool.and(Nat.is_lt(C, 25n), Nat.is_lt(P, Pk.lenn(rs))), h))

def gd.p(+rs: List<&2, U32>, +K: Nat, +P: Nat, +C: Nat, +h: {gd(rs, K, P, C) == True{} : Bool}) -> {Nat.is_lt(P, Pk.lenn(rs)) == True{} : Bool}:
  Arr.BP.and.r(Nat.is_lt(C, 25n), Nat.is_lt(P, Pk.lenn(rs)), Arr.BP.and.r(Nat.is_lt(C, K), Bool.and(Nat.is_lt(C, 25n), Nat.is_lt(P, Pk.lenn(rs))), h))

# the code's refill is the model's
def RFO(fuel: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat},
    +pos: U32, +buf: U32, +cnt: U32, +kk: U32, +P: Nat, +C: Nat, +K: Nat, +hP: {U32.to_nat(pos) == P : Nat}, +hC: {U32.to_nat(cnt) == C : Nat}, +hK: {U32.to_nat(kk) == K : Nat}, c: Bool, +hc: {gd(rs, K, P, C) == c : Bool})
    -> {CK.rf_loop(fuel, D.Bf{Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt, c}, kk) == Rd.MBr(d, rs, n, rfx(fuel, rs, K, pos, buf, cnt, P, C)) : D.Br}:
  match fuel c:
    case 0n c:
      {==}
    case 1n+(+p) False{}:
      +A2 : Rd.MB = Rd.MB{pos, buf, cnt, P, C}
      +A1 : Rd.MB = rfx(p, rs, K, (pos + 1 : U32), U32.or(buf, U32.shln(Pk.Sp(rs, P), C)), (cnt + 8 : U32), 1n+P, Nat.add(C, 8n))
      Equal.sym(D.Br, Rd.MBr(d, rs, n, Bool.pick(Rd.MB, gd(rs, K, P, C), A1, A2)), Rd.MBr(d, rs, n, A2), Equal.cong(Bool, D.Br, z => Rd.MBr(d, rs, n, Bool.pick(Rd.MB, z, A1, A2)), gd(rs, K, P, C), False{}, hc))
    case 1n+(+p) True{}:
      +A2 : Rd.MB = Rd.MB{pos, buf, cnt, P, C}
      +B1 : U32 = U32.or(buf, U32.shln(Pk.Sp(rs, P), C))
      +A1 : Rd.MB = rfx(p, rs, K, (pos + 1 : U32), B1, (cnt + 8 : U32), 1n+P, Nat.add(C, 8n))
      +hPL = gd.p(rs, K, P, C, hc)
      +h1P = Nt.lelt(1n+P, Pk.lenn(rs), Lk.Bd(d), hPL, hl)
      +hP0 = Pk.lt.pred(P, Lk.Bd(d), h1P)
      +hP1 = Lk.succ.ok(d, h2, pos, P, hP, h1P)
      +hC25 = gd.c(rs, K, P, C, hc)
      +hC8 = Rd.cnt8(cnt, C, hC, Arr.BP.lt.trans(C, 25n, 33n, hC25, {==}))
      +hc2 = GO((cnt + 8 : U32), kk, (pos + 1 : U32), n, rs, K, 1n+P, Nat.add(C, 8n), hC8, hK, hP1, hn)
      +st = Equal.trans(D.Bf, D.bf_step(Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt, kk, U32.is_lt(pos, n)), D.Bf{Arr.AR.toArr(Pk.packr(d, rs)), (pos + 1 : U32), n, U32.or(buf, U32.shln(Pk.Sp(rs, P), U32.to_nat(cnt))), (cnt + 8 : U32), U32.is_lt((cnt + 8 : U32), kk)}, D.Bf{Arr.AR.toArr(Pk.packr(d, rs)), (pos + 1 : U32), n, B1, (cnt + 8 : U32), U32.is_lt((cnt + 8 : U32), kk)},
        Rd.step.ok(d, hd, rs, hl, pos, n, buf, cnt, kk, P, hP, hP0, hn),
        Equal.cong(Nat, D.Bf, z => D.Bf{Arr.AR.toArr(Pk.packr(d, rs)), (pos + 1 : U32), n, U32.or(buf, U32.shln(Pk.Sp(rs, P), z)), (cnt + 8 : U32), U32.is_lt((cnt + 8 : U32), kk)}, U32.to_nat(cnt), C, hC))
      +ih = RFO(p, d, hd, h2, rs, hl, n, hn, (pos + 1 : U32), B1, (cnt + 8 : U32), kk, 1n+P, Nat.add(C, 8n), K, hP1, hC8, hK, CK.rf_go((cnt + 8 : U32), kk, (pos + 1 : U32), n), Equal.sym(Bool, CK.rf_go((cnt + 8 : U32), kk, (pos + 1 : U32), n), gd(rs, K, 1n+P, Nat.add(C, 8n)), hc2))
      Equal.trans(D.Br, CK.rf_loop(p, CK.rf_nx(D.bf_step(Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt, kk, U32.is_lt(pos, n)), kk), kk), Rd.MBr(d, rs, n, A1), Rd.MBr(d, rs, n, Bool.pick(Rd.MB, gd(rs, K, P, C), A1, A2)),
        Equal.trans(D.Br, CK.rf_loop(p, CK.rf_nx(D.bf_step(Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt, kk, U32.is_lt(pos, n)), kk), kk), CK.rf_loop(p, CK.rf_nx(D.Bf{Arr.AR.toArr(Pk.packr(d, rs)), (pos + 1 : U32), n, B1, (cnt + 8 : U32), U32.is_lt((cnt + 8 : U32), kk)}, kk), kk), Rd.MBr(d, rs, n, A1),
          Equal.cong(D.Bf, D.Br, r => CK.rf_loop(p, CK.rf_nx(r, kk), kk), D.bf_step(Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt, kk, U32.is_lt(pos, n)), D.Bf{Arr.AR.toArr(Pk.packr(d, rs)), (pos + 1 : U32), n, B1, (cnt + 8 : U32), U32.is_lt((cnt + 8 : U32), kk)}, st), ih),
        Equal.sym(D.Br, Rd.MBr(d, rs, n, Bool.pick(Rd.MB, gd(rs, K, P, C), A1, A2)), Rd.MBr(d, rs, n, A1), Equal.cong(Bool, D.Br, z => Rd.MBr(d, rs, n, Bool.pick(Rd.MB, z, A1, A2)), gd(rs, K, P, C), True{}, hc)))

# what the model's refill keeps: the view, no bits past C, the U32 fields
def RV(+rs: List<&2, U32>, +E: Nat, +P: Nat, +C: Nat, +buf: U32, +M: Rd.MB) -> Data:
  Sigma<&2, &2, {Rd.VWs(rs, E, M) == Rd.VW(rs, E, P, C, buf) : List<&2, Bool>}, _ =>
  Sigma<&2, &2, {Rd.HZs(M) == 0 : U32}, _ =>
  Sigma<&2, &2, {U32.to_nat(Rd.mpos(M)) == Rd.mP(M) : Nat}, _ =>
  {U32.to_nat(Rd.mcnt(M)) == Rd.mC(M) : Nat}>>>

def RV.step(+rs: List<&2, U32>, +E: Nat, +P: Nat, +C: Nat, +buf: U32, +M: Rd.MB, +hz: {U32.shrn(buf, C) == 0 : U32}, +hC25: {Nat.is_lt(C, 25n) == True{} : Bool}, +hPE: {Nat.is_lt(P, E) == True{} : Bool},
    ih: RV(rs, E, 1n+P, Nat.add(C, 8n), U32.or(buf, U32.shln(Pk.Sp(rs, P), C)), M)) -> RV(rs, E, P, C, buf, M):
  match ih:
    case (+v, +r):
      (Equal.trans(List<&2, Bool>, Rd.VWs(rs, E, M), Rd.VW(rs, E, 1n+P, Nat.add(C, 8n), U32.or(buf, U32.shln(Pk.Sp(rs, P), C))), Rd.VW(rs, E, P, C, buf), v,
         Rd.VW.step(rs, E, P, C, Nat.sub(24n, C), buf, hz, Rd.add.sub8(C, 24n, hC25), hPE)), r)

# the model's refill keeps the view (RV)
def RFV(fuel: Nat, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +E: Nat, +hLE: {Nat.is_lt(Pk.lenn(rs), 1n+E) == True{} : Bool},
    +pos: U32, +buf: U32, +cnt: U32, +P: Nat, +C: Nat, +K: Nat, +hP: {U32.to_nat(pos) == P : Nat}, +hC: {U32.to_nat(cnt) == C : Nat}, +hz: {U32.shrn(buf, C) == 0 : U32}, c: Bool, +hc: {gd(rs, K, P, C) == c : Bool})
    -> RV(rs, E, P, C, buf, rfx(fuel, rs, K, pos, buf, cnt, P, C)):
  match fuel c:
    case 0n c:
      ({==}, (hz, (hP, hC)))
    case 1n+(+p) False{}:
      +A2 : Rd.MB = Rd.MB{pos, buf, cnt, P, C}
      +A1 : Rd.MB = rfx(p, rs, K, (pos + 1 : U32), U32.or(buf, U32.shln(Pk.Sp(rs, P), C)), (cnt + 8 : U32), 1n+P, Nat.add(C, 8n))
      +e = Equal.sym(Bool, gd(rs, K, P, C), False{}, hc)
      %e : RV(rs, E, P, C, buf, Bool.pick(Rd.MB, _, A1, A2))
      ({==}, (hz, (hP, hC)))
    case 1n+(+p) True{}:
      +B1 : U32 = U32.or(buf, U32.shln(Pk.Sp(rs, P), C))
      +A2 : Rd.MB = Rd.MB{pos, buf, cnt, P, C}
      +A1 : Rd.MB = rfx(p, rs, K, (pos + 1 : U32), B1, (cnt + 8 : U32), 1n+P, Nat.add(C, 8n))
      +hPL = gd.p(rs, K, P, C, hc)
      +h1P = Nt.lelt(1n+P, Pk.lenn(rs), Lk.Bd(d), hPL, hl)
      +hP1 = Lk.succ.ok(d, h2, pos, P, hP, h1P)
      +hC25 = gd.c(rs, K, P, C, hc)
      +hC8 = Rd.cnt8(cnt, C, hC, Arr.BP.lt.trans(C, 25n, 33n, hC25, {==}))
      +hz1 = RB.rf.hz(C, Nat.sub(24n, C), buf, Pk.Sp(rs, P), hz, Rd.Sp.hi(rs, P), Rd.add.sub8(C, 24n, hC25))
      +hPE = Nt.lelt(1n+P, Pk.lenn(rs), 1n+E, hPL, hLE)
      +e = Equal.sym(Bool, gd(rs, K, P, C), True{}, hc)
      %e : RV(rs, E, P, C, buf, Bool.pick(Rd.MB, _, A1, A2))
      RV.step(rs, E, P, C, buf, A1, hz, hC25, hPE,
        RFV(p, d, h2, rs, hl, E, hLE, (pos + 1 : U32), B1, (cnt + 8 : U32), 1n+P, Nat.add(C, 8n), K, hP1, hC8, hz1, gd(rs, K, 1n+P, Nat.add(C, 8n)), {==}))

# The check
# ---------

# the check's verdict
def ok(r: D.Br & Bool) -> Bool:
  match r:
    case (br, v):
      v

def UEQN(+a: U32, +b: U32) -> {U32.is_eq(a, b) == Nat.is_eq(U32.to_nat(a), U32.to_nat(b)) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), U32.cmp(a, b), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), Equal.sym(Cmp, Nat.cmp(U32.to_nat(a), U32.to_nat(b)), U32.cmp(a, b), Arr.BP.U.cmp(a, b)))

def EQU(+a: U32, +b: U32, +h: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  Nt.uinj(a, b, Pk.eq.true(U32.to_nat(a), U32.to_nat(b), Equal.trans(Bool, Nat.is_eq(U32.to_nat(a), U32.to_nat(b)), U32.is_eq(a, b), True{}, Equal.sym(Bool, U32.is_eq(a, b), Nat.is_eq(U32.to_nat(a), U32.to_nat(b)), UEQN(a, b)), h)))

# what a passed check gives: the key in the window, its bit below 8, and
# start_at's reader (byte b + 1, Cn = 8 - j bits of byte b shifted by j)
# viewing the input as the stopped reader does
def CKR(+rs: List<&2, U32>, +E: Nat, +bp: U32, +buf: U32, +cnt: U32, +P: Nat, +C: Nat) -> Data:
  Sigma<&2, &2, {Nat.is_lt(U32.to_nat(CK.ck_b(bp, cnt)), Pk.lenn(rs)) == True{} : Bool}, _ =>
  Sigma<&2, &2, {Nat.is_lt(U32.to_nat(CK.ck_j(bp, cnt)), 8n) == True{} : Bool}, _ =>
  {Rd.VW(rs, E, 1n+U32.to_nat(CK.ck_b(bp, cnt)), U32.to_nat((8 - CK.ck_j(bp, cnt) : U32)), U32.shrn(Pk.Sp(rs, U32.to_nat(CK.ck_b(bp, cnt))), U32.to_nat(CK.ck_j(bp, cnt)))) == Rd.VW(rs, E, P, C, buf) : List<&2, Bool>}>>

# the three comparisons of a passed check, on the model's refill
def CMP(+rs: List<&2, U32>, +E: Nat, +bp: U32, +buf: U32, +cnt: U32, +P: Nat, +C: Nat, +hP: {U32.to_nat(bp) == P : Nat}, +hC: {U32.to_nat(cnt) == C : Nat}, +X: List<&2, Bool>, +M: Rd.MB,
    +hv: {Rd.VWs(rs, E, M) == X : List<&2, Bool>}, +hp: {U32.to_nat(Rd.mpos(M)) == Rd.mP(M) : Nat}, +hc: {U32.to_nat(Rd.mcnt(M)) == Rd.mC(M) : Nat},
    +h: {Bool.and(U32.is_eq(Rd.mpos(M), bp), Bool.and(U32.is_eq(Rd.mbuf(M), buf), U32.is_eq(Rd.mcnt(M), cnt))) == True{} : Bool}) -> {X == Rd.VW(rs, E, P, C, buf) : List<&2, Bool>}:
  +h1 = Arr.BP.and.l(U32.is_eq(Rd.mpos(M), bp), Bool.and(U32.is_eq(Rd.mbuf(M), buf), U32.is_eq(Rd.mcnt(M), cnt)), h)
  +h23 = Arr.BP.and.r(U32.is_eq(Rd.mpos(M), bp), Bool.and(U32.is_eq(Rd.mbuf(M), buf), U32.is_eq(Rd.mcnt(M), cnt)), h)
  +h2 = Arr.BP.and.l(U32.is_eq(Rd.mbuf(M), buf), U32.is_eq(Rd.mcnt(M), cnt), h23)
  +h3 = Arr.BP.and.r(U32.is_eq(Rd.mbuf(M), buf), U32.is_eq(Rd.mcnt(M), cnt), h23)
  +eP = Equal.trans(Nat, Rd.mP(M), U32.to_nat(Rd.mpos(M)), P, Equal.sym(Nat, U32.to_nat(Rd.mpos(M)), Rd.mP(M), hp),
    Equal.trans(Nat, U32.to_nat(Rd.mpos(M)), U32.to_nat(bp), P, Equal.cong(U32, Nat, u => U32.to_nat(u), Rd.mpos(M), bp, EQU(Rd.mpos(M), bp, h1)), hP))
  +eC = Equal.trans(Nat, Rd.mC(M), U32.to_nat(Rd.mcnt(M)), C, Equal.sym(Nat, U32.to_nat(Rd.mcnt(M)), Rd.mC(M), hc),
    Equal.trans(Nat, U32.to_nat(Rd.mcnt(M)), U32.to_nat(cnt), C, Equal.cong(U32, Nat, u => U32.to_nat(u), Rd.mcnt(M), cnt, EQU(Rd.mcnt(M), cnt, h3)), hC))
  +eB = EQU(Rd.mbuf(M), buf, h2)
  Equal.trans(List<&2, Bool>, X, Rd.VWs(rs, E, M), Rd.VW(rs, E, P, C, buf), Equal.sym(List<&2, Bool>, Rd.VWs(rs, E, M), X, hv),
    Equal.trans(List<&2, Bool>, Rd.VWs(rs, E, M), Rd.VW(rs, E, Rd.mP(M), Rd.mC(M), Rd.mbuf(M)), Rd.VW(rs, E, P, C, buf), Rd.VWs.flat(rs, E, M),
      Equal.trans(List<&2, Bool>, Rd.VW(rs, E, Rd.mP(M), Rd.mC(M), Rd.mbuf(M)), Rd.VW(rs, E, P, Rd.mC(M), Rd.mbuf(M)), Rd.VW(rs, E, P, C, buf),
        Equal.cong(Nat, List<&2, Bool>, x => Rd.VW(rs, E, x, Rd.mC(M), Rd.mbuf(M)), Rd.mP(M), P, eP),
        Equal.trans(List<&2, Bool>, Rd.VW(rs, E, P, Rd.mC(M), Rd.mbuf(M)), Rd.VW(rs, E, P, C, Rd.mbuf(M)), Rd.VW(rs, E, P, C, buf),
          Equal.cong(Nat, List<&2, Bool>, x => Rd.VW(rs, E, P, x, Rd.mbuf(M)), Rd.mC(M), C, eC),
          Equal.cong(U32, List<&2, Bool>, x => Rd.VW(rs, E, P, C, x), Rd.mbuf(M), buf, eB)))))

def CMPV(+rs: List<&2, U32>, +E: Nat, +bp: U32, +buf: U32, +cnt: U32, +P: Nat, +C: Nat, +hP: {U32.to_nat(bp) == P : Nat}, +hC: {U32.to_nat(cnt) == C : Nat}, +P0: Nat, +C0: Nat, +b0: U32, +M: Rd.MB, rv: RV(rs, E, P0, C0, b0, M),
    +h: {Bool.and(U32.is_eq(Rd.mpos(M), bp), Bool.and(U32.is_eq(Rd.mbuf(M), buf), U32.is_eq(Rd.mcnt(M), cnt))) == True{} : Bool}) -> {Rd.VW(rs, E, P0, C0, b0) == Rd.VW(rs, E, P, C, buf) : List<&2, Bool>}:
  match rv:
    case (+v, +r1):
      match r1:
        case (+hz2, +r2):
          match r2:
            case (+hp, +hc):
              CMP(rs, E, bp, buf, cnt, P, C, hP, hC, Rd.VW(rs, E, P0, C0, b0), M, v, hp, hc, h)

def CHK.go(c: Bool, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat},
    +E: Nat, +hLE: {Nat.is_lt(Pk.lenn(rs), 1n+E) == True{} : Bool}, +bp: U32, +buf: U32, +cnt: U32, +P: Nat, +C: Nat, +hP: {U32.to_nat(bp) == P : Nat}, +hC: {U32.to_nat(cnt) == C : Nat},
    +hin: {CK.ck_in(bp, cnt, n) == c : Bool}, +hck: {ok(CK.ck_pre(c, Arr.AR.toArr(Pk.packr(d, rs)), bp, n, buf, cnt)) == True{} : Bool}) -> CKR(rs, E, bp, buf, cnt, P, C):
  match c:
    case False{}:
      Arr.C1.Bool.clash.ft(CKR(rs, E, bp, buf, cnt, P, C), hck)
    case True{}:
      +b = CK.ck_b(bp, cnt)
      +j = CK.ck_j(bp, cnt)
      +Bn = U32.to_nat(b)
      +jn = U32.to_nat(j)
      +hju = Arr.BP.and.l(U32.is_lt(j, 8), U32.is_lt(b, n), hin)
      +hbu = Arr.BP.and.r(U32.is_lt(j, 8), U32.is_lt(b, n), hin)
      +hj8 = Equal.trans(Bool, Nat.is_lt(jn, 8n), U32.is_lt(j, 8), True{}, Equal.sym(Bool, U32.is_lt(j, 8), Nat.is_lt(jn, 8n), Rd.lt.pos(j, 8, jn, 8n, {==}, Rd.eight())), hju)
      +hbn = Equal.trans(Bool, Nat.is_lt(Bn, Pk.lenn(rs)), U32.is_lt(b, n), True{}, Equal.sym(Bool, U32.is_lt(b, n), Nat.is_lt(Bn, Pk.lenn(rs)), Rd.lt.pos(b, n, Bn, Pk.lenn(rs), {==}, hn)), hbu)
      +hBd = Arr.BP.lt.trans(Bn, Pk.lenn(rs), Lk.Bd(d), hbn, hl)
      +x = Pk.Sp(rs, Bn)
      +eb = Equal.trans(Array<U32> & U32, Words.byte_at(Arr.AR.toArr(Pk.packr(d, rs)), b), (Arr.AR.toArr(Pk.packr(d, rs)), Pk.M.byte(d, Pk.packr(d, rs), Bn)), (Arr.AR.toArr(Pk.packr(d, rs)), x), Lk.bt(d, hd, Pk.packr(d, rs), Pk.packr.perf(d, rs), b, Bn, {==}, hBd),
        Equal.cong(U32, Array<U32> & U32, y => (Arr.AR.toArr(Pk.packr(d, rs)), y), Pk.M.byte(d, Pk.packr(d, rs), Bn), x, Pk.Read(d, rs, Bn, Pk.q4.lt(Bn, Arr.AR.P2(d), hBd), hl)))
      +c0 = (8 - j : U32)
      +Cn = U32.to_nat(c0)
      +hj9 = Nt.lt.succ(jn, 8n, hj8)
      +nj = Equal.trans(Bool, Nat.is_lt(U32.to_nat(8), jn), Nat.is_lt(8n, jn), False{}, Equal.cong(Nat, Bool, y => Nat.is_lt(y, jn), U32.to_nat(8), 8n, Rd.eight()), Nt.le.flip(jn, 8n, hj9))
      +eC = Equal.trans(Nat, Cn, Nat.sub(U32.to_nat(8), jn), Nat.sub(8n, jn), Arr.BP.U.sub(8, j, nj), Equal.cong(Nat, Nat, y => Nat.sub(y, jn), U32.to_nat(8), 8n, Rd.eight()))
      +eS = Equal.trans(Nat, Nat.add(Cn, jn), Nat.add(Nat.sub(8n, jn), jn), 8n, Equal.cong(Nat, Nat, y => Nat.add(y, jn), Cn, Nat.sub(8n, jn), eC),
        Equal.trans(Nat, Nat.add(Nat.sub(8n, jn), jn), Nat.add(jn, Nat.sub(8n, jn)), 8n, Arr.C4.Nat.add_comm(Nat.sub(8n, jn), jn), Rd.add.sub(jn, 8n, hj9)))
      +hz = Equal.trans(U32, U32.shrn(U32.shrn(x, jn), Cn), U32.shrn(x, Nat.add(Cn, jn)), 0, RB.shrn.add(x, jn, Cn),
        Equal.trans(U32, U32.shrn(x, Nat.add(Cn, jn)), U32.shrn(x, 8n), 0, Equal.cong(Nat, U32, y => U32.shrn(x, y), Nat.add(Cn, jn), 8n, eS), Rd.Sp.hi(rs, Bn)))
      +h1 = Nt.lelt(1n+Bn, Pk.lenn(rs), Lk.Bd(d), hbn, hl)
      +hP1 = Lk.succ.ok(d, h2, b, Bn, {==}, h1)
      +M = rfx(4n, rs, C, (b + 1 : U32), U32.shrn(x, jn), c0, 1n+Bn, Cn)
      +g0 = CK.rf_go(c0, cnt, (b + 1 : U32), n)
      +eg = GO(c0, cnt, (b + 1 : U32), n, rs, C, 1n+Bn, Cn, {==}, hC, hP1, hn)
      +ro = RFO(4n, d, hd, h2, rs, hl, n, hn, (b + 1 : U32), U32.shrn(x, jn), c0, cnt, 1n+Bn, Cn, C, hP1, {==}, hC, g0, Equal.sym(Bool, g0, gd(rs, C, 1n+Bn, Cn), eg))
      +rv = RFV(4n, d, h2, rs, hl, E, hLE, (b + 1 : U32), U32.shrn(x, jn), c0, 1n+Bn, Cn, C, hP1, {==}, hz, gd(rs, C, 1n+Bn, Cn), {==})
      +e1 = Equal.cong(Array<U32> & U32, Bool, r => ok(CK.ck_go(r, b, j, n, bp, buf, cnt)), Words.byte_at(Arr.AR.toArr(Pk.packr(d, rs)), b), (Arr.AR.toArr(Pk.packr(d, rs)), x), eb)
      +e2 = Equal.cong(D.Br, Bool, r => ok(CK.ck_cmp(r, bp, buf, cnt)), CK.rf_loop(4n, D.Bf{Arr.AR.toArr(Pk.packr(d, rs)), (b + 1 : U32), n, U32.shrn(x, jn), c0, g0}, cnt), Rd.MBr(d, rs, n, M), ro)
      +e3 = Equal.cong(D.Br, Bool, r => ok(CK.ck_cmp(r, bp, buf, cnt)), Rd.MBr(d, rs, n, M), D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(M), n, Rd.mbuf(M), Rd.mcnt(M)}, Rd.MBr.flat(d, rs, n, M))
      +V = Bool.and(U32.is_eq(Rd.mpos(M), bp), Bool.and(U32.is_eq(Rd.mbuf(M), buf), U32.is_eq(Rd.mcnt(M), cnt)))
      +hh = Equal.trans(Bool, V, ok(CK.ck_go(Words.byte_at(Arr.AR.toArr(Pk.packr(d, rs)), b), b, j, n, bp, buf, cnt)), True{},
        Equal.sym(Bool, ok(CK.ck_go(Words.byte_at(Arr.AR.toArr(Pk.packr(d, rs)), b), b, j, n, bp, buf, cnt)), V,
          Equal.trans(Bool, ok(CK.ck_go(Words.byte_at(Arr.AR.toArr(Pk.packr(d, rs)), b), b, j, n, bp, buf, cnt)), ok(CK.ck_cmp(CK.rf_loop(4n, D.Bf{Arr.AR.toArr(Pk.packr(d, rs)), (b + 1 : U32), n, U32.shrn(x, jn), c0, g0}, cnt), bp, buf, cnt)), V, e1,
            Equal.trans(Bool, ok(CK.ck_cmp(CK.rf_loop(4n, D.Bf{Arr.AR.toArr(Pk.packr(d, rs)), (b + 1 : U32), n, U32.shrn(x, jn), c0, g0}, cnt), bp, buf, cnt)), ok(CK.ck_cmp(Rd.MBr(d, rs, n, M), bp, buf, cnt)), V, e2, e3))), hck)
      (hbn, (hj8, CMPV(rs, E, bp, buf, cnt, P, C, hP, hC, 1n+Bn, Cn, U32.shrn(x, jn), M, rv, hh)))

# Exported: a passed check (rd_check on the stopped reader over the input
# window rs) gives the key in the window, its bit below 8, and start_at's
# reader at the key viewing the input as the stopped reader does
def CHK(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat},
    +E: Nat, +hLE: {Nat.is_lt(Pk.lenn(rs), 1n+E) == True{} : Bool}, +bp: U32, +buf: U32, +cnt: U32, +P: Nat, +C: Nat, +hP: {U32.to_nat(bp) == P : Nat}, +hC: {U32.to_nat(cnt) == C : Nat},
    +hck: {ok(CK.rd_check(D.Br{Arr.AR.toArr(Pk.packr(d, rs)), bp, n, buf, cnt})) == True{} : Bool}) -> CKR(rs, E, bp, buf, cnt, P, C):
  CHK.go(CK.ck_in(bp, cnt, n), d, hd, h2, rs, hl, n, hn, E, hLE, bp, buf, cnt, P, C, hP, hC, {==}, hck)

# Exported: with j < 8, the bits left of the key's byte and j make 8
def CN8(+j: U32, +hj8: {Nat.is_lt(U32.to_nat(j), 8n) == True{} : Bool}) -> {Nat.add(U32.to_nat((8 - j : U32)), U32.to_nat(j)) == 8n : Nat}:
  +jn = U32.to_nat(j)
  +hj9 = Nt.lt.succ(jn, 8n, hj8)
  +nj = Equal.trans(Bool, Nat.is_lt(U32.to_nat(8), jn), Nat.is_lt(8n, jn), False{}, Equal.cong(Nat, Bool, y => Nat.is_lt(y, jn), U32.to_nat(8), 8n, Rd.eight()), Nt.le.flip(jn, 8n, hj9))
  +eC = Equal.trans(Nat, U32.to_nat((8 - j : U32)), Nat.sub(U32.to_nat(8), jn), Nat.sub(8n, jn), Arr.BP.U.sub(8, j, nj), Equal.cong(Nat, Nat, y => Nat.sub(y, jn), U32.to_nat(8), 8n, Rd.eight()))
  Equal.trans(Nat, Nat.add(U32.to_nat((8 - j : U32)), jn), Nat.add(Nat.sub(8n, jn), jn), 8n, Equal.cong(Nat, Nat, y => Nat.add(y, jn), U32.to_nat((8 - j : U32)), Nat.sub(8n, jn), eC),
    Equal.trans(Nat, Nat.add(Nat.sub(8n, jn), jn), Nat.add(jn, Nat.sub(8n, jn)), 8n, Arr.C4.Nat.add_comm(Nat.sub(8n, jn), jn), Rd.add.sub(jn, 8n, hj9)))
