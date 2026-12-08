# compress reads only the bytes it is given, part 4 (E2, the law compress_parts): a batch of at
# most 15237120 bytes (dict + n <= 2^24, packed at a depth D with room)
# compresses to fewer than 64 parts. Level 0 is one leaf; above 0 there is
# one part per chunk (bchunk's TOP.d), and the chunk count
# (n + 253951) / 253952 is at most 60.
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/divmod.bend as DM
import ./chunks.bend as C
import ./chunks2.bend as C2
import ./bchunk.bend as Bc
import ./cdi2.bend as I2
import ./cdi3.bend as I3
import ../deflate.bend as D
import ../../byte-words/words.bend as Words
import ../../proof-kit/nat.bend as Nt
import ../roundtrip.bend as R

def lenK(l: List<&2, C.CkD>) -> Nat:
  match l:
    case Nil{}:
      0n
    case Con{h, t}:
      1n+lenK(t)

# one part per chunk
def RL(L: List<&2, C.CkD>, +cf: D.Cf) -> {R.parts_count(C.runs(C.rlk(L), cf, [])) == lenK(L) : Nat}:
  match L:
    case Nil{}:
      {==}
    case Con{h, +t}:
      Equal.cong(Nat, Nat, z => 1n+z, R.parts_count(C.runs(C.rlk(t), cf, [])), lenK(t), RL(t, cf))

# ckL pushes m chunks
def CL(m: Nat, +acc: List<&2, C.CkD>, +k: U32, +count: U32, +dict: U32, +n: U32, +final: Bool, +ds: Nat, +S: Arr.D.BT) -> {lenK(C2.ckL(m, acc, k, count, dict, n, final, ds, S)) == Nat.add(m, lenK(acc)) : Nat}:
  match m:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Nat, lenK(C2.ckL(1n+p, acc, k, count, dict, n, final, ds, S)), Nat.add(p, 1n+lenK(acc)), 1n+Nat.add(p, lenK(acc)), CL(p, Con{C.CkD{C.cpT(U32.to_nat((((C.ce(dict, n, k) - C.cb(dict, k) + 3) >> 2n) + 3 : U32)), ds, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(dict, k) >> 2n : U32)), U32.to_nat(0)), (C.cs(dict, k) - C.cb(dict, k) : U32), (C.ce(dict, n, k) - C.cb(dict, k) : U32), C.cd(dict, k), final && U32.is_eq((k + 1 : U32), count)}, acc}, (k - 1 : U32), count, dict, n, final, ds, S), Arr.C4.Nat.add_succ(p, lenK(acc)))

# The chunk count
# ---------------

# qa C + ra <= qb C + rb, rb < C: qa <= qb
def DV(qa: Nat, qb: Nat, +C: Nat, +ra: Nat, +rb: Nat, +h: {Nat.is_lt(Nat.add(Nat.mul(qa, C), ra), 1n+Nat.add(Nat.mul(qb, C), rb)) == True{} : Bool}, +hr: {Nat.is_lt(rb, C) == True{} : Bool}) -> {Nat.is_lt(qa, 1n+qb) == True{} : Bool}:
  match qa qb:
    case 0n qb:
      {==}
    case 1n+(+x) 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(1n+x, 1n) == True{} : Bool}, Equal.trans(Bool, True{}, Nat.is_lt(Nat.add(Nat.add(C, Nat.mul(x, C)), ra), C), False{}, Equal.sym(Bool, Nat.is_lt(Nat.add(Nat.add(C, Nat.mul(x, C)), ra), C), True{}, Nt.lelt(Nat.add(Nat.add(C, Nat.mul(x, C)), ra), rb, C, h, hr)),
        Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.add(C, Nat.mul(x, C)), ra), C), Nat.is_lt(Nat.add(C, Nat.add(Nat.mul(x, C), ra)), C), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, C), Nat.add(Nat.add(C, Nat.mul(x, C)), ra), Nat.add(C, Nat.add(Nat.mul(x, C), ra)), Arr.C4.Nat.add_assoc(C, Nat.mul(x, C), ra)), DM.nlt_add(C, Nat.add(Nat.mul(x, C), ra)))))
    case 1n+(+x) 1n+(+y):
      +X = Nat.add(Nat.mul(x, C), ra)
      +Y = Nat.add(Nat.mul(y, C), rb)
      +e1 = Equal.trans(Bool, Nat.is_lt(X, 1n+Y), Nat.is_lt(Nat.add(C, X), Nat.add(C, 1n+Y)), True{}, Equal.sym(Bool, Nat.is_lt(Nat.add(C, X), Nat.add(C, 1n+Y)), Nat.is_lt(X, 1n+Y), Arr.V.Lt.sh(C, X, 1n+Y)),
        Equal.trans(Bool, Nat.is_lt(Nat.add(C, X), Nat.add(C, 1n+Y)), Nat.is_lt(Nat.add(Nat.add(C, Nat.mul(x, C)), ra), 1n+Nat.add(Nat.add(C, Nat.mul(y, C)), rb)), True{},
          Equal.trans(Bool, Nat.is_lt(Nat.add(C, X), Nat.add(C, 1n+Y)), Nat.is_lt(Nat.add(C, X), 1n+Nat.add(C, Y)), Nat.is_lt(Nat.add(Nat.add(C, Nat.mul(x, C)), ra), 1n+Nat.add(Nat.add(C, Nat.mul(y, C)), rb)),
            Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(C, X), z), Nat.add(C, 1n+Y), 1n+Nat.add(C, Y), Arr.C4.Nat.add_succ(C, Y)),
            Equal.trans(Bool, Nat.is_lt(Nat.add(C, X), 1n+Nat.add(C, Y)), Nat.is_lt(Nat.add(Nat.add(C, Nat.mul(x, C)), ra), 1n+Nat.add(C, Y)), Nat.is_lt(Nat.add(Nat.add(C, Nat.mul(x, C)), ra), 1n+Nat.add(Nat.add(C, Nat.mul(y, C)), rb)),
              Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Nat.add(C, Y)), Nat.add(C, X), Nat.add(Nat.add(C, Nat.mul(x, C)), ra), Equal.sym(Nat, Nat.add(Nat.add(C, Nat.mul(x, C)), ra), Nat.add(C, X), Arr.C4.Nat.add_assoc(C, Nat.mul(x, C), ra))),
              Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(Nat.add(C, Nat.mul(x, C)), ra), 1n+z), Nat.add(C, Y), Nat.add(Nat.add(C, Nat.mul(y, C)), rb), Equal.sym(Nat, Nat.add(Nat.add(C, Nat.mul(y, C)), rb), Nat.add(C, Y), Arr.C4.Nat.add_assoc(C, Nat.mul(y, C), rb))))),
          h))
      DV(x, y, C, ra, rb, e1, hr)

# 15237120 <= 2^24
def K24() -> {Nat.is_lt(U32.to_nat(15237120), 1n+Arr.AR.P2(24n)) == True{} : Bool}:
  +h = Equal.trans(Bool, Nat.is_lt(U32.to_nat(15237120), U32.to_nat(Arr.AR.A.pow(24n))), U32.is_lt(15237120, Arr.AR.A.pow(24n)), True{}, Equal.sym(Bool, U32.is_lt(15237120, Arr.AR.A.pow(24n)), Nat.is_lt(U32.to_nat(15237120), U32.to_nat(Arr.AR.A.pow(24n))), C.ult(15237120, Arr.AR.A.pow(24n))), {==})
  Nt.lt.le1(U32.to_nat(15237120), Arr.AR.P2(24n), Equal.trans(Bool, Nat.is_lt(U32.to_nat(15237120), Arr.AR.P2(24n)), Nat.is_lt(U32.to_nat(15237120), U32.to_nat(Arr.AR.A.pow(24n))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(15237120), z), Arr.AR.P2(24n), U32.to_nat(Arr.AR.A.pow(24n)), Equal.sym(Nat, U32.to_nat(Arr.AR.A.pow(24n)), Arr.AR.P2(24n), Arr.AR.pow.val(24n, {==}))), h))

# n <= 15237120 as Nats
def NT(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def NL1(+n: U32, +hle: {U32.is_le(n, 15237120) == True{} : Bool}) -> {Bool.not(Nat.is_lt(U32.to_nat(15237120), U32.to_nat(n))) == True{} : Bool}:
  Equal.trans(Bool, Bool.not(Nat.is_lt(U32.to_nat(15237120), U32.to_nat(n))), U32.is_le(n, 15237120), True{}, Equal.sym(Bool, U32.is_le(n, 15237120), Bool.not(Nat.is_lt(U32.to_nat(15237120), U32.to_nat(n))), Arr.BP.U.le(n, 15237120)), hle)

def NL2(+n: U32, +hle: {U32.is_le(n, 15237120) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(15237120), U32.to_nat(n)) == False{} : Bool}:
  NT(Nat.is_lt(U32.to_nat(15237120), U32.to_nat(n)), NL1(n, hle))

def NLE(+n: U32, +hle: {U32.is_le(n, 15237120) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(15237120)) == True{} : Bool}:
  Nt.nlt.le(U32.to_nat(n), U32.to_nat(15237120), NL2(n, hle))

# n + 253951 <= 15237120 + 253951 as Nats
def SLE(+n: U32, +hN: {Nat.is_lt(U32.to_nat(n), 1n+Arr.AR.P2(24n)) == True{} : Bool}, +hle: {U32.is_le(n, 15237120) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat((n + 253951 : U32)), 1n+U32.to_nat((15237120 + 253951 : U32))) == True{} : Bool}:
  +ea = Arr.BP.U.add(n, 253951, C.n.sum(n, hN))
  +eb = Arr.BP.U.add(15237120, 253951, C.n.sum(15237120, K24()))
  +h0 = Nt.add.le.l(U32.to_nat(n), U32.to_nat(15237120), U32.to_nat(253951), NLE(n, hle))
  +h1 = Nt.le.rw(U32.to_nat((n + 253951 : U32)), Nat.add(U32.to_nat(n), U32.to_nat(253951)), Nat.add(U32.to_nat(15237120), U32.to_nat(253951)), ea, h0)
  Nt.le.rwb(U32.to_nat((n + 253951 : U32)), Nat.add(U32.to_nat(15237120), U32.to_nat(253951)), U32.to_nat((15237120 + 253951 : U32)), Equal.sym(Nat, U32.to_nat((15237120 + 253951 : U32)), Nat.add(U32.to_nat(15237120), U32.to_nat(253951)), eb), h1)

# the quotient of 15237120 + 253951
def Q60() -> {Nat.is_lt(U32.to_nat(((15237120 + 253951) / 253952 : U32)), 64n) == True{} : Bool}:
  {==}

def QB(+n: U32, da: DM.UD((n + 253951 : U32), 253952), db: DM.UD((15237120 + 253951 : U32), 253952), +hs: {Nat.is_lt(U32.to_nat((n + 253951 : U32)), 1n+U32.to_nat((15237120 + 253951 : U32))) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(((n + 253951) / 253952 : U32)), 64n) == True{} : Bool}:
  match da:
    case (ea, ra):
      match db:
        case (eb, rb):
          +qa = U32.to_nat(((n + 253951) / 253952 : U32))
          +qb = U32.to_nat(((15237120 + 253951) / 253952 : U32))
          +Cc = U32.to_nat(253952)
          +h1 = Nt.le.rw(Nat.add(Nat.mul(qa, Cc), U32.to_nat(((n + 253951) % 253952 : U32))), U32.to_nat((n + 253951 : U32)), U32.to_nat((15237120 + 253951 : U32)), ea, hs)
          +h2 = Nt.le.rwb(Nat.add(Nat.mul(qa, Cc), U32.to_nat(((n + 253951) % 253952 : U32))), U32.to_nat((15237120 + 253951 : U32)), Nat.add(Nat.mul(qb, Cc), U32.to_nat(((15237120 + 253951) % 253952 : U32))), Equal.sym(Nat, Nat.add(Nat.mul(qb, Cc), U32.to_nat(((15237120 + 253951) % 253952 : U32))), U32.to_nat((15237120 + 253951 : U32)), eb), h1)
          Nt.lelt(qa, qb, 64n, DV(qa, qb, Cc, U32.to_nat(((n + 253951) % 253952 : U32)), U32.to_nat(((15237120 + 253951) % 253952 : U32)), h2, rb), Q60())

# the count: below 64, positive, below 2^31
def CNT(c: Bool, +n: U32, +hc: {U32.is_eq(n, 0) == c : Bool}, +hN: {Nat.is_lt(U32.to_nat(n), 1n+Arr.AR.P2(24n)) == True{} : Bool}, +hle: {U32.is_le(n, 15237120) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), 64n) == True{} : Bool}:
  match c:
    case True{}:
      Equal.trans(Bool, Nat.is_lt(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), 64n), Nat.is_lt(1n, 64n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 64n), U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), 1n, C.cnt.z(n, hc)), {==})
    case False{}:
      Nt.lt.rw(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), U32.to_nat(((n + 253951) / 253952 : U32)), 64n, C.cnt.q(n, hc), QB(n, DM.div.ok((n + 253951 : U32), 253952, C.c.pos(), C.c.big()), DM.div.ok((15237120 + 253951 : U32), 253952, C.c.pos(), C.c.big()), SLE(n, hN, hle)))

def H1(c: Bool, +n: U32, +hc: {U32.is_eq(n, 0) == c : Bool}, +hN: {Nat.is_lt(U32.to_nat(n), 1n+Arr.AR.P2(24n)) == True{} : Bool}) -> {Nat.is_lt(0n, U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)))) == True{} : Bool}:
  match c:
    case True{}:
      Equal.trans(Bool, Nat.is_lt(0n, U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)))), Nat.is_lt(0n, 1n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(0n, z), U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), 1n, C.cnt.z(n, hc)), {==})
    case False{}:
      C.cnt.pos(n, hc, hN)

def one.up() -> {Nat.is_lt(1n, Arr.C4.Nat.up(31n, 1n)) == True{} : Bool}:
  DM.lt.le(1n, U32.to_nat(253952), Arr.C4.Nat.up(31n, 1n), C.c.two(), C.c.big())

def HW(c: Bool, +n: U32, +hc: {U32.is_eq(n, 0) == c : Bool}) -> {Nat.is_lt(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), Arr.C4.Nat.up(31n, 1n)) == True{} : Bool}:
  match c:
    case True{}:
      Nt.lt.rw(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), 1n, Arr.C4.Nat.up(31n, 1n), C.cnt.z(n, hc), one.up())
    case False{}:
      C.cnt.lt(n, hc)

# Parts above level 0
# --------------------

def P3(+ds: Nat, +S: Arr.D.BT, +dict: U32, +n: U32, +final: Bool) -> {lenK(Bc.cksLd(ds, S, dict, n, final)) == U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))) : Nat}:
  Equal.trans(Nat, lenK(Bc.cksLd(ds, S, dict, n, final)), Nat.add(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), 0n), U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), CL(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), [], (D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32), D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), dict, n, final, ds, S), Arr.C4.Nat.add_zero(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)))))

def P2(+ds: Nat, +S: Arr.D.BT, +dict: U32, +n: U32, +final: Bool, +cf: D.Cf) -> {R.parts_count(C.runs(C.rlk(Bc.cksLd(ds, S, dict, n, final)), cf, [])) == U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))) : Nat}:
  Equal.trans(Nat, R.parts_count(C.runs(C.rlk(Bc.cksLd(ds, S, dict, n, final)), cf, [])), lenK(Bc.cksLd(ds, S, dict, n, final)), U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), RL(Bc.cksLd(ds, S, dict, n, final), cf), P3(ds, S, dict, n, final))

# the chunk records' runs: one part per chunk
def P1(+ds: Nat, +S: Arr.D.BT, +dict: U32, +n: U32, +final: Bool, +cf: D.Cf) -> {R.parts_count(C.runs(C.lflat(C.rl(Bc.cksd(ds, S, dict, n, final)), []), cf, [])) == U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))) : Nat}:
  Equal.trans(Nat, R.parts_count(C.runs(C.lflat(C.rl(Bc.cksd(ds, S, dict, n, final)), []), cf, [])), R.parts_count(C.runs(C.rlk(Bc.cksLd(ds, S, dict, n, final)), cf, [])), U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))),
    Equal.cong(List<&1, D.Ck>, Nat, z => R.parts_count(C.runs(z, cf, [])), C.lflat(C.rl(Bc.cksd(ds, S, dict, n, final)), []), C.rlk(Bc.cksLd(ds, S, dict, n, final)), Bc.cks.Ld(ds, S, dict, n, final)),
    P2(ds, S, dict, n, final, cf))

# n <= 2^24 from dict + n <= 2^24
def HN(+dict: U32, +n: U32, +hDN: {Nat.is_lt(Nat.add(U32.to_nat(dict), U32.to_nat(n)), 1n+Arr.AR.P2(24n)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(n), 1n+Arr.AR.P2(24n)) == True{} : Bool}:
  Nt.le.trans(U32.to_nat(n), Nat.add(U32.to_nat(dict), U32.to_nat(n)), Arr.AR.P2(24n), Nt.le.addl(U32.to_nat(dict), U32.to_nat(n)), hDN)

# compress above level 0 on a packed batch: one part per chunk
def PL(+rs: List<&2, U32>, +dict: U32, +n: U32, +level: U32, +final: Bool, +Dp: Nat, +h31: {Nat.is_lt(2n+Dp, 31n) == True{} : Bool}, +hL: {Nat.add(U32.to_nat(dict), U32.to_nat(n)) == Pk.lenn(rs) : Nat}, +hDN: {Nat.is_lt(Nat.add(U32.to_nat(dict), U32.to_nat(n)), 1n+Arr.AR.P2(24n)) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(Pk.lenn(rs), 16n), Lk.Bd(Dp)) == True{} : Bool}, +hl: {U32.is_eq(level, 0) == False{} : Bool}, +Q: Nat, +eQ: {Arr.AR.P2(17n) == Q : Nat}) -> {R.parts_count(D.parts_list(D.compress(Arr.AR.toArr(Pk.packr(Dp, rs)), dict, n, level, final), [])) == U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))) : Nat}:
  +hb = I3.hb15(Nat.add(U32.to_nat(dict), U32.to_nat(n)), Pk.lenn(rs), hL, Lk.Bd(Dp), hB)
  +t = Bc.TOP.d(Dp, Pk.packr(Dp, rs), Pk.packr.perf(Dp, rs), I3.hdof(Dp, h31), dict, n, final, level, hl, Q, eQ, I2.OKA(U32.is_eq(n, 0), dict, n, {==}, hDN, Dp, hb, Q, eQ), H1(U32.is_eq(n, 0), n, {==}, HN(dict, n, hDN)), HW(U32.is_eq(n, 0), n, {==}))
  Equal.trans(Nat, R.parts_count(D.parts_list(D.compress(Arr.AR.toArr(Pk.packr(Dp, rs)), dict, n, level, final), [])), R.parts_count(C.runs(C.lflat(C.rl(Bc.cksd(Dp, Pk.packr(Dp, rs), dict, n, final)), []), D.cf_of(level), [])), U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))),
    Equal.cong(List<&1, Words.Sink>, Nat, z => R.parts_count(z), D.parts_list(D.compress(Arr.AR.toArr(Pk.packr(Dp, rs)), dict, n, level, final), []), C.runs(C.lflat(C.rl(Bc.cksd(Dp, Pk.packr(Dp, rs), dict, n, final)), []), D.cf_of(level), []), t),
    P1(Dp, Pk.packr(Dp, rs), dict, n, final, D.cf_of(level)))

# Every level
# -----------

def G(c: Bool, +rs: List<&2, U32>, +dict: U32, +n: U32, +level: U32, +final: Bool, +Dp: Nat, +h31: {Nat.is_lt(2n+Dp, 31n) == True{} : Bool}, +hL: {Nat.add(U32.to_nat(dict), U32.to_nat(n)) == Pk.lenn(rs) : Nat}, +hDN: {Nat.is_lt(Nat.add(U32.to_nat(dict), U32.to_nat(n)), 1n+Arr.AR.P2(24n)) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(Pk.lenn(rs), 16n), Lk.Bd(Dp)) == True{} : Bool}, +hle: {U32.is_le(n, 15237120) == True{} : Bool}, +hc: {U32.is_eq(level, 0) == c : Bool}, +Q: Nat, +eQ: {Arr.AR.P2(17n) == Q : Nat}) -> {Nat.is_lt(R.parts_count(D.parts_list(D.compress(Arr.AR.toArr(Pk.packr(Dp, rs)), dict, n, level, final), [])), 64n) == True{} : Bool}:
  match c:
    case True{}:
      +e = Equal.cong(Bool, Nat, b => R.parts_count(D.parts_list(D.deflate_batch_go(Arr.AR.toArr(Pk.packr(Dp, rs)), dict, n, level, final, b), [])), U32.is_eq(level, 0), True{}, hc)
      Equal.trans(Bool, Nat.is_lt(R.parts_count(D.parts_list(D.compress(Arr.AR.toArr(Pk.packr(Dp, rs)), dict, n, level, final), [])), 64n), Nat.is_lt(R.parts_count(D.parts_list(D.deflate_batch_go(Arr.AR.toArr(Pk.packr(Dp, rs)), dict, n, level, final, True{}), [])), 64n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 64n), R.parts_count(D.parts_list(D.compress(Arr.AR.toArr(Pk.packr(Dp, rs)), dict, n, level, final), [])), R.parts_count(D.parts_list(D.deflate_batch_go(Arr.AR.toArr(Pk.packr(Dp, rs)), dict, n, level, final, True{}), [])), e), {==})
    case False{}:
      Nt.lt.rw(R.parts_count(D.parts_list(D.compress(Arr.AR.toArr(Pk.packr(Dp, rs)), dict, n, level, final), [])), U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), 64n, PL(rs, dict, n, level, final, Dp, h31, hL, hDN, hB, hc, Q, eQ), CNT(U32.is_eq(n, 0), n, {==}, HN(dict, n, hDN), hle))

# Exported (E2): a batch of at most 15237120 new bytes (dict + n <= 2^24,
# |rs| = dict + n, |rs| + 16 < 4 2^Dp, 2 + Dp < 31) compresses to fewer
# than 64 parts at every level (one at level 0, at most 60 above).
def E2(+rs: List<&2, U32>, +dict: U32, +n: U32, +level: U32, +final: Bool, +Dp: Nat, +h31: {Nat.is_lt(2n+Dp, 31n) == True{} : Bool}, +hL: {Nat.add(U32.to_nat(dict), U32.to_nat(n)) == Pk.lenn(rs) : Nat}, +hDN: {Nat.is_lt(Nat.add(U32.to_nat(dict), U32.to_nat(n)), 1n+Arr.AR.P2(24n)) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(Pk.lenn(rs), 16n), Lk.Bd(Dp)) == True{} : Bool}, +hle: {U32.is_le(n, 15237120) == True{} : Bool}) -> {Nat.is_lt(R.parts_count(D.parts_list(D.compress(Arr.AR.toArr(Pk.packr(Dp, rs)), dict, n, level, final), [])), 64n) == True{} : Bool}:
  G(U32.is_eq(level, 0), rs, dict, n, level, final, Dp, h31, hL, hDN, hB, hle, {==}, Arr.AR.P2(17n), {==})
