# The bit reader (inflate's Br) against a bit stream: the input is a packed
# byte list (Pk.packr(d, rs), rs the bytes last first, so byte j is
# Pk.Sp(rs, j), zero past the end), and a reader at byte P with C bits in
# buf has the view
#
#     VW(rs, E, P, C, buf) = bitsn(C, buf) ++ bbits(bytes P .. E - 1)
#
# for an end E the caller picks (the stream's bytes and zeros after them).
# Invariants: to_nat(pos) == P, to_nat(cnt) == C, C <= 32, buf >> C == 0.
import Base
import ./spec.bend as S
import ./rbits.bend as RB
import ../../proof-kit/bits.bend as Bits
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/bytes.bend as By
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/divmod.bend as Dv
import ../deflate.bend as D
import ../../byte-words/words.bend as Words
import ../../proof-kit/nat.bend as Nt

# The view
# --------

# m bytes from P
def seg(+m: Nat, +rs: List<&2, U32>, +P: Nat) -> List<&2, U32>:
  match m:
    case 0n:
      []
    case 1n+(+k):
      Con{Pk.Sp(rs, P), seg(k, rs, 1n+P)}

def VW(+rs: List<&2, U32>, +E: Nat, +P: Nat, +C: Nat, +buf: U32) -> List<&2, Bool>:
  S.app(S.bitsn(C, buf), S.bbits(seg(Nat.sub(E, P), rs, P)))

# Small facts
# -----------

def shln0(+k: Nat) -> {U32.shln(0, k) == 0 : U32}:
  match k:
    case 0n:
      {==}
    case 1n+(+j):
      Equal.cong(U32, U32, x => U32.shl(x), U32.shln(0, j), 0, shln0(j))

def or0(+v: U32) -> {U32.or(v, 0) == v : U32}:
  match v:
    case U32{+w}:
      Equal.cong(Word(32n), U32, x => U32{x}, Word.or(32n, w, Word.zero(32n)), w, Bits.or_zero(32n, w))

# E - P is one more than E - (P + 1) when P < E
def sub.s(+E: Nat, +P: Nat, +h: {Nat.is_lt(P, E) == True{} : Bool}) -> {Nat.sub(E, P) == 1n+Nat.sub(E, 1n+P) : Nat}:
  match E P:
    case 0n P:
      Arr.C1.Bool.clash.ft({Nat.sub(0n, P) == 1n+Nat.sub(0n, 1n+P) : Nat}, Equal.trans(Bool, False{}, Nat.is_lt(P, 0n), True{}, Equal.sym(Bool, Nat.is_lt(P, 0n), False{}, Nt.lt0(P)), h))
    case 1n+(+e) 0n:
      Equal.cong(Nat, Nat, z => 1n+z, e, Nat.sub(e, 0n), Equal.sym(Nat, Nat.sub(e, 0n), e, Lk.sub0(e)))
    case 1n+(+e) 1n+(+q):
      sub.s(e, q, h)

# the U32 comparison of positions as Nats
def lt.pos(+pos: U32, +n: U32, +P: Nat, +N: Nat, +hP: {U32.to_nat(pos) == P : Nat}, +hN: {U32.to_nat(n) == N : Nat}) -> {U32.is_lt(pos, n) == Nat.is_lt(P, N) : Bool}:
  Equal.trans(Bool, U32.is_lt(pos, n), Nat.is_lt(U32.to_nat(pos), U32.to_nat(n)), Nat.is_lt(P, N), Equal.sym(Bool, Nat.is_lt(U32.to_nat(pos), U32.to_nat(n)), U32.is_lt(pos, n), Lk.u.lt(pos, n)),
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(pos), U32.to_nat(n)), Nat.is_lt(P, U32.to_nat(n)), Nat.is_lt(P, N), Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(n)), U32.to_nat(pos), P, hP), Equal.cong(Nat, Bool, z => Nat.is_lt(P, z), U32.to_nat(n), N, hN)))

# One refill
# ----------
# bf_step ORs in the byte at pos when pos < n and nothing past it: both are
# the stream's byte Sp(rs, P), zero past the end (n is the input's length)

# one refill on any position (the array is read only below n)
def step.gog(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +pos: U32, +n: U32, +buf: U32, +cnt: U32, +kk: U32, +P: Nat, +hP: {U32.to_nat(pos) == P : Nat}, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +live: Bool, +hlv: {U32.is_lt(pos, n) == live : Bool}) -> {D.bf_step(Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt, kk, live) == D.Bf{Arr.AR.toArr(Pk.packr(d, rs)), (pos + 1 : U32), n, U32.or(buf, U32.shln(Pk.Sp(rs, P), U32.to_nat(cnt))), (cnt + 8 : U32), U32.is_lt((cnt + 8 : U32), kk)} : D.Bf}:
  match live:
    case True{}:
      +hb = Arr.BP.lt.trans(P, Pk.lenn(rs), Lk.Bd(d), Equal.trans(Bool, Nat.is_lt(P, Pk.lenn(rs)), U32.is_lt(pos, n), True{}, Equal.sym(Bool, U32.is_lt(pos, n), Nat.is_lt(P, Pk.lenn(rs)), lt.pos(pos, n, P, Pk.lenn(rs), hP, hn)), hlv), hl)
      +T = Pk.packr(d, rs)
      +rd = Pk.Read(d, rs, P, Pk.q4.lt(P, Arr.AR.P2(d), hb), hl)
      +eb = Equal.trans(Array<U32> & U32, Words.byte_at(Arr.AR.toArr(T), pos), (Arr.AR.toArr(T), Pk.M.byte(d, T, P)), (Arr.AR.toArr(T), Pk.Sp(rs, P)), Lk.bt(d, hd, T, Pk.packr.perf(d, rs), pos, P, hP, hb),
        Equal.cong(U32, Array<U32> & U32, z => (Arr.AR.toArr(T), z), Pk.M.byte(d, T, P), Pk.Sp(rs, P), rd))
      Equal.cong(Array<U32> & U32, D.Bf, r => D.bf_byte(r, pos, n, buf, cnt, kk), Words.byte_at(Arr.AR.toArr(T), pos), (Arr.AR.toArr(T), Pk.Sp(rs, P)), eb)
    case False{}:
      +nl = Equal.trans(Bool, Nat.is_lt(P, Pk.lenn(rs)), U32.is_lt(pos, n), False{}, Equal.sym(Bool, U32.is_lt(pos, n), Nat.is_lt(P, Pk.lenn(rs)), lt.pos(pos, n, P, Pk.lenn(rs), hP, hn)), hlv)
      +z = Equal.trans(U32, U32.or(buf, U32.shln(Pk.Sp(rs, P), U32.to_nat(cnt))), U32.or(buf, U32.shln(0, U32.to_nat(cnt))), buf,
        Equal.cong(U32, U32, x => U32.or(buf, U32.shln(x, U32.to_nat(cnt))), Pk.Sp(rs, P), 0, Pk.Sp.high(rs, P, nl)),
        Equal.trans(U32, U32.or(buf, U32.shln(0, U32.to_nat(cnt))), U32.or(buf, 0), buf, Equal.cong(U32, U32, x => U32.or(buf, x), U32.shln(0, U32.to_nat(cnt)), 0, shln0(U32.to_nat(cnt))), or0(buf)))
      Equal.cong(U32, D.Bf, x => D.Bf{Arr.AR.toArr(Pk.packr(d, rs)), (pos + 1 : U32), n, x, (cnt + 8 : U32), U32.is_lt((cnt + 8 : U32), kk)}, buf, U32.or(buf, U32.shln(Pk.Sp(rs, P), U32.to_nat(cnt))), Equal.sym(U32, U32.or(buf, U32.shln(Pk.Sp(rs, P), U32.to_nat(cnt))), buf, z))

def step.go(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +pos: U32, +n: U32, +buf: U32, +cnt: U32, +kk: U32, +P: Nat, +hP: {U32.to_nat(pos) == P : Nat}, +hb: {Nat.is_lt(P, Lk.Bd(d)) == True{} : Bool}, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +live: Bool, +hlv: {U32.is_lt(pos, n) == live : Bool}) -> {D.bf_step(Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt, kk, live) == D.Bf{Arr.AR.toArr(Pk.packr(d, rs)), (pos + 1 : U32), n, U32.or(buf, U32.shln(Pk.Sp(rs, P), U32.to_nat(cnt))), (cnt + 8 : U32), U32.is_lt((cnt + 8 : U32), kk)} : D.Bf}:
  step.gog(d, hd, rs, hl, pos, n, buf, cnt, kk, P, hP, hn, live, hlv)

def step.ok(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +pos: U32, +n: U32, +buf: U32, +cnt: U32, +kk: U32, +P: Nat, +hP: {U32.to_nat(pos) == P : Nat}, +hb: {Nat.is_lt(P, Lk.Bd(d)) == True{} : Bool}, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}) -> {D.bf_step(Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt, kk, U32.is_lt(pos, n)) == D.Bf{Arr.AR.toArr(Pk.packr(d, rs)), (pos + 1 : U32), n, U32.or(buf, U32.shln(Pk.Sp(rs, P), U32.to_nat(cnt))), (cnt + 8 : U32), U32.is_lt((cnt + 8 : U32), kk)} : D.Bf}:
  step.go(d, hd, rs, hl, pos, n, buf, cnt, kk, P, hP, hb, hn, U32.is_lt(pos, n), {==})

def step.okg(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +pos: U32, +n: U32, +buf: U32, +cnt: U32, +kk: U32, +P: Nat, +hP: {U32.to_nat(pos) == P : Nat}, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}) -> {D.bf_step(Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt, kk, U32.is_lt(pos, n)) == D.Bf{Arr.AR.toArr(Pk.packr(d, rs)), (pos + 1 : U32), n, U32.or(buf, U32.shln(Pk.Sp(rs, P), U32.to_nat(cnt))), (cnt + 8 : U32), U32.is_lt((cnt + 8 : U32), kk)} : D.Bf}:
  step.gog(d, hd, rs, hl, pos, n, buf, cnt, kk, P, hP, hn, U32.is_lt(pos, n), {==})

# Bytes are bytes
# ---------------

def mask.hi(+b: U32) -> {U32.shrn(U32.and(b, 255), 8n) == 0 : U32}:
  +Z = Word.zero(8n)
  +B = By.b4(By.byte0(b), Z, Z, Z)
  Equal.trans(U32, U32.shrn(U32.and(b, 255), 8n), U32.shrn(B, 8n), 0, Equal.cong(U32, U32, x => U32.shrn(x, 8n), U32.and(b, 255), B, Pk.mask.b4(b)),
    Equal.trans(U32, U32.shrn(B, 8n), By.b4(Z, Z, Z, Z), 0, By.shr8(By.byte0(b), Z, Z, Z), {==}))

def pick.hi(+c: Bool, +x: U32, +y: U32, +hx: {U32.shrn(x, 8n) == 0 : U32}, +hy: {U32.shrn(y, 8n) == 0 : U32}) -> {U32.shrn(Bool.pick(U32, c, x, y), 8n) == 0 : U32}:
  match c:
    case True{}:
      hx
    case False{}:
      hy

# a stream byte is below 256
def Sp.hi(+rs: List<&2, U32>, +j: Nat) -> {U32.shrn(Pk.Sp(rs, j), 8n) == 0 : U32}:
  match rs:
    case Nil{}:
      {==}
    case Con{+b, +r}:
      pick.hi(Nat.is_eq(j, Pk.lenn(r)), U32.and(b, 255), Pk.Sp(r, j), mask.hi(b), Sp.hi(r, j))

# One refill keeps the view
# -------------------------

def VW.step(+rs: List<&2, U32>, +E: Nat, +P: Nat, +C: Nat, +r: Nat, +buf: U32, +hz: {U32.shrn(buf, C) == 0 : U32}, +e: {Nat.add(C, Nat.add(8n, r)) == 32n : Nat}, +hE: {Nat.is_lt(P, E) == True{} : Bool}) -> {VW(rs, E, 1n+P, Nat.add(C, 8n), U32.or(buf, U32.shln(Pk.Sp(rs, P), C))) == VW(rs, E, P, C, buf) : List<&2, Bool>}:
  +B = Pk.Sp(rs, P)
  +R = S.bbits(seg(Nat.sub(E, 1n+P), rs, 1n+P))
  +X = S.bitsn(C, buf)
  +Y = S.bitsn(8n, B)
  +e1 = Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, R), S.bitsn(Nat.add(C, 8n), U32.or(buf, U32.shln(B, C))), S.app(X, Y), RB.rf.bits(C, r, buf, B, hz, Sp.hi(rs, P), e))
  +e2 = RB.app.assoc(X, Y, R)
  +e3 = Equal.cong(Nat, List<&2, Bool>, m => S.app(X, S.bbits(seg(m, rs, P))), 1n+Nat.sub(E, 1n+P), Nat.sub(E, P), Equal.sym(Nat, Nat.sub(E, P), 1n+Nat.sub(E, 1n+P), sub.s(E, P, hE)))
  Equal.trans(List<&2, Bool>, S.app(S.bitsn(Nat.add(C, 8n), U32.or(buf, U32.shln(B, C))), R), S.app(S.app(X, Y), R), VW(rs, E, P, C, buf), e1,
    Equal.trans(List<&2, Bool>, S.app(S.app(X, Y), R), S.app(X, S.app(Y, R)), VW(rs, E, P, C, buf), e2, e3))

# Counts stay small
# -----------------

def add.lt0(+m: Nat, +b: Nat) -> {Nat.is_lt(m, Nat.add(1n+b, m)) == True{} : Bool}:
  match m:
    case 0n:
      {==}
    case 1n+(+j):
      Equal.trans(Bool, Nat.is_lt(1n+j, Nat.add(1n+b, 1n+j)), Nat.is_lt(1n+j, 1n+Nat.add(1n+b, j)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(1n+j, z), Nat.add(1n+b, 1n+j), 1n+Nat.add(1n+b, j), Arr.C4.Nat.add_succ(1n+b, j)), add.lt0(j, b))

def add.lt(+C: Nat, +m: Nat, +B: Nat, +h: {Nat.is_lt(C, B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(C, m), Nat.add(B, m)) == True{} : Bool}:
  match C B:
    case 0n 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(Nat.add(0n, m), Nat.add(0n, m)) == True{} : Bool}, h)
    case 0n 1n+(+b):
      add.lt0(m, b)
    case 1n+(+c) 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(Nat.add(1n+c, m), Nat.add(0n, m)) == True{} : Bool}, h)
    case 1n+(+c) 1n+(+b):
      add.lt(c, m, b, h)

def lt.k(+k: Nat, +x: Nat, +h: {Nat.is_lt(x, Arr.AR.P2(6n)) == True{} : Bool}, +hk: {Nat.is_lt(6n, k) == True{} : Bool}) -> {Nat.is_lt(x, Arr.C4.Nat.up(k, 1n)) == True{} : Bool}:
  Arr.BP.lt.trans(x, Arr.AR.P2(6n), Arr.C4.Nat.up(k, 1n), h, Arr.AR.p2.lt(6n, k, hk))

# a count below 64 fits a U32
def lt.u32(+x: Nat, +h: {Nat.is_lt(x, Arr.AR.P2(6n)) == True{} : Bool}) -> {Nat.is_lt(x, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  lt.k(32n, x, h, {==})

def eight() -> {U32.to_nat(8) == 8n : Nat}:
  {==}

# cnt + 8 counts eight more
def cnt8(+cnt: U32, +C: Nat, +hC: {U32.to_nat(cnt) == C : Nat}, +h: {Nat.is_lt(C, 33n) == True{} : Bool}) -> {U32.to_nat((cnt + 8 : U32)) == Nat.add(C, 8n) : Nat}:
  +e0 = Equal.trans(Nat, Nat.add(U32.to_nat(cnt), U32.to_nat(8)), Nat.add(C, U32.to_nat(8)), Nat.add(C, 8n), Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(8)), U32.to_nat(cnt), C, hC), Equal.cong(Nat, Nat, z => Nat.add(C, z), U32.to_nat(8), 8n, eight()))
  +h41 = Arr.BP.lt.trans(Nat.add(C, 8n), 41n, Arr.AR.P2(6n), add.lt(C, 8n, 33n, h), {==})
  +hs = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(cnt), U32.to_nat(8)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(Nat.add(C, 8n), Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(U32.to_nat(cnt), U32.to_nat(8)), Nat.add(C, 8n), e0), lt.u32(Nat.add(C, 8n), h41))
  Equal.trans(Nat, U32.to_nat((cnt + 8 : U32)), Nat.add(U32.to_nat(cnt), U32.to_nat(8)), Nat.add(C, 8n), Arr.BP.U.add(cnt, 8, hs), e0)

# The refill loop
# ---------------
# br_ready refills a byte at a time while fewer than kk (K) bits wait, at
# most four times. The model runs on the fields with P and C beside them.

type MB is Data:
  MB{pos: U32, buf: U32, cnt: U32, P: Nat, C: Nat}

def mlx(fuel: Nat, +rs: List<&2, U32>, +K: Nat, +pos: U32, +buf: U32, +cnt: U32, +P: Nat, +C: Nat) -> MB:
  match fuel:
    case 0n:
      MB{pos, buf, cnt, P, C}
    case 1n+(+p):
      Bool.pick(MB, Nat.is_lt(C, K), mlx(p, rs, K, (pos + 1 : U32), U32.or(buf, U32.shln(Pk.Sp(rs, P), C)), (cnt + 8 : U32), 1n+P, Nat.add(C, 8n)), MB{pos, buf, cnt, P, C})
# br_ready: when fewer than kk (K) bits wait, whole bytes on to 25 bits
# (the exact loop mlx run on with 25), at most four
def mloop(fuel: Nat, +rs: List<&2, U32>, +K: Nat, +pos: U32, +buf: U32, +cnt: U32, +P: Nat, +C: Nat) -> MB:
  match fuel:
    case 0n:
      MB{pos, buf, cnt, P, C}
    case 1n+(+p):
      Bool.pick(MB, Nat.is_lt(C, K), mlx(p, rs, 25n, (pos + 1 : U32), U32.or(buf, U32.shln(Pk.Sp(rs, P), C)), (cnt + 8 : U32), 1n+P, Nat.add(C, 8n)), MB{pos, buf, cnt, P, C})

def MBr(+d: Nat, +rs: List<&2, U32>, +n: U32, +st: MB) -> D.Br:
  match st:
    case MB{pos, buf, cnt, P, C}:
      D.Br{Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt}

# the code's loop is the model's
def rdx.okg(fuel: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +pos: U32, +buf: U32, +cnt: U32, +kk: U32, +P: Nat, +C: Nat, +K: Nat, +hP: {U32.to_nat(pos) == P : Nat}, +hC: {U32.to_nat(cnt) == C : Nat}, +hK: {U32.to_nat(kk) == K : Nat}, +hK26: {Nat.is_lt(K, 26n) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(fuel, P), Lk.Bd(dE)) == True{} : Bool}, c: Bool, +hc: {Nat.is_lt(C, K) == c : Bool}) -> {D.bf_br(D.bf_loop(fuel, D.Bf{Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt, c}, kk)) == MBr(d, rs, n, mlx(fuel, rs, K, pos, buf, cnt, P, C)) : D.Br}:
  match fuel c:
    case 0n c:
      {==}
    case 1n+(+p) False{}:
      +A2 : MB = MB{pos, buf, cnt, P, C}
      +A1 : MB = mlx(p, rs, K, (pos + 1 : U32), U32.or(buf, U32.shln(Pk.Sp(rs, P), C)), (cnt + 8 : U32), 1n+P, Nat.add(C, 8n))
      Equal.sym(D.Br, MBr(d, rs, n, Bool.pick(MB, Nat.is_lt(C, K), A1, A2)), MBr(d, rs, n, A2), Equal.cong(Bool, D.Br, z => MBr(d, rs, n, Bool.pick(MB, z, A1, A2)), Nat.is_lt(C, K), False{}, hc))
    case 1n+(+p) True{}:
      +A2 : MB = MB{pos, buf, cnt, P, C}
      +B1 : U32 = U32.or(buf, U32.shln(Pk.Sp(rs, P), C))
      +A1 : MB = mlx(p, rs, K, (pos + 1 : U32), B1, (cnt + 8 : U32), 1n+P, Nat.add(C, 8n))
      +hb2 = Equal.trans(Bool, Nat.is_lt(Nat.add(p, 1n+P), Lk.Bd(dE)), Nat.is_lt(1n+Nat.add(p, P), Lk.Bd(dE)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(dE)), Nat.add(p, 1n+P), 1n+Nat.add(p, P), Arr.C4.Nat.add_succ(p, P)), hb)
      +h1P = Nt.lt.addr(p, 1n+P, Lk.Bd(dE), hb2)
      +hP1 = Lk.succ.ok(dE, hdE, pos, P, hP, h1P)
      +hC25 = Nt.lt.le(K, C, 25n, hc, hK26)
      +hC8 = cnt8(cnt, C, hC, Arr.BP.lt.trans(C, 25n, 33n, hC25, {==}))
      +hc2 = Equal.trans(Bool, Nat.is_lt(Nat.add(C, 8n), K), U32.is_lt((cnt + 8 : U32), kk), U32.is_lt((cnt + 8 : U32), kk), Equal.sym(Bool, U32.is_lt((cnt + 8 : U32), kk), Nat.is_lt(Nat.add(C, 8n), K), lt.pos((cnt + 8 : U32), kk, Nat.add(C, 8n), K, hC8, hK)), {==})
      +st = Equal.trans(D.Bf, D.bf_step(Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt, kk, U32.is_lt(pos, n)), D.Bf{Arr.AR.toArr(Pk.packr(d, rs)), (pos + 1 : U32), n, U32.or(buf, U32.shln(Pk.Sp(rs, P), U32.to_nat(cnt))), (cnt + 8 : U32), U32.is_lt((cnt + 8 : U32), kk)}, D.Bf{Arr.AR.toArr(Pk.packr(d, rs)), (pos + 1 : U32), n, B1, (cnt + 8 : U32), U32.is_lt((cnt + 8 : U32), kk)},
        step.okg(d, hd, rs, hl, pos, n, buf, cnt, kk, P, hP, hn),
        Equal.cong(Nat, D.Bf, z => D.Bf{Arr.AR.toArr(Pk.packr(d, rs)), (pos + 1 : U32), n, U32.or(buf, U32.shln(Pk.Sp(rs, P), z)), (cnt + 8 : U32), U32.is_lt((cnt + 8 : U32), kk)}, U32.to_nat(cnt), C, hC))
      +ih = rdx.okg(p, d, hd, dE, hdE, rs, hl, n, hn, (pos + 1 : U32), B1, (cnt + 8 : U32), kk, 1n+P, Nat.add(C, 8n), K, hP1, hC8, hK, hK26, hb2, U32.is_lt((cnt + 8 : U32), kk), hc2)
      Equal.trans(D.Br, D.bf_br(D.bf_loop(p, D.bf_step(Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt, kk, U32.is_lt(pos, n)), kk)), MBr(d, rs, n, A1), MBr(d, rs, n, Bool.pick(MB, Nat.is_lt(C, K), A1, A2)),
        Equal.trans(D.Br, D.bf_br(D.bf_loop(p, D.bf_step(Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt, kk, U32.is_lt(pos, n)), kk)), D.bf_br(D.bf_loop(p, D.Bf{Arr.AR.toArr(Pk.packr(d, rs)), (pos + 1 : U32), n, B1, (cnt + 8 : U32), U32.is_lt((cnt + 8 : U32), kk)}, kk)), MBr(d, rs, n, A1),
          Equal.cong(D.Bf, D.Br, r => D.bf_br(D.bf_loop(p, r, kk)), D.bf_step(Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt, kk, U32.is_lt(pos, n)), D.Bf{Arr.AR.toArr(Pk.packr(d, rs)), (pos + 1 : U32), n, B1, (cnt + 8 : U32), U32.is_lt((cnt + 8 : U32), kk)}, st), ih),
        Equal.sym(D.Br, MBr(d, rs, n, Bool.pick(MB, Nat.is_lt(C, K), A1, A2)), MBr(d, rs, n, A1), Equal.cong(Bool, D.Br, z => MBr(d, rs, n, Bool.pick(MB, z, A1, A2)), Nat.is_lt(C, K), True{}, hc)))

def rdx.ok(fuel: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +pos: U32, +buf: U32, +cnt: U32, +kk: U32, +P: Nat, +C: Nat, +K: Nat, +hP: {U32.to_nat(pos) == P : Nat}, +hC: {U32.to_nat(cnt) == C : Nat}, +hK: {U32.to_nat(kk) == K : Nat}, +hK26: {Nat.is_lt(K, 26n) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(fuel, P), Lk.Bd(d)) == True{} : Bool}, c: Bool, +hc: {Nat.is_lt(C, K) == c : Bool}) -> {D.bf_br(D.bf_loop(fuel, D.Bf{Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt, c}, kk)) == MBr(d, rs, n, mlx(fuel, rs, K, pos, buf, cnt, P, C)) : D.Br}:
  rdx.okg(fuel, d, hd, d, h2, rs, hl, n, hn, pos, buf, cnt, kk, P, C, K, hP, hC, hK, hK26, hb, c, hc)
# the code's wide loop is the model's
def rd.okg(fuel: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +pos: U32, +buf: U32, +cnt: U32, +P: Nat, +C: Nat, +K: Nat, +hP: {U32.to_nat(pos) == P : Nat}, +hC: {U32.to_nat(cnt) == C : Nat}, +hK26: {Nat.is_lt(K, 26n) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(fuel, P), Lk.Bd(dE)) == True{} : Bool}, c: Bool, +hc: {Nat.is_lt(C, K) == c : Bool}) -> {D.bf_br(D.bf_loop(fuel, D.Bf{Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt, c}, 25)) == MBr(d, rs, n, mloop(fuel, rs, K, pos, buf, cnt, P, C)) : D.Br}:
  match fuel c:
    case 0n c:
      {==}
    case 1n+(+p) False{}:
      +A2 : MB = MB{pos, buf, cnt, P, C}
      +A1 : MB = mlx(p, rs, 25n, (pos + 1 : U32), U32.or(buf, U32.shln(Pk.Sp(rs, P), C)), (cnt + 8 : U32), 1n+P, Nat.add(C, 8n))
      Equal.sym(D.Br, MBr(d, rs, n, Bool.pick(MB, Nat.is_lt(C, K), A1, A2)), MBr(d, rs, n, A2), Equal.cong(Bool, D.Br, z => MBr(d, rs, n, Bool.pick(MB, z, A1, A2)), Nat.is_lt(C, K), False{}, hc))
    case 1n+(+p) True{}:
      +A2 : MB = MB{pos, buf, cnt, P, C}
      +B1 : U32 = U32.or(buf, U32.shln(Pk.Sp(rs, P), C))
      +A1 : MB = mlx(p, rs, 25n, (pos + 1 : U32), B1, (cnt + 8 : U32), 1n+P, Nat.add(C, 8n))
      +hb2 = Equal.trans(Bool, Nat.is_lt(Nat.add(p, 1n+P), Lk.Bd(dE)), Nat.is_lt(1n+Nat.add(p, P), Lk.Bd(dE)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(dE)), Nat.add(p, 1n+P), 1n+Nat.add(p, P), Arr.C4.Nat.add_succ(p, P)), hb)
      +h1P = Nt.lt.addr(p, 1n+P, Lk.Bd(dE), hb2)
      +hP1 = Lk.succ.ok(dE, hdE, pos, P, hP, h1P)
      +hC25 = Nt.lt.le(K, C, 25n, hc, hK26)
      +hC8 = cnt8(cnt, C, hC, Arr.BP.lt.trans(C, 25n, 33n, hC25, {==}))
      +hc2 = Equal.sym(Bool, U32.is_lt((cnt + 8 : U32), 25), Nat.is_lt(Nat.add(C, 8n), 25n), lt.pos((cnt + 8 : U32), 25, Nat.add(C, 8n), 25n, hC8, {==}))
      +st = Equal.trans(D.Bf, D.bf_step(Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt, 25, U32.is_lt(pos, n)), D.Bf{Arr.AR.toArr(Pk.packr(d, rs)), (pos + 1 : U32), n, U32.or(buf, U32.shln(Pk.Sp(rs, P), U32.to_nat(cnt))), (cnt + 8 : U32), U32.is_lt((cnt + 8 : U32), 25)}, D.Bf{Arr.AR.toArr(Pk.packr(d, rs)), (pos + 1 : U32), n, B1, (cnt + 8 : U32), U32.is_lt((cnt + 8 : U32), 25)},
        step.okg(d, hd, rs, hl, pos, n, buf, cnt, 25, P, hP, hn),
        Equal.cong(Nat, D.Bf, z => D.Bf{Arr.AR.toArr(Pk.packr(d, rs)), (pos + 1 : U32), n, U32.or(buf, U32.shln(Pk.Sp(rs, P), z)), (cnt + 8 : U32), U32.is_lt((cnt + 8 : U32), 25)}, U32.to_nat(cnt), C, hC))
      +ih = rdx.okg(p, d, hd, dE, hdE, rs, hl, n, hn, (pos + 1 : U32), B1, (cnt + 8 : U32), 25, 1n+P, Nat.add(C, 8n), 25n, hP1, hC8, {==}, {==}, hb2, U32.is_lt((cnt + 8 : U32), 25), hc2)
      Equal.trans(D.Br, D.bf_br(D.bf_loop(p, D.bf_step(Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt, 25, U32.is_lt(pos, n)), 25)), MBr(d, rs, n, A1), MBr(d, rs, n, Bool.pick(MB, Nat.is_lt(C, K), A1, A2)),
        Equal.trans(D.Br, D.bf_br(D.bf_loop(p, D.bf_step(Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt, 25, U32.is_lt(pos, n)), 25)), D.bf_br(D.bf_loop(p, D.Bf{Arr.AR.toArr(Pk.packr(d, rs)), (pos + 1 : U32), n, B1, (cnt + 8 : U32), U32.is_lt((cnt + 8 : U32), 25)}, 25)), MBr(d, rs, n, A1),
          Equal.cong(D.Bf, D.Br, r => D.bf_br(D.bf_loop(p, r, 25)), D.bf_step(Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt, 25, U32.is_lt(pos, n)), D.Bf{Arr.AR.toArr(Pk.packr(d, rs)), (pos + 1 : U32), n, B1, (cnt + 8 : U32), U32.is_lt((cnt + 8 : U32), 25)}, st), ih),
        Equal.sym(D.Br, MBr(d, rs, n, Bool.pick(MB, Nat.is_lt(C, K), A1, A2)), MBr(d, rs, n, A1), Equal.cong(Bool, D.Br, z => MBr(d, rs, n, Bool.pick(MB, z, A1, A2)), Nat.is_lt(C, K), True{}, hc)))

def rd.ok(fuel: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +pos: U32, +buf: U32, +cnt: U32, +P: Nat, +C: Nat, +K: Nat, +hP: {U32.to_nat(pos) == P : Nat}, +hC: {U32.to_nat(cnt) == C : Nat}, +hK26: {Nat.is_lt(K, 26n) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(fuel, P), Lk.Bd(d)) == True{} : Bool}, c: Bool, +hc: {Nat.is_lt(C, K) == c : Bool}) -> {D.bf_br(D.bf_loop(fuel, D.Bf{Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt, c}, 25)) == MBr(d, rs, n, mloop(fuel, rs, K, pos, buf, cnt, P, C)) : D.Br}:
  rd.okg(fuel, d, hd, d, h2, rs, hl, n, hn, pos, buf, cnt, P, C, K, hP, hC, hK26, hb, c, hc)

# The model keeps the view
# ------------------------

def VWs(+rs: List<&2, U32>, +E: Nat, +st: MB) -> List<&2, Bool>:
  match st:
    case MB{pos, buf, cnt, P, C}:
      VW(rs, E, P, C, buf)

def HZs(+st: MB) -> U32:
  match st:
    case MB{pos, buf, cnt, P, C}:
      U32.shrn(buf, C)

def mC(+st: MB) -> Nat:
  match st:
    case MB{pos, buf, cnt, P, C}:
      C

def mP(+st: MB) -> Nat:
  match st:
    case MB{pos, buf, cnt, P, C}:
      P

# C + 8 + (m - C) is 8 + m
def add.sub8(+C: Nat, +m: Nat, +h: {Nat.is_lt(C, 1n+m) == True{} : Bool}) -> {Nat.add(C, Nat.add(8n, Nat.sub(m, C))) == Nat.add(8n, m) : Nat}:
  match C m:
    case 0n m:
      Equal.cong(Nat, Nat, z => Nat.add(8n, z), Nat.sub(m, 0n), m, Lk.sub0(m))
    case 1n+(+c) 0n:
      Nt.nolt0({Nat.add(1n+c, Nat.add(8n, Nat.sub(0n, 1n+c))) == Nat.add(8n, 0n) : Nat}, c, h)
    case 1n+(+c) 1n+(+k):
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(c, Nat.add(8n, Nat.sub(k, c))), Nat.add(8n, k), add.sub8(c, k, h))

def m2.t(+rs: List<&2, U32>, +E: Nat, +P: Nat, +C: Nat, +buf: U32, +A1: MB, +hz: {U32.shrn(buf, C) == 0 : U32}, +e: {Nat.add(C, Nat.add(8n, Nat.sub(24n, C))) == 32n : Nat}, +hPE: {Nat.is_lt(P, E) == True{} : Bool}, ih: {VWs(rs, E, A1) == VW(rs, E, 1n+P, Nat.add(C, 8n), U32.or(buf, U32.shln(Pk.Sp(rs, P), C))) : List<&2, Bool>} & {HZs(A1) == 0 : U32}) -> {VWs(rs, E, A1) == VW(rs, E, P, C, buf) : List<&2, Bool>} & {HZs(A1) == 0 : U32}:
  (v1, z1) = ih
  (Equal.trans(List<&2, Bool>, VWs(rs, E, A1), VW(rs, E, 1n+P, Nat.add(C, 8n), U32.or(buf, U32.shln(Pk.Sp(rs, P), C))), VW(rs, E, P, C, buf), v1, VW.step(rs, E, P, C, Nat.sub(24n, C), buf, hz, e, hPE)), z1)

def m2.pick(+rs: List<&2, U32>, +E: Nat, +c: Bool, +x: Bool, +A1: MB, +A2: MB, +hc: {c == x : Bool}, +G: List<&2, Bool>, pr: {VWs(rs, E, Bool.pick(MB, x, A1, A2)) == G : List<&2, Bool>} & {HZs(Bool.pick(MB, x, A1, A2)) == 0 : U32}) -> {VWs(rs, E, Bool.pick(MB, c, A1, A2)) == G : List<&2, Bool>} & {HZs(Bool.pick(MB, c, A1, A2)) == 0 : U32}:
  (v, z) = pr
  (Equal.trans(List<&2, Bool>, VWs(rs, E, Bool.pick(MB, c, A1, A2)), VWs(rs, E, Bool.pick(MB, x, A1, A2)), G, Equal.cong(Bool, List<&2, Bool>, y => VWs(rs, E, Bool.pick(MB, y, A1, A2)), c, x, hc), v),
   Equal.trans(U32, HZs(Bool.pick(MB, c, A1, A2)), HZs(Bool.pick(MB, x, A1, A2)), 0, Equal.cong(Bool, U32, y => HZs(Bool.pick(MB, y, A1, A2)), c, x, hc), z))

# the loop's view is the view it started with, and buf keeps no bits past C
def mviewx(fuel: Nat, +rs: List<&2, U32>, +E: Nat, +K: Nat, +hK26: {Nat.is_lt(K, 26n) == True{} : Bool}, +pos: U32, +buf: U32, +cnt: U32, +P: Nat, +C: Nat, +hz: {U32.shrn(buf, C) == 0 : U32}, +hE: {Nat.is_lt(Nat.add(fuel, P), 1n+E) == True{} : Bool}, c: Bool, +hc: {Nat.is_lt(C, K) == c : Bool}) -> {VWs(rs, E, mlx(fuel, rs, K, pos, buf, cnt, P, C)) == VW(rs, E, P, C, buf) : List<&2, Bool>} & {HZs(mlx(fuel, rs, K, pos, buf, cnt, P, C)) == 0 : U32}:
  match fuel c:
    case 0n c:
      ({==}, hz)
    case 1n+(+p) False{}:
      +A2 : MB = MB{pos, buf, cnt, P, C}
      +A1 : MB = mlx(p, rs, K, (pos + 1 : U32), U32.or(buf, U32.shln(Pk.Sp(rs, P), C)), (cnt + 8 : U32), 1n+P, Nat.add(C, 8n))
      m2.pick(rs, E, Nat.is_lt(C, K), False{}, A1, A2, hc, VW(rs, E, P, C, buf), ({==}, hz))
    case 1n+(+p) True{}:
      +A2 : MB = MB{pos, buf, cnt, P, C}
      +B1 : U32 = U32.or(buf, U32.shln(Pk.Sp(rs, P), C))
      +A1 : MB = mlx(p, rs, K, (pos + 1 : U32), B1, (cnt + 8 : U32), 1n+P, Nat.add(C, 8n))
      +hC25 = Nt.lt.le(K, C, 25n, hc, hK26)
      +e = add.sub8(C, 24n, hC25)
      +hE2 = Equal.trans(Bool, Nat.is_lt(Nat.add(p, 1n+P), 1n+E), Nat.is_lt(1n+Nat.add(p, P), 1n+E), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+E), Nat.add(p, 1n+P), 1n+Nat.add(p, P), Arr.C4.Nat.add_succ(p, P)), hE)
      +hPE = Nt.lt.addr(p, P, E, hE)
      +hz1 = RB.rf.hz(C, Nat.sub(24n, C), buf, Pk.Sp(rs, P), hz, Sp.hi(rs, P), e)
      m2.pick(rs, E, Nat.is_lt(C, K), True{}, A1, A2, hc, VW(rs, E, P, C, buf),
        m2.t(rs, E, P, C, buf, A1, hz, e, hPE, mviewx(p, rs, E, K, hK26, (pos + 1 : U32), B1, (cnt + 8 : U32), 1n+P, Nat.add(C, 8n), hz1, hE2, Nat.is_lt(Nat.add(C, 8n), K), {==})))
# the wide loop's view is the view it started with
def mview(fuel: Nat, +rs: List<&2, U32>, +E: Nat, +K: Nat, +hK26: {Nat.is_lt(K, 26n) == True{} : Bool}, +pos: U32, +buf: U32, +cnt: U32, +P: Nat, +C: Nat, +hz: {U32.shrn(buf, C) == 0 : U32}, +hE: {Nat.is_lt(Nat.add(fuel, P), 1n+E) == True{} : Bool}, c: Bool, +hc: {Nat.is_lt(C, K) == c : Bool}) -> {VWs(rs, E, mloop(fuel, rs, K, pos, buf, cnt, P, C)) == VW(rs, E, P, C, buf) : List<&2, Bool>} & {HZs(mloop(fuel, rs, K, pos, buf, cnt, P, C)) == 0 : U32}:
  match fuel c:
    case 0n c:
      ({==}, hz)
    case 1n+(+p) False{}:
      +A2 : MB = MB{pos, buf, cnt, P, C}
      +A1 : MB = mlx(p, rs, 25n, (pos + 1 : U32), U32.or(buf, U32.shln(Pk.Sp(rs, P), C)), (cnt + 8 : U32), 1n+P, Nat.add(C, 8n))
      m2.pick(rs, E, Nat.is_lt(C, K), False{}, A1, A2, hc, VW(rs, E, P, C, buf), ({==}, hz))
    case 1n+(+p) True{}:
      +A2 : MB = MB{pos, buf, cnt, P, C}
      +B1 : U32 = U32.or(buf, U32.shln(Pk.Sp(rs, P), C))
      +A1 : MB = mlx(p, rs, 25n, (pos + 1 : U32), B1, (cnt + 8 : U32), 1n+P, Nat.add(C, 8n))
      +hC25 = Nt.lt.le(K, C, 25n, hc, hK26)
      +e = add.sub8(C, 24n, hC25)
      +hE2 = Equal.trans(Bool, Nat.is_lt(Nat.add(p, 1n+P), 1n+E), Nat.is_lt(1n+Nat.add(p, P), 1n+E), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+E), Nat.add(p, 1n+P), 1n+Nat.add(p, P), Arr.C4.Nat.add_succ(p, P)), hE)
      +hPE = Nt.lt.addr(p, P, E, hE)
      +hz1 = RB.rf.hz(C, Nat.sub(24n, C), buf, Pk.Sp(rs, P), hz, Sp.hi(rs, P), e)
      m2.pick(rs, E, Nat.is_lt(C, K), True{}, A1, A2, hc, VW(rs, E, P, C, buf),
        m2.t(rs, E, P, C, buf, A1, hz, e, hPE, mviewx(p, rs, E, 25n, {==}, (pos + 1 : U32), B1, (cnt + 8 : U32), 1n+P, Nat.add(C, 8n), hz1, hE2, Nat.is_lt(Nat.add(C, 8n), 25n), {==})))

def mpos(+st: MB) -> U32:
  match st:
    case MB{pos, buf, cnt, P, C}:
      pos

def mcnt(+st: MB) -> U32:
  match st:
    case MB{pos, buf, cnt, P, C}:
      cnt

def mbuf(+st: MB) -> U32:
  match st:
    case MB{pos, buf, cnt, P, C}:
      buf

# a fact about the picked state is the fact about the branch taken
def mC.pick(+c: Bool, +x: Bool, +A1: MB, +A2: MB, +hc: {c == x : Bool}, +G: Nat, +h: {mC(Bool.pick(MB, x, A1, A2)) == G : Nat}) -> {mC(Bool.pick(MB, c, A1, A2)) == G : Nat}:
  Equal.trans(Nat, mC(Bool.pick(MB, c, A1, A2)), mC(Bool.pick(MB, x, A1, A2)), G, Equal.cong(Bool, Nat, y => mC(Bool.pick(MB, y, A1, A2)), c, x, hc), h)

# the loop's count, on Nats
def clx(fuel: Nat, +K: Nat, +C: Nat) -> Nat:
  match fuel:
    case 0n:
      C
    case 1n+(+p):
      Bool.pick(Nat, Nat.is_lt(C, K), clx(p, K, Nat.add(C, 8n)), C)
# the wide loop's count, on Nats
def cl(fuel: Nat, +K: Nat, +C: Nat) -> Nat:
  match fuel:
    case 0n:
      C
    case 1n+(+p):
      Bool.pick(Nat, Nat.is_lt(C, K), clx(p, 25n, Nat.add(C, 8n)), C)

def cl.pick(+c: Bool, +x: Bool, +a: Nat, +b: Nat, +hc: {c == x : Bool}) -> {Bool.pick(Nat, c, a, b) == Bool.pick(Nat, x, a, b) : Nat}:
  Equal.cong(Bool, Nat, y => Bool.pick(Nat, y, a, b), c, x, hc)

def mC.clx(fuel: Nat, +rs: List<&2, U32>, +K: Nat, +pos: U32, +buf: U32, +cnt: U32, +P: Nat, +C: Nat, c: Bool, +hc: {Nat.is_lt(C, K) == c : Bool}) -> {mC(mlx(fuel, rs, K, pos, buf, cnt, P, C)) == clx(fuel, K, C) : Nat}:
  match fuel c:
    case 0n c:
      {==}
    case 1n+(+p) False{}:
      +A2 : MB = MB{pos, buf, cnt, P, C}
      +A1 : MB = mlx(p, rs, K, (pos + 1 : U32), U32.or(buf, U32.shln(Pk.Sp(rs, P), C)), (cnt + 8 : U32), 1n+P, Nat.add(C, 8n))
      mC.pick(Nat.is_lt(C, K), False{}, A1, A2, hc, clx(1n+p, K, C), Equal.sym(Nat, clx(1n+p, K, C), C, cl.pick(Nat.is_lt(C, K), False{}, clx(p, K, Nat.add(C, 8n)), C, hc)))
    case 1n+(+p) True{}:
      +A2 : MB = MB{pos, buf, cnt, P, C}
      +A1 : MB = mlx(p, rs, K, (pos + 1 : U32), U32.or(buf, U32.shln(Pk.Sp(rs, P), C)), (cnt + 8 : U32), 1n+P, Nat.add(C, 8n))
      mC.pick(Nat.is_lt(C, K), True{}, A1, A2, hc, clx(1n+p, K, C),
        Equal.trans(Nat, mC(A1), clx(p, K, Nat.add(C, 8n)), clx(1n+p, K, C), mC.clx(p, rs, K, (pos + 1 : U32), U32.or(buf, U32.shln(Pk.Sp(rs, P), C)), (cnt + 8 : U32), 1n+P, Nat.add(C, 8n), Nat.is_lt(Nat.add(C, 8n), K), {==}),
          Equal.sym(Nat, clx(1n+p, K, C), clx(p, K, Nat.add(C, 8n)), cl.pick(Nat.is_lt(C, K), True{}, clx(p, K, Nat.add(C, 8n)), C, hc))))
def mC.cl(fuel: Nat, +rs: List<&2, U32>, +K: Nat, +pos: U32, +buf: U32, +cnt: U32, +P: Nat, +C: Nat, c: Bool, +hc: {Nat.is_lt(C, K) == c : Bool}) -> {mC(mloop(fuel, rs, K, pos, buf, cnt, P, C)) == cl(fuel, K, C) : Nat}:
  match fuel c:
    case 0n c:
      {==}
    case 1n+(+p) False{}:
      +A2 : MB = MB{pos, buf, cnt, P, C}
      +A1 : MB = mlx(p, rs, 25n, (pos + 1 : U32), U32.or(buf, U32.shln(Pk.Sp(rs, P), C)), (cnt + 8 : U32), 1n+P, Nat.add(C, 8n))
      mC.pick(Nat.is_lt(C, K), False{}, A1, A2, hc, cl(1n+p, K, C), Equal.sym(Nat, cl(1n+p, K, C), C, cl.pick(Nat.is_lt(C, K), False{}, clx(p, 25n, Nat.add(C, 8n)), C, hc)))
    case 1n+(+p) True{}:
      +A2 : MB = MB{pos, buf, cnt, P, C}
      +A1 : MB = mlx(p, rs, 25n, (pos + 1 : U32), U32.or(buf, U32.shln(Pk.Sp(rs, P), C)), (cnt + 8 : U32), 1n+P, Nat.add(C, 8n))
      mC.pick(Nat.is_lt(C, K), True{}, A1, A2, hc, cl(1n+p, K, C),
        Equal.trans(Nat, mC(A1), clx(p, 25n, Nat.add(C, 8n)), cl(1n+p, K, C), mC.clx(p, rs, 25n, (pos + 1 : U32), U32.or(buf, U32.shln(Pk.Sp(rs, P), C)), (cnt + 8 : U32), 1n+P, Nat.add(C, 8n), Nat.is_lt(Nat.add(C, 8n), 25n), {==}),
          Equal.sym(Nat, cl(1n+p, K, C), clx(p, 25n, Nat.add(C, 8n)), cl.pick(Nat.is_lt(C, K), True{}, clx(p, 25n, Nat.add(C, 8n)), C, hc))))

def e8(+f: Nat) -> Nat:
  match f:
    case 0n:
      0n
    case 1n+(+p):
      Nat.add(8n, e8(p))

# enough fuel: the count reaches K
def cl.gex(fuel: Nat, +K: Nat, +C: Nat, +h: {Nat.is_lt(Nat.add(C, e8(fuel)), K) == False{} : Bool}, c: Bool, +hc: {Nat.is_lt(C, K) == c : Bool}) -> {Nat.is_lt(clx(fuel, K, C), K) == False{} : Bool}:
  match fuel c:
    case 0n c:
      Equal.trans(Bool, Nat.is_lt(C, K), Nat.is_lt(Nat.add(C, 0n), K), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, K), C, Nat.add(C, 0n), Equal.sym(Nat, Nat.add(C, 0n), C, Arr.C4.Nat.add_zero(C))), h)
    case 1n+(+p) False{}:
      Equal.trans(Bool, Nat.is_lt(clx(1n+p, K, C), K), Nat.is_lt(C, K), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, K), clx(1n+p, K, C), C, cl.pick(Nat.is_lt(C, K), False{}, clx(p, K, Nat.add(C, 8n)), C, hc)), hc)
    case 1n+(+p) True{}:
      +h2 = Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.add(C, 8n), e8(p)), K), Nat.is_lt(Nat.add(C, e8(1n+p)), K), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, K), Nat.add(Nat.add(C, 8n), e8(p)), Nat.add(C, Nat.add(8n, e8(p))), Arr.C4.Nat.add_assoc(C, 8n, e8(p))), h)
      Equal.trans(Bool, Nat.is_lt(clx(1n+p, K, C), K), Nat.is_lt(clx(p, K, Nat.add(C, 8n)), K), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, K), clx(1n+p, K, C), clx(p, K, Nat.add(C, 8n)), cl.pick(Nat.is_lt(C, K), True{}, clx(p, K, Nat.add(C, 8n)), C, hc)),
        cl.gex(p, K, Nat.add(C, 8n), h2, Nat.is_lt(Nat.add(C, 8n), K), {==}))
# 25 or more bits are K or more, for K <= 25
def ge.k(+x: Nat, +K: Nat, +hx: {Nat.is_lt(x, 25n) == False{} : Bool}, +hK: {Nat.is_lt(K, 26n) == True{} : Bool}, c: Bool, +hc: {Nat.is_lt(x, K) == c : Bool}) -> {Nat.is_lt(x, K) == False{} : Bool}:
  match c:
    case False{}:
      hc
    case True{}:
      Arr.C1.Bool.clash.ft({Nat.is_lt(x, K) == False{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(x, 25n), True{}, Equal.sym(Bool, Nat.is_lt(x, 25n), False{}, hx), Nt.lt.le(K, x, 25n, hc, hK)))

# enough fuel: the wide count reaches K
def cl.ge(fuel: Nat, +K: Nat, +C: Nat, +hK26: {Nat.is_lt(K, 26n) == True{} : Bool}, +h: {Nat.is_lt(Nat.add(C, e8(fuel)), 25n) == False{} : Bool}, c: Bool, +hc: {Nat.is_lt(C, K) == c : Bool}) -> {Nat.is_lt(cl(fuel, K, C), K) == False{} : Bool}:
  match fuel c:
    case 0n c:
      +h0 = Equal.trans(Bool, Nat.is_lt(C, 25n), Nat.is_lt(Nat.add(C, 0n), 25n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 25n), C, Nat.add(C, 0n), Equal.sym(Nat, Nat.add(C, 0n), C, Arr.C4.Nat.add_zero(C))), h)
      ge.k(C, K, h0, hK26, Nat.is_lt(C, K), {==})
    case 1n+(+p) False{}:
      Equal.trans(Bool, Nat.is_lt(cl(1n+p, K, C), K), Nat.is_lt(C, K), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, K), cl(1n+p, K, C), C, cl.pick(Nat.is_lt(C, K), False{}, clx(p, 25n, Nat.add(C, 8n)), C, hc)), hc)
    case 1n+(+p) True{}:
      +h2 = Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.add(C, 8n), e8(p)), 25n), Nat.is_lt(Nat.add(C, e8(1n+p)), 25n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 25n), Nat.add(Nat.add(C, 8n), e8(p)), Nat.add(C, Nat.add(8n, e8(p))), Arr.C4.Nat.add_assoc(C, 8n, e8(p))), h)
      +g25 = cl.gex(p, 25n, Nat.add(C, 8n), h2, Nat.is_lt(Nat.add(C, 8n), 25n), {==})
      Equal.trans(Bool, Nat.is_lt(cl(1n+p, K, C), K), Nat.is_lt(clx(p, 25n, Nat.add(C, 8n)), K), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, K), cl(1n+p, K, C), clx(p, 25n, Nat.add(C, 8n)), cl.pick(Nat.is_lt(C, K), True{}, clx(p, 25n, Nat.add(C, 8n)), C, hc)),
        ge.k(clx(p, 25n, Nat.add(C, 8n)), K, g25, hK26, Nat.is_lt(clx(p, 25n, Nat.add(C, 8n)), K), {==}))

# and stays within 32 bits
def cl.ltx(fuel: Nat, +K: Nat, +C: Nat, +hK26: {Nat.is_lt(K, 26n) == True{} : Bool}, +h: {Nat.is_lt(C, 33n) == True{} : Bool}, c: Bool, +hc: {Nat.is_lt(C, K) == c : Bool}) -> {Nat.is_lt(clx(fuel, K, C), 33n) == True{} : Bool}:
  match fuel c:
    case 0n c:
      h
    case 1n+(+p) False{}:
      Equal.trans(Bool, Nat.is_lt(clx(1n+p, K, C), 33n), Nat.is_lt(C, 33n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 33n), clx(1n+p, K, C), C, cl.pick(Nat.is_lt(C, K), False{}, clx(p, K, Nat.add(C, 8n)), C, hc)), h)
    case 1n+(+p) True{}:
      +h8 = add.lt(C, 8n, 25n, Nt.lt.le(K, C, 25n, hc, hK26))
      Equal.trans(Bool, Nat.is_lt(clx(1n+p, K, C), 33n), Nat.is_lt(clx(p, K, Nat.add(C, 8n)), 33n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 33n), clx(1n+p, K, C), clx(p, K, Nat.add(C, 8n)), cl.pick(Nat.is_lt(C, K), True{}, clx(p, K, Nat.add(C, 8n)), C, hc)),
        cl.ltx(p, K, Nat.add(C, 8n), hK26, h8, Nat.is_lt(Nat.add(C, 8n), K), {==}))
# and stays within 32 bits
def cl.lt(fuel: Nat, +K: Nat, +C: Nat, +hK26: {Nat.is_lt(K, 26n) == True{} : Bool}, +h: {Nat.is_lt(C, 33n) == True{} : Bool}, c: Bool, +hc: {Nat.is_lt(C, K) == c : Bool}) -> {Nat.is_lt(cl(fuel, K, C), 33n) == True{} : Bool}:
  match fuel c:
    case 0n c:
      h
    case 1n+(+p) False{}:
      Equal.trans(Bool, Nat.is_lt(cl(1n+p, K, C), 33n), Nat.is_lt(C, 33n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 33n), cl(1n+p, K, C), C, cl.pick(Nat.is_lt(C, K), False{}, clx(p, 25n, Nat.add(C, 8n)), C, hc)), h)
    case 1n+(+p) True{}:
      +h8 = add.lt(C, 8n, 25n, Nt.lt.le(K, C, 25n, hc, hK26))
      Equal.trans(Bool, Nat.is_lt(cl(1n+p, K, C), 33n), Nat.is_lt(clx(p, 25n, Nat.add(C, 8n)), 33n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 33n), cl(1n+p, K, C), clx(p, 25n, Nat.add(C, 8n)), cl.pick(Nat.is_lt(C, K), True{}, clx(p, 25n, Nat.add(C, 8n)), C, hc)),
        cl.ltx(p, 25n, Nat.add(C, 8n), {==}, h8, Nat.is_lt(Nat.add(C, 8n), 25n), {==}))

def fd.p1(+c: Bool, +x: Bool, +A1: MB, +A2: MB, +hc: {c == x : Bool}, +a: {U32.to_nat(mpos(Bool.pick(MB, x, A1, A2))) == mP(Bool.pick(MB, x, A1, A2)) : Nat}) -> {U32.to_nat(mpos(Bool.pick(MB, c, A1, A2))) == mP(Bool.pick(MB, c, A1, A2)) : Nat}:
  %Equal.sym(Bool, c, x, hc) : {U32.to_nat(mpos(Bool.pick(MB, _, A1, A2))) == mP(Bool.pick(MB, _, A1, A2)) : Nat}
  a

def fd.p2(+c: Bool, +x: Bool, +A1: MB, +A2: MB, +hc: {c == x : Bool}, +a: {U32.to_nat(mcnt(Bool.pick(MB, x, A1, A2))) == mC(Bool.pick(MB, x, A1, A2)) : Nat}) -> {U32.to_nat(mcnt(Bool.pick(MB, c, A1, A2))) == mC(Bool.pick(MB, c, A1, A2)) : Nat}:
  %Equal.sym(Bool, c, x, hc) : {U32.to_nat(mcnt(Bool.pick(MB, _, A1, A2))) == mC(Bool.pick(MB, _, A1, A2)) : Nat}
  a

def fd.pick(+c: Bool, +x: Bool, +A1: MB, +A2: MB, +hc: {c == x : Bool}, pr: {U32.to_nat(mpos(Bool.pick(MB, x, A1, A2))) == mP(Bool.pick(MB, x, A1, A2)) : Nat} & {U32.to_nat(mcnt(Bool.pick(MB, x, A1, A2))) == mC(Bool.pick(MB, x, A1, A2)) : Nat}) -> {U32.to_nat(mpos(Bool.pick(MB, c, A1, A2))) == mP(Bool.pick(MB, c, A1, A2)) : Nat} & {U32.to_nat(mcnt(Bool.pick(MB, c, A1, A2))) == mC(Bool.pick(MB, c, A1, A2)) : Nat}:
  (a, b) = pr
  (fd.p1(c, x, A1, A2, hc, a), fd.p2(c, x, A1, A2, hc, b))

# the loop's U32 fields count what its Nats say
def mfdx(fuel: Nat, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +K: Nat, +hK26: {Nat.is_lt(K, 26n) == True{} : Bool}, +pos: U32, +buf: U32, +cnt: U32, +P: Nat, +C: Nat, +hP: {U32.to_nat(pos) == P : Nat}, +hC: {U32.to_nat(cnt) == C : Nat}, +hC33: {Nat.is_lt(C, 33n) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(fuel, P), Lk.Bd(d)) == True{} : Bool}, c: Bool, +hc: {Nat.is_lt(C, K) == c : Bool}) -> {U32.to_nat(mpos(mlx(fuel, rs, K, pos, buf, cnt, P, C))) == mP(mlx(fuel, rs, K, pos, buf, cnt, P, C)) : Nat} & {U32.to_nat(mcnt(mlx(fuel, rs, K, pos, buf, cnt, P, C))) == mC(mlx(fuel, rs, K, pos, buf, cnt, P, C)) : Nat}:
  match fuel c:
    case 0n c:
      (hP, hC)
    case 1n+(+p) False{}:
      +A2 : MB = MB{pos, buf, cnt, P, C}
      +A1 : MB = mlx(p, rs, K, (pos + 1 : U32), U32.or(buf, U32.shln(Pk.Sp(rs, P), C)), (cnt + 8 : U32), 1n+P, Nat.add(C, 8n))
      fd.pick(Nat.is_lt(C, K), False{}, A1, A2, hc, (hP, hC))
    case 1n+(+p) True{}:
      +A2 : MB = MB{pos, buf, cnt, P, C}
      +B1 : U32 = U32.or(buf, U32.shln(Pk.Sp(rs, P), C))
      +A1 : MB = mlx(p, rs, K, (pos + 1 : U32), B1, (cnt + 8 : U32), 1n+P, Nat.add(C, 8n))
      +hb2 = Equal.trans(Bool, Nat.is_lt(Nat.add(p, 1n+P), Lk.Bd(d)), Nat.is_lt(1n+Nat.add(p, P), Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(d)), Nat.add(p, 1n+P), 1n+Nat.add(p, P), Arr.C4.Nat.add_succ(p, P)), hb)
      +h1P = Nt.lt.addr(p, 1n+P, Lk.Bd(d), hb2)
      +hP1 = Lk.succ.ok(d, h2, pos, P, hP, h1P)
      +h8 = add.lt(C, 8n, 25n, Nt.lt.le(K, C, 25n, hc, hK26))
      +hC8 = cnt8(cnt, C, hC, hC33)
      fd.pick(Nat.is_lt(C, K), True{}, A1, A2, hc, mfdx(p, d, h2, rs, K, hK26, (pos + 1 : U32), B1, (cnt + 8 : U32), 1n+P, Nat.add(C, 8n), hP1, hC8, h8, hb2, Nat.is_lt(Nat.add(C, 8n), K), {==}))
# the wide loop's U32 fields count what its Nats say
def mfd(fuel: Nat, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +K: Nat, +hK26: {Nat.is_lt(K, 26n) == True{} : Bool}, +pos: U32, +buf: U32, +cnt: U32, +P: Nat, +C: Nat, +hP: {U32.to_nat(pos) == P : Nat}, +hC: {U32.to_nat(cnt) == C : Nat}, +hC33: {Nat.is_lt(C, 33n) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(fuel, P), Lk.Bd(d)) == True{} : Bool}, c: Bool, +hc: {Nat.is_lt(C, K) == c : Bool}) -> {U32.to_nat(mpos(mloop(fuel, rs, K, pos, buf, cnt, P, C))) == mP(mloop(fuel, rs, K, pos, buf, cnt, P, C)) : Nat} & {U32.to_nat(mcnt(mloop(fuel, rs, K, pos, buf, cnt, P, C))) == mC(mloop(fuel, rs, K, pos, buf, cnt, P, C)) : Nat}:
  match fuel c:
    case 0n c:
      (hP, hC)
    case 1n+(+p) False{}:
      +A2 : MB = MB{pos, buf, cnt, P, C}
      +A1 : MB = mlx(p, rs, 25n, (pos + 1 : U32), U32.or(buf, U32.shln(Pk.Sp(rs, P), C)), (cnt + 8 : U32), 1n+P, Nat.add(C, 8n))
      fd.pick(Nat.is_lt(C, K), False{}, A1, A2, hc, (hP, hC))
    case 1n+(+p) True{}:
      +A2 : MB = MB{pos, buf, cnt, P, C}
      +B1 : U32 = U32.or(buf, U32.shln(Pk.Sp(rs, P), C))
      +A1 : MB = mlx(p, rs, 25n, (pos + 1 : U32), B1, (cnt + 8 : U32), 1n+P, Nat.add(C, 8n))
      +hb2 = Equal.trans(Bool, Nat.is_lt(Nat.add(p, 1n+P), Lk.Bd(d)), Nat.is_lt(1n+Nat.add(p, P), Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(d)), Nat.add(p, 1n+P), 1n+Nat.add(p, P), Arr.C4.Nat.add_succ(p, P)), hb)
      +h1P = Nt.lt.addr(p, 1n+P, Lk.Bd(d), hb2)
      +hP1 = Lk.succ.ok(d, h2, pos, P, hP, h1P)
      +h8 = add.lt(C, 8n, 25n, Nt.lt.le(K, C, 25n, hc, hK26))
      +hC8 = cnt8(cnt, C, hC, hC33)
      fd.pick(Nat.is_lt(C, K), True{}, A1, A2, hc, mfdx(p, d, h2, rs, 25n, {==}, (pos + 1 : U32), B1, (cnt + 8 : U32), 1n+P, Nat.add(C, 8n), hP1, hC8, h8, hb2, Nat.is_lt(Nat.add(C, 8n), 25n), {==}))

# br_ready
# --------

def ready.okg(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +pos: U32, +buf: U32, +cnt: U32, +kk: U32, +P: Nat, +C: Nat, +K: Nat, +hP: {U32.to_nat(pos) == P : Nat}, +hC: {U32.to_nat(cnt) == C : Nat}, +hK: {U32.to_nat(kk) == K : Nat}, +hK26: {Nat.is_lt(K, 26n) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(4n, P), Lk.Bd(dE)) == True{} : Bool}) -> {D.br_ready(D.Br{Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt}, kk) == MBr(d, rs, n, mloop(4n, rs, K, pos, buf, cnt, P, C)) : D.Br}:
  rd.okg(4n, d, hd, dE, hdE, rs, hl, n, hn, pos, buf, cnt, P, C, K, hP, hC, hK26, hb, U32.is_lt(cnt, kk), Equal.sym(Bool, U32.is_lt(cnt, kk), Nat.is_lt(C, K), lt.pos(cnt, kk, C, K, hC, hK)))

def ready.ok(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +pos: U32, +buf: U32, +cnt: U32, +kk: U32, +P: Nat, +C: Nat, +K: Nat, +hP: {U32.to_nat(pos) == P : Nat}, +hC: {U32.to_nat(cnt) == C : Nat}, +hK: {U32.to_nat(kk) == K : Nat}, +hK26: {Nat.is_lt(K, 26n) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(4n, P), Lk.Bd(d)) == True{} : Bool}) -> {D.br_ready(D.Br{Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt}, kk) == MBr(d, rs, n, mloop(4n, rs, K, pos, buf, cnt, P, C)) : D.Br}:
  ready.okg(d, hd, d, h2, rs, hl, n, hn, pos, buf, cnt, kk, P, C, K, hP, hC, hK, hK26, hb)

# br_ready
# --------

def readyx.okg(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +pos: U32, +buf: U32, +cnt: U32, +kk: U32, +P: Nat, +C: Nat, +K: Nat, +hP: {U32.to_nat(pos) == P : Nat}, +hC: {U32.to_nat(cnt) == C : Nat}, +hK: {U32.to_nat(kk) == K : Nat}, +hK26: {Nat.is_lt(K, 26n) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(4n, P), Lk.Bd(dE)) == True{} : Bool}) -> {D.br_readyx(D.Br{Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt}, kk) == MBr(d, rs, n, mlx(4n, rs, K, pos, buf, cnt, P, C)) : D.Br}:
  rdx.okg(4n, d, hd, dE, hdE, rs, hl, n, hn, pos, buf, cnt, kk, P, C, K, hP, hC, hK, hK26, hb, U32.is_lt(cnt, kk), Equal.sym(Bool, U32.is_lt(cnt, kk), Nat.is_lt(C, K), lt.pos(cnt, kk, C, K, hC, hK)))

def readyx.ok(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +pos: U32, +buf: U32, +cnt: U32, +kk: U32, +P: Nat, +C: Nat, +K: Nat, +hP: {U32.to_nat(pos) == P : Nat}, +hC: {U32.to_nat(cnt) == C : Nat}, +hK: {U32.to_nat(kk) == K : Nat}, +hK26: {Nat.is_lt(K, 26n) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(4n, P), Lk.Bd(d)) == True{} : Bool}) -> {D.br_readyx(D.Br{Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt}, kk) == MBr(d, rs, n, mlx(4n, rs, K, pos, buf, cnt, P, C)) : D.Br}:
  readyx.okg(d, hd, d, h2, rs, hl, n, hn, pos, buf, cnt, kk, P, C, K, hP, hC, hK, hK26, hb)

def MBr.flat(+d: Nat, +rs: List<&2, U32>, +n: U32, +st: MB) -> {MBr(d, rs, n, st) == D.Br{Arr.AR.toArr(Pk.packr(d, rs)), mpos(st), n, mbuf(st), mcnt(st)} : D.Br}:
  match st:
    case MB{pos, buf, cnt, P, C}:
      {==}

# Masks
# -----

def mask(+k: Nat) -> U32:
  U32.sub(U32.shln(1, k), 1)

def mask.bits(+k: Nat, +h: {Nat.is_lt(k, 17n) == True{} : Bool}) -> {S.bitsn(32n, mask(k)) == S.app(RB.ones(k), S.zeros(Nat.sub(32n, k))) : List<&2, Bool>}:
  match k:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n:
      {==}
    case 9n:
      {==}
    case 10n:
      {==}
    case 11n:
      {==}
    case 12n:
      {==}
    case 13n:
      {==}
    case 14n:
      {==}
    case 15n:
      {==}
    case 16n:
      {==}
    case 17n+(+j):
      Nt.nolt0({S.bitsn(32n, mask(17n+j)) == S.app(RB.ones(17n+j), S.zeros(Nat.sub(32n, 17n+j))) : List<&2, Bool>}, j, h)

def add.sub(+k: Nat, +m: Nat, +h: {Nat.is_lt(k, 1n+m) == True{} : Bool}) -> {Nat.add(k, Nat.sub(m, k)) == m : Nat}:
  match k m:
    case 0n m:
      Lk.sub0(m)
    case 1n+(+c) 0n:
      Nt.nolt0({Nat.add(1n+c, Nat.sub(0n, 1n+c)) == 0n : Nat}, c, h)
    case 1n+(+c) 1n+(+j):
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(c, Nat.sub(j, c)), j, add.sub(c, j, h))

# b masked to its k low bits: those bits, then zeros
def tk.bits(+k: Nat, +b: U32, +h: {Nat.is_lt(k, 17n) == True{} : Bool}) -> {S.bitsn(32n, U32.and(b, mask(k))) == S.app(S.bitsn(k, b), S.zeros(Nat.sub(32n, k))) : List<&2, Bool>}:
  +r = Nat.sub(32n, k)
  +X = S.bitsn(k, b)
  +Y = S.bitsn(r, U32.shrn(b, k))
  +hk = Arr.BP.lt.trans(k, 17n, 33n, h, {==})
  +eb = Equal.trans(List<&2, Bool>, S.bitsn(32n, b), S.bitsn(Nat.add(k, r), b), S.app(X, Y), Equal.cong(Nat, List<&2, Bool>, z => S.bitsn(z, b), 32n, Nat.add(k, r), Equal.sym(Nat, Nat.add(k, r), 32n, add.sub(k, 32n, hk))), RB.split(k, r, b))
  +eo = Equal.cong(Nat, List<&2, Bool>, z => RB.zand(S.app(X, Y), S.app(RB.ones(z), S.zeros(r))), k, S.blen(X), Equal.sym(Nat, S.blen(X), k, RB.bits.len(k, b)))
  +ez = Equal.trans(List<&2, Bool>, RB.zand(Y, S.zeros(r)), RB.zand(Y, S.zeros(S.blen(Y))), S.zeros(r),
    Equal.cong(Nat, List<&2, Bool>, z => RB.zand(Y, S.zeros(z)), r, S.blen(Y), Equal.sym(Nat, S.blen(Y), r, RB.bits.len(r, U32.shrn(b, k)))),
    Equal.trans(List<&2, Bool>, RB.zand(Y, S.zeros(S.blen(Y))), S.zeros(S.blen(Y)), S.zeros(r), RB.zand.zeros(Y), Equal.cong(Nat, List<&2, Bool>, z => S.zeros(z), S.blen(Y), r, RB.bits.len(r, U32.shrn(b, k)))))
  Equal.trans(List<&2, Bool>, S.bitsn(32n, U32.and(b, mask(k))), RB.zand(S.bitsn(32n, b), S.bitsn(32n, mask(k))), S.app(X, S.zeros(r)), RB.bits.and(32n, b, mask(k)),
    Equal.trans(List<&2, Bool>, RB.zand(S.bitsn(32n, b), S.bitsn(32n, mask(k))), RB.zand(S.app(X, Y), S.app(RB.ones(k), S.zeros(r))), S.app(X, S.zeros(r)),
      Equal.trans(List<&2, Bool>, RB.zand(S.bitsn(32n, b), S.bitsn(32n, mask(k))), RB.zand(S.app(X, Y), S.bitsn(32n, mask(k))), RB.zand(S.app(X, Y), S.app(RB.ones(k), S.zeros(r))),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, l => RB.zand(l, S.bitsn(32n, mask(k))), S.bitsn(32n, b), S.app(X, Y), eb),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, l => RB.zand(S.app(X, Y), l), S.bitsn(32n, mask(k)), S.app(RB.ones(k), S.zeros(r)), mask.bits(k, h))),
      Equal.trans(List<&2, Bool>, RB.zand(S.app(X, Y), S.app(RB.ones(k), S.zeros(r))), RB.zand(S.app(X, Y), S.app(RB.ones(S.blen(X)), S.zeros(r))), S.app(X, S.zeros(r)), eo,
        Equal.trans(List<&2, Bool>, RB.zand(S.app(X, Y), S.app(RB.ones(S.blen(X)), S.zeros(r))), S.app(X, RB.zand(Y, S.zeros(r))), S.app(X, S.zeros(r)), RB.zand.ones(X, Y, S.zeros(r)),
          Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(X, l), RB.zand(Y, S.zeros(r)), S.zeros(r), ez)))))

# its value is the value of those k bits
def tk.val(+k: Nat, +b: U32, +h: {Nat.is_lt(k, 17n) == True{} : Bool}) -> {U32.to_nat(U32.and(b, mask(k))) == S.val(S.bitsn(k, b)) : Nat}:
  Equal.trans(Nat, U32.to_nat(U32.and(b, mask(k))), S.val(S.bitsn(32n, U32.and(b, mask(k)))), S.val(S.bitsn(k, b)), Equal.sym(Nat, S.val(S.bitsn(32n, U32.and(b, mask(k)))), U32.to_nat(U32.and(b, mask(k))), RB.val.u32(U32.and(b, mask(k)))),
    Equal.trans(Nat, S.val(S.bitsn(32n, U32.and(b, mask(k)))), S.val(S.app(S.bitsn(k, b), S.zeros(Nat.sub(32n, k)))), S.val(S.bitsn(k, b)), Equal.cong(List<&2, Bool>, Nat, l => S.val(l), S.bitsn(32n, U32.and(b, mask(k))), S.app(S.bitsn(k, b), S.zeros(Nat.sub(32n, k))), tk.bits(k, b, h)), RB.val.zeros(S.bitsn(k, b), Nat.sub(32n, k))))

# Taking bits
# -----------

# the view is the first k bits, then the view of what is left
def tk.view(+rs: List<&2, U32>, +E: Nat, +P: Nat, +C: Nat, +k: Nat, +buf: U32, +hk: {Nat.is_lt(k, 1n+C) == True{} : Bool}) -> {VW(rs, E, P, C, buf) == S.app(S.bitsn(k, buf), VW(rs, E, P, Nat.sub(C, k), U32.shrn(buf, k))) : List<&2, Bool>}:
  +R = S.bbits(seg(Nat.sub(E, P), rs, P))
  +X = S.bitsn(k, buf)
  +Y = S.bitsn(Nat.sub(C, k), U32.shrn(buf, k))
  +eb = Equal.trans(List<&2, Bool>, S.bitsn(C, buf), S.bitsn(Nat.add(k, Nat.sub(C, k)), buf), S.app(X, Y), Equal.cong(Nat, List<&2, Bool>, z => S.bitsn(z, buf), C, Nat.add(k, Nat.sub(C, k)), Equal.sym(Nat, Nat.add(k, Nat.sub(C, k)), C, add.sub(k, C, hk))), RB.split(k, Nat.sub(C, k), buf))
  Equal.trans(List<&2, Bool>, S.app(S.bitsn(C, buf), R), S.app(S.app(X, Y), R), S.app(X, S.app(Y, R)), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, R), S.bitsn(C, buf), S.app(X, Y), eb), RB.app.assoc(X, Y, R))

def tk.hz(+C: Nat, +k: Nat, +buf: U32, +hk: {Nat.is_lt(k, 1n+C) == True{} : Bool}, +hz: {U32.shrn(buf, C) == 0 : U32}) -> {U32.shrn(U32.shrn(buf, k), Nat.sub(C, k)) == 0 : U32}:
  +e = Equal.trans(Nat, Nat.add(Nat.sub(C, k), k), Nat.add(k, Nat.sub(C, k)), C, Arr.C4.Nat.add_comm(Nat.sub(C, k), k), add.sub(k, C, hk))
  Equal.trans(U32, U32.shrn(U32.shrn(buf, k), Nat.sub(C, k)), U32.shrn(buf, Nat.add(Nat.sub(C, k), k)), 0, RB.shrn.add(buf, k, Nat.sub(C, k)),
    Equal.trans(U32, U32.shrn(buf, Nat.add(Nat.sub(C, k), k)), U32.shrn(buf, C), 0, Equal.cong(Nat, U32, z => U32.shrn(buf, z), Nat.add(Nat.sub(C, k), k), C, e), hz))

def tk.cnt(+cnt: U32, +kk: U32, +C: Nat, +k: Nat, +hC: {U32.to_nat(cnt) == C : Nat}, +hK: {U32.to_nat(kk) == k : Nat}, +hge: {Nat.is_lt(C, k) == False{} : Bool}) -> {U32.to_nat((cnt - kk : U32)) == Nat.sub(C, k) : Nat}:
  +hl = Equal.trans(Bool, Nat.is_lt(U32.to_nat(cnt), U32.to_nat(kk)), Nat.is_lt(C, k), False{}, Equal.trans(Bool, Nat.is_lt(U32.to_nat(cnt), U32.to_nat(kk)), Nat.is_lt(C, U32.to_nat(kk)), Nat.is_lt(C, k), Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(kk)), U32.to_nat(cnt), C, hC), Equal.cong(Nat, Bool, z => Nat.is_lt(C, z), U32.to_nat(kk), k, hK)), hge)
  Equal.trans(Nat, U32.to_nat((cnt - kk : U32)), Nat.sub(U32.to_nat(cnt), U32.to_nat(kk)), Nat.sub(C, k), Arr.BP.U.sub(cnt, kk, hl),
    Equal.trans(Nat, Nat.sub(U32.to_nat(cnt), U32.to_nat(kk)), Nat.sub(C, U32.to_nat(kk)), Nat.sub(C, k), Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(kk)), U32.to_nat(cnt), C, hC), Equal.cong(Nat, Nat, z => Nat.sub(C, z), U32.to_nat(kk), k, hK)))

def fn.ok(+k: Nat, +h: {Nat.is_lt(k, 17n) == True{} : Bool}) -> {U32.to_nat(U32.from_nat(k)) == k : Nat}:
  match k:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n:
      {==}
    case 9n:
      {==}
    case 10n:
      {==}
    case 11n:
      {==}
    case 12n:
      {==}
    case 13n:
      {==}
    case 14n:
      {==}
    case 15n:
      {==}
    case 16n:
      {==}
    case 17n+(+j):
      Nt.nolt0({U32.to_nat(U32.from_nat(17n+j)) == 17n+j : Nat}, j, h)

# br_bits on a reader: the model's refill, then the take
def bits.okg(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +pos: U32, +buf: U32, +cnt: U32, +k: Nat, +P: Nat, +C: Nat, +hP: {U32.to_nat(pos) == P : Nat}, +hC: {U32.to_nat(cnt) == C : Nat}, +hk: {Nat.is_lt(k, 17n) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(4n, P), Lk.Bd(dE)) == True{} : Bool}) -> {D.br_bits(k, D.Br{Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt}) == (D.Br{Arr.AR.toArr(Pk.packr(d, rs)), mpos(mloop(4n, rs, k, pos, buf, cnt, P, C)), n, U32.shrn(mbuf(mloop(4n, rs, k, pos, buf, cnt, P, C)), k), (mcnt(mloop(4n, rs, k, pos, buf, cnt, P, C)) - U32.from_nat(k) : U32)}, U32.and(mbuf(mloop(4n, rs, k, pos, buf, cnt, P, C)), mask(k))) : D.Br & U32}:
  +o = mloop(4n, rs, k, pos, buf, cnt, P, C)
  +kk = U32.from_nat(k)
  +hK26 = Arr.BP.lt.trans(k, 17n, 26n, hk, {==})
  +e1 = Equal.trans(D.Br, D.br_ready(D.Br{Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt}, kk), MBr(d, rs, n, o), D.Br{Arr.AR.toArr(Pk.packr(d, rs)), mpos(o), n, mbuf(o), mcnt(o)},
    ready.okg(d, hd, dE, hdE, rs, hl, n, hn, pos, buf, cnt, kk, P, C, k, hP, hC, fn.ok(k, hk), hK26, hb), MBr.flat(d, rs, n, o))
  Equal.cong(D.Br, D.Br & U32, r => D.br_take(k, kk, r), D.br_ready(D.Br{Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt}, kk), D.Br{Arr.AR.toArr(Pk.packr(d, rs)), mpos(o), n, mbuf(o), mcnt(o)}, e1)

def bits.ok(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +pos: U32, +buf: U32, +cnt: U32, +k: Nat, +P: Nat, +C: Nat, +hP: {U32.to_nat(pos) == P : Nat}, +hC: {U32.to_nat(cnt) == C : Nat}, +hk: {Nat.is_lt(k, 17n) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(4n, P), Lk.Bd(d)) == True{} : Bool}) -> {D.br_bits(k, D.Br{Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt}) == (D.Br{Arr.AR.toArr(Pk.packr(d, rs)), mpos(mloop(4n, rs, k, pos, buf, cnt, P, C)), n, U32.shrn(mbuf(mloop(4n, rs, k, pos, buf, cnt, P, C)), k), (mcnt(mloop(4n, rs, k, pos, buf, cnt, P, C)) - U32.from_nat(k) : U32)}, U32.and(mbuf(mloop(4n, rs, k, pos, buf, cnt, P, C)), mask(k))) : D.Br & U32}:
  bits.okg(d, hd, d, h2, rs, hl, n, hn, pos, buf, cnt, k, P, C, hP, hC, hk, hb)

# br_bits on a reader: the model's refill, then the take
def bitsx.okg(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +pos: U32, +buf: U32, +cnt: U32, +k: Nat, +P: Nat, +C: Nat, +hP: {U32.to_nat(pos) == P : Nat}, +hC: {U32.to_nat(cnt) == C : Nat}, +hk: {Nat.is_lt(k, 17n) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(4n, P), Lk.Bd(dE)) == True{} : Bool}) -> {D.br_bitsx(k, D.Br{Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt}) == (D.Br{Arr.AR.toArr(Pk.packr(d, rs)), mpos(mlx(4n, rs, k, pos, buf, cnt, P, C)), n, U32.shrn(mbuf(mlx(4n, rs, k, pos, buf, cnt, P, C)), k), (mcnt(mlx(4n, rs, k, pos, buf, cnt, P, C)) - U32.from_nat(k) : U32)}, U32.and(mbuf(mlx(4n, rs, k, pos, buf, cnt, P, C)), mask(k))) : D.Br & U32}:
  +o = mlx(4n, rs, k, pos, buf, cnt, P, C)
  +kk = U32.from_nat(k)
  +hK26 = Arr.BP.lt.trans(k, 17n, 26n, hk, {==})
  +e1 = Equal.trans(D.Br, D.br_readyx(D.Br{Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt}, kk), MBr(d, rs, n, o), D.Br{Arr.AR.toArr(Pk.packr(d, rs)), mpos(o), n, mbuf(o), mcnt(o)},
    readyx.okg(d, hd, dE, hdE, rs, hl, n, hn, pos, buf, cnt, kk, P, C, k, hP, hC, fn.ok(k, hk), hK26, hb), MBr.flat(d, rs, n, o))
  Equal.cong(D.Br, D.Br & U32, r => D.br_take(k, kk, r), D.br_readyx(D.Br{Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt}, kk), D.Br{Arr.AR.toArr(Pk.packr(d, rs)), mpos(o), n, mbuf(o), mcnt(o)}, e1)

def bitsx.ok(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +pos: U32, +buf: U32, +cnt: U32, +k: Nat, +P: Nat, +C: Nat, +hP: {U32.to_nat(pos) == P : Nat}, +hC: {U32.to_nat(cnt) == C : Nat}, +hk: {Nat.is_lt(k, 17n) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(4n, P), Lk.Bd(d)) == True{} : Bool}) -> {D.br_bitsx(k, D.Br{Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt}) == (D.Br{Arr.AR.toArr(Pk.packr(d, rs)), mpos(mlx(4n, rs, k, pos, buf, cnt, P, C)), n, U32.shrn(mbuf(mlx(4n, rs, k, pos, buf, cnt, P, C)), k), (mcnt(mlx(4n, rs, k, pos, buf, cnt, P, C)) - U32.from_nat(k) : U32)}, U32.and(mbuf(mlx(4n, rs, k, pos, buf, cnt, P, C)), mask(k))) : D.Br & U32}:
  bitsx.okg(d, hd, d, h2, rs, hl, n, hn, pos, buf, cnt, k, P, C, hP, hC, hk, hb)

# After br_bits
# -------------
# The state after reading k bits from (pos, buf, cnt) at (P, C), with
# o = mloop(4n, rs, k, pos, buf, cnt, P, C):
#   pos' = mpos(o), buf' = shrn(mbuf(o), k), cnt' = mcnt(o) - k
#   P' = mP(o), C' = mC(o) - k

def pv1(+rs: List<&2, U32>, +E: Nat, +st: MB, +G: List<&2, Bool>, pr: {VWs(rs, E, st) == G : List<&2, Bool>} & {HZs(st) == 0 : U32}) -> {VWs(rs, E, st) == G : List<&2, Bool>}:
  (a, b) = pr
  a

def pv2(+rs: List<&2, U32>, +E: Nat, +st: MB, +G: List<&2, Bool>, pr: {VWs(rs, E, st) == G : List<&2, Bool>} & {HZs(st) == 0 : U32}) -> {HZs(st) == 0 : U32}:
  (a, b) = pr
  b

def fd1(+st: MB, pr: {U32.to_nat(mpos(st)) == mP(st) : Nat} & {U32.to_nat(mcnt(st)) == mC(st) : Nat}) -> {U32.to_nat(mpos(st)) == mP(st) : Nat}:
  (a, b) = pr
  a

def fd2(+st: MB, pr: {U32.to_nat(mpos(st)) == mP(st) : Nat} & {U32.to_nat(mcnt(st)) == mC(st) : Nat}) -> {U32.to_nat(mcnt(st)) == mC(st) : Nat}:
  (a, b) = pr
  b

def nlt(+x: Nat, +K: Nat, +h: {Nat.is_lt(K, 1n+x) == True{} : Bool}) -> {Nat.is_lt(x, K) == False{} : Bool}:
  match x K:
    case x 0n:
      Nt.lt0(x)
    case 0n 1n+(+k):
      Nt.nolt0({Nat.is_lt(0n, 1n+k) == False{} : Bool}, k, h)
    case 1n+(+y) 1n+(+k):
      nlt(y, k, h)

def sub.lt(+a: Nat, +b: Nat, +B: Nat, +h: {Nat.is_lt(a, B) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(a, b), B) == True{} : Bool}:
  match a b:
    case 0n b:
      h
    case 1n+(+x) 0n:
      h
    case 1n+(+x) 1n+(+y):
      sub.lt(x, y, B, Pk.lt.pred(x, B, h))

# after four refills at least k (< 17) bits wait
def ready.ge(+rs: List<&2, U32>, +pos: U32, +buf: U32, +cnt: U32, +k: Nat, +P: Nat, +C: Nat, +hk: {Nat.is_lt(k, 17n) == True{} : Bool}) -> {Nat.is_lt(mC(mloop(4n, rs, k, pos, buf, cnt, P, C)), k) == False{} : Bool}:
  +e25 = Equal.trans(Bool, Nat.is_lt(Nat.add(C, 32n), 25n), Nat.is_lt(Nat.add(32n, C), 25n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 25n), Nat.add(C, 32n), Nat.add(32n, C), Arr.C4.Nat.add_comm(C, 32n)), nlt(Nat.add(32n, C), 25n, {==}))
  Equal.trans(Bool, Nat.is_lt(mC(mloop(4n, rs, k, pos, buf, cnt, P, C)), k), Nat.is_lt(cl(4n, k, C), k), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, k), mC(mloop(4n, rs, k, pos, buf, cnt, P, C)), cl(4n, k, C), mC.cl(4n, rs, k, pos, buf, cnt, P, C, Nat.is_lt(C, k), {==})),
    cl.ge(4n, k, C, Arr.BP.lt.trans(k, 17n, 26n, hk, {==}), e25, Nat.is_lt(C, k), {==}))

# after four refills at least k (< 17) bits wait
def readyx.ge(+rs: List<&2, U32>, +pos: U32, +buf: U32, +cnt: U32, +k: Nat, +P: Nat, +C: Nat, +hk: {Nat.is_lt(k, 17n) == True{} : Bool}) -> {Nat.is_lt(mC(mlx(4n, rs, k, pos, buf, cnt, P, C)), k) == False{} : Bool}:
  +e32 = Equal.trans(Bool, Nat.is_lt(Nat.add(C, 32n), k), Nat.is_lt(Nat.add(32n, C), k), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, k), Nat.add(C, 32n), Nat.add(32n, C), Arr.C4.Nat.add_comm(C, 32n)), nlt(Nat.add(32n, C), k, Arr.BP.lt.trans(k, 17n, 1n+Nat.add(32n, C), hk, {==})))
  Equal.trans(Bool, Nat.is_lt(mC(mlx(4n, rs, k, pos, buf, cnt, P, C)), k), Nat.is_lt(clx(4n, k, C), k), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, k), mC(mlx(4n, rs, k, pos, buf, cnt, P, C)), clx(4n, k, C), mC.clx(4n, rs, k, pos, buf, cnt, P, C, Nat.is_lt(C, k), {==})),
    cl.gex(4n, k, C, e32, Nat.is_lt(C, k), {==}))

def ready.lt(+rs: List<&2, U32>, +pos: U32, +buf: U32, +cnt: U32, +k: Nat, +P: Nat, +C: Nat, +hk: {Nat.is_lt(k, 17n) == True{} : Bool}, +hC33: {Nat.is_lt(C, 33n) == True{} : Bool}) -> {Nat.is_lt(mC(mloop(4n, rs, k, pos, buf, cnt, P, C)), 33n) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(mC(mloop(4n, rs, k, pos, buf, cnt, P, C)), 33n), Nat.is_lt(cl(4n, k, C), 33n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 33n), mC(mloop(4n, rs, k, pos, buf, cnt, P, C)), cl(4n, k, C), mC.cl(4n, rs, k, pos, buf, cnt, P, C, Nat.is_lt(C, k), {==})),
    cl.lt(4n, k, C, Arr.BP.lt.trans(k, 17n, 26n, hk, {==}), hC33, Nat.is_lt(C, k), {==}))

def readyx.lt(+rs: List<&2, U32>, +pos: U32, +buf: U32, +cnt: U32, +k: Nat, +P: Nat, +C: Nat, +hk: {Nat.is_lt(k, 17n) == True{} : Bool}, +hC33: {Nat.is_lt(C, 33n) == True{} : Bool}) -> {Nat.is_lt(mC(mlx(4n, rs, k, pos, buf, cnt, P, C)), 33n) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(mC(mlx(4n, rs, k, pos, buf, cnt, P, C)), 33n), Nat.is_lt(clx(4n, k, C), 33n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 33n), mC(mlx(4n, rs, k, pos, buf, cnt, P, C)), clx(4n, k, C), mC.clx(4n, rs, k, pos, buf, cnt, P, C, Nat.is_lt(C, k), {==})),
    cl.ltx(4n, k, C, Arr.BP.lt.trans(k, 17n, 26n, hk, {==}), hC33, Nat.is_lt(C, k), {==}))

# the k <= C' bits needed are there
def ready.hk(+rs: List<&2, U32>, +pos: U32, +buf: U32, +cnt: U32, +k: Nat, +P: Nat, +C: Nat, +hk: {Nat.is_lt(k, 17n) == True{} : Bool}) -> {Nat.is_lt(k, 1n+mC(mloop(4n, rs, k, pos, buf, cnt, P, C))) == True{} : Bool}:
  Nt.ge.lt(mC(mloop(4n, rs, k, pos, buf, cnt, P, C)), k, ready.ge(rs, pos, buf, cnt, k, P, C, hk))

# the k <= C' bits needed are there
def readyx.hk(+rs: List<&2, U32>, +pos: U32, +buf: U32, +cnt: U32, +k: Nat, +P: Nat, +C: Nat, +hk: {Nat.is_lt(k, 17n) == True{} : Bool}) -> {Nat.is_lt(k, 1n+mC(mlx(4n, rs, k, pos, buf, cnt, P, C))) == True{} : Bool}:
  Nt.ge.lt(mC(mlx(4n, rs, k, pos, buf, cnt, P, C)), k, readyx.ge(rs, pos, buf, cnt, k, P, C, hk))

def HZs.flat(+st: MB) -> {HZs(st) == U32.shrn(mbuf(st), mC(st)) : U32}:
  match st:
    case MB{pos, buf, cnt, P, C}:
      {==}

def VWs.flat(+rs: List<&2, U32>, +E: Nat, +st: MB) -> {VWs(rs, E, st) == VW(rs, E, mP(st), mC(st), mbuf(st)) : List<&2, Bool>}:
  match st:
    case MB{pos, buf, cnt, P, C}:
      {==}

def le.add(+q: Nat, +P: Nat) -> {Nat.is_lt(P, 1n+Nat.add(q, P)) == True{} : Bool}:
  match q:
    case 0n:
      Lk.lt.self(P)
    case 1n+(+j):
      Arr.V.Lt.succ(P, 1n+Nat.add(j, P), le.add(j, P))

def mP.pick(+c: Bool, +x: Bool, +A1: MB, +A2: MB, +hc: {c == x : Bool}, +B: Nat, +h: {Nat.is_lt(mP(Bool.pick(MB, x, A1, A2)), B) == True{} : Bool}) -> {Nat.is_lt(mP(Bool.pick(MB, c, A1, A2)), B) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(mP(Bool.pick(MB, c, A1, A2)), B), Nat.is_lt(mP(Bool.pick(MB, x, A1, A2)), B), True{}, Equal.cong(Bool, Bool, y => Nat.is_lt(mP(Bool.pick(MB, y, A1, A2)), B), c, x, hc), h)

# the loop reads at most fuel bytes
def mP.lex(fuel: Nat, +rs: List<&2, U32>, +K: Nat, +pos: U32, +buf: U32, +cnt: U32, +P: Nat, +C: Nat, c: Bool, +hc: {Nat.is_lt(C, K) == c : Bool}) -> {Nat.is_lt(mP(mlx(fuel, rs, K, pos, buf, cnt, P, C)), 1n+Nat.add(fuel, P)) == True{} : Bool}:
  match fuel c:
    case 0n c:
      Lk.lt.self(P)
    case 1n+(+p) False{}:
      +A2 : MB = MB{pos, buf, cnt, P, C}
      +A1 : MB = mlx(p, rs, K, (pos + 1 : U32), U32.or(buf, U32.shln(Pk.Sp(rs, P), C)), (cnt + 8 : U32), 1n+P, Nat.add(C, 8n))
      mP.pick(Nat.is_lt(C, K), False{}, A1, A2, hc, 1n+Nat.add(1n+p, P), le.add(1n+p, P))
    case 1n+(+p) True{}:
      +A2 : MB = MB{pos, buf, cnt, P, C}
      +A1 : MB = mlx(p, rs, K, (pos + 1 : U32), U32.or(buf, U32.shln(Pk.Sp(rs, P), C)), (cnt + 8 : U32), 1n+P, Nat.add(C, 8n))
      +ih = mP.lex(p, rs, K, (pos + 1 : U32), U32.or(buf, U32.shln(Pk.Sp(rs, P), C)), (cnt + 8 : U32), 1n+P, Nat.add(C, 8n), Nat.is_lt(Nat.add(C, 8n), K), {==})
      mP.pick(Nat.is_lt(C, K), True{}, A1, A2, hc, 1n+Nat.add(1n+p, P),
        Equal.trans(Bool, Nat.is_lt(mP(A1), 1n+Nat.add(1n+p, P)), Nat.is_lt(mP(A1), 1n+Nat.add(p, 1n+P)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(mP(A1), 1n+z), Nat.add(1n+p, P), Nat.add(p, 1n+P), Equal.sym(Nat, Nat.add(p, 1n+P), 1n+Nat.add(p, P), Arr.C4.Nat.add_succ(p, P))), ih))
# the wide loop reads at most fuel bytes
def mP.le(fuel: Nat, +rs: List<&2, U32>, +K: Nat, +pos: U32, +buf: U32, +cnt: U32, +P: Nat, +C: Nat, c: Bool, +hc: {Nat.is_lt(C, K) == c : Bool}) -> {Nat.is_lt(mP(mloop(fuel, rs, K, pos, buf, cnt, P, C)), 1n+Nat.add(fuel, P)) == True{} : Bool}:
  match fuel c:
    case 0n c:
      Lk.lt.self(P)
    case 1n+(+p) False{}:
      +A2 : MB = MB{pos, buf, cnt, P, C}
      +A1 : MB = mlx(p, rs, 25n, (pos + 1 : U32), U32.or(buf, U32.shln(Pk.Sp(rs, P), C)), (cnt + 8 : U32), 1n+P, Nat.add(C, 8n))
      mP.pick(Nat.is_lt(C, K), False{}, A1, A2, hc, 1n+Nat.add(1n+p, P), le.add(1n+p, P))
    case 1n+(+p) True{}:
      +A2 : MB = MB{pos, buf, cnt, P, C}
      +A1 : MB = mlx(p, rs, 25n, (pos + 1 : U32), U32.or(buf, U32.shln(Pk.Sp(rs, P), C)), (cnt + 8 : U32), 1n+P, Nat.add(C, 8n))
      +ih = mP.lex(p, rs, 25n, (pos + 1 : U32), U32.or(buf, U32.shln(Pk.Sp(rs, P), C)), (cnt + 8 : U32), 1n+P, Nat.add(C, 8n), Nat.is_lt(Nat.add(C, 8n), 25n), {==})
      mP.pick(Nat.is_lt(C, K), True{}, A1, A2, hc, 1n+Nat.add(1n+p, P),
        Equal.trans(Bool, Nat.is_lt(mP(A1), 1n+Nat.add(1n+p, P)), Nat.is_lt(mP(A1), 1n+Nat.add(p, 1n+P)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(mP(A1), 1n+z), Nat.add(1n+p, P), Nat.add(p, 1n+P), Equal.sym(Nat, Nat.add(p, 1n+P), 1n+Nat.add(p, P), Arr.C4.Nat.add_succ(p, P))), ih))

# Exported: the state after br_bits(k) (see bits.ok for the equation)
# ---------------------------------------------------------------------
# Hypotheses throughout: hP: to_nat(pos) == P, hC: to_nat(cnt) == C,
# hz: buf >> C == 0, hC33: C < 33, hk: k < 17, hb: 4 + P < Bd(d)
# (reads stay in the array), hE: 4 + P <= E (reads stay in the view).

def rb.pos(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +pos: U32, +buf: U32, +cnt: U32, +k: Nat, +P: Nat, +C: Nat, +hP: {U32.to_nat(pos) == P : Nat}, +hC: {U32.to_nat(cnt) == C : Nat}, +hC33: {Nat.is_lt(C, 33n) == True{} : Bool}, +hk: {Nat.is_lt(k, 17n) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(4n, P), Lk.Bd(d)) == True{} : Bool}) -> {U32.to_nat(mpos(mloop(4n, rs, k, pos, buf, cnt, P, C))) == mP(mloop(4n, rs, k, pos, buf, cnt, P, C)) : Nat}:
  fd1(mloop(4n, rs, k, pos, buf, cnt, P, C), mfd(4n, d, h2, rs, k, Arr.BP.lt.trans(k, 17n, 26n, hk, {==}), pos, buf, cnt, P, C, hP, hC, hC33, hb, Nat.is_lt(C, k), {==}))

# Exported: the state after br_bits(k) (see bits.ok for the equation)
# ---------------------------------------------------------------------
# Hypotheses throughout: hP: to_nat(pos) == P, hC: to_nat(cnt) == C,
# hz: buf >> C == 0, hC33: C < 33, hk: k < 17, hb: 4 + P < Bd(d)
# (reads stay in the array), hE: 4 + P <= E (reads stay in the view).

def rbx.pos(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +pos: U32, +buf: U32, +cnt: U32, +k: Nat, +P: Nat, +C: Nat, +hP: {U32.to_nat(pos) == P : Nat}, +hC: {U32.to_nat(cnt) == C : Nat}, +hC33: {Nat.is_lt(C, 33n) == True{} : Bool}, +hk: {Nat.is_lt(k, 17n) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(4n, P), Lk.Bd(d)) == True{} : Bool}) -> {U32.to_nat(mpos(mlx(4n, rs, k, pos, buf, cnt, P, C))) == mP(mlx(4n, rs, k, pos, buf, cnt, P, C)) : Nat}:
  fd1(mlx(4n, rs, k, pos, buf, cnt, P, C), mfdx(4n, d, h2, rs, k, Arr.BP.lt.trans(k, 17n, 26n, hk, {==}), pos, buf, cnt, P, C, hP, hC, hC33, hb, Nat.is_lt(C, k), {==}))

def rb.cnt(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +pos: U32, +buf: U32, +cnt: U32, +k: Nat, +P: Nat, +C: Nat, +hP: {U32.to_nat(pos) == P : Nat}, +hC: {U32.to_nat(cnt) == C : Nat}, +hC33: {Nat.is_lt(C, 33n) == True{} : Bool}, +hk: {Nat.is_lt(k, 17n) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(4n, P), Lk.Bd(d)) == True{} : Bool}) -> {U32.to_nat((mcnt(mloop(4n, rs, k, pos, buf, cnt, P, C)) - U32.from_nat(k) : U32)) == Nat.sub(mC(mloop(4n, rs, k, pos, buf, cnt, P, C)), k) : Nat}:
  +o = mloop(4n, rs, k, pos, buf, cnt, P, C)
  tk.cnt(mcnt(o), U32.from_nat(k), mC(o), k, fd2(o, mfd(4n, d, h2, rs, k, Arr.BP.lt.trans(k, 17n, 26n, hk, {==}), pos, buf, cnt, P, C, hP, hC, hC33, hb, Nat.is_lt(C, k), {==})), fn.ok(k, hk), ready.ge(rs, pos, buf, cnt, k, P, C, hk))

def rbx.cnt(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +pos: U32, +buf: U32, +cnt: U32, +k: Nat, +P: Nat, +C: Nat, +hP: {U32.to_nat(pos) == P : Nat}, +hC: {U32.to_nat(cnt) == C : Nat}, +hC33: {Nat.is_lt(C, 33n) == True{} : Bool}, +hk: {Nat.is_lt(k, 17n) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(4n, P), Lk.Bd(d)) == True{} : Bool}) -> {U32.to_nat((mcnt(mlx(4n, rs, k, pos, buf, cnt, P, C)) - U32.from_nat(k) : U32)) == Nat.sub(mC(mlx(4n, rs, k, pos, buf, cnt, P, C)), k) : Nat}:
  +o = mlx(4n, rs, k, pos, buf, cnt, P, C)
  tk.cnt(mcnt(o), U32.from_nat(k), mC(o), k, fd2(o, mfdx(4n, d, h2, rs, k, Arr.BP.lt.trans(k, 17n, 26n, hk, {==}), pos, buf, cnt, P, C, hP, hC, hC33, hb, Nat.is_lt(C, k), {==})), fn.ok(k, hk), readyx.ge(rs, pos, buf, cnt, k, P, C, hk))

def rb.hz(+rs: List<&2, U32>, +E: Nat, +pos: U32, +buf: U32, +cnt: U32, +k: Nat, +P: Nat, +C: Nat, +hz: {U32.shrn(buf, C) == 0 : U32}, +hk: {Nat.is_lt(k, 17n) == True{} : Bool}, +hE: {Nat.is_lt(Nat.add(4n, P), 1n+E) == True{} : Bool}) -> {U32.shrn(U32.shrn(mbuf(mloop(4n, rs, k, pos, buf, cnt, P, C)), k), Nat.sub(mC(mloop(4n, rs, k, pos, buf, cnt, P, C)), k)) == 0 : U32}:
  +o = mloop(4n, rs, k, pos, buf, cnt, P, C)
  +z = Equal.trans(U32, U32.shrn(mbuf(o), mC(o)), HZs(o), 0, Equal.sym(U32, HZs(o), U32.shrn(mbuf(o), mC(o)), HZs.flat(o)), pv2(rs, E, o, VW(rs, E, P, C, buf), mview(4n, rs, E, k, Arr.BP.lt.trans(k, 17n, 26n, hk, {==}), pos, buf, cnt, P, C, hz, hE, Nat.is_lt(C, k), {==})))
  tk.hz(mC(o), k, mbuf(o), ready.hk(rs, pos, buf, cnt, k, P, C, hk), z)

def rbx.hz(+rs: List<&2, U32>, +E: Nat, +pos: U32, +buf: U32, +cnt: U32, +k: Nat, +P: Nat, +C: Nat, +hz: {U32.shrn(buf, C) == 0 : U32}, +hk: {Nat.is_lt(k, 17n) == True{} : Bool}, +hE: {Nat.is_lt(Nat.add(4n, P), 1n+E) == True{} : Bool}) -> {U32.shrn(U32.shrn(mbuf(mlx(4n, rs, k, pos, buf, cnt, P, C)), k), Nat.sub(mC(mlx(4n, rs, k, pos, buf, cnt, P, C)), k)) == 0 : U32}:
  +o = mlx(4n, rs, k, pos, buf, cnt, P, C)
  +z = Equal.trans(U32, U32.shrn(mbuf(o), mC(o)), HZs(o), 0, Equal.sym(U32, HZs(o), U32.shrn(mbuf(o), mC(o)), HZs.flat(o)), pv2(rs, E, o, VW(rs, E, P, C, buf), mviewx(4n, rs, E, k, Arr.BP.lt.trans(k, 17n, 26n, hk, {==}), pos, buf, cnt, P, C, hz, hE, Nat.is_lt(C, k), {==})))
  tk.hz(mC(o), k, mbuf(o), readyx.hk(rs, pos, buf, cnt, k, P, C, hk), z)

def rb.c33(+rs: List<&2, U32>, +pos: U32, +buf: U32, +cnt: U32, +k: Nat, +P: Nat, +C: Nat, +hC33: {Nat.is_lt(C, 33n) == True{} : Bool}, +hk: {Nat.is_lt(k, 17n) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(mC(mloop(4n, rs, k, pos, buf, cnt, P, C)), k), 33n) == True{} : Bool}:
  sub.lt(mC(mloop(4n, rs, k, pos, buf, cnt, P, C)), k, 33n, ready.lt(rs, pos, buf, cnt, k, P, C, hk, hC33))

def rbx.c33(+rs: List<&2, U32>, +pos: U32, +buf: U32, +cnt: U32, +k: Nat, +P: Nat, +C: Nat, +hC33: {Nat.is_lt(C, 33n) == True{} : Bool}, +hk: {Nat.is_lt(k, 17n) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(mC(mlx(4n, rs, k, pos, buf, cnt, P, C)), k), 33n) == True{} : Bool}:
  sub.lt(mC(mlx(4n, rs, k, pos, buf, cnt, P, C)), k, 33n, readyx.lt(rs, pos, buf, cnt, k, P, C, hk, hC33))

# the view: the k bits read, then the view left
def rb.view(+rs: List<&2, U32>, +E: Nat, +pos: U32, +buf: U32, +cnt: U32, +k: Nat, +P: Nat, +C: Nat, +hz: {U32.shrn(buf, C) == 0 : U32}, +hk: {Nat.is_lt(k, 17n) == True{} : Bool}, +hE: {Nat.is_lt(Nat.add(4n, P), 1n+E) == True{} : Bool}) -> {VW(rs, E, P, C, buf) == S.app(S.bitsn(k, mbuf(mloop(4n, rs, k, pos, buf, cnt, P, C))), VW(rs, E, mP(mloop(4n, rs, k, pos, buf, cnt, P, C)), Nat.sub(mC(mloop(4n, rs, k, pos, buf, cnt, P, C)), k), U32.shrn(mbuf(mloop(4n, rs, k, pos, buf, cnt, P, C)), k))) : List<&2, Bool>}:
  +o = mloop(4n, rs, k, pos, buf, cnt, P, C)
  +v = pv1(rs, E, o, VW(rs, E, P, C, buf), mview(4n, rs, E, k, Arr.BP.lt.trans(k, 17n, 26n, hk, {==}), pos, buf, cnt, P, C, hz, hE, Nat.is_lt(C, k), {==}))
  Equal.trans(List<&2, Bool>, VW(rs, E, P, C, buf), VW(rs, E, mP(o), mC(o), mbuf(o)), S.app(S.bitsn(k, mbuf(o)), VW(rs, E, mP(o), Nat.sub(mC(o), k), U32.shrn(mbuf(o), k))),
    Equal.sym(List<&2, Bool>, VW(rs, E, mP(o), mC(o), mbuf(o)), VW(rs, E, P, C, buf), Equal.trans(List<&2, Bool>, VW(rs, E, mP(o), mC(o), mbuf(o)), VWs(rs, E, o), VW(rs, E, P, C, buf), Equal.sym(List<&2, Bool>, VWs(rs, E, o), VW(rs, E, mP(o), mC(o), mbuf(o)), VWs.flat(rs, E, o)), v)),
    tk.view(rs, E, mP(o), mC(o), k, mbuf(o), ready.hk(rs, pos, buf, cnt, k, P, C, hk)))

# the view: the k bits read, then the view left
def rbx.view(+rs: List<&2, U32>, +E: Nat, +pos: U32, +buf: U32, +cnt: U32, +k: Nat, +P: Nat, +C: Nat, +hz: {U32.shrn(buf, C) == 0 : U32}, +hk: {Nat.is_lt(k, 17n) == True{} : Bool}, +hE: {Nat.is_lt(Nat.add(4n, P), 1n+E) == True{} : Bool}) -> {VW(rs, E, P, C, buf) == S.app(S.bitsn(k, mbuf(mlx(4n, rs, k, pos, buf, cnt, P, C))), VW(rs, E, mP(mlx(4n, rs, k, pos, buf, cnt, P, C)), Nat.sub(mC(mlx(4n, rs, k, pos, buf, cnt, P, C)), k), U32.shrn(mbuf(mlx(4n, rs, k, pos, buf, cnt, P, C)), k))) : List<&2, Bool>}:
  +o = mlx(4n, rs, k, pos, buf, cnt, P, C)
  +v = pv1(rs, E, o, VW(rs, E, P, C, buf), mviewx(4n, rs, E, k, Arr.BP.lt.trans(k, 17n, 26n, hk, {==}), pos, buf, cnt, P, C, hz, hE, Nat.is_lt(C, k), {==}))
  Equal.trans(List<&2, Bool>, VW(rs, E, P, C, buf), VW(rs, E, mP(o), mC(o), mbuf(o)), S.app(S.bitsn(k, mbuf(o)), VW(rs, E, mP(o), Nat.sub(mC(o), k), U32.shrn(mbuf(o), k))),
    Equal.sym(List<&2, Bool>, VW(rs, E, mP(o), mC(o), mbuf(o)), VW(rs, E, P, C, buf), Equal.trans(List<&2, Bool>, VW(rs, E, mP(o), mC(o), mbuf(o)), VWs(rs, E, o), VW(rs, E, P, C, buf), Equal.sym(List<&2, Bool>, VWs(rs, E, o), VW(rs, E, mP(o), mC(o), mbuf(o)), VWs.flat(rs, E, o)), v)),
    tk.view(rs, E, mP(o), mC(o), k, mbuf(o), readyx.hk(rs, pos, buf, cnt, k, P, C, hk)))

# the value read is the value of those k bits
def rb.val(+rs: List<&2, U32>, +pos: U32, +buf: U32, +cnt: U32, +k: Nat, +P: Nat, +C: Nat, +hk: {Nat.is_lt(k, 17n) == True{} : Bool}) -> {U32.to_nat(U32.and(mbuf(mloop(4n, rs, k, pos, buf, cnt, P, C)), mask(k))) == S.val(S.bitsn(k, mbuf(mloop(4n, rs, k, pos, buf, cnt, P, C)))) : Nat}:
  tk.val(k, mbuf(mloop(4n, rs, k, pos, buf, cnt, P, C)), hk)

# the value read is the value of those k bits
def rbx.val(+rs: List<&2, U32>, +pos: U32, +buf: U32, +cnt: U32, +k: Nat, +P: Nat, +C: Nat, +hk: {Nat.is_lt(k, 17n) == True{} : Bool}) -> {U32.to_nat(U32.and(mbuf(mlx(4n, rs, k, pos, buf, cnt, P, C)), mask(k))) == S.val(S.bitsn(k, mbuf(mlx(4n, rs, k, pos, buf, cnt, P, C)))) : Nat}:
  tk.val(k, mbuf(mlx(4n, rs, k, pos, buf, cnt, P, C)), hk)

# the byte position moves at most four
def rb.adv(+rs: List<&2, U32>, +pos: U32, +buf: U32, +cnt: U32, +k: Nat, +P: Nat, +C: Nat) -> {Nat.is_lt(mP(mloop(4n, rs, k, pos, buf, cnt, P, C)), 1n+Nat.add(4n, P)) == True{} : Bool}:
  mP.le(4n, rs, k, pos, buf, cnt, P, C, Nat.is_lt(C, k), {==})

# the byte position moves at most four
def rbx.adv(+rs: List<&2, U32>, +pos: U32, +buf: U32, +cnt: U32, +k: Nat, +P: Nat, +C: Nat) -> {Nat.is_lt(mP(mlx(4n, rs, k, pos, buf, cnt, P, C)), 1n+Nat.add(4n, P)) == True{} : Bool}:
  mP.lex(4n, rs, k, pos, buf, cnt, P, C, Nat.is_lt(C, k), {==})

# br_align
# --------
# br_align(Br{a, pos, n, buf, cnt}) is Br{a, pos, n, buf >> r, cnt - cnt % 8}
# by definition, r = to_nat(cnt % 8): it drops the r bits of a partial byte,
# leaving C - r = 8 q bits, q = to_nat(cnt / 8).

def b8.lt(+b: U32, +hb: {U32.to_nat(b) == 8n : Nat}, +k: Nat, +hk: {Nat.is_lt(6n, k) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(b), 1n+Arr.C4.Nat.up(k, 1n)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(b), 1n+Arr.C4.Nat.up(k, 1n)), Nat.is_lt(8n, 1n+Arr.C4.Nat.up(k, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Arr.C4.Nat.up(k, 1n)), U32.to_nat(b), 8n, hb),
    Arr.V.Lt.succ(8n, Arr.C4.Nat.up(k, 1n), lt.k(k, 8n, {==}, hk)))

def al.ud(+cnt: U32) -> Dv.UD(cnt, 8):
  Dv.div.ok(cnt, 8, {==}, b8.lt(8, eight(), 31n, {==}))

def ud1(+a: U32, +b: U32, u: Dv.UD(a, b)) -> {Nat.add(Nat.mul(U32.to_nat(U32.div(a, b)), U32.to_nat(b)), U32.to_nat(U32.mod(a, b))) == U32.to_nat(a) : Nat}:
  (e, l) = u
  e

def ud2(+a: U32, +b: U32, u: Dv.UD(a, b)) -> {Nat.is_lt(U32.to_nat(U32.mod(a, b)), U32.to_nat(b)) == True{} : Bool}:
  (e, l) = u
  l

# C = 8 q + r
def al.eq(+cnt: U32, +C: Nat, +hC: {U32.to_nat(cnt) == C : Nat}) -> {Nat.add(Nat.mul(U32.to_nat(U32.div(cnt, 8)), 8n), U32.to_nat(U32.mod(cnt, 8))) == C : Nat}:
  Equal.trans(Nat, Nat.add(Nat.mul(U32.to_nat(U32.div(cnt, 8)), 8n), U32.to_nat(U32.mod(cnt, 8))), U32.to_nat(cnt), C,
    Equal.trans(Nat, Nat.add(Nat.mul(U32.to_nat(U32.div(cnt, 8)), 8n), U32.to_nat(U32.mod(cnt, 8))), Nat.add(Nat.mul(U32.to_nat(U32.div(cnt, 8)), U32.to_nat(8)), U32.to_nat(U32.mod(cnt, 8))), U32.to_nat(cnt),
      Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(U32.to_nat(U32.div(cnt, 8)), z), U32.to_nat(U32.mod(cnt, 8))), 8n, U32.to_nat(8), Equal.sym(Nat, U32.to_nat(8), 8n, eight())),
      ud1(cnt, 8, al.ud(cnt))),
    hC)

# r <= C
def al.le(+cnt: U32, +C: Nat, +hC: {U32.to_nat(cnt) == C : Nat}) -> {Nat.is_lt(U32.to_nat(U32.mod(cnt, 8)), 1n+C) == True{} : Bool}:
  +m = Nat.mul(U32.to_nat(U32.div(cnt, 8)), 8n)
  +r = U32.to_nat(U32.mod(cnt, 8))
  Equal.trans(Bool, Nat.is_lt(r, 1n+C), Nat.is_lt(r, 1n+Nat.add(m, r)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(r, 1n+z), C, Nat.add(m, r), Equal.sym(Nat, Nat.add(m, r), C, al.eq(cnt, C, hC))), le.add(m, r))

# what is left is whole bytes: C - r = 8 q
def al.bytes(+cnt: U32, +C: Nat, +hC: {U32.to_nat(cnt) == C : Nat}) -> {Nat.sub(C, U32.to_nat(U32.mod(cnt, 8))) == Nat.mul(U32.to_nat(U32.div(cnt, 8)), 8n) : Nat}:
  +m = Nat.mul(U32.to_nat(U32.div(cnt, 8)), 8n)
  +r = U32.to_nat(U32.mod(cnt, 8))
  Equal.trans(Nat, Nat.sub(C, r), Nat.sub(Nat.add(r, m), r), m,
    Equal.cong(Nat, Nat, z => Nat.sub(z, r), C, Nat.add(r, m), Equal.trans(Nat, C, Nat.add(m, r), Nat.add(r, m), Equal.sym(Nat, Nat.add(m, r), C, al.eq(cnt, C, hC)), Arr.C4.Nat.add_comm(m, r))),
    Arr.V.Sub.add(r, m))

def al.cnt(+cnt: U32, +C: Nat, +hC: {U32.to_nat(cnt) == C : Nat}) -> {U32.to_nat((cnt - U32.mod(cnt, 8) : U32)) == Nat.sub(C, U32.to_nat(U32.mod(cnt, 8))) : Nat}:
  tk.cnt(cnt, U32.mod(cnt, 8), C, U32.to_nat(U32.mod(cnt, 8)), hC, {==}, nlt(C, U32.to_nat(U32.mod(cnt, 8)), al.le(cnt, C, hC)))

def al.hz(+cnt: U32, +buf: U32, +C: Nat, +hC: {U32.to_nat(cnt) == C : Nat}, +hz: {U32.shrn(buf, C) == 0 : U32}) -> {U32.shrn(U32.shrn(buf, U32.to_nat(U32.mod(cnt, 8))), Nat.sub(C, U32.to_nat(U32.mod(cnt, 8)))) == 0 : U32}:
  tk.hz(C, U32.to_nat(U32.mod(cnt, 8)), buf, al.le(cnt, C, hC), hz)

# the view: the r dropped bits, then the aligned view
def al.view(+rs: List<&2, U32>, +E: Nat, +P: Nat, +cnt: U32, +buf: U32, +C: Nat, +hC: {U32.to_nat(cnt) == C : Nat}) -> {VW(rs, E, P, C, buf) == S.app(S.bitsn(U32.to_nat(U32.mod(cnt, 8)), buf), VW(rs, E, P, Nat.sub(C, U32.to_nat(U32.mod(cnt, 8))), U32.shrn(buf, U32.to_nat(U32.mod(cnt, 8))))) : List<&2, Bool>}:
  tk.view(rs, E, P, C, U32.to_nat(U32.mod(cnt, 8)), buf, al.le(cnt, C, hC))

# Exported: the state after br_ready(kk) with to_nat(kk) == K < 26
# ----------------------------------------------------------------
# br_ready(Br{a, pos, n, buf, cnt}, kk) == MBr(d, rs, n, o) (ready.ok) with
# o = mloop(4n, rs, K, pos, buf, cnt, P, C); MBr.flat spells out its fields.

def rr.ge(+rs: List<&2, U32>, +pos: U32, +buf: U32, +cnt: U32, +K: Nat, +P: Nat, +C: Nat, +hK: {Nat.is_lt(K, 26n) == True{} : Bool}) -> {Nat.is_lt(mC(mloop(4n, rs, K, pos, buf, cnt, P, C)), K) == False{} : Bool}:
  +e25 = Equal.trans(Bool, Nat.is_lt(Nat.add(C, 32n), 25n), Nat.is_lt(Nat.add(32n, C), 25n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 25n), Nat.add(C, 32n), Nat.add(32n, C), Arr.C4.Nat.add_comm(C, 32n)), nlt(Nat.add(32n, C), 25n, {==}))
  Equal.trans(Bool, Nat.is_lt(mC(mloop(4n, rs, K, pos, buf, cnt, P, C)), K), Nat.is_lt(cl(4n, K, C), K), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, K), mC(mloop(4n, rs, K, pos, buf, cnt, P, C)), cl(4n, K, C), mC.cl(4n, rs, K, pos, buf, cnt, P, C, Nat.is_lt(C, K), {==})),
    cl.ge(4n, K, C, hK, e25, Nat.is_lt(C, K), {==}))

def rr.c33(+rs: List<&2, U32>, +pos: U32, +buf: U32, +cnt: U32, +K: Nat, +P: Nat, +C: Nat, +hK: {Nat.is_lt(K, 26n) == True{} : Bool}, +hC33: {Nat.is_lt(C, 33n) == True{} : Bool}) -> {Nat.is_lt(mC(mloop(4n, rs, K, pos, buf, cnt, P, C)), 33n) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(mC(mloop(4n, rs, K, pos, buf, cnt, P, C)), 33n), Nat.is_lt(cl(4n, K, C), 33n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 33n), mC(mloop(4n, rs, K, pos, buf, cnt, P, C)), cl(4n, K, C), mC.cl(4n, rs, K, pos, buf, cnt, P, C, Nat.is_lt(C, K), {==})),
    cl.lt(4n, K, C, hK, hC33, Nat.is_lt(C, K), {==}))

# the view is unchanged
def rr.view(+rs: List<&2, U32>, +E: Nat, +pos: U32, +buf: U32, +cnt: U32, +K: Nat, +P: Nat, +C: Nat, +hz: {U32.shrn(buf, C) == 0 : U32}, +hK: {Nat.is_lt(K, 26n) == True{} : Bool}, +hE: {Nat.is_lt(Nat.add(4n, P), 1n+E) == True{} : Bool}) -> {VW(rs, E, mP(mloop(4n, rs, K, pos, buf, cnt, P, C)), mC(mloop(4n, rs, K, pos, buf, cnt, P, C)), mbuf(mloop(4n, rs, K, pos, buf, cnt, P, C))) == VW(rs, E, P, C, buf) : List<&2, Bool>}:
  +o = mloop(4n, rs, K, pos, buf, cnt, P, C)
  Equal.trans(List<&2, Bool>, VW(rs, E, mP(o), mC(o), mbuf(o)), VWs(rs, E, o), VW(rs, E, P, C, buf), Equal.sym(List<&2, Bool>, VWs(rs, E, o), VW(rs, E, mP(o), mC(o), mbuf(o)), VWs.flat(rs, E, o)),
    pv1(rs, E, o, VW(rs, E, P, C, buf), mview(4n, rs, E, K, hK, pos, buf, cnt, P, C, hz, hE, Nat.is_lt(C, K), {==})))

def rr.hz(+rs: List<&2, U32>, +E: Nat, +pos: U32, +buf: U32, +cnt: U32, +K: Nat, +P: Nat, +C: Nat, +hz: {U32.shrn(buf, C) == 0 : U32}, +hK: {Nat.is_lt(K, 26n) == True{} : Bool}, +hE: {Nat.is_lt(Nat.add(4n, P), 1n+E) == True{} : Bool}) -> {U32.shrn(mbuf(mloop(4n, rs, K, pos, buf, cnt, P, C)), mC(mloop(4n, rs, K, pos, buf, cnt, P, C))) == 0 : U32}:
  +o = mloop(4n, rs, K, pos, buf, cnt, P, C)
  Equal.trans(U32, U32.shrn(mbuf(o), mC(o)), HZs(o), 0, Equal.sym(U32, HZs(o), U32.shrn(mbuf(o), mC(o)), HZs.flat(o)), pv2(rs, E, o, VW(rs, E, P, C, buf), mview(4n, rs, E, K, hK, pos, buf, cnt, P, C, hz, hE, Nat.is_lt(C, K), {==})))

def rr.pos(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +pos: U32, +buf: U32, +cnt: U32, +K: Nat, +P: Nat, +C: Nat, +hP: {U32.to_nat(pos) == P : Nat}, +hC: {U32.to_nat(cnt) == C : Nat}, +hC33: {Nat.is_lt(C, 33n) == True{} : Bool}, +hK: {Nat.is_lt(K, 26n) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(4n, P), Lk.Bd(d)) == True{} : Bool}) -> {U32.to_nat(mpos(mloop(4n, rs, K, pos, buf, cnt, P, C))) == mP(mloop(4n, rs, K, pos, buf, cnt, P, C)) : Nat}:
  fd1(mloop(4n, rs, K, pos, buf, cnt, P, C), mfd(4n, d, h2, rs, K, hK, pos, buf, cnt, P, C, hP, hC, hC33, hb, Nat.is_lt(C, K), {==}))

def rr.cnt(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +pos: U32, +buf: U32, +cnt: U32, +K: Nat, +P: Nat, +C: Nat, +hP: {U32.to_nat(pos) == P : Nat}, +hC: {U32.to_nat(cnt) == C : Nat}, +hC33: {Nat.is_lt(C, 33n) == True{} : Bool}, +hK: {Nat.is_lt(K, 26n) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(4n, P), Lk.Bd(d)) == True{} : Bool}) -> {U32.to_nat(mcnt(mloop(4n, rs, K, pos, buf, cnt, P, C))) == mC(mloop(4n, rs, K, pos, buf, cnt, P, C)) : Nat}:
  fd2(mloop(4n, rs, K, pos, buf, cnt, P, C), mfd(4n, d, h2, rs, K, hK, pos, buf, cnt, P, C, hP, hC, hC33, hb, Nat.is_lt(C, K), {==}))
