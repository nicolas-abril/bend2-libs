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
import ./bits.bend as Bits
import ./array.bend as Arr
import ./packed.bend as Pk
import ./bytes.bend as By
import ./link.bend as Lk
import ../deflate.bend as D
import gralha-byte-words@0.1.0.0/words.bend as Words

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
      Arr.C1.Bool.clash.ft({Nat.sub(0n, P) == 1n+Nat.sub(0n, 1n+P) : Nat}, Equal.trans(Bool, False{}, Nat.is_lt(P, 0n), True{}, Equal.sym(Bool, Nat.is_lt(P, 0n), False{}, RB.lt0(P)), h))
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

def step.go(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +pos: U32, +n: U32, +buf: U32, +cnt: U32, +kk: U32, +P: Nat, +hP: {U32.to_nat(pos) == P : Nat}, +hb: {Nat.is_lt(P, Lk.Bd(d)) == True{} : Bool}, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +live: Bool, +hlv: {U32.is_lt(pos, n) == live : Bool}) -> {D.bf_step(Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt, kk, live) == D.Bf{Arr.AR.toArr(Pk.packr(d, rs)), (pos + 1 : U32), n, U32.or(buf, U32.shln(Pk.Sp(rs, P), U32.to_nat(cnt))), (cnt + 8 : U32), U32.is_lt((cnt + 8 : U32), kk)} : D.Bf}:
  match live:
    case True{}:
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

def step.ok(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +pos: U32, +n: U32, +buf: U32, +cnt: U32, +kk: U32, +P: Nat, +hP: {U32.to_nat(pos) == P : Nat}, +hb: {Nat.is_lt(P, Lk.Bd(d)) == True{} : Bool}, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}) -> {D.bf_step(Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt, kk, U32.is_lt(pos, n)) == D.Bf{Arr.AR.toArr(Pk.packr(d, rs)), (pos + 1 : U32), n, U32.or(buf, U32.shln(Pk.Sp(rs, P), U32.to_nat(cnt))), (cnt + 8 : U32), U32.is_lt((cnt + 8 : U32), kk)} : D.Bf}:
  step.go(d, hd, rs, hl, pos, n, buf, cnt, kk, P, hP, hb, hn, U32.is_lt(pos, n), {==})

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
