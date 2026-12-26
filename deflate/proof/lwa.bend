# Liveness (S6, source_ends; xgs 23): the numbers W.run's walk with
# progress (lwr.bend) takes. A reader at byte P (bit count C) of an input
# window of N bytes, the view zero padded to E bytes: its view is C + 8 (E -
# P) bits (fwalk's VLR), and the bits a slice takes are the view's drop.
# The reader stays at most G past N (G = 1024 at the input's end, 0 before
# it: GV), so its view keeps the 8 (E - (N + G)) bits past N + G.
# - SUB0, SUBP, SUBR, MCL, KC: Nat facts (a k-symbol slice has k < 4065);
# - W7G, W7M, N48E, K48: 766 bytes a bit; 48 k + 128 <= 8 b for 6 k + 16 <= b;
# - VSH: the view at E is the view at E' and 8 (E - E') more (P <= E' <= E);
# - budgets (avail): BF1 the budget and P stay within N + G, BF2 before the
#   input's end the budget is N - P, BF3 a header runs only 1016 bytes
#   before N + G, BF4 a stored block's bytes are at most N - P; KI0 / MN0:
#   a slice short of input had a budget below 1024 (before the input's end).
import Base
import ./spec.bend as S
import ./hblock.bend as Hb
import ./hb1.bend as Hb1
import ./fwalk.bend as Fwk
import ./ffm.bend as Fm
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/divmod.bend as DM
import ../../proof-kit/bytes.bend as By
import ./outbuf.bend as Ob
import ./outword.bend as Ow
import ./outcopy.bend as Oc
import ./stored.bend as So
import ../../byte-words/words.bend as Words
import ../deflate.bend as D
import ../window.bend as W

# Nat facts
# ---------

# how far past the input window's end the reader may get: 1024 bytes at
# the input's end, none before it
def GV(+eof: Bool) -> Nat:
  match eof:
    case True{}:
      1024n
    case False{}:
      0n

# a <= b: a - b = 0
def SUB0(a: Nat, b: Nat, +h: {Nat.is_lt(b, a) == False{} : Bool}) -> {Nat.sub(a, b) == 0n : Nat}:
  match a b:
    case 0n b:
      {==}
    case 1n+(+x) 0n:
      Arr.C1.Bool.clash.tf({Nat.sub(1n+x, 0n) == 0n : Nat}, h)
    case 1n+(+x) 1n+(+y):
      SUB0(x, y, h)

# P <= N + X: (N - P) + P <= N + X
def SUBP(N: Nat, P: Nat, +X: Nat, +h: {Nat.is_lt(P, 1n+Nat.add(N, X)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.sub(N, P), P), 1n+Nat.add(N, X)) == True{} : Bool}:
  match N P:
    case 0n P:
      h
    case 1n+(+x) 0n:
      Nt.add.le.r(1n+x, 0n, X, {==})
    case 1n+(+x) 1n+(+y):
      Nt.le.rw(Nat.add(Nat.sub(x, y), 1n+y), 1n+Nat.add(Nat.sub(x, y), y), Nat.add(1n+x, X), Arr.C4.Nat.add_succ(Nat.sub(x, y), y), SUBP(x, y, X, h))

# P + a <= B: a <= B - P
def SUBR(P: Nat, B: Nat, +a: Nat, +h: {Nat.is_lt(Nat.add(P, a), 1n+B) == True{} : Bool}) -> {Nat.is_lt(a, 1n+Nat.sub(B, P)) == True{} : Bool}:
  match P B:
    case 0n 0n:
      h
    case 0n 1n+(+b):
      h
    case 1n+(+p) 0n:
      Nt.clash.lt0({Nat.is_lt(a, 1n+Nat.sub(0n, 1n+p)) == True{} : Bool}, Nat.add(p, a), h)
    case 1n+(+p) 1n+(+b):
      SUBR(p, b, a, h)

# a c < b c: a < b
def MCL(a: Nat, b: Nat, +c: Nat, +h: {Nat.is_lt(Nat.mul(a, c), Nat.mul(b, c)) == True{} : Bool}) -> {Nat.is_lt(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      Nt.clash.ft({Nat.is_lt(0n, 0n) == True{} : Bool}, h)
    case 0n 1n+(+q):
      {==}
    case 1n+(+p) 0n:
      Nt.clash.ft({Nat.is_lt(1n+p, 0n) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(Nat.mul(1n+p, c), 0n), True{}, Equal.sym(Bool, Nat.is_lt(Nat.mul(1n+p, c), 0n), False{}, Nt.lt0(Nat.mul(1n+p, c))), h))
    case 1n+(+p) 1n+(+q):
      MCL(p, q, c, Equal.trans(Bool, Nat.is_lt(Nat.mul(p, c), Nat.mul(q, c)), Nat.is_lt(Nat.add(c, Nat.mul(p, c)), Nat.add(c, Nat.mul(q, c))), True{}, Equal.sym(Bool, Nat.is_lt(Nat.add(c, Nat.mul(p, c)), Nat.add(c, Nat.mul(q, c))), Nat.is_lt(Nat.mul(p, c), Nat.mul(q, c)), Arr.V.Lt.sh(c, Nat.mul(p, c), Nat.mul(q, c))), h))

# Exported: k symbols of 258 bytes below lim, lim < 4065 * 258: k < 4065
def KC(+k: Nat, +P: Nat, +L: Nat, +h1: {Nat.is_lt(Nat.add(Nat.mul(k, 258n), P), 1n+L) == True{} : Bool}, +h2: {Nat.is_lt(L, Nat.mul(4065n, 258n)) == True{} : Bool}) -> {Nat.is_lt(k, 4065n) == True{} : Bool}:
  MCL(k, 4065n, 258n, Nt.lelt(Nat.mul(k, 258n), L, Nat.mul(4065n, 258n), Nt.le.trans(Nat.mul(k, 258n), Nat.add(Nat.mul(k, 258n), P), L, Nt.le.addr(Nat.mul(k, 258n), P), h1), h2))

# 766 bytes a bit
# --------------

# x <= 766 x
def W7G(x: Nat) -> {Nat.is_lt(x, 1n+Fm.W7(x)) == True{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+(+j):
      Nt.le.trans(j, Fm.W7(j), Nat.add(765n, Fm.W7(j)), W7G(j), Nt.le.addl(765n, Fm.W7(j)))

def W7M(a: Nat, b: Nat, +h: {Nat.is_lt(a, 1n+b) == True{} : Bool}) -> {Nat.is_lt(Fm.W7(a), 1n+Fm.W7(b)) == True{} : Bool}:
  match a b:
    case 0n b:
      {==}
    case 1n+(+x) 0n:
      Nt.clash.lt0({Nat.is_lt(Fm.W7(1n+x), 1n) == True{} : Bool}, x, h)
    case 1n+(+x) 1n+(+y):
      Nt.add.le.r(766n, Fm.W7(x), Fm.W7(y), W7M(x, y, h))

# 48 bits a symbol: 8 times 6 bytes
def N48E(k: Nat) -> {Fm.N48(k) == Nat.mul(Nat.mul(k, 6n), 8n) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+j):
      Equal.cong(Nat, Nat, z => Nat.add(48n, z), Fm.N48(j), Nat.mul(Nat.mul(j, 6n), 8n), N48E(j))

# Exported: k symbols in a budget b (6 k + 16 <= b) take 48 k + 128 <= 8 b bits
def K48(+k: Nat, +b: Nat, +h: {Nat.is_lt(Nat.add(Nat.mul(k, 6n), 16n), 1n+b) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Fm.N48(k), 128n), 1n+Nat.mul(b, 8n)) == True{} : Bool}:
  +x = Nat.mul(k, 6n)
  +e : {Nat.add(Fm.N48(k), 128n) == Nat.mul(Nat.add(x, 16n), 8n) : Nat} = Equal.trans(Nat, Nat.add(Fm.N48(k), 128n), Nat.add(Nat.mul(x, 8n), 128n), Nat.mul(Nat.add(x, 16n), 8n),
    Equal.cong(Nat, Nat, z => Nat.add(z, 128n), Fm.N48(k), Nat.mul(x, 8n), N48E(k)),
    Equal.sym(Nat, Nat.mul(Nat.add(x, 16n), 8n), Nat.add(Nat.mul(x, 8n), 128n), Fwk.MD8(x, 16n)))
  Nt.le.rw(Nat.add(Fm.N48(k), 128n), Nat.mul(Nat.add(x, 16n), 8n), Nat.mul(b, 8n), e, Fwk.MR8(Nat.add(x, 16n), b, h))

# P + k < N from k < N - P
def ADDR(P: Nat, N: Nat, +k: Nat, +h: {Nat.is_lt(k, Nat.sub(N, P)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(P, k), N) == True{} : Bool}:
  match P N:
    case 0n 0n:
      Nt.clash.lt0({Nat.is_lt(k, 0n) == True{} : Bool}, k, h)
    case 0n 1n+(+x):
      h
    case 1n+(+p) 0n:
      Nt.clash.lt0({Nat.is_lt(Nat.add(1n+p, k), 0n) == True{} : Bool}, k, h)
    case 1n+(+p) 1n+(+x):
      ADDR(p, x, k, h)

# N - P < k: N < P + k
def SUBL(N: Nat, P: Nat, +k: Nat, +h: {Nat.is_lt(Nat.sub(N, P), k) == True{} : Bool}) -> {Nat.is_lt(N, Nat.add(P, k)) == True{} : Bool}:
  match N P:
    case 0n 0n:
      h
    case 0n 1n+(+p):
      {==}
    case 1n+(+x) 0n:
      h
    case 1n+(+x) 1n+(+p):
      SUBL(x, p, k, h)

# (k + s) - k = s
def SUBK(k: Nat, +s: Nat) -> {Nat.sub(Nat.add(k, s), k) == s : Nat}:
  match k:
    case 0n:
      Fwk.S0(s)
    case 1n+(+j):
      SUBK(j, s)

# The view's ends
# ---------------

# Exported: P <= E' <= E: the view at E is the view at E' and 8 (E - E')
def VSH(+rs: List<&2, U32>, +E: Nat, +E1: Nat, +r: Hb.RS, +h1: {Nat.is_lt(Hb.rP(r), 1n+E1) == True{} : Bool}, +h2: {Nat.is_lt(E1, 1n+E) == True{} : Bool}) -> {S.blen(Hb.rview(rs, E, r)) == Nat.add(S.blen(Hb.rview(rs, E1, r)), Nat.mul(Nat.sub(E, E1), 8n)) : Nat}:
  +C = Hb.rC(r)
  +a = Nat.mul(Nat.sub(E, E1), 8n)
  +b = Nat.mul(Nat.sub(E1, Hb.rP(r)), 8n)
  +e1 : {Nat.mul(Nat.sub(E, Hb.rP(r)), 8n) == Nat.add(a, b) : Nat} = Equal.trans(Nat, Nat.mul(Nat.sub(E, Hb.rP(r)), 8n), Nat.mul(Nat.add(Nat.sub(E, E1), Nat.sub(E1, Hb.rP(r))), 8n), Nat.add(a, b),
    Equal.cong(Nat, Nat, t => Nat.mul(t, 8n), Nat.sub(E, Hb.rP(r)), Nat.add(Nat.sub(E, E1), Nat.sub(E1, Hb.rP(r))), Equal.sym(Nat, Nat.add(Nat.sub(E, E1), Nat.sub(E1, Hb.rP(r))), Nat.sub(E, Hb.rP(r)), Fwk.ADDSUB(Hb.rP(r), E1, E, h1, h2))),
    Fwk.MD8(Nat.sub(E, E1), Nat.sub(E1, Hb.rP(r))))
  +e2 : {Nat.add(C, Nat.add(a, b)) == Nat.add(Nat.add(C, b), a) : Nat} = Equal.trans(Nat, Nat.add(C, Nat.add(a, b)), Nat.add(C, Nat.add(b, a)), Nat.add(Nat.add(C, b), a),
    Equal.cong(Nat, Nat, t => Nat.add(C, t), Nat.add(a, b), Nat.add(b, a), Arr.C4.Nat.add_comm(a, b)),
    Equal.sym(Nat, Nat.add(Nat.add(C, b), a), Nat.add(C, Nat.add(b, a)), Arr.C4.Nat.add_assoc(C, b, a)))
  Equal.trans(Nat, S.blen(Hb.rview(rs, E, r)), Nat.add(C, Nat.mul(Nat.sub(E, Hb.rP(r)), 8n)), Nat.add(S.blen(Hb.rview(rs, E1, r)), a), Fwk.VLR(rs, E, r),
    Equal.trans(Nat, Nat.add(C, Nat.mul(Nat.sub(E, Hb.rP(r)), 8n)), Nat.add(C, Nat.add(a, b)), Nat.add(S.blen(Hb.rview(rs, E1, r)), a), Equal.cong(Nat, Nat, t => Nat.add(C, t), Nat.mul(Nat.sub(E, Hb.rP(r)), 8n), Nat.add(a, b), e1),
      Equal.trans(Nat, Nat.add(C, Nat.add(a, b)), Nat.add(Nat.add(C, b), a), Nat.add(S.blen(Hb.rview(rs, E1, r)), a), e2,
        Equal.cong(Nat, Nat, t => Nat.add(t, a), Nat.add(C, b), S.blen(Hb.rview(rs, E1, r)), Equal.sym(Nat, S.blen(Hb.rview(rs, E1, r)), Nat.add(C, b), Fwk.VLR(rs, E1, r))))))

# Exported: P <= X: the view has the 8 (E - X) bits past X
def VX(+rs: List<&2, U32>, +E: Nat, +X: Nat, +r: Hb.RS, +h: {Nat.is_lt(Hb.rP(r), 1n+X) == True{} : Bool}) -> {Nat.is_lt(Nat.mul(Nat.sub(E, X), 8n), 1n+S.blen(Hb.rview(rs, E, r))) == True{} : Bool}:
  Nt.le.trans(Nat.mul(Nat.sub(E, X), 8n), Nat.mul(Nat.sub(E, Hb.rP(r)), 8n), S.blen(Hb.rview(rs, E, r)), Fwk.MR8(Nat.sub(E, X), Nat.sub(E, Hb.rP(r)), Fwk.SBM(E, Hb.rP(r), X, h)), Fwk.V8(rs, E, r))

# The budget (avail)
# ------------------

def AV(+p: U32, +n: U32) -> U32:
  D.pick(U32.is_lt(p, n), (n - p : U32), 0)

def AVb(+eof: Bool, +p: U32, +n: U32) -> U32:
  D.pick(eof, D.pick(U32.is_lt((n + 8 : U32), p), 0, (AV(p, n) + 64 : U32)), AV(p, n))

# avail on a plain reader
def AVQ(+d: Nat, +rs: List<&2, U32>, +n: U32, +r: Hb.RS, +eof: Bool) -> {W.avail(Hb.BR(d, rs, n, r), eof) == (Hb.BR(d, rs, n, r), AVb(eof, Hb.rpos(r), n)) : D.Br & U32}:
  {==}

def AVV.go(c: Bool, +p: U32, +n: U32, +e: {U32.is_lt(p, n) == c : Bool}) -> {U32.to_nat(D.pick(c, (n - p : U32), 0)) == Nat.sub(U32.to_nat(n), U32.to_nat(p)) : Nat}:
  match c:
    case True{}:
      Arr.BP.U.sub(n, p, Arr.V.Lt.asym(U32.to_nat(p), U32.to_nat(n), Nt.u.lt(p, n, e)))
    case False{}:
      Equal.sym(Nat, Nat.sub(U32.to_nat(n), U32.to_nat(p)), 0n, SUB0(U32.to_nat(n), U32.to_nat(p), Nt.u.nlt(p, n, e)))

# Exported: the bytes past the reader: N - P
def AVV(+p: U32, +n: U32) -> {U32.to_nat(AV(p, n)) == Nat.sub(U32.to_nat(n), U32.to_nat(p)) : Nat}:
  AVV.go(U32.is_lt(p, n), p, n, {==})

# n + 8 and AV + 64 do not wrap
def N8(+n: U32, +hN: {Nat.is_lt(Nat.add(U32.to_nat(n), 1088n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {U32.to_nat((n + 8 : U32)) == Nat.add(U32.to_nat(n), 8n) : Nat}:
  Arr.BP.U.add(n, 8, Nt.lt.sub(Nat.add(U32.to_nat(n), U32.to_nat(8)), Nat.add(U32.to_nat(n), 8n), Arr.C4.Nat.up(32n, 1n), {==}, Nt.lelt(Nat.add(U32.to_nat(n), 8n), Nat.add(U32.to_nat(n), 1088n), Arr.C4.Nat.up(32n, 1n), Nt.add.le.r(U32.to_nat(n), 8n, 1088n, {==}), hN)))

def A64(+p: U32, +n: U32, +hN: {Nat.is_lt(Nat.add(U32.to_nat(n), 1088n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {U32.to_nat((AV(p, n) + 64 : U32)) == Nat.add(Nat.sub(U32.to_nat(n), U32.to_nat(p)), 64n) : Nat}:
  +s = Nat.sub(U32.to_nat(n), U32.to_nat(p))
  +ea = Equal.cong(Nat, Nat, t => Nat.add(t, 64n), U32.to_nat(AV(p, n)), s, AVV(p, n))
  +hb = Nt.lelt(Nat.add(s, 64n), Nat.add(U32.to_nat(n), 1088n), Arr.C4.Nat.up(32n, 1n), Nt.add.le(s, 64n, U32.to_nat(n), 1088n, Hb1.sub.le(U32.to_nat(n), U32.to_nat(p)), {==}), hN)
  Equal.trans(Nat, U32.to_nat((AV(p, n) + 64 : U32)), Nat.add(U32.to_nat(AV(p, n)), 64n), Nat.add(s, 64n),
    Arr.BP.U.add(AV(p, n), 64, Nt.lt.sub(Nat.add(U32.to_nat(AV(p, n)), U32.to_nat(64)), Nat.add(s, 64n), Arr.C4.Nat.up(32n, 1n), ea, hb)), ea)

# not n + 8 < p: P <= N + 8
def P8E(+p: U32, +n: U32, +hN: {Nat.is_lt(Nat.add(U32.to_nat(n), 1088n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +e: {U32.is_lt((n + 8 : U32), p) == False{} : Bool}) -> {Nat.is_lt(U32.to_nat(p), 1n+Nat.add(U32.to_nat(n), 8n)) == True{} : Bool}:
  +f = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(n), 8n), U32.to_nat(p)), Nat.is_lt(U32.to_nat((n + 8 : U32)), U32.to_nat(p)), False{},
    Equal.cong(Nat, Bool, t => Nat.is_lt(t, U32.to_nat(p)), Nat.add(U32.to_nat(n), 8n), U32.to_nat((n + 8 : U32)), Equal.sym(Nat, U32.to_nat((n + 8 : U32)), Nat.add(U32.to_nat(n), 8n), N8(n, hN))),
    Nt.u.nlt((n + 8 : U32), p, e))
  Nt.nlt.le(U32.to_nat(p), Nat.add(U32.to_nat(n), 8n), f)

# (s + 64) + P <= N + 1024 for s + P <= N + 8
def S64(+s: Nat, +P: Nat, +N: Nat, +h: {Nat.is_lt(Nat.add(s, P), 1n+Nat.add(N, 8n)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.add(s, 64n), P), 1n+Nat.add(N, 1024n)) == True{} : Bool}:
  +e1 : {Nat.add(Nat.add(s, 64n), P) == Nat.add(Nat.add(s, P), 64n) : Nat} = Equal.trans(Nat, Nat.add(Nat.add(s, 64n), P), Nat.add(s, Nat.add(64n, P)), Nat.add(Nat.add(s, P), 64n), Arr.C4.Nat.add_assoc(s, 64n, P),
    Equal.trans(Nat, Nat.add(s, Nat.add(64n, P)), Nat.add(s, Nat.add(P, 64n)), Nat.add(Nat.add(s, P), 64n), Equal.cong(Nat, Nat, t => Nat.add(s, t), Nat.add(64n, P), Nat.add(P, 64n), Arr.C4.Nat.add_comm(64n, P)),
      Equal.sym(Nat, Nat.add(Nat.add(s, P), 64n), Nat.add(s, Nat.add(P, 64n)), Arr.C4.Nat.add_assoc(s, P, 64n))))
  +h2 = Nt.add.le.l(Nat.add(s, P), Nat.add(N, 8n), 64n, h)
  +e2 : {Nat.add(Nat.add(N, 8n), 64n) == Nat.add(N, 72n) : Nat} = Arr.C4.Nat.add_assoc(N, 8n, 64n)
  Nt.le.rw(Nat.add(Nat.add(s, 64n), P), Nat.add(Nat.add(s, P), 64n), Nat.add(N, 1024n), e1,
    Nt.le.trans(Nat.add(Nat.add(s, P), 64n), Nat.add(Nat.add(N, 8n), 64n), Nat.add(N, 1024n), h2,
      Nt.le.trans(Nat.add(Nat.add(N, 8n), 64n), Nat.add(N, 72n), Nat.add(N, 1024n), Nt.le.rw(Nat.add(Nat.add(N, 8n), 64n), Nat.add(N, 72n), Nat.add(N, 72n), e2, Nt.le.refl(Nat.add(N, 72n))), Nt.add.le.r(N, 72n, 1024n, {==}))))

def BF1E.go(c: Bool, +p: U32, +n: U32, +hN: {Nat.is_lt(Nat.add(U32.to_nat(n), 1088n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +e: {U32.is_lt((n + 8 : U32), p) == c : Bool}, +hP: {Nat.is_lt(U32.to_nat(p), 1n+Nat.add(U32.to_nat(n), 1024n)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(U32.to_nat(D.pick(c, 0, (AV(p, n) + 64 : U32))), U32.to_nat(p)), 1n+Nat.add(U32.to_nat(n), 1024n)) == True{} : Bool}:
  match c:
    case True{}:
      hP
    case False{}:
      +N = U32.to_nat(n)
      +P = U32.to_nat(p)
      +s = Nat.sub(N, P)
      Nt.le.rw(Nat.add(U32.to_nat((AV(p, n) + 64 : U32)), P), Nat.add(Nat.add(s, 64n), P), Nat.add(N, 1024n), Equal.cong(Nat, Nat, t => Nat.add(t, P), U32.to_nat((AV(p, n) + 64 : U32)), Nat.add(s, 64n), A64(p, n, hN)),
        S64(s, P, N, SUBP(N, P, 8n, P8E(p, n, hN, e))))

# Exported: the budget and the reader stay within N + G
def BF1(eof: Bool, +p: U32, +n: U32, +hN: {Nat.is_lt(Nat.add(U32.to_nat(n), 1088n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +hP: {Nat.is_lt(U32.to_nat(p), 1n+Nat.add(U32.to_nat(n), GV(eof))) == True{} : Bool}) -> {Nat.is_lt(Nat.add(U32.to_nat(AVb(eof, p, n)), U32.to_nat(p)), 1n+Nat.add(U32.to_nat(n), GV(eof))) == True{} : Bool}:
  match eof:
    case True{}:
      BF1E.go(U32.is_lt((n + 8 : U32), p), p, n, hN, {==}, hP)
    case False{}:
      Nt.le.rw(Nat.add(U32.to_nat(AV(p, n)), U32.to_nat(p)), Nat.add(Nat.sub(U32.to_nat(n), U32.to_nat(p)), U32.to_nat(p)), Nat.add(U32.to_nat(n), 0n), Equal.cong(Nat, Nat, t => Nat.add(t, U32.to_nat(p)), U32.to_nat(AV(p, n)), Nat.sub(U32.to_nat(n), U32.to_nat(p)), AVV(p, n)),
        SUBP(U32.to_nat(n), U32.to_nat(p), 0n, hP))

# Exported: before the input's end the budget is N - P
def BF2(+p: U32, +n: U32) -> {U32.to_nat(AVb(False{}, p, n)) == Nat.sub(U32.to_nat(n), U32.to_nat(p)) : Nat}:
  AVV(p, n)

def BF3E.go(c: Bool, +p: U32, +n: U32, +hN: {Nat.is_lt(Nat.add(U32.to_nat(n), 1088n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +e: {U32.is_lt((n + 8 : U32), p) == c : Bool}, +h: {U32.is_le(1, D.pick(c, 0, (AV(p, n) + 64 : U32))) == True{} : Bool}) -> {Nat.is_lt(Nat.add(U32.to_nat(p), 1016n), 1n+Nat.add(U32.to_nat(n), 1024n)) == True{} : Bool}:
  match c:
    case True{}:
      Nt.clash.ft({Nat.is_lt(Nat.add(U32.to_nat(p), 1016n), 1n+Nat.add(U32.to_nat(n), 1024n)) == True{} : Bool}, h)
    case False{}:
      +N = U32.to_nat(n)
      +P = U32.to_nat(p)
      Nt.le.rwb(Nat.add(P, 1016n), Nat.add(Nat.add(N, 8n), 1016n), Nat.add(N, 1024n), Arr.C4.Nat.add_assoc(N, 8n, 1016n), Nt.add.le.l(P, Nat.add(N, 8n), 1016n, P8E(p, n, hN, e)))

# Exported: a header runs (its budget at least 1 at the input's end, 1024
# before it) only 1016 bytes or more before N + G
def BF3(eof: Bool, +p: U32, +n: U32, +hN: {Nat.is_lt(Nat.add(U32.to_nat(n), 1088n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +h: {U32.is_le(D.pick(eof, 1, 1024), AVb(eof, p, n)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(U32.to_nat(p), 1016n), 1n+Nat.add(U32.to_nat(n), GV(eof))) == True{} : Bool}:
  match eof:
    case True{}:
      BF3E.go(U32.is_lt((n + 8 : U32), p), p, n, hN, {==}, h)
    case False{}:
      +N = U32.to_nat(n)
      +P = U32.to_nat(p)
      +f1 : {Nat.is_lt(U32.to_nat(AV(p, n)), 1024n) == False{} : Bool} = Nt.not.t(Nat.is_lt(U32.to_nat(AV(p, n)), 1024n), Equal.trans(Bool, True{}, U32.is_le(1024, AV(p, n)), Bool.not(Nat.is_lt(U32.to_nat(AV(p, n)), 1024n)), Equal.sym(Bool, U32.is_le(1024, AV(p, n)), True{}, h), Arr.BP.U.le(1024, AV(p, n))))
      +f2 : {Nat.is_lt(Nat.sub(N, P), 1024n) == False{} : Bool} = Equal.trans(Bool, Nat.is_lt(Nat.sub(N, P), 1024n), Nat.is_lt(U32.to_nat(AV(p, n)), 1024n), False{}, Equal.cong(Nat, Bool, t => Nat.is_lt(t, 1024n), Nat.sub(N, P), U32.to_nat(AV(p, n)), Equal.sym(Nat, U32.to_nat(AV(p, n)), Nat.sub(N, P), AVV(p, n))), f1)
      +f3 : {Nat.is_lt(Nat.add(P, 1023n), N) == True{} : Bool} = ADDR(P, N, 1023n, Nt.lt.le(1024n, 1023n, Nat.sub(N, P), {==}, Nt.ge.lt(Nat.sub(N, P), 1024n, f2)))
      Nt.le.trans(Nat.add(P, 1016n), Nat.add(P, 1023n), Nat.add(N, 0n), Nt.add.le.r(P, 1016n, 1023n, {==}), Nt.lt.le1(Nat.add(P, 1023n), Nat.add(N, 0n), Nt.lt.rw(Nat.add(P, 1023n), Nat.add(P, 1023n), Nat.add(N, 0n), {==}, Equal.trans(Bool, Nat.is_lt(Nat.add(P, 1023n), Nat.add(N, 0n)), Nat.is_lt(Nat.add(P, 1023n), N), True{}, Equal.cong(Nat, Bool, t => Nat.is_lt(Nat.add(P, 1023n), t), Nat.add(N, 0n), N, Arr.C4.Nat.add_zero(N)), f3))))

# a stored block's bytes this slice: a = the budget (less the 64 bytes of
# zeros at the input's end), as sl_sto takes it
def SA(+eof: Bool, +bb: U32) -> U32:
  D.pick(eof, D.pick(U32.is_lt(bb, 64), 0, (bb - 64 : U32)), bb)

# AV + 64 is not below 64
def F64(+p: U32, +n: U32, +hN: {Nat.is_lt(Nat.add(U32.to_nat(n), 1088n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat((AV(p, n) + 64 : U32)), U32.to_nat(64)) == False{} : Bool}:
  +s = Nat.sub(U32.to_nat(n), U32.to_nat(p))
  Equal.trans(Bool, Nat.is_lt(U32.to_nat((AV(p, n) + 64 : U32)), U32.to_nat(64)), Nat.is_lt(Nat.add(s, 64n), 64n), False{}, Equal.cong(Nat, Bool, t => Nat.is_lt(t, 64n), U32.to_nat((AV(p, n) + 64 : U32)), Nat.add(s, 64n), A64(p, n, hN)), Nt.le.flip(64n, Nat.add(s, 64n), Nt.le.addl(s, 64n)))

# (AV + 64) - 64 is AV's N - P
def F64S(+p: U32, +n: U32, +hN: {Nat.is_lt(Nat.add(U32.to_nat(n), 1088n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {U32.to_nat(((AV(p, n) + 64 : U32) - 64 : U32)) == Nat.sub(U32.to_nat(n), U32.to_nat(p)) : Nat}:
  +s = Nat.sub(U32.to_nat(n), U32.to_nat(p))
  +x = (AV(p, n) + 64 : U32)
  Equal.trans(Nat, U32.to_nat((x - 64 : U32)), Nat.sub(U32.to_nat(x), 64n), s, Arr.BP.U.sub(x, 64, F64(p, n, hN)),
    Equal.trans(Nat, Nat.sub(U32.to_nat(x), 64n), Nat.sub(Nat.add(64n, s), 64n), s, Equal.cong(Nat, Nat, t => Nat.sub(t, 64n), U32.to_nat(x), Nat.add(64n, s), Equal.trans(Nat, U32.to_nat(x), Nat.add(s, 64n), Nat.add(64n, s), A64(p, n, hN), Arr.C4.Nat.add_comm(s, 64n))), SUBK(64n, s)))

def BF4F.go(c: Bool, +p: U32, +n: U32, +hN: {Nat.is_lt(Nat.add(U32.to_nat(n), 1088n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +e: {U32.is_lt((AV(p, n) + 64 : U32), 64) == c : Bool}) -> {Nat.is_lt(U32.to_nat(D.pick(c, 0, ((AV(p, n) + 64 : U32) - 64 : U32))), 1n+Nat.sub(U32.to_nat(n), U32.to_nat(p))) == True{} : Bool}:
  match c:
    case True{}:
      Nt.clash.ft({Nat.is_lt(U32.to_nat(0), 1n+Nat.sub(U32.to_nat(n), U32.to_nat(p))) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(U32.to_nat((AV(p, n) + 64 : U32)), U32.to_nat(64)), True{}, Equal.sym(Bool, Nat.is_lt(U32.to_nat((AV(p, n) + 64 : U32)), U32.to_nat(64)), False{}, F64(p, n, hN)), Equal.trans(Bool, Nat.is_lt(U32.to_nat((AV(p, n) + 64 : U32)), U32.to_nat(64)), U32.is_lt((AV(p, n) + 64 : U32), 64), True{}, Equal.sym(Bool, U32.is_lt((AV(p, n) + 64 : U32), 64), Nat.is_lt(U32.to_nat((AV(p, n) + 64 : U32)), U32.to_nat(64)), Arr.AR.u32.lt((AV(p, n) + 64 : U32), 64)), e)))
    case False{}:
      Nt.le.rw(U32.to_nat(((AV(p, n) + 64 : U32) - 64 : U32)), Nat.sub(U32.to_nat(n), U32.to_nat(p)), Nat.sub(U32.to_nat(n), U32.to_nat(p)), F64S(p, n, hN), Nt.le.refl(Nat.sub(U32.to_nat(n), U32.to_nat(p))))

def BF4E.go(c: Bool, +p: U32, +n: U32, +hN: {Nat.is_lt(Nat.add(U32.to_nat(n), 1088n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +e: {U32.is_lt((n + 8 : U32), p) == c : Bool}) -> {Nat.is_lt(U32.to_nat(SA(True{}, D.pick(c, 0, (AV(p, n) + 64 : U32)))), 1n+Nat.sub(U32.to_nat(n), U32.to_nat(p))) == True{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      BF4F.go(U32.is_lt((AV(p, n) + 64 : U32), 64), p, n, hN, {==})

# Exported: a stored block's bytes this slice are at most N - P
def BF4(eof: Bool, +p: U32, +n: U32, +hN: {Nat.is_lt(Nat.add(U32.to_nat(n), 1088n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(SA(eof, AVb(eof, p, n))), 1n+Nat.sub(U32.to_nat(n), U32.to_nat(p))) == True{} : Bool}:
  match eof:
    case True{}:
      BF4E.go(U32.is_lt((n + 8 : U32), p), p, n, hN, {==})
    case False{}:
      Nt.le.rw(U32.to_nat(AV(p, n)), Nat.sub(U32.to_nat(n), U32.to_nat(p)), Nat.sub(U32.to_nat(n), U32.to_nat(p)), AVV(p, n), Nt.le.refl(Nat.sub(U32.to_nat(n), U32.to_nat(p))))

# Stops
# -----

def MN0.go(c: Bool, +x: U32, +y: U32, +e: {U32.is_lt(x, y) == c : Bool}, +h: {U32.is_eq(D.pick(c, x, y), 0) == True{} : Bool}, +hx: {U32.is_eq(x, 0) == False{} : Bool}) -> {U32.is_eq(y, 0) == True{} : Bool}:
  match c:
    case True{}:
      Nt.clash.ft({U32.is_eq(y, 0) == True{} : Bool}, Equal.trans(Bool, False{}, U32.is_eq(x, 0), True{}, Equal.sym(Bool, U32.is_eq(x, 0), False{}, hx), h))
    case False{}:
      h

# Exported: min(x, y) = 0 with x nonzero: y = 0
def MN0(+x: U32, +y: U32, +h: {U32.is_eq(W.min(x, y), 0) == True{} : Bool}, +hx: {U32.is_eq(x, 0) == False{} : Bool}) -> {U32.is_eq(y, 0) == True{} : Bool}:
  MN0.go(U32.is_lt(x, y), x, y, {==}, h, hx)

def MNZ.go(c: Bool, +x: U32, +y: U32, +e: {U32.is_lt(x, y) == c : Bool}, +hx: {U32.is_eq(x, 0) == False{} : Bool}, +hy: {U32.is_eq(y, 0) == False{} : Bool}) -> {U32.is_eq(D.pick(c, x, y), 0) == False{} : Bool}:
  match c:
    case True{}:
      hx
    case False{}:
      hy

# Exported: the min of two nonzero words is nonzero
def MNZ(+x: U32, +y: U32, +hx: {U32.is_eq(x, 0) == False{} : Bool}, +hy: {U32.is_eq(y, 0) == False{} : Bool}) -> {U32.is_eq(W.min(x, y), 0) == False{} : Bool}:
  MNZ.go(U32.is_lt(x, y), x, y, {==}, hx, hy)

def KI0.go(c: Bool, +b: U32, +e: {U32.is_lt(16, b) == c : Bool}, +h: {U32.is_eq(D.pick(c, ((b - 16 : U32) / 6 : U32), 0), 0) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(b), 1024n) == True{} : Bool}:
  match c:
    case False{}:
      Nt.lelt(U32.to_nat(b), 16n, 1024n, Nt.nlt.le(U32.to_nat(b), 16n, Nt.u.nlt(16, b, e)), {==})
    case True{}:
      +B = U32.to_nat(b)
      +x = (b - 16 : U32)
      +hB = Arr.V.Lt.asym(16n, B, Nt.u.lt(16, b, e))
      +eR : {U32.to_nat(x) == Nat.sub(B, 16n) : Nat} = Arr.BP.U.sub(b, 16, hB)
      +eq : {U32.to_nat((x / 6 : U32)) == 0n : Nat} = Equal.cong(U32, Nat, t => U32.to_nat(t), (x / 6 : U32), 0, Nt.ueq((x / 6 : U32), 0, h))
      +e1 : {U32.to_nat((x % 6 : U32)) == Nat.add(Nat.mul(U32.to_nat((x / 6 : U32)), U32.to_nat(6)), U32.to_nat((x % 6 : U32))) : Nat} = Equal.cong(Nat, Nat, t => Nat.add(Nat.mul(t, U32.to_nat(6)), U32.to_nat((x % 6 : U32))), 0n, U32.to_nat((x / 6 : U32)), Equal.sym(Nat, U32.to_nat((x / 6 : U32)), 0n, eq))
      +e2 : {U32.to_nat((x % 6 : U32)) == Nat.sub(B, 16n) : Nat} = Equal.trans(Nat, U32.to_nat((x % 6 : U32)), U32.to_nat(x), Nat.sub(B, 16n), Equal.trans(Nat, U32.to_nat((x % 6 : U32)), Nat.add(Nat.mul(U32.to_nat((x / 6 : U32)), U32.to_nat(6)), U32.to_nat((x % 6 : U32))), U32.to_nat(x), e1, Nt.ud.eq(x, 6, DM.div.ok(x, 6, {==}, {==}))), eR)
      +l6 : {Nat.is_lt(Nat.sub(B, 16n), 6n) == True{} : Bool} = Nt.lt.rw(Nat.sub(B, 16n), U32.to_nat((x % 6 : U32)), 6n, Equal.sym(Nat, U32.to_nat((x % 6 : U32)), Nat.sub(B, 16n), e2), Nt.ud.lt(x, 6, DM.div.ok(x, 6, {==}, {==})))
      Nt.lelt(B, Nat.add(16n, 6n), 1024n, Nt.lt.le1(B, Nat.add(16n, 6n), SUBL(B, 16n, 6n, l6)), {==})

# Exported: a Huffman slice's input count ki is 0 only for a budget below 1024
def KI0(+b: U32, +h: {U32.is_eq(D.pick(U32.is_lt(16, b), ((b - 16 : U32) / 6 : U32), 0), 0) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(b), 1024n) == True{} : Bool}:
  KI0.go(U32.is_lt(16, b), b, {==}, h)


# Stored blocks (lengths only)
# ----------------------------
# a stored block's copy moves the reader m bytes on, with its bit buffer
# empty, and the output m bytes on, whatever the output window holds

def iout(st: D.Inf) -> Array<U32>:
  match st:
    case D.Inf{br, out, cap, pos, last}:
      out

# m + 1 words
def SWB(m: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +ip: U32, +buf: U32, +cnt: U32, -out: Array<U32>, +cap: U32, +at: U32, +last: Bool, +I: Nat, +hI: {U32.to_nat(ip) == I : Nat}, +hb: {Nat.is_lt(Nat.add(Ob.dd(1n+m), I), Lk.Bd(d)) == True{} : Bool}) -> {D.stored_words(1n+m, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), ip, n, buf, cnt}, out, cap, at, last}) == D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), So.posw(1n+m, ip), n, 0, 0}, iout(D.stored_words(1n+m, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), ip, n, buf, cnt}, out, cap, at, last})), cap, So.posw(1n+m, at), last} : D.Inf}:
  match m:
    case 0n:
      +hI4 = Nt.lt.addr(0n, 4n+I, Lk.Bd(d), hb)
      +e1 = Equal.cong(Array<U32> & U32, D.Inf, r => D.stored_word(r, ip, n, out, cap, at, last), Words.le32_at(Arr.AR.toArr(Pk.packr(d, rs)), ip), (Arr.AR.toArr(Pk.packr(d, rs)), By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I)))), Ow.le.ok(d, hd, h2, rs, ip, I, hI, hl, hI4))
      Equal.trans(D.Inf, D.stored_word(Words.le32_at(Arr.AR.toArr(Pk.packr(d, rs)), ip), ip, n, out, cap, at, last), D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), (ip + 4 : U32), n, 0, 0}, D.inf_word(out, at, By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I)))), cap, (at + 4 : U32), last}, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), (ip + 4 : U32), n, 0, 0}, iout(D.stored_word(Words.le32_at(Arr.AR.toArr(Pk.packr(d, rs)), ip), ip, n, out, cap, at, last)), cap, (at + 4 : U32), last}, e1, Equal.cong(D.Inf, D.Inf, s => D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), (ip + 4 : U32), n, 0, 0}, iout(s), cap, (at + 4 : U32), last}, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), (ip + 4 : U32), n, 0, 0}, D.inf_word(out, at, By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I)))), cap, (at + 4 : U32), last}, D.stored_word(Words.le32_at(Arr.AR.toArr(Pk.packr(d, rs)), ip), ip, n, out, cap, at, last), Equal.sym(D.Inf, D.stored_word(Words.le32_at(Arr.AR.toArr(Pk.packr(d, rs)), ip), ip, n, out, cap, at, last), D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), (ip + 4 : U32), n, 0, 0}, D.inf_word(out, at, By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I)))), cap, (at + 4 : U32), last}, e1)))
    case 1n+(+q):
      +hbi2 = Equal.trans(Bool, Nat.is_lt(Nat.add(Ob.dd(1n+q), 4n+I), Lk.Bd(d)), Nat.is_lt(4n+Nat.add(Ob.dd(1n+q), I), Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(d)), Nat.add(Ob.dd(1n+q), 4n+I), 4n+Nat.add(Ob.dd(1n+q), I), Oc.add4s(Ob.dd(1n+q), I)), hb)
      +hI4 = Nt.lt.addr(Ob.dd(1n+q), 4n+I, Lk.Bd(d), hbi2)
      +e1 = Equal.cong(Array<U32> & U32, D.Inf, r => D.stored_word(r, ip, n, out, cap, at, last), Words.le32_at(Arr.AR.toArr(Pk.packr(d, rs)), ip), (Arr.AR.toArr(Pk.packr(d, rs)), By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I)))), Ow.le.ok(d, hd, h2, rs, ip, I, hI, hl, hI4))
      +ih = SWB(q, d, hd, h2, rs, hl, n, (ip + 4 : U32), 0, 0, D.inf_word(out, at, By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I)))), cap, (at + 4 : U32), last, 4n+I, Oc.add4.ok(d, h2, ip, I, hI, hI4), hbi2)
      Equal.trans(D.Inf, D.stored_words(1n+q, D.stored_word(Words.le32_at(Arr.AR.toArr(Pk.packr(d, rs)), ip), ip, n, out, cap, at, last)), D.stored_words(1n+q, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), (ip + 4 : U32), n, 0, 0}, D.inf_word(out, at, By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I)))), cap, (at + 4 : U32), last}), D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), So.posw(1n+q, (ip + 4 : U32)), n, 0, 0}, iout(D.stored_words(1n+q, D.stored_word(Words.le32_at(Arr.AR.toArr(Pk.packr(d, rs)), ip), ip, n, out, cap, at, last))), cap, So.posw(1n+q, (at + 4 : U32)), last}, Equal.cong(D.Inf, D.Inf, s => D.stored_words(1n+q, s), D.stored_word(Words.le32_at(Arr.AR.toArr(Pk.packr(d, rs)), ip), ip, n, out, cap, at, last), D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), (ip + 4 : U32), n, 0, 0}, D.inf_word(out, at, By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I)))), cap, (at + 4 : U32), last}, e1), Equal.trans(D.Inf, D.stored_words(1n+q, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), (ip + 4 : U32), n, 0, 0}, D.inf_word(out, at, By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I)))), cap, (at + 4 : U32), last}), D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), So.posw(1n+q, (ip + 4 : U32)), n, 0, 0}, iout(D.stored_words(1n+q, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), (ip + 4 : U32), n, 0, 0}, D.inf_word(out, at, By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I)))), cap, (at + 4 : U32), last})), cap, So.posw(1n+q, (at + 4 : U32)), last}, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), So.posw(1n+q, (ip + 4 : U32)), n, 0, 0}, iout(D.stored_words(1n+q, D.stored_word(Words.le32_at(Arr.AR.toArr(Pk.packr(d, rs)), ip), ip, n, out, cap, at, last))), cap, So.posw(1n+q, (at + 4 : U32)), last}, ih, Equal.cong(D.Inf, D.Inf, s => D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), So.posw(1n+q, (ip + 4 : U32)), n, 0, 0}, iout(D.stored_words(1n+q, s)), cap, So.posw(1n+q, (at + 4 : U32)), last}, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), (ip + 4 : U32), n, 0, 0}, D.inf_word(out, at, By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I)))), cap, (at + 4 : U32), last}, D.stored_word(Words.le32_at(Arr.AR.toArr(Pk.packr(d, rs)), ip), ip, n, out, cap, at, last), Equal.sym(D.Inf, D.stored_word(Words.le32_at(Arr.AR.toArr(Pk.packr(d, rs)), ip), ip, n, out, cap, at, last), D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), (ip + 4 : U32), n, 0, 0}, D.inf_word(out, at, By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I)))), cap, (at + 4 : U32), last}, e1))))

# k + 1 bytes
def SCB(m: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +ip: U32, +buf: U32, +cnt: U32, -out: Array<U32>, +cap: U32, +at: U32, +last: Bool, +I: Nat, +hI: {U32.to_nat(ip) == I : Nat}, +hb: {Nat.is_lt(Nat.add(1n+m, I), Lk.Bd(d)) == True{} : Bool}) -> {D.stored_copy(1n+m, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), ip, n, buf, cnt}, out, cap, at, last}) == D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), So.posc(1n+m, ip), n, 0, 0}, iout(D.stored_copy(1n+m, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), ip, n, buf, cnt}, out, cap, at, last})), cap, So.posc(1n+m, at), last} : D.Inf}:
  match m:
    case 0n:
      +hI0 = Pk.lt.pred(I, Lk.Bd(d), hb)
      +e1 = Equal.cong(Array<U32> & U32, D.Inf, r => D.stored_put(r, ip, n, out, cap, at, last), Words.byte_at(Arr.AR.toArr(Pk.packr(d, rs)), ip), (Arr.AR.toArr(Pk.packr(d, rs)), Pk.M.byte(d, Pk.packr(d, rs), I)), Lk.bt(d, hd, Pk.packr(d, rs), Pk.packr.perf(d, rs), ip, I, hI, hI0))
      Equal.trans(D.Inf, D.stored_put(Words.byte_at(Arr.AR.toArr(Pk.packr(d, rs)), ip), ip, n, out, cap, at, last), D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), (ip + 1 : U32), n, 0, 0}, D.inf_put(out, at, Pk.M.byte(d, Pk.packr(d, rs), I)), cap, (at + 1 : U32), last}, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), (ip + 1 : U32), n, 0, 0}, iout(D.stored_put(Words.byte_at(Arr.AR.toArr(Pk.packr(d, rs)), ip), ip, n, out, cap, at, last)), cap, (at + 1 : U32), last}, e1, Equal.cong(D.Inf, D.Inf, s => D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), (ip + 1 : U32), n, 0, 0}, iout(s), cap, (at + 1 : U32), last}, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), (ip + 1 : U32), n, 0, 0}, D.inf_put(out, at, Pk.M.byte(d, Pk.packr(d, rs), I)), cap, (at + 1 : U32), last}, D.stored_put(Words.byte_at(Arr.AR.toArr(Pk.packr(d, rs)), ip), ip, n, out, cap, at, last), Equal.sym(D.Inf, D.stored_put(Words.byte_at(Arr.AR.toArr(Pk.packr(d, rs)), ip), ip, n, out, cap, at, last), D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), (ip + 1 : U32), n, 0, 0}, D.inf_put(out, at, Pk.M.byte(d, Pk.packr(d, rs), I)), cap, (at + 1 : U32), last}, e1)))
    case 1n+(+q):
      +hbi2 = Equal.trans(Bool, Nat.is_lt(Nat.add(1n+q, 1n+I), Lk.Bd(d)), Nat.is_lt(1n+Nat.add(1n+q, I), Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(d)), Nat.add(1n+q, 1n+I), 1n+Nat.add(1n+q, I), Arr.C4.Nat.add_succ(1n+q, I)), hb)
      +hI1 = Nt.lt.addr(1n+q, 1n+I, Lk.Bd(d), hbi2)
      +hI0 = Pk.lt.pred(I, Lk.Bd(d), hI1)
      +e1 = Equal.cong(Array<U32> & U32, D.Inf, r => D.stored_put(r, ip, n, out, cap, at, last), Words.byte_at(Arr.AR.toArr(Pk.packr(d, rs)), ip), (Arr.AR.toArr(Pk.packr(d, rs)), Pk.M.byte(d, Pk.packr(d, rs), I)), Lk.bt(d, hd, Pk.packr(d, rs), Pk.packr.perf(d, rs), ip, I, hI, hI0))
      +ih = SCB(q, d, hd, h2, rs, hl, n, (ip + 1 : U32), 0, 0, D.inf_put(out, at, Pk.M.byte(d, Pk.packr(d, rs), I)), cap, (at + 1 : U32), last, 1n+I, Lk.succ.ok(d, h2, ip, I, hI, hI1), hbi2)
      Equal.trans(D.Inf, D.stored_copy(1n+q, D.stored_put(Words.byte_at(Arr.AR.toArr(Pk.packr(d, rs)), ip), ip, n, out, cap, at, last)), D.stored_copy(1n+q, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), (ip + 1 : U32), n, 0, 0}, D.inf_put(out, at, Pk.M.byte(d, Pk.packr(d, rs), I)), cap, (at + 1 : U32), last}), D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), So.posc(1n+q, (ip + 1 : U32)), n, 0, 0}, iout(D.stored_copy(1n+q, D.stored_put(Words.byte_at(Arr.AR.toArr(Pk.packr(d, rs)), ip), ip, n, out, cap, at, last))), cap, So.posc(1n+q, (at + 1 : U32)), last}, Equal.cong(D.Inf, D.Inf, s => D.stored_copy(1n+q, s), D.stored_put(Words.byte_at(Arr.AR.toArr(Pk.packr(d, rs)), ip), ip, n, out, cap, at, last), D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), (ip + 1 : U32), n, 0, 0}, D.inf_put(out, at, Pk.M.byte(d, Pk.packr(d, rs), I)), cap, (at + 1 : U32), last}, e1), Equal.trans(D.Inf, D.stored_copy(1n+q, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), (ip + 1 : U32), n, 0, 0}, D.inf_put(out, at, Pk.M.byte(d, Pk.packr(d, rs), I)), cap, (at + 1 : U32), last}), D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), So.posc(1n+q, (ip + 1 : U32)), n, 0, 0}, iout(D.stored_copy(1n+q, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), (ip + 1 : U32), n, 0, 0}, D.inf_put(out, at, Pk.M.byte(d, Pk.packr(d, rs), I)), cap, (at + 1 : U32), last})), cap, So.posc(1n+q, (at + 1 : U32)), last}, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), So.posc(1n+q, (ip + 1 : U32)), n, 0, 0}, iout(D.stored_copy(1n+q, D.stored_put(Words.byte_at(Arr.AR.toArr(Pk.packr(d, rs)), ip), ip, n, out, cap, at, last))), cap, So.posc(1n+q, (at + 1 : U32)), last}, ih, Equal.cong(D.Inf, D.Inf, s => D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), So.posc(1n+q, (ip + 1 : U32)), n, 0, 0}, iout(D.stored_copy(1n+q, s)), cap, So.posc(1n+q, (at + 1 : U32)), last}, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), (ip + 1 : U32), n, 0, 0}, D.inf_put(out, at, Pk.M.byte(d, Pk.packr(d, rs), I)), cap, (at + 1 : U32), last}, D.stored_put(Words.byte_at(Arr.AR.toArr(Pk.packr(d, rs)), ip), ip, n, out, cap, at, last), Equal.sym(D.Inf, D.stored_put(Words.byte_at(Arr.AR.toArr(Pk.packr(d, rs)), ip), ip, n, out, cap, at, last), D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), (ip + 1 : U32), n, 0, 0}, D.inf_put(out, at, Pk.M.byte(d, Pk.packr(d, rs), I)), cap, (at + 1 : U32), last}, e1))))

# Exported: a stored block's 4 Q + K bytes (nonzero): words, then bytes
def STB(Q: Nat, K: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +ip: U32, +buf: U32, +cnt: U32, -out: Array<U32>, +cap: U32, +at: U32, +last: Bool, +I: Nat, +hI: {U32.to_nat(ip) == I : Nat}, +h0: {Nat.is_lt(0n, Nat.add(Ob.dd(Q), K)) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(Nat.add(Ob.dd(Q), K), I), Lk.Bd(d)) == True{} : Bool}) -> {D.stored_copy(K, D.stored_words(Q, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), ip, n, buf, cnt}, out, cap, at, last})) == D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), So.posc(K, So.posw(Q, ip)), n, 0, 0}, iout(D.stored_copy(K, D.stored_words(Q, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), ip, n, buf, cnt}, out, cap, at, last}))), cap, So.posc(K, So.posw(Q, at)), last} : D.Inf}:
  match Q K:
    case 0n 0n:
      Nt.clash.ft({D.stored_copy(0n, D.stored_words(0n, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), ip, n, buf, cnt}, out, cap, at, last})) == D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), So.posc(0n, So.posw(0n, ip)), n, 0, 0}, iout(D.stored_copy(0n, D.stored_words(0n, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), ip, n, buf, cnt}, out, cap, at, last}))), cap, So.posc(0n, So.posw(0n, at)), last} : D.Inf}, h0)
    case 0n 1n+(+k):
      SCB(k, d, hd, h2, rs, hl, n, ip, buf, cnt, out, cap, at, last, I, hI, hb)
    case 1n+(+q) 0n:
      SWB(q, d, hd, h2, rs, hl, n, ip, buf, cnt, out, cap, at, last, I, hI, Equal.trans(Bool, Nat.is_lt(Nat.add(Ob.dd(1n+q), I), Lk.Bd(d)), Nat.is_lt(Nat.add(Nat.add(Ob.dd(1n+q), 0n), I), Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, I), Lk.Bd(d)), Ob.dd(1n+q), Nat.add(Ob.dd(1n+q), 0n), Equal.sym(Nat, Nat.add(Ob.dd(1n+q), 0n), Ob.dd(1n+q), Arr.C4.Nat.add_zero(Ob.dd(1n+q)))), hb))
    case 1n+(+q) 1n+(+k):
      +ea : {Nat.add(Nat.add(Ob.dd(1n+q), 1n+k), I) == Nat.add(1n+k, Nat.add(Ob.dd(1n+q), I)) : Nat} = Equal.trans(Nat, Nat.add(Nat.add(Ob.dd(1n+q), 1n+k), I), Nat.add(Nat.add(1n+k, Ob.dd(1n+q)), I), Nat.add(1n+k, Nat.add(Ob.dd(1n+q), I)), Equal.cong(Nat, Nat, z => Nat.add(z, I), Nat.add(Ob.dd(1n+q), 1n+k), Nat.add(1n+k, Ob.dd(1n+q)), Arr.C4.Nat.add_comm(Ob.dd(1n+q), 1n+k)), Arr.C4.Nat.add_assoc(1n+k, Ob.dd(1n+q), I))
      +hb1 : {Nat.is_lt(Nat.add(1n+k, Nat.add(Ob.dd(1n+q), I)), Lk.Bd(d)) == True{} : Bool} = Nt.lt.rw(Nat.add(1n+k, Nat.add(Ob.dd(1n+q), I)), Nat.add(Nat.add(Ob.dd(1n+q), 1n+k), I), Lk.Bd(d), Equal.sym(Nat, Nat.add(Nat.add(Ob.dd(1n+q), 1n+k), I), Nat.add(1n+k, Nat.add(Ob.dd(1n+q), I)), ea), hb)
      +hbw : {Nat.is_lt(Nat.add(Ob.dd(1n+q), I), Lk.Bd(d)) == True{} : Bool} = Nt.lt.addr(1n+k, Nat.add(Ob.dd(1n+q), I), Lk.Bd(d), hb1)
      +ew = SWB(q, d, hd, h2, rs, hl, n, ip, buf, cnt, out, cap, at, last, I, hI, hbw)
      +ec = SCB(k, d, hd, h2, rs, hl, n, So.posw(1n+q, ip), 0, 0, iout(D.stored_words(1n+q, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), ip, n, buf, cnt}, out, cap, at, last})), cap, So.posw(1n+q, at), last, Nat.add(Ob.dd(1n+q), I), So.posw.nat(1n+q, d, h2, ip, I, hI, hbw), hb1)
      Equal.trans(D.Inf, D.stored_copy(1n+k, D.stored_words(1n+q, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), ip, n, buf, cnt}, out, cap, at, last})), D.stored_copy(1n+k, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), So.posw(1n+q, ip), n, 0, 0}, iout(D.stored_words(1n+q, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), ip, n, buf, cnt}, out, cap, at, last})), cap, So.posw(1n+q, at), last}), D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), So.posc(1n+k, So.posw(1n+q, ip)), n, 0, 0}, iout(D.stored_copy(1n+k, D.stored_words(1n+q, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), ip, n, buf, cnt}, out, cap, at, last}))), cap, So.posc(1n+k, So.posw(1n+q, at)), last}, Equal.cong(D.Inf, D.Inf, x => D.stored_copy(1n+k, x), D.stored_words(1n+q, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), ip, n, buf, cnt}, out, cap, at, last}), D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), So.posw(1n+q, ip), n, 0, 0}, iout(D.stored_words(1n+q, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), ip, n, buf, cnt}, out, cap, at, last})), cap, So.posw(1n+q, at), last}, ew), Equal.trans(D.Inf, D.stored_copy(1n+k, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), So.posw(1n+q, ip), n, 0, 0}, iout(D.stored_words(1n+q, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), ip, n, buf, cnt}, out, cap, at, last})), cap, So.posw(1n+q, at), last}), D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), So.posc(1n+k, So.posw(1n+q, ip)), n, 0, 0}, iout(D.stored_copy(1n+k, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), So.posw(1n+q, ip), n, 0, 0}, iout(D.stored_words(1n+q, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), ip, n, buf, cnt}, out, cap, at, last})), cap, So.posw(1n+q, at), last})), cap, So.posc(1n+k, So.posw(1n+q, at)), last}, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), So.posc(1n+k, So.posw(1n+q, ip)), n, 0, 0}, iout(D.stored_copy(1n+k, D.stored_words(1n+q, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), ip, n, buf, cnt}, out, cap, at, last}))), cap, So.posc(1n+k, So.posw(1n+q, at)), last}, ec, Equal.cong(D.Inf, D.Inf, x => D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), So.posc(1n+k, So.posw(1n+q, ip)), n, 0, 0}, iout(D.stored_copy(1n+k, x)), cap, So.posc(1n+k, So.posw(1n+q, at)), last}, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), So.posw(1n+q, ip), n, 0, 0}, iout(D.stored_words(1n+q, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), ip, n, buf, cnt}, out, cap, at, last})), cap, So.posw(1n+q, at), last}, D.stored_words(1n+q, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), ip, n, buf, cnt}, out, cap, at, last}), Equal.sym(D.Inf, D.stored_words(1n+q, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), ip, n, buf, cnt}, out, cap, at, last}), D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), So.posw(1n+q, ip), n, 0, 0}, iout(D.stored_words(1n+q, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), ip, n, buf, cnt}, out, cap, at, last})), cap, So.posw(1n+q, at), last}, ew))))

# A header's phase
# ----------------
# a block header leaves no stored block of 0 bytes to go (wh_go goes to
# the next header then) and never stops for room or input: by the program
# alone (fhd's O* walk, with okp for its window); nor moves the output
def okph(ph: W.Ph) -> Bool:
  match ph:
    case W.PHead{}:
      True{}
    case W.PHuf{hs}:
      True{}
    case W.PSto{left}:
      U32.is_ne(left, 0)
    case W.PEnd{}:
      True{}
    case W.PFull{q}:
      False{}
    case W.PIn{q}:
      False{}

def okp(z: W.Wz, +p0: U32) -> Bool:
  match z:
    case W.Wz{br, out, pos, ph, last}:
      Bool.and(okph(ph), U32.is_eq(pos, p0))

def KGO(+empty: Bool, -br: D.Br, -out: Array<U32>, +pos: U32, +len: U32, +last: Bool, +e: {U32.is_eq(len, 0) == empty : Bool}) -> {okp(W.wh_go(empty, br, out, pos, len, last), pos) == True{} : Bool}:
  match empty:
    case True{}:
      Nt.ueqr(pos)
    case False{}:
      Equal.trans(Bool, Bool.and(Bool.not(U32.is_eq(len, 0)), U32.is_eq(pos, pos)), Bool.and(Bool.not(False{}), U32.is_eq(pos, pos)), True{}, Equal.cong(Bool, Bool, b => Bool.and(Bool.not(b), U32.is_eq(pos, pos)), U32.is_eq(len, 0), False{}, e), Nt.ueqr(pos))

def KNLEN(+ok: Bool, -br: D.Br, -out: Array<U32>, +pos: U32, +len: U32, +last: Bool) -> {okp(W.wh_nlen(ok, br, out, pos, len, last), pos) == True{} : Bool}:
  match ok:
    case True{}:
      KGO(U32.is_eq(len, 0), br, out, pos, len, last, {==})
    case False{}:
      Nt.ueqr(pos)

def KLEFT(r: D.Br & U32, -out: Array<U32>, +pos: U32, +len: U32, +last: Bool) -> {okp(W.wh_left(r, out, pos, len, last), pos) == True{} : Bool}:
  match r:
    case (br, nlen):
      +nl = nlen
      KNLEN(U32.is_eq(nl, U32.xor(len, 65535)), br, out, pos, len, last)

def KSTORED(r: D.Br & U32, -out: Array<U32>, +pos: U32, +last: Bool) -> {okp(W.wh_stored(r, out, pos, last), pos) == True{} : Bool}:
  match r:
    case (br, len):
      +l = len
      KLEFT(D.br_bitsx(16n, br), out, pos, l, last)

def KKK(+ok: Bool, -lit_lens: Array<U32>, -dist_lens: Array<U32>, -br: D.Br, +nlit: U32, +ndist: U32, -out: Array<U32>, +pos: U32, +last: Bool) -> {okp(W.wd_kk(ok, lit_lens, dist_lens, br, nlit, ndist, out, pos, last), pos) == True{} : Bool}:
  match ok:
    case True{}:
      Nt.ueqr(pos)
    case False{}:
      Nt.ueqr(pos)

def KKL2(+okl: Bool, lit_lens: Array<U32>, b: Array<U32> & Bool, -br: D.Br, +nlit: U32, +ndist: U32, -out: Array<U32>, +pos: U32, +last: Bool) -> {okp(W.wd_kl((lit_lens, okl), b, br, nlit, ndist, out, pos, last), pos) == True{} : Bool}:
  match b:
    case (dist_lens, okd):
      KKK(okl && okd, lit_lens, dist_lens, br, nlit, ndist, out, pos, last)

def KKL(a: Array<U32> & Bool, b: Array<U32> & Bool, -br: D.Br, +nlit: U32, +ndist: U32, -out: Array<U32>, +pos: U32, +last: Bool) -> {okp(W.wd_kl(a, b, br, nlit, ndist, out, pos, last), pos) == True{} : Bool}:
  match a:
    case (lit_lens, okl):
      KKL2(okl, lit_lens, b, br, nlit, ndist, out, pos, last)

def KDIST(r: Array<U32> & Array<U32>, -br: D.Br, +nlit: U32, +ndist: U32, -out: Array<U32>, +pos: U32, +last: Bool) -> {okp(W.wd_dist(r, br, nlit, ndist, out, pos, last), pos) == True{} : Bool}:
  match r:
    case (lit_lens, dist_lens):
      KKL(D.code_ok(lit_lens, nlit), D.code_ok(dist_lens, ndist), br, nlit, ndist, out, pos, last)

def KTAB(r: D.Br & Array<U32>, +nlit: U32, +ndist: U32, -out: Array<U32>, +pos: U32, +last: Bool) -> {okp(W.wd_tables(r, nlit, ndist, out, pos, last), pos) == True{} : Bool}:
  match r:
    case (br, lens):
      KDIST(D.split_lens(ndist, lens, Array.new(U32, 5n, 0), nlit), br, nlit, ndist, out, pos, last)

def KENDC(+ok: Bool, br: D.Br, lens: Array<U32>, +nlit: U32, +ndist: U32, -out: Array<U32>, +pos: U32, +last: Bool) -> {okp(W.wd_endc(ok, br, lens, nlit, ndist, out, pos, last), pos) == True{} : Bool}:
  match ok:
    case True{}:
      KTAB((br, lens), nlit, ndist, out, pos, last)
    case False{}:
      Nt.ueqr(pos)

def KEND(st: D.Dl, +nlit: U32, +ndist: U32, -out: Array<U32>, +pos: U32, +last: Bool) -> {okp(W.wd_end(st, nlit, ndist, out, pos, last), pos) == True{} : Bool}:
  match st:
    case D.Dl{dy, h, more}:
      match dy:
        case D.Dy{br, lens, i, n, prev}:
          +ii = i
          +nn = n
          KENDC(U32.is_eq(ii, nn), br, lens, nlit, ndist, out, pos, last)

def KCLK(+ok: Bool, cl_lens: Array<U32>, br: D.Br, +nlit: U32, +ndist: U32, -out: Array<U32>, +pos: U32, +last: Bool) -> {okp(W.wd_clk(ok, cl_lens, br, nlit, ndist, out, pos, last), pos) == True{} : Bool}:
  match ok:
    case True{}:
      KEND(D.rl_loopc(U32.to_nat(((nlit + ndist : U32) + 1 : U32)), D.Dl{D.Dy{br, Array.new(U32, 9n, 0), 0, (nlit + ndist : U32), 16}, D.huf_build(cl_lens, 19, D.KP{}), True{}}), nlit, ndist, out, pos, last)
    case False{}:
      Nt.ueqr(pos)

def KCL(r: Array<U32> & Bool, br: D.Br, +nlit: U32, +ndist: U32, -out: Array<U32>, +pos: U32, +last: Bool) -> {okp(W.wd_cl(r, br, nlit, ndist, out, pos, last), pos) == True{} : Bool}:
  match r:
    case (cl_lens, ok):
      KCLK(ok, cl_lens, br, nlit, ndist, out, pos, last)

def KBODY(cl: D.Dy, +nlit: U32, +ndist: U32, -out: Array<U32>, +pos: U32, +last: Bool) -> {okp(W.wd_body(cl, nlit, ndist, out, pos, last), pos) == True{} : Bool}:
  match cl:
    case D.Dy{br, cl_lens, i, k, prev}:
      KCL(D.code_ok(cl_lens, 19), br, nlit, ndist, out, pos, last)

def KHCLEN(r: D.Br & U32, +nlit: U32, +ndist: U32, -out: Array<U32>, +pos: U32, +last: Bool) -> {okp(W.wd_hclen(r, nlit, ndist, out, pos, last), pos) == True{} : Bool}:
  match r:
    case (br, hclen):
      KBODY(D.cl_lens(U32.to_nat((hclen + 4 : U32)), D.Dy{br, Array.new(U32, 5n, 0), 0, 0, 0}), nlit, ndist, out, pos, last)

def KHDIST(r: D.Br & U32, +nlit: U32, -out: Array<U32>, +pos: U32, +last: Bool) -> {okp(W.wd_hdist(r, nlit, out, pos, last), pos) == True{} : Bool}:
  match r:
    case (br, hdist):
      KHCLEN(D.br_bits(4n, br), nlit, (hdist + 1 : U32), out, pos, last)

def KNLIT(+ok: Bool, br: D.Br, +hlit: U32, -out: Array<U32>, +pos: U32, +last: Bool) -> {okp(W.wd_nlit(ok, br, hlit, out, pos, last), pos) == True{} : Bool}:
  match ok:
    case True{}:
      KHDIST(D.br_bits(5n, br), (hlit + 257 : U32), out, pos, last)
    case False{}:
      Nt.ueqr(pos)

def KHLIT(r: D.Br & U32, -out: Array<U32>, +pos: U32, +last: Bool) -> {okp(W.wd_hlit(r, out, pos, last), pos) == True{} : Bool}:
  match r:
    case (br, hlit):
      +h = hlit
      KNLIT(U32.is_lt(h, 30), br, h, out, pos, last)

def KRUN(+stored: Bool, +fixed: Bool, br: D.Br, -out: Array<U32>, +pos: U32, +last: Bool) -> {okp(W.wh_run(stored, fixed, br, out, pos, last), pos) == True{} : Bool}:
  match stored fixed:
    case True{} k:
      KSTORED(D.br_bitsx(16n, D.br_align(br)), out, pos, last)
    case False{} True{}:
      Nt.ueqr(pos)
    case False{} False{}:
      KHLIT(D.br_bits(5n, br), out, pos, last)

def KTYPE(+ok: Bool, br: D.Br, -out: Array<U32>, +pos: U32, +h: U32) -> {okp(W.wh_type(ok, br, out, pos, h), pos) == True{} : Bool}:
  match ok:
    case True{}:
      KRUN(U32.is_eq(U32.shrn(h, 1n), 0), U32.is_eq(U32.shrn(h, 1n), 1), br, out, pos, U32.is_eq(U32.and(h, 1), 1))
    case False{}:
      Nt.ueqr(pos)

def KHEAD(r: D.Br & U32, -out: Array<U32>, +pos: U32) -> {okp(W.wh_head(r, out, pos), pos) == True{} : Bool}:
  match r:
    case (br, hd):
      +h = hd
      KTYPE(U32.is_lt(h, 6), br, out, pos, h)

# Exported: a header slice's phase is okp
def KSLH(br: D.Br, -out: Array<U32>, +pos: U32) -> {okp(W.sl_head(True{}, br, out, pos), pos) == True{} : Bool}:
  KHEAD(D.br_bits(3n, br), out, pos)

# The walk's arithmetic
# ---------------------

# c + X <= c + Y: X <= Y
def CAN(c: Nat, +X: Nat, +Y: Nat, +h: {Nat.is_lt(Nat.add(c, X), 1n+Nat.add(c, Y)) == True{} : Bool}) -> {Nat.is_lt(X, 1n+Y) == True{} : Bool}:
  match c:
    case 0n:
      h
    case 1n+(+j):
      CAN(j, X, Y, h)

# M <= N - P, M > 0: P + M <= N
def ADDLE(P: Nat, N: Nat, +M: Nat, +h: {Nat.is_lt(M, 1n+Nat.sub(N, P)) == True{} : Bool}, +hM: {Nat.is_lt(0n, M) == True{} : Bool}) -> {Nat.is_lt(Nat.add(P, M), 1n+N) == True{} : Bool}:
  match P N:
    case 0n 0n:
      Nt.clash.lt0({Nat.is_lt(M, 1n) == True{} : Bool}, 0n, Nt.lt.le(M, 0n, 0n, hM, h))
    case 0n 1n+(+x):
      h
    case 1n+(+p) 0n:
      Nt.clash.lt0({Nat.is_lt(Nat.add(1n+p, M), 1n) == True{} : Bool}, 0n, Nt.lt.le(M, 0n, 0n, hM, h))
    case 1n+(+p) 1n+(+x):
      ADDLE(p, x, M, h, hM)

# x <= 8 x
def LE8(x: Nat) -> {Nat.is_lt(x, 1n+Nat.mul(x, 8n)) == True{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+(+j):
      Nt.le.trans(j, Nat.mul(j, 8n), Nat.add(7n, Nat.mul(j, 8n)), LE8(j), Nt.le.addl(7n, Nat.mul(j, 8n)))

# the closed bound for pos + 766 k: below 4065 * 258 + 766 * 4064 < 2^32
def CW() -> {Nat.is_lt(Nat.add(Nat.mul(4065n, 258n), Fm.W7(4064n)), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  {==}

# Exported: pos + 766 k < 2^32 for pos < 4065 * 258, k <= 4064
def HW(+p: Nat, +k: Nat, +hp: {Nat.is_lt(p, Nat.mul(4065n, 258n)) == True{} : Bool}, +hk: {Nat.is_lt(k, 4065n) == True{} : Bool}) -> {Nat.is_lt(Nat.add(p, Fm.W7(k)), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  Nt.lelt(Nat.add(p, Fm.W7(k)), Nat.add(Nat.mul(4065n, 258n), Fm.W7(4064n)), Arr.C4.Nat.up(32n, 1n), Nt.lt.le1(Nat.add(p, Fm.W7(k)), Nat.add(Nat.mul(4065n, 258n), Fm.W7(4064n)), Nt.lt.add2(p, Nat.mul(4065n, 258n), Fm.W7(k), Fm.W7(4064n), hp, W7M(k, 4064n, hk))), CW())

# Exported: c + L == L0 and c2 + L2 == L: (c + c2) + L2 == L0
def COMBA(+c: Nat, +c2: Nat, +L: Nat, +L2: Nat, +L0: Nat, +hA: {Nat.add(c, L) == L0 : Nat}, +h1: {Nat.add(c2, L2) == L : Nat}) -> {Nat.add(Nat.add(c, c2), L2) == L0 : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(c, c2), L2), Nat.add(c, Nat.add(c2, L2)), L0, Arr.C4.Nat.add_assoc(c, c2, L2),
    Equal.trans(Nat, Nat.add(c, Nat.add(c2, L2)), Nat.add(c, L), L0, Equal.cong(Nat, Nat, t => Nat.add(c, t), Nat.add(c2, L2), L, h1), hA))

# Exported: a Huffman slice's reader: k symbols took c2 <= 48 k bits of a
# budget b (6 k + 16 <= b) with b + P <= NG <= E: the reader is still
# before NG
def HPQ(+rs: List<&2, U32>, +E: Nat, +r: Hb.RS, +r2: Hb.RS, +NG: Nat, +b: Nat, +k: Nat, +c2: Nat, +h1: {Nat.add(c2, S.blen(Hb.rview(rs, E, r2))) == S.blen(Hb.rview(rs, E, r)) : Nat}, +h2: {Nat.is_lt(c2, 1n+Fm.N48(k)) == True{} : Bool}, +h3: {Nat.is_lt(Nat.add(Nat.mul(k, 6n), 16n), 1n+b) == True{} : Bool}, +h4: {Nat.is_lt(Nat.add(b, Hb.rP(r)), 1n+NG) == True{} : Bool}, +h5: {Nat.is_lt(NG, 1n+E) == True{} : Bool}, +hC: {Nat.is_lt(Hb.rC(r2), 33n) == True{} : Bool}) -> {Nat.is_lt(Hb.rP(r2), 1n+NG) == True{} : Bool}:
  +P = Hb.rP(r)
  +L = S.blen(Hb.rview(rs, E, r))
  +L2 = S.blen(Hb.rview(rs, E, r2))
  +X = Nat.mul(Nat.sub(E, NG), 8n)
  +Y = Nat.mul(Nat.sub(E, Hb.rP(r2)), 8n)
  +s1 : {Nat.is_lt(Nat.add(c2, 128n), 1n+Nat.mul(b, 8n)) == True{} : Bool} = Nt.le.trans(Nat.add(c2, 128n), Nat.add(Fm.N48(k), 128n), Nat.mul(b, 8n), Nt.add.le.l(c2, Fm.N48(k), 128n, h2), K48(k, b, h3))
  +h4c : {Nat.is_lt(Nat.add(P, b), 1n+NG) == True{} : Bool} = Nt.le.rw(Nat.add(P, b), Nat.add(b, P), NG, Arr.C4.Nat.add_comm(P, b), h4)
  +s4 : {Nat.is_lt(b, 1n+Nat.sub(NG, P)) == True{} : Bool} = SUBR(P, NG, b, h4c)
  +hPN : {Nat.is_lt(P, 1n+NG) == True{} : Bool} = Nt.le.trans(P, Nat.add(b, P), NG, Nt.le.addl(b, P), h4)
  +e3 : {Nat.mul(Nat.sub(E, P), 8n) == Nat.add(X, Nat.mul(Nat.sub(NG, P), 8n)) : Nat} = Equal.trans(Nat, Nat.mul(Nat.sub(E, P), 8n), Nat.mul(Nat.add(Nat.sub(E, NG), Nat.sub(NG, P)), 8n), Nat.add(X, Nat.mul(Nat.sub(NG, P), 8n)),
    Equal.cong(Nat, Nat, t => Nat.mul(t, 8n), Nat.sub(E, P), Nat.add(Nat.sub(E, NG), Nat.sub(NG, P)), Equal.sym(Nat, Nat.add(Nat.sub(E, NG), Nat.sub(NG, P)), Nat.sub(E, P), Fwk.ADDSUB(P, NG, E, hPN, h5))),
    Fwk.MD8(Nat.sub(E, NG), Nat.sub(NG, P)))
  +a1 : {Nat.is_lt(Nat.add(X, Nat.add(c2, 128n)), 1n+Nat.add(X, Nat.mul(Nat.sub(NG, P), 8n))) == True{} : Bool} = Nt.add.le.r(X, Nat.add(c2, 128n), Nat.mul(Nat.sub(NG, P), 8n), Nt.le.trans(Nat.add(c2, 128n), Nat.mul(b, 8n), Nat.mul(Nat.sub(NG, P), 8n), s1, Fwk.MR8(b, Nat.sub(NG, P), s4)))
  +a2 : {Nat.is_lt(Nat.add(X, Nat.add(c2, 128n)), 1n+L) == True{} : Bool} = Nt.le.trans(Nat.add(X, Nat.add(c2, 128n)), Nat.mul(Nat.sub(E, P), 8n), L, Nt.le.rwb(Nat.add(X, Nat.add(c2, 128n)), Nat.add(X, Nat.mul(Nat.sub(NG, P), 8n)), Nat.mul(Nat.sub(E, P), 8n), Equal.sym(Nat, Nat.mul(Nat.sub(E, P), 8n), Nat.add(X, Nat.mul(Nat.sub(NG, P), 8n)), e3), a1), Fwk.V8(rs, E, r))
  +e4 : {Nat.add(X, Nat.add(c2, 128n)) == Nat.add(c2, Nat.add(X, 128n)) : Nat} = Equal.trans(Nat, Nat.add(X, Nat.add(c2, 128n)), Nat.add(Nat.add(X, c2), 128n), Nat.add(c2, Nat.add(X, 128n)), Equal.sym(Nat, Nat.add(Nat.add(X, c2), 128n), Nat.add(X, Nat.add(c2, 128n)), Arr.C4.Nat.add_assoc(X, c2, 128n)),
    Equal.trans(Nat, Nat.add(Nat.add(X, c2), 128n), Nat.add(Nat.add(c2, X), 128n), Nat.add(c2, Nat.add(X, 128n)), Equal.cong(Nat, Nat, t => Nat.add(t, 128n), Nat.add(X, c2), Nat.add(c2, X), Arr.C4.Nat.add_comm(X, c2)), Arr.C4.Nat.add_assoc(c2, X, 128n)))
  +a3 : {Nat.is_lt(Nat.add(c2, Nat.add(X, 128n)), 1n+Nat.add(c2, L2)) == True{} : Bool} = Nt.le.rw(Nat.add(c2, Nat.add(X, 128n)), Nat.add(X, Nat.add(c2, 128n)), Nat.add(c2, L2), Equal.sym(Nat, Nat.add(X, Nat.add(c2, 128n)), Nat.add(c2, Nat.add(X, 128n)), e4), Nt.le.rwb(Nat.add(X, Nat.add(c2, 128n)), L, Nat.add(c2, L2), Equal.sym(Nat, Nat.add(c2, L2), L, h1), a2))
  +a4 : {Nat.is_lt(Nat.add(X, 128n), 1n+L2) == True{} : Bool} = CAN(c2, Nat.add(X, 128n), L2, a3)
  +a5 : {Nat.is_lt(L2, 1n+Nat.add(32n, Y)) == True{} : Bool} = Nt.le.rw(L2, Nat.add(Hb.rC(r2), Y), Nat.add(32n, Y), Fwk.VLR(rs, E, r2), Nt.add.le.l(Hb.rC(r2), 32n, Y, hC))
  +e6 : {Nat.add(X, 128n) == Nat.add(32n, Nat.add(X, 96n)) : Nat} = Equal.trans(Nat, Nat.add(X, 128n), Nat.add(128n, X), Nat.add(32n, Nat.add(X, 96n)), Arr.C4.Nat.add_comm(X, 128n), Equal.cong(Nat, Nat, t => Nat.add(32n, t), Nat.add(96n, X), Nat.add(X, 96n), Arr.C4.Nat.add_comm(96n, X)))
  +a6 : {Nat.is_lt(Nat.add(X, 96n), 1n+Y) == True{} : Bool} = CAN(32n, Nat.add(X, 96n), Y, Nt.le.rw(Nat.add(32n, Nat.add(X, 96n)), Nat.add(X, 128n), Nat.add(32n, Y), Equal.sym(Nat, Nat.add(X, 128n), Nat.add(32n, Nat.add(X, 96n)), e6), Nt.le.trans(Nat.add(X, 128n), L2, Nat.add(32n, Y), a4, a5)))
  +l96 : {Nat.is_lt(X, Nat.add(X, 96n)) == True{} : Bool} = Nt.lt.rw(X, X, Nat.add(X, 96n), {==}, Equal.trans(Bool, Nat.is_lt(X, Nat.add(X, 96n)), Nat.is_lt(X, Nat.add(96n, X)), True{}, Equal.cong(Nat, Bool, t => Nat.is_lt(X, t), Nat.add(X, 96n), Nat.add(96n, X), Arr.C4.Nat.add_comm(X, 96n)), Nt.le.addl(95n, X)))
  +a7 : {Nat.is_lt(X, Y) == True{} : Bool} = Nt.lt.le(Nat.add(X, 96n), X, Y, l96, a6)
  +a8 : {Nat.is_lt(Nat.sub(E, NG), Nat.sub(E, Hb.rP(r2))) == True{} : Bool} = MCL(Nat.sub(E, NG), Nat.sub(E, Hb.rP(r2)), 8n, a7)
  Nt.lt.le1(Hb.rP(r2), NG, Fwk.SBL(E, Hb.rP(r2), NG, Nt.le.flip(1n+Nat.sub(E, NG), Nat.sub(E, Hb.rP(r2)), a8)))

# Exported: a stored copy of M bytes from a reader at P (bits C) to a
# plain one at P + M <= E: it took C + 8 M bits
def SVA(+rs: List<&2, U32>, +E: Nat, +r: Hb.RS, +ip: U32, +M: Nat, +h: {Nat.is_lt(Nat.add(Hb.rP(r), M), 1n+E) == True{} : Bool}) -> {Nat.add(Nat.add(Hb.rC(r), Nat.mul(M, 8n)), S.blen(Hb.rview(rs, E, Hb.RS{ip, 0, 0, Nat.add(Hb.rP(r), M), 0n}))) == S.blen(Hb.rview(rs, E, r)) : Nat}:
  +P = Hb.rP(r)
  +C = Hb.rC(r)
  +Z = Nat.mul(Nat.sub(E, Nat.add(P, M)), 8n)
  +e1 : {Nat.sub(E, P) == Nat.add(Nat.sub(E, Nat.add(P, M)), M) : Nat} = Equal.trans(Nat, Nat.sub(E, P), Nat.add(Nat.sub(E, Nat.add(P, M)), Nat.sub(Nat.add(P, M), P)), Nat.add(Nat.sub(E, Nat.add(P, M)), M),
    Equal.sym(Nat, Nat.add(Nat.sub(E, Nat.add(P, M)), Nat.sub(Nat.add(P, M), P)), Nat.sub(E, P), Fwk.ADDSUB(P, Nat.add(P, M), E, Nt.le.addr(P, M), h)),
    Equal.cong(Nat, Nat, t => Nat.add(Nat.sub(E, Nat.add(P, M)), t), Nat.sub(Nat.add(P, M), P), M, SUBK(P, M)))
  +e2 : {Nat.mul(Nat.sub(E, P), 8n) == Nat.add(Z, Nat.mul(M, 8n)) : Nat} = Equal.trans(Nat, Nat.mul(Nat.sub(E, P), 8n), Nat.mul(Nat.add(Nat.sub(E, Nat.add(P, M)), M), 8n), Nat.add(Z, Nat.mul(M, 8n)), Equal.cong(Nat, Nat, t => Nat.mul(t, 8n), Nat.sub(E, P), Nat.add(Nat.sub(E, Nat.add(P, M)), M), e1), Fwk.MD8(Nat.sub(E, Nat.add(P, M)), M))
  +e3 : {Nat.add(Nat.add(C, Nat.mul(M, 8n)), Z) == Nat.add(C, Nat.add(Z, Nat.mul(M, 8n))) : Nat} = Equal.trans(Nat, Nat.add(Nat.add(C, Nat.mul(M, 8n)), Z), Nat.add(C, Nat.add(Nat.mul(M, 8n), Z)), Nat.add(C, Nat.add(Z, Nat.mul(M, 8n))), Arr.C4.Nat.add_assoc(C, Nat.mul(M, 8n), Z), Equal.cong(Nat, Nat, t => Nat.add(C, t), Nat.add(Nat.mul(M, 8n), Z), Nat.add(Z, Nat.mul(M, 8n)), Arr.C4.Nat.add_comm(Nat.mul(M, 8n), Z)))
  Equal.trans(Nat, Nat.add(Nat.add(C, Nat.mul(M, 8n)), S.blen(Hb.rview(rs, E, Hb.RS{ip, 0, 0, Nat.add(Hb.rP(r), M), 0n}))), Nat.add(Nat.add(C, Nat.mul(M, 8n)), Z), S.blen(Hb.rview(rs, E, r)), Equal.cong(Nat, Nat, t => Nat.add(Nat.add(C, Nat.mul(M, 8n)), t), S.blen(Hb.rview(rs, E, Hb.RS{ip, 0, 0, Nat.add(Hb.rP(r), M), 0n})), Z, Fwk.VLR(rs, E, Hb.RS{ip, 0, 0, Nat.add(Hb.rP(r), M), 0n})),
    Equal.trans(Nat, Nat.add(Nat.add(C, Nat.mul(M, 8n)), Z), Nat.add(C, Nat.add(Z, Nat.mul(M, 8n))), S.blen(Hb.rview(rs, E, r)), e3,
    Equal.trans(Nat, Nat.add(C, Nat.add(Z, Nat.mul(M, 8n))), Nat.add(C, Nat.mul(Nat.sub(E, P), 8n)), S.blen(Hb.rview(rs, E, r)), Equal.cong(Nat, Nat, t => Nat.add(C, t), Nat.add(Z, Nat.mul(M, 8n)), Nat.mul(Nat.sub(E, P), 8n), Equal.sym(Nat, Nat.mul(Nat.sub(E, P), 8n), Nat.add(Z, Nat.mul(M, 8n)), e2)),
      Equal.sym(Nat, S.blen(Hb.rview(rs, E, r)), Nat.add(C, Nat.mul(Nat.sub(E, P), 8n)), Fwk.VLR(rs, E, r)))))
