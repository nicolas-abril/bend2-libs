# Step 5 of PROOF-PLAN.md's "Streaming", the drive step's last case: the
# input short (KI, not at the input's end). dw_fill slides the input
# window to the reader's word (sw = rpos & ~3 bytes, S = to_nat sw) and
# fills it on from z with K bytes (as many as fit in cin - 17 or are
# left); the reader moves back by sw (ssh). The window's start and end in
# z and the bytes left are U64s (wu64.bend: z of any size below 2^64 = W). DSI: the drive's next state is
# a live snapshot over win(z, I + S, N - S + K); INV.F: the invariant
# holds there (the reader reads at the same input byte I + P); the
# arithmetic facts (F.*) give the new window's bounds and K >= 1 (a fill
# always adds input: fewer than 1024 bytes past the reader, We.kin, and
# cin >= 1045).
import Base
import ./spec.bend as S
import ./reader.bend as Rd
import ./hblock.bend as Hb
import ./wmodel.bend as Wm
import ./wout.bend as Wo
import ./wput.bend as Wp
import ./wrun.bend as Wr
import ./whuf.bend as Wh
import ./wstep.bend as Ws
import ./wdrv.bend as Wdr
import ./outcopy.bend as Oc
import ./outbuf.bend as Ob
import ./hb1.bend as Hb1
import ./weof.bend as We
import ../wdrive.bend as Wd
import ../../u64/u64.bend as U64
import ./wu64.bend as Wu
import ../deflate.bend as D
import ../window.bend as W
import ../../byte-words/lists.bend as BL
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/divmod.bend as DM

# dw_fill's values
# ----------------

# the slide: the reader's byte, low 2 bits cleared
def fsw(+b: U32) -> U32:
  (b .&. 4294967292 : U32)

# the bytes kept
def fn1(+n: U32, +b: U32) -> U32:
  (n - fsw(b) : U32)

# the window's new start
def fi1(+inb: U32, +b: U32) -> U32:
  (inb + fsw(b) : U32)

# wdrive's window start, a U64
def gi1(+inb: U64.U64, +b: U32) -> U64.U64:
  U64.add_u32(inb, fsw(b))

# the window's end after the slide: where the fill reads z from
def goff(+inb: U64.U64, +n: U32, +b: U32) -> U64.U64:
  U64.add_u32(gi1(inb, b), fn1(n, b))

# the bytes filled (zn: z's length)
def fk(+zn: U64.U64, +inb: U64.U64, +n: U32, +b: U32, +cin: U32) -> U32:
  U64.clamp(U64.sub_sat(zn, goff(inb, n, b)), (cin - 17 - fn1(n, b) : U32))

# the reader moved back by sw bytes (S = to_nat sw)
def rsh(+r: Hb.RS, +sw: U32, +S: Nat) -> Hb.RS:
  Hb.RS{(Hb.rpos(r) - sw : U32), Hb.rbuf(r), Hb.rcnt(r), Nat.sub(Hb.rP(r), S), Hb.rC(r)}

def ssh(+s: Ws.Sp, +sw: U32, +S: Nat) -> Ws.Sp:
  match s:
    case Ws.SH{+r, +o, +fs, +ps, +last}:
      Ws.SH{rsh(r, sw, S), o, fs, ps, last}
    case Ws.SU{+r, +l1, +l2, +ts, +fin, +o, +fs, +ps, +dl1, +Lt1, +nU1, +dl2, +Lt2, +nU2}:
      Ws.SU{rsh(r, sw, S), l1, l2, ts, fin, o, fs, ps, dl1, Lt1, nU1, dl2, Lt2, nU2}
    case Ws.SS{+p, +P, +bs, +fin, +o, +fs, +ps, +left}:
      Ws.SS{(p - sw : U32), Nat.sub(P, S), bs, fin, o, fs, ps, left}
    case Ws.SE{+r, +o, +ps}:
      Ws.SE{rsh(r, sw, S), o, ps}

# The unfolding
# -------------

# Exported: the input short, the drive slides and fills its input window
def DSI0(+d: Nat, +R: List<&2, U32>, +n: U32, +e: Nat, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +inb: U64.U64, +zs: List<&2, U32>, +zn: U64.U64, +cin: U32, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Wd.Wv>)
    -> {Wd.dw_after(Ws.wz(d, R, n, e, os, pos, s, Ws.KI{}), inb, False{}, zs, zn, cin, ss, base, acc) == Wd.DQ{W.Wz{D.Br{Wd.put_bytes(List.take(&2, U32, List.drop(&2, U32, zs, U64.to_nat(goff(inb, n, Hb.rpos(Ws.srd(s))))), U32.to_nat(fk(zn, inb, n, Hb.rpos(Ws.srd(s)), cin))), W.shift(Arr.AR.toArr(Pk.packr(d, R)), fsw(Hb.rpos(Ws.srd(s))), n), fn1(n, Hb.rpos(Ws.srd(s)))), (Hb.rpos(Ws.srd(s)) - fsw(Hb.rpos(Ws.srd(s))) : U32), (fn1(n, Hb.rpos(Ws.srd(s))) + fk(zn, inb, n, Hb.rpos(Ws.srd(s)), cin) : U32), Hb.rbuf(Ws.srd(s)), Hb.rcnt(Ws.srd(s))}, Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.sph(s), Ws.slast(s)}, gi1(inb, Hb.rpos(Ws.srd(s))), U64.eq(U64.add_u32(goff(inb, n, Hb.rpos(Ws.srd(s))), fk(zn, inb, n, Hb.rpos(Ws.srd(s)), cin)), zn), ss, base, acc} : Wd.Ds}:
  {==}

# Exported: a live snapshot moved back is the decoder's state dw_fill builds
def WZS(+d: Nat, +rs: List<&2, U32>, +n: U32, +e: Nat, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +sw: U32, +S: Nat)
    -> {Ws.wz(d, rs, n, e, os, pos, ssh(s, sw, S), Ws.KL{}) == W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), (Hb.rpos(Ws.srd(s)) - sw : U32), n, Hb.rbuf(Ws.srd(s)), Hb.rcnt(Ws.srd(s))}, Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.sph(s), Ws.slast(s)} : W.Wz}:
  match s:
    case Ws.SH{+r, +o, +fs, +ps, +last}:
      {==}
    case Ws.SU{+r, +l1, +l2, +ts, +fin, +o, +fs, +ps, +dl1, +Lt1, +nU1, +dl2, +Lt2, +nU2}:
      {==}
    case Ws.SS{+p, +P, +bs, +fin, +o, +fs, +ps, +left}:
      {==}
    case Ws.SE{+r, +o, +ps}:
      {==}

# Exported: the moved reader is srd's moved back
def SRD(+s: Ws.Sp, +sw: U32, +S: Nat) -> {Ws.srd(ssh(s, sw, S)) == rsh(Ws.srd(s), sw, S) : Hb.RS}:
  match s:
    case Ws.SH{+r, +o, +fs, +ps, +last}:
      {==}
    case Ws.SU{+r, +l1, +l2, +ts, +fin, +o, +fs, +ps, +dl1, +Lt1, +nU1, +dl2, +Lt2, +nU2}:
      {==}
    case Ws.SS{+p, +P, +bs, +fin, +o, +fs, +ps, +left}:
      {==}
    case Ws.SE{+r, +o, +ps}:
      {==}

# Nat facts
# ---------

# x below 4 q4(x) + 4
def Q4U(x: Nat) -> {Nat.is_lt(x, 4n+Nat.double(Nat.double(Pk.q4(x)))) == True{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n+(+k):
      Q4U(k)

def SSUB(a: Nat, b: Nat, +c: Nat) -> {Nat.sub(Nat.sub(a, b), c) == Nat.sub(a, Nat.add(b, c)) : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+(+q):
      {==}
    case 1n+(+p) 0n:
      {==}
    case 1n+(+p) 1n+(+q):
      SSUB(p, q, c)

# a at least b + c: a - b at least c
def SUBLE(a: Nat, b: Nat, +c: Nat, +h: {Nat.is_lt(a, Nat.add(b, c)) == False{} : Bool}) -> {Nat.is_lt(Nat.sub(a, b), c) == False{} : Bool}:
  match a b:
    case 0n 0n:
      h
    case 0n 1n+(+q):
      Arr.C1.Bool.clash.tf({Nat.is_lt(0n, c) == False{} : Bool}, h)
    case 1n+(+p) 0n:
      h
    case 1n+(+p) 1n+(+q):
      SUBLE(p, q, c, h)

# N below S + K, S at most N: N - S below K
def SUBLT(N: Nat, S: Nat, +K: Nat, +hS: {Nat.is_lt(N, S) == False{} : Bool}, +h: {Nat.is_lt(N, Nat.add(S, K)) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(N, S), K) == True{} : Bool}:
  match N S:
    case 0n 0n:
      h
    case 0n 1n+(+q):
      Arr.C1.Bool.clash.tf({Nat.is_lt(0n, K) == True{} : Bool}, hS)
    case 1n+(+p) 0n:
      h
    case 1n+(+p) 1n+(+q):
      SUBLT(p, q, K, hS, h)

# P at most N: P - S at most N - S
def SUBM(P: Nat, N: Nat, S: Nat, +h: {Nat.is_lt(N, P) == False{} : Bool}) -> {Nat.is_lt(Nat.sub(N, S), Nat.sub(P, S)) == False{} : Bool}:
  match P N S:
    case 0n m t:
      Nt.lt0(Nat.sub(m, t))
    case 1n+(+p) 0n t:
      Arr.C1.Bool.clash.tf({Nat.is_lt(Nat.sub(0n, t), Nat.sub(1n+p, t)) == False{} : Bool}, h)
    case 1n+(+p) 1n+(+m) 0n:
      h
    case 1n+(+p) 1n+(+m) 1n+(+t):
      SUBM(p, m, t, h)

# a at most b, not equal: a below b
def NEQLT(a: Nat, b: Nat, +h1: {Nat.is_lt(b, a) == False{} : Bool}, +h2: {Nat.is_eq(a, b) == False{} : Bool}) -> {Nat.is_lt(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(0n, 0n) == True{} : Bool}, h2)
    case 0n 1n+(+q):
      {==}
    case 1n+(+p) 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(1n+p, 0n) == True{} : Bool}, h1)
    case 1n+(+p) 1n+(+q):
      NEQLT(p, q, h1, h2)

# rewriting under is_lt
def RWL(+x: Nat, +y: Nat, +B: Nat, +c: Bool, +e: {x == y : Nat}, +h: {Nat.is_lt(y, B) == c : Bool}) -> {Nat.is_lt(x, B) == c : Bool}:
  Equal.trans(Bool, Nat.is_lt(x, B), Nat.is_lt(y, B), c, Equal.cong(Nat, Bool, v => Nat.is_lt(v, B), x, y, e), h)

def RWR(+A: Nat, +x: Nat, +y: Nat, +c: Bool, +e: {x == y : Nat}, +h: {Nat.is_lt(A, y) == c : Bool}) -> {Nat.is_lt(A, x) == c : Bool}:
  Equal.trans(Bool, Nat.is_lt(A, x), Nat.is_lt(A, y), c, Equal.cong(Nat, Bool, v => Nat.is_lt(A, v), x, y, e), h)

# X + Y at most A: X at most A
def GEX(+A: Nat, +X: Nat, +Y: Nat, +h: {Nat.is_lt(A, Nat.add(X, Y)) == False{} : Bool}) -> {Nat.is_lt(A, X) == False{} : Bool}:
  Nt.le.nlt(X, A, Nt.le.trans(X, Nat.add(X, Y), A, Nt.le.addr(X, Y), Nt.nlt.le(Nat.add(X, Y), A, h)))

# (I + S) + (N - S) is I + N, S at most N
def E1(+I: Nat, +S: Nat, +N: Nat, +h: {Nat.is_lt(N, S) == False{} : Bool}) -> {Nat.add(Nat.add(I, S), Nat.sub(N, S)) == Nat.add(I, N) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(I, S), Nat.sub(N, S)), Nat.add(I, Nat.add(S, Nat.sub(N, S))), Nat.add(I, N), Arr.C4.Nat.add_assoc(I, S, Nat.sub(N, S)),
    Equal.cong(Nat, Nat, v => Nat.add(I, v), Nat.add(S, Nat.sub(N, S)), N, DM.add_sub(S, N, h)))

# U32 facts
# ---------

def ueqn(+a: U32, +b: U32) -> {U32.is_eq(a, b) == Nat.is_eq(U32.to_nat(a), U32.to_nat(b)) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), U32.cmp(a, b), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), Equal.sym(Cmp, Nat.cmp(U32.to_nat(a), U32.to_nat(b)), U32.cmp(a, b), Arr.BP.U.cmp(a, b)))

def UADD(+a: U32, +b: U32, +A: Nat, +B: Nat, +ha: {U32.to_nat(a) == A : Nat}, +hb: {U32.to_nat(b) == B : Nat}, +h: {Nat.is_lt(Nat.add(A, B), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {U32.to_nat((a + b : U32)) == Nat.add(A, B) : Nat}:
  +e = Nt.uaeq(a, b, A, B, ha, hb)
  Equal.trans(Nat, U32.to_nat((a + b : U32)), Nat.add(U32.to_nat(a), U32.to_nat(b)), Nat.add(A, B), Arr.BP.U.add(a, b, RWL(Nat.add(U32.to_nat(a), U32.to_nat(b)), Nat.add(A, B), Arr.C4.Nat.up(32n, 1n), True{}, e, h)), e)

def USUB(+a: U32, +x: U32, +A: Nat, +X: Nat, +ha: {U32.to_nat(a) == A : Nat}, +hx: {U32.to_nat(x) == X : Nat}, +h: {Nat.is_lt(A, X) == False{} : Bool}) -> {U32.to_nat((a - x : U32)) == Nat.sub(A, X) : Nat}:
  +e = Equal.trans(Nat, Nat.sub(U32.to_nat(a), U32.to_nat(x)), Nat.sub(A, U32.to_nat(x)), Nat.sub(A, X), Equal.cong(Nat, Nat, v => Nat.sub(v, U32.to_nat(x)), U32.to_nat(a), A, ha), Equal.cong(Nat, Nat, v => Nat.sub(A, v), U32.to_nat(x), X, hx))
  +h1 = RWL(U32.to_nat(a), A, U32.to_nat(x), False{}, ha, RWR(A, U32.to_nat(x), X, False{}, hx, h))
  Equal.trans(Nat, U32.to_nat((a - x : U32)), Nat.sub(U32.to_nat(a), U32.to_nat(x)), Nat.sub(A, X), Arr.BP.U.sub(a, x, h1), e)

def USUB2(+a: U32, +x: U32, +y: U32, +A: Nat, +X: Nat, +Y: Nat, +ha: {U32.to_nat(a) == A : Nat}, +hx: {U32.to_nat(x) == X : Nat}, +hy: {U32.to_nat(y) == Y : Nat}, +h: {Nat.is_lt(A, Nat.add(X, Y)) == False{} : Bool}) -> {U32.to_nat((a - x - y : U32)) == Nat.sub(A, Nat.add(X, Y)) : Nat}:
  +e1 = USUB(a, x, A, X, ha, hx, GEX(A, X, Y, h))
  Equal.trans(Nat, U32.to_nat((a - x - y : U32)), Nat.sub(Nat.sub(A, X), Y), Nat.sub(A, Nat.add(X, Y)), USUB((a - x : U32), y, Nat.sub(A, X), Y, e1, hy, SUBLE(A, X, Y, h)), SSUB(A, X, Y))

# The fill's numbers
# ------------------

# the slide, the bytes filled (as Nats)
def bS(+b: U32) -> Nat:
  U32.to_nat(fsw(b))

def bK(+zn: U64.U64, +inb: U64.U64, +n: U32, +b: U32, +cin: U32) -> Nat:
  U32.to_nat(fk(zn, inb, n, b, cin))

# the slide is 4 q4(P) for the reader at P
def F.S0(+b: U32, +P: Nat, +hb: {U32.to_nat(b) == P : Nat}) -> {bS(b) == Nat.double(Nat.double(Pk.q4(P))) : Nat}:
  Equal.trans(Nat, U32.to_nat(U32.and(b, 4294967292)), Ob.dd(U32.to_nat(U32.shrn(b, 2n))), Ob.dd(Pk.q4(P)), Oc.andm3(b),
    Equal.trans(Nat, Ob.dd(U32.to_nat(U32.shrn(b, 2n))), Ob.dd(Pk.q4(U32.to_nat(b))), Ob.dd(Pk.q4(P)), Equal.cong(Nat, Nat, v => Ob.dd(v), U32.to_nat(U32.shrn(b, 2n)), Pk.q4(U32.to_nat(b)), Pk.idx.q(b)),
      Equal.cong(Nat, Nat, v => Ob.dd(Pk.q4(v)), U32.to_nat(b), P, hb)))

# S at most P, P below S + 4
def F.SP(+b: U32, +P: Nat, +hb: {U32.to_nat(b) == P : Nat}) -> {Nat.is_lt(bS(b), 1n+P) == True{} : Bool}:
  RWL(bS(b), Nat.double(Nat.double(Pk.q4(P))), 1n+P, True{}, F.S0(b, P, hb), Wdr.QLE(P))

def F.PS(+b: U32, +P: Nat, +hb: {U32.to_nat(b) == P : Nat}) -> {Nat.is_lt(P, 4n+bS(b)) == True{} : Bool}:
  RWR(P, 4n+bS(b), 4n+Nat.double(Nat.double(Pk.q4(P))), True{}, Equal.cong(Nat, Nat, v => 4n+v, bS(b), Nat.double(Nat.double(Pk.q4(P))), F.S0(b, P, hb)), Q4U(P))

def F.PNS(+b: U32, +P: Nat, +hb: {U32.to_nat(b) == P : Nat}) -> {Nat.is_lt(P, bS(b)) == False{} : Bool}:
  Nt.le.nlt(bS(b), P, F.SP(b, P, hb))

# S at most N (the reader within the window: P at most N)
def F.SN(+b: U32, +P: Nat, +N: Nat, +hb: {U32.to_nat(b) == P : Nat}, +hP: {Nat.is_lt(N, P) == False{} : Bool}) -> {Nat.is_lt(N, bS(b)) == False{} : Bool}:
  Nt.le.nlt(bS(b), N, Nt.le.trans(bS(b), P, N, F.SP(b, P, hb), Nt.nlt.le(P, N, hP)))

def F.n1(+n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +b: U32, +P: Nat, +hb: {U32.to_nat(b) == P : Nat}, +hP: {Nat.is_lt(N, P) == False{} : Bool}) -> {U32.to_nat(fn1(n, b)) == Nat.sub(N, bS(b)) : Nat}:
  USUB(n, fsw(b), N, bS(b), hn, {==}, F.SN(b, P, N, hb, hP))

def F.rp(+b: U32, +P: Nat, +hb: {U32.to_nat(b) == P : Nat}) -> {U32.to_nat((b - fsw(b) : U32)) == Nat.sub(P, bS(b)) : Nat}:
  USUB(b, fsw(b), P, bS(b), hb, {==}, F.PNS(b, P, hb))

def F.zU(+z: List<&2, U32>, +hz64: {Nat.is_lt(Nat.add(Pk.lenn(z), 64n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(z), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  Nt.lelt(Pk.lenn(z), Nat.add(Pk.lenn(z), 64n), Arr.C4.Nat.up(32n, 1n), Nt.le.addr(Pk.lenn(z), 64n), hz64)

# I + N below 2^32
def F.INU(+z: List<&2, U32>, +I: Nat, +N: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hz64: {Nat.is_lt(Nat.add(Pk.lenn(z), 64n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(I, N), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  Nt.lelt(Nat.add(I, N), Pk.lenn(z), Arr.C4.Nat.up(32n, 1n), Nt.nlt.le(Nat.add(I, N), Pk.lenn(z), hzI), F.zU(z, hz64))

def F.i1(+z: List<&2, U32>, +I: Nat, +N: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hz64: {Nat.is_lt(Nat.add(Pk.lenn(z), 64n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool},
    +inb: U32, +hi: {U32.to_nat(inb) == I : Nat}, +b: U32, +P: Nat, +hb: {U32.to_nat(b) == P : Nat}, +hP: {Nat.is_lt(N, P) == False{} : Bool}) -> {U32.to_nat(fi1(inb, b)) == Nat.add(I, bS(b)) : Nat}:
  UADD(inb, fsw(b), I, bS(b), hi, {==}, Nt.lelt(Nat.add(I, bS(b)), Nat.add(I, N), Arr.C4.Nat.up(32n, 1n), Nt.add.le.r(I, bS(b), N, Nt.nlt.le(bS(b), N, F.SN(b, P, N, hb, hP))), F.INU(z, I, N, hzI, hz64)))

def F.ix(+z: List<&2, U32>, +I: Nat, +N: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hz64: {Nat.is_lt(Nat.add(Pk.lenn(z), 64n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool},
    +inb: U32, +hi: {U32.to_nat(inb) == I : Nat}, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +b: U32, +P: Nat, +hb: {U32.to_nat(b) == P : Nat}, +hP: {Nat.is_lt(N, P) == False{} : Bool})
    -> {U32.to_nat((fi1(inb, b) + fn1(n, b) : U32)) == Nat.add(Nat.add(I, bS(b)), Nat.sub(N, bS(b))) : Nat}:
  UADD(fi1(inb, b), fn1(n, b), Nat.add(I, bS(b)), Nat.sub(N, bS(b)), F.i1(z, I, N, hzI, hz64, inb, hi, b, P, hb, hP), F.n1(n, N, hn, b, P, hb, hP),
    RWL(Nat.add(Nat.add(I, bS(b)), Nat.sub(N, bS(b))), Nat.add(I, N), Arr.C4.Nat.up(32n, 1n), True{}, E1(I, bS(b), N, F.SN(b, P, N, hb, hP)), F.INU(z, I, N, hzI, hz64)))

# The fill's facts (z, I, N the window before; the reader at P <= N, fewer
# than 1024 bytes before N; 17 + N <= cin = Cn, 1045 <= Cn)
# ------------------

def F.zl(+z: List<&2, U32>, +I: Nat, +N: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == False{} : Bool}, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +hz: {Nat.is_lt(Pk.lenn(z), W) == True{} : Bool}, +inb: U64.U64, +hi: {U64.to_nat(inb) == I : Nat}, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +cin: U32, +Cn: Nat, +hc: {U32.to_nat(cin) == Cn : Nat}, +hC: {Nat.is_lt(Nat.add(17n, N), 1n+Cn) == True{} : Bool}, +hCk: {Nat.is_lt(1045n, 1n+Cn) == True{} : Bool}, +b: U32, +P: Nat, +hb: {U32.to_nat(b) == P : Nat}, +hP: {Nat.is_lt(N, P) == False{} : Bool}, +hK: {Nat.is_lt(Nat.sub(N, P), 1024n) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(z), Nat.add(Nat.add(I, bS(b)), Nat.sub(N, bS(b)))) == False{} : Bool}:
  RWR(Pk.lenn(z), Nat.add(Nat.add(I, bS(b)), Nat.sub(N, bS(b))), Nat.add(I, N), False{}, E1(I, bS(b), N, F.SN(b, P, N, hb, hP)), hzI)

# the window's new start and the fill's offset in z (no wrap: below |z| < W)
def F.gi1(+z: List<&2, U32>, +I: Nat, +N: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == False{} : Bool}, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +hz: {Nat.is_lt(Pk.lenn(z), W) == True{} : Bool}, +inb: U64.U64, +hi: {U64.to_nat(inb) == I : Nat}, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +cin: U32, +Cn: Nat, +hc: {U32.to_nat(cin) == Cn : Nat}, +hC: {Nat.is_lt(Nat.add(17n, N), 1n+Cn) == True{} : Bool}, +hCk: {Nat.is_lt(1045n, 1n+Cn) == True{} : Bool}, +b: U32, +P: Nat, +hb: {U32.to_nat(b) == P : Nat}, +hP: {Nat.is_lt(N, P) == False{} : Bool}, +hK: {Nat.is_lt(Nat.sub(N, P), 1024n) == True{} : Bool}) -> {U64.to_nat(gi1(inb, b)) == Nat.add(I, bS(b)) : Nat}:
  Wu.ADD32(inb, fsw(b), I, hi, W, hW, Nt.lelt(Nat.add(I, bS(b)), Pk.lenn(z), W, Nt.le.trans(Nat.add(I, bS(b)), Nat.add(I, N), Pk.lenn(z), Nt.add.le.r(I, bS(b), N, Nt.nlt.le(bS(b), N, F.SN(b, P, N, hb, hP))), Nt.nlt.le(Nat.add(I, N), Pk.lenn(z), hzI)), hz))

def F.ox(+z: List<&2, U32>, +I: Nat, +N: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == False{} : Bool}, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +hz: {Nat.is_lt(Pk.lenn(z), W) == True{} : Bool}, +inb: U64.U64, +hi: {U64.to_nat(inb) == I : Nat}, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +cin: U32, +Cn: Nat, +hc: {U32.to_nat(cin) == Cn : Nat}, +hC: {Nat.is_lt(Nat.add(17n, N), 1n+Cn) == True{} : Bool}, +hCk: {Nat.is_lt(1045n, 1n+Cn) == True{} : Bool}, +b: U32, +P: Nat, +hb: {U32.to_nat(b) == P : Nat}, +hP: {Nat.is_lt(N, P) == False{} : Bool}, +hK: {Nat.is_lt(Nat.sub(N, P), 1024n) == True{} : Bool}) -> {U64.to_nat(goff(inb, n, b)) == Nat.add(Nat.add(I, bS(b)), Nat.sub(N, bS(b))) : Nat}:
  +eN = Equal.cong(Nat, Nat, v => Nat.add(Nat.add(I, bS(b)), v), U32.to_nat(fn1(n, b)), Nat.sub(N, bS(b)), F.n1(n, N, hn, b, P, hb, hP))
  +hB = RWL(Nat.add(Nat.add(I, bS(b)), U32.to_nat(fn1(n, b))), Nat.add(Nat.add(I, bS(b)), Nat.sub(N, bS(b))), W, True{}, eN, RWL(Nat.add(Nat.add(I, bS(b)), Nat.sub(N, bS(b))), Nat.add(I, N), W, True{}, E1(I, bS(b), N, F.SN(b, P, N, hb, hP)), Nt.lelt(Nat.add(I, N), Pk.lenn(z), W, Nt.nlt.le(Nat.add(I, N), Pk.lenn(z), hzI), hz)))
  Equal.trans(Nat, U64.to_nat(goff(inb, n, b)), Nat.add(Nat.add(I, bS(b)), U32.to_nat(fn1(n, b))), Nat.add(Nat.add(I, bS(b)), Nat.sub(N, bS(b))), Wu.ADD32(gi1(inb, b), fn1(n, b), Nat.add(I, bS(b)), F.gi1(z, I, N, hzI, hE, zn, hzn, W, hW, hz, inb, hi, n, hn, cin, Cn, hc, hC, hCk, b, P, hb, hP, hK), W, hW, hB), eN)

# the bytes left in z past the window
def F.tL(+z: List<&2, U32>, +I: Nat, +N: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == False{} : Bool}, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +hz: {Nat.is_lt(Pk.lenn(z), W) == True{} : Bool}, +inb: U64.U64, +hi: {U64.to_nat(inb) == I : Nat}, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +cin: U32, +Cn: Nat, +hc: {U32.to_nat(cin) == Cn : Nat}, +hC: {Nat.is_lt(Nat.add(17n, N), 1n+Cn) == True{} : Bool}, +hCk: {Nat.is_lt(1045n, 1n+Cn) == True{} : Bool}, +b: U32, +P: Nat, +hb: {U32.to_nat(b) == P : Nat}, +hP: {Nat.is_lt(N, P) == False{} : Bool}, +hK: {Nat.is_lt(Nat.sub(N, P), 1024n) == True{} : Bool}) -> {U64.to_nat(U64.sub_sat(zn, goff(inb, n, b))) == Nat.sub(Pk.lenn(z), Nat.add(Nat.add(I, bS(b)), Nat.sub(N, bS(b)))) : Nat}:
  Wu.SUBS(zn, goff(inb, n, b), Pk.lenn(z), Nat.add(Nat.add(I, bS(b)), Nat.sub(N, bS(b))), hzn, F.ox(z, I, N, hzI, hE, zn, hzn, W, hW, hz, inb, hi, n, hn, cin, Cn, hc, hC, hCk, b, P, hb, hP, hK))

def F.cl(+z: List<&2, U32>, +I: Nat, +N: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == False{} : Bool}, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +hz: {Nat.is_lt(Pk.lenn(z), W) == True{} : Bool}, +inb: U64.U64, +hi: {U64.to_nat(inb) == I : Nat}, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +cin: U32, +Cn: Nat, +hc: {U32.to_nat(cin) == Cn : Nat}, +hC: {Nat.is_lt(Nat.add(17n, N), 1n+Cn) == True{} : Bool}, +hCk: {Nat.is_lt(1045n, 1n+Cn) == True{} : Bool}, +b: U32, +P: Nat, +hb: {U32.to_nat(b) == P : Nat}, +hP: {Nat.is_lt(N, P) == False{} : Bool}, +hK: {Nat.is_lt(Nat.sub(N, P), 1024n) == True{} : Bool}) -> {Nat.is_lt(Cn, Nat.add(17n, Nat.sub(N, bS(b)))) == False{} : Bool}:
  Nt.le.nlt(Nat.add(17n, Nat.sub(N, bS(b))), Cn, Nt.le.trans(Nat.add(17n, Nat.sub(N, bS(b))), Nat.add(17n, N), Cn, Hb1.sub.le(N, bS(b)), hC))

# the room left in the input window
def F.tR(+z: List<&2, U32>, +I: Nat, +N: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == False{} : Bool}, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +hz: {Nat.is_lt(Pk.lenn(z), W) == True{} : Bool}, +inb: U64.U64, +hi: {U64.to_nat(inb) == I : Nat}, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +cin: U32, +Cn: Nat, +hc: {U32.to_nat(cin) == Cn : Nat}, +hC: {Nat.is_lt(Nat.add(17n, N), 1n+Cn) == True{} : Bool}, +hCk: {Nat.is_lt(1045n, 1n+Cn) == True{} : Bool}, +b: U32, +P: Nat, +hb: {U32.to_nat(b) == P : Nat}, +hP: {Nat.is_lt(N, P) == False{} : Bool}, +hK: {Nat.is_lt(Nat.sub(N, P), 1024n) == True{} : Bool}) -> {U32.to_nat((cin - 17 - fn1(n, b) : U32)) == Nat.sub(Cn, Nat.add(17n, Nat.sub(N, bS(b)))) : Nat}:
  USUB2(cin, 17, fn1(n, b), Cn, 17n, Nat.sub(N, bS(b)), hc, {==}, F.n1(n, N, hn, b, P, hb, hP), F.cl(z, I, N, hzI, hE, zn, hzn, W, hW, hz, inb, hi, n, hn, cin, Cn, hc, hC, hCk, b, P, hb, hP, hK))

# the fill: the bytes left or the room, the fewer
def F.eK(+z: List<&2, U32>, +I: Nat, +N: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == False{} : Bool}, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +hz: {Nat.is_lt(Pk.lenn(z), W) == True{} : Bool}, +inb: U64.U64, +hi: {U64.to_nat(inb) == I : Nat}, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +cin: U32, +Cn: Nat, +hc: {U32.to_nat(cin) == Cn : Nat}, +hC: {Nat.is_lt(Nat.add(17n, N), 1n+Cn) == True{} : Bool}, +hCk: {Nat.is_lt(1045n, 1n+Cn) == True{} : Bool}, +b: U32, +P: Nat, +hb: {U32.to_nat(b) == P : Nat}, +hP: {Nat.is_lt(N, P) == False{} : Bool}, +hK: {Nat.is_lt(Nat.sub(N, P), 1024n) == True{} : Bool}) -> {bK(zn, inb, n, b, cin) == Nat.min(Nat.sub(Pk.lenn(z), Nat.add(Nat.add(I, bS(b)), Nat.sub(N, bS(b)))), Nat.sub(Cn, Nat.add(17n, Nat.sub(N, bS(b))))) : Nat}:
  Equal.trans(Nat, bK(zn, inb, n, b, cin), Nat.min(Nat.sub(Pk.lenn(z), Nat.add(Nat.add(I, bS(b)), Nat.sub(N, bS(b)))), U32.to_nat((cin - 17 - fn1(n, b) : U32))), Nat.min(Nat.sub(Pk.lenn(z), Nat.add(Nat.add(I, bS(b)), Nat.sub(N, bS(b)))), Nat.sub(Cn, Nat.add(17n, Nat.sub(N, bS(b))))), Wu.CLAMP(U64.sub_sat(zn, goff(inb, n, b)), (cin - 17 - fn1(n, b) : U32), Nat.sub(Pk.lenn(z), Nat.add(Nat.add(I, bS(b)), Nat.sub(N, bS(b)))), F.tL(z, I, N, hzI, hE, zn, hzn, W, hW, hz, inb, hi, n, hn, cin, Cn, hc, hC, hCk, b, P, hb, hP, hK)),
    Equal.cong(Nat, Nat, v => Nat.min(Nat.sub(Pk.lenn(z), Nat.add(Nat.add(I, bS(b)), Nat.sub(N, bS(b)))), v), U32.to_nat((cin - 17 - fn1(n, b) : U32)), Nat.sub(Cn, Nat.add(17n, Nat.sub(N, bS(b)))), F.tR(z, I, N, hzI, hE, zn, hzn, W, hW, hz, inb, hi, n, hn, cin, Cn, hc, hC, hCk, b, P, hb, hP, hK)))

# Exported: K at most the bytes left and the room
def F.KL(+z: List<&2, U32>, +I: Nat, +N: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == False{} : Bool}, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +hz: {Nat.is_lt(Pk.lenn(z), W) == True{} : Bool}, +inb: U64.U64, +hi: {U64.to_nat(inb) == I : Nat}, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +cin: U32, +Cn: Nat, +hc: {U32.to_nat(cin) == Cn : Nat}, +hC: {Nat.is_lt(Nat.add(17n, N), 1n+Cn) == True{} : Bool}, +hCk: {Nat.is_lt(1045n, 1n+Cn) == True{} : Bool}, +b: U32, +P: Nat, +hb: {U32.to_nat(b) == P : Nat}, +hP: {Nat.is_lt(N, P) == False{} : Bool}, +hK: {Nat.is_lt(Nat.sub(N, P), 1024n) == True{} : Bool}) -> {Nat.is_lt(bK(zn, inb, n, b, cin), 1n+Nat.sub(Pk.lenn(z), Nat.add(Nat.add(I, bS(b)), Nat.sub(N, bS(b))))) == True{} : Bool}:
  RWL(bK(zn, inb, n, b, cin), Nat.min(Nat.sub(Pk.lenn(z), Nat.add(Nat.add(I, bS(b)), Nat.sub(N, bS(b)))), Nat.sub(Cn, Nat.add(17n, Nat.sub(N, bS(b))))), 1n+Nat.sub(Pk.lenn(z), Nat.add(Nat.add(I, bS(b)), Nat.sub(N, bS(b)))), True{}, F.eK(z, I, N, hzI, hE, zn, hzn, W, hW, hz, inb, hi, n, hn, cin, Cn, hc, hC, hCk, b, P, hb, hP, hK), Wu.MINA(Nat.sub(Pk.lenn(z), Nat.add(Nat.add(I, bS(b)), Nat.sub(N, bS(b)))), Nat.sub(Cn, Nat.add(17n, Nat.sub(N, bS(b))))))

def F.KR(+z: List<&2, U32>, +I: Nat, +N: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == False{} : Bool}, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +hz: {Nat.is_lt(Pk.lenn(z), W) == True{} : Bool}, +inb: U64.U64, +hi: {U64.to_nat(inb) == I : Nat}, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +cin: U32, +Cn: Nat, +hc: {U32.to_nat(cin) == Cn : Nat}, +hC: {Nat.is_lt(Nat.add(17n, N), 1n+Cn) == True{} : Bool}, +hCk: {Nat.is_lt(1045n, 1n+Cn) == True{} : Bool}, +b: U32, +P: Nat, +hb: {U32.to_nat(b) == P : Nat}, +hP: {Nat.is_lt(N, P) == False{} : Bool}, +hK: {Nat.is_lt(Nat.sub(N, P), 1024n) == True{} : Bool}) -> {Nat.is_lt(bK(zn, inb, n, b, cin), 1n+Nat.sub(Cn, Nat.add(17n, Nat.sub(N, bS(b))))) == True{} : Bool}:
  RWL(bK(zn, inb, n, b, cin), Nat.min(Nat.sub(Pk.lenn(z), Nat.add(Nat.add(I, bS(b)), Nat.sub(N, bS(b)))), Nat.sub(Cn, Nat.add(17n, Nat.sub(N, bS(b))))), 1n+Nat.sub(Cn, Nat.add(17n, Nat.sub(N, bS(b)))), True{}, F.eK(z, I, N, hzI, hE, zn, hzn, W, hW, hz, inb, hi, n, hn, cin, Cn, hc, hC, hCk, b, P, hb, hP, hK), Wu.MINB(Nat.sub(Pk.lenn(z), Nat.add(Nat.add(I, bS(b)), Nat.sub(N, bS(b)))), Nat.sub(Cn, Nat.add(17n, Nat.sub(N, bS(b))))))

# the window ends before z does (not eof)
def F.lt0(+z: List<&2, U32>, +I: Nat, +N: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == False{} : Bool}, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +hz: {Nat.is_lt(Pk.lenn(z), W) == True{} : Bool}, +inb: U64.U64, +hi: {U64.to_nat(inb) == I : Nat}, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +cin: U32, +Cn: Nat, +hc: {U32.to_nat(cin) == Cn : Nat}, +hC: {Nat.is_lt(Nat.add(17n, N), 1n+Cn) == True{} : Bool}, +hCk: {Nat.is_lt(1045n, 1n+Cn) == True{} : Bool}, +b: U32, +P: Nat, +hb: {U32.to_nat(b) == P : Nat}, +hP: {Nat.is_lt(N, P) == False{} : Bool}, +hK: {Nat.is_lt(Nat.sub(N, P), 1024n) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.add(I, bS(b)), Nat.sub(N, bS(b))), Pk.lenn(z)) == True{} : Bool}:
  RWL(Nat.add(Nat.add(I, bS(b)), Nat.sub(N, bS(b))), Nat.add(I, N), Pk.lenn(z), True{}, E1(I, bS(b), N, F.SN(b, P, N, hb, hP)), NEQLT(Nat.add(I, N), Pk.lenn(z), hzI, hE))

# the bytes kept: under 1024 past the reader, under 4 before it
def F.N1(+z: List<&2, U32>, +I: Nat, +N: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == False{} : Bool}, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +hz: {Nat.is_lt(Pk.lenn(z), W) == True{} : Bool}, +inb: U64.U64, +hi: {U64.to_nat(inb) == I : Nat}, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +cin: U32, +Cn: Nat, +hc: {U32.to_nat(cin) == Cn : Nat}, +hC: {Nat.is_lt(Nat.add(17n, N), 1n+Cn) == True{} : Bool}, +hCk: {Nat.is_lt(1045n, 1n+Cn) == True{} : Bool}, +b: U32, +P: Nat, +hb: {U32.to_nat(b) == P : Nat}, +hP: {Nat.is_lt(N, P) == False{} : Bool}, +hK: {Nat.is_lt(Nat.sub(N, P), 1024n) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(N, bS(b)), 1028n) == True{} : Bool}:
  +h1 = RWR(N, Nat.add(1024n, P), Nat.add(P, 1024n), True{}, Arr.C4.Nat.add_comm(1024n, P), We.SLT(N, P, 1024n, hK))
  +h2 = Nt.lt.le(Nat.add(1024n, P), N, Nat.add(1028n, bS(b)), h1, Nt.lt.le1(P, 4n+bS(b), F.PS(b, P, hb)))
  SUBLT(N, bS(b), 1028n, F.SN(b, P, N, hb, hP), RWR(N, Nat.add(bS(b), 1028n), Nat.add(1028n, bS(b)), True{}, Arr.C4.Nat.add_comm(bS(b), 1028n), h2))

def F.R0(+z: List<&2, U32>, +I: Nat, +N: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == False{} : Bool}, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +hz: {Nat.is_lt(Pk.lenn(z), W) == True{} : Bool}, +inb: U64.U64, +hi: {U64.to_nat(inb) == I : Nat}, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +cin: U32, +Cn: Nat, +hc: {U32.to_nat(cin) == Cn : Nat}, +hC: {Nat.is_lt(Nat.add(17n, N), 1n+Cn) == True{} : Bool}, +hCk: {Nat.is_lt(1045n, 1n+Cn) == True{} : Bool}, +b: U32, +P: Nat, +hb: {U32.to_nat(b) == P : Nat}, +hP: {Nat.is_lt(N, P) == False{} : Bool}, +hK: {Nat.is_lt(Nat.sub(N, P), 1024n) == True{} : Bool}) -> {Nat.is_lt(0n, Nat.sub(Cn, Nat.add(17n, Nat.sub(N, bS(b))))) == True{} : Bool}:
  We.SUBP(Cn, Nat.add(17n, Nat.sub(N, bS(b))), Nt.LTLE(Nat.add(17n, Nat.sub(N, bS(b))), 1045n, Cn, F.N1(z, I, N, hzI, hE, zn, hzn, W, hW, hz, inb, hi, n, hn, cin, Cn, hc, hC, hCk, b, P, hb, hP, hK), hCk))

def F.L0(+z: List<&2, U32>, +I: Nat, +N: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == False{} : Bool}, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +hz: {Nat.is_lt(Pk.lenn(z), W) == True{} : Bool}, +inb: U64.U64, +hi: {U64.to_nat(inb) == I : Nat}, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +cin: U32, +Cn: Nat, +hc: {U32.to_nat(cin) == Cn : Nat}, +hC: {Nat.is_lt(Nat.add(17n, N), 1n+Cn) == True{} : Bool}, +hCk: {Nat.is_lt(1045n, 1n+Cn) == True{} : Bool}, +b: U32, +P: Nat, +hb: {U32.to_nat(b) == P : Nat}, +hP: {Nat.is_lt(N, P) == False{} : Bool}, +hK: {Nat.is_lt(Nat.sub(N, P), 1024n) == True{} : Bool}) -> {Nat.is_lt(0n, Nat.sub(Pk.lenn(z), Nat.add(Nat.add(I, bS(b)), Nat.sub(N, bS(b))))) == True{} : Bool}:
  We.SUBP(Pk.lenn(z), Nat.add(Nat.add(I, bS(b)), Nat.sub(N, bS(b))), F.lt0(z, I, N, hzI, hE, zn, hzn, W, hW, hz, inb, hi, n, hn, cin, Cn, hc, hC, hCk, b, P, hb, hP, hK))

# Exported: a fill adds a byte at least
def F.K1(+z: List<&2, U32>, +I: Nat, +N: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == False{} : Bool}, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +hz: {Nat.is_lt(Pk.lenn(z), W) == True{} : Bool}, +inb: U64.U64, +hi: {U64.to_nat(inb) == I : Nat}, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +cin: U32, +Cn: Nat, +hc: {U32.to_nat(cin) == Cn : Nat}, +hC: {Nat.is_lt(Nat.add(17n, N), 1n+Cn) == True{} : Bool}, +hCk: {Nat.is_lt(1045n, 1n+Cn) == True{} : Bool}, +b: U32, +P: Nat, +hb: {U32.to_nat(b) == P : Nat}, +hP: {Nat.is_lt(N, P) == False{} : Bool}, +hK: {Nat.is_lt(Nat.sub(N, P), 1024n) == True{} : Bool}) -> {Nat.is_lt(0n, bK(zn, inb, n, b, cin)) == True{} : Bool}:
  RWR(0n, bK(zn, inb, n, b, cin), Nat.min(Nat.sub(Pk.lenn(z), Nat.add(Nat.add(I, bS(b)), Nat.sub(N, bS(b)))), Nat.sub(Cn, Nat.add(17n, Nat.sub(N, bS(b))))), True{}, F.eK(z, I, N, hzI, hE, zn, hzn, W, hW, hz, inb, hi, n, hn, cin, Cn, hc, hC, hCk, b, P, hb, hP, hK), Wu.MINP(Nat.sub(Pk.lenn(z), Nat.add(Nat.add(I, bS(b)), Nat.sub(N, bS(b)))), Nat.sub(Cn, Nat.add(17n, Nat.sub(N, bS(b)))), F.L0(z, I, N, hzI, hE, zn, hzn, W, hW, hz, inb, hi, n, hn, cin, Cn, hc, hC, hCk, b, P, hb, hP, hK), F.R0(z, I, N, hzI, hE, zn, hzn, W, hW, hz, inb, hi, n, hn, cin, Cn, hc, hC, hCk, b, P, hb, hP, hK)))

def F.le2(+z: List<&2, U32>, +I: Nat, +N: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == False{} : Bool}, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +hz: {Nat.is_lt(Pk.lenn(z), W) == True{} : Bool}, +inb: U64.U64, +hi: {U64.to_nat(inb) == I : Nat}, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +cin: U32, +Cn: Nat, +hc: {U32.to_nat(cin) == Cn : Nat}, +hC: {Nat.is_lt(Nat.add(17n, N), 1n+Cn) == True{} : Bool}, +hCk: {Nat.is_lt(1045n, 1n+Cn) == True{} : Bool}, +b: U32, +P: Nat, +hb: {U32.to_nat(b) == P : Nat}, +hP: {Nat.is_lt(N, P) == False{} : Bool}, +hK: {Nat.is_lt(Nat.sub(N, P), 1024n) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.add(Nat.add(I, bS(b)), Nat.sub(N, bS(b))), bK(zn, inb, n, b, cin)), 1n+Pk.lenn(z)) == True{} : Bool}:
  Nt.le.rwb(Nat.add(Nat.add(Nat.add(I, bS(b)), Nat.sub(N, bS(b))), bK(zn, inb, n, b, cin)), Nat.add(Nat.add(Nat.add(I, bS(b)), Nat.sub(N, bS(b))), Nat.sub(Pk.lenn(z), Nat.add(Nat.add(I, bS(b)), Nat.sub(N, bS(b))))), Pk.lenn(z), DM.add_sub(Nat.add(Nat.add(I, bS(b)), Nat.sub(N, bS(b))), Pk.lenn(z), F.zl(z, I, N, hzI, hE, zn, hzn, W, hW, hz, inb, hi, n, hn, cin, Cn, hc, hC, hCk, b, P, hb, hP, hK)), Nt.add.le.r(Nat.add(Nat.add(I, bS(b)), Nat.sub(N, bS(b))), bK(zn, inb, n, b, cin), Nat.sub(Pk.lenn(z), Nat.add(Nat.add(I, bS(b)), Nat.sub(N, bS(b)))), F.KL(z, I, N, hzI, hE, zn, hzn, W, hW, hz, inb, hi, n, hn, cin, Cn, hc, hC, hCk, b, P, hb, hP, hK)))

# Exported: the new window within z
def F.zI2(+z: List<&2, U32>, +I: Nat, +N: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == False{} : Bool}, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +hz: {Nat.is_lt(Pk.lenn(z), W) == True{} : Bool}, +inb: U64.U64, +hi: {U64.to_nat(inb) == I : Nat}, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +cin: U32, +Cn: Nat, +hc: {U32.to_nat(cin) == Cn : Nat}, +hC: {Nat.is_lt(Nat.add(17n, N), 1n+Cn) == True{} : Bool}, +hCk: {Nat.is_lt(1045n, 1n+Cn) == True{} : Bool}, +b: U32, +P: Nat, +hb: {U32.to_nat(b) == P : Nat}, +hP: {Nat.is_lt(N, P) == False{} : Bool}, +hK: {Nat.is_lt(Nat.sub(N, P), 1024n) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(z), Nat.add(Nat.add(I, bS(b)), Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin)))) == False{} : Bool}:
  +ea = Equal.sym(Nat, Nat.add(Nat.add(Nat.add(I, bS(b)), Nat.sub(N, bS(b))), bK(zn, inb, n, b, cin)), Nat.add(Nat.add(I, bS(b)), Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin))), Arr.C4.Nat.add_assoc(Nat.add(I, bS(b)), Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin)))
  Nt.le.nlt(Nat.add(Nat.add(I, bS(b)), Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin))), Pk.lenn(z), Nt.le.rw(Nat.add(Nat.add(I, bS(b)), Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin))), Nat.add(Nat.add(Nat.add(I, bS(b)), Nat.sub(N, bS(b))), bK(zn, inb, n, b, cin)), Pk.lenn(z), ea, F.le2(z, I, N, hzI, hE, zn, hzn, W, hW, hz, inb, hi, n, hn, cin, Cn, hc, hC, hCk, b, P, hb, hP, hK)))

# Exported: the new window within cin - 17
def F.C2(+z: List<&2, U32>, +I: Nat, +N: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == False{} : Bool}, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +hz: {Nat.is_lt(Pk.lenn(z), W) == True{} : Bool}, +inb: U64.U64, +hi: {U64.to_nat(inb) == I : Nat}, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +cin: U32, +Cn: Nat, +hc: {U32.to_nat(cin) == Cn : Nat}, +hC: {Nat.is_lt(Nat.add(17n, N), 1n+Cn) == True{} : Bool}, +hCk: {Nat.is_lt(1045n, 1n+Cn) == True{} : Bool}, +b: U32, +P: Nat, +hb: {U32.to_nat(b) == P : Nat}, +hP: {Nat.is_lt(N, P) == False{} : Bool}, +hK: {Nat.is_lt(Nat.sub(N, P), 1024n) == True{} : Bool}) -> {Nat.is_lt(Nat.add(17n, Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin))), 1n+Cn) == True{} : Bool}:
  Nt.le.rwb(Nat.add(Nat.add(17n, Nat.sub(N, bS(b))), bK(zn, inb, n, b, cin)), Nat.add(Nat.add(17n, Nat.sub(N, bS(b))), Nat.sub(Cn, Nat.add(17n, Nat.sub(N, bS(b))))), Cn, DM.add_sub(Nat.add(17n, Nat.sub(N, bS(b))), Cn, F.cl(z, I, N, hzI, hE, zn, hzn, W, hW, hz, inb, hi, n, hn, cin, Cn, hc, hC, hCk, b, P, hb, hP, hK)), Nt.add.le.r(Nat.add(17n, Nat.sub(N, bS(b))), bK(zn, inb, n, b, cin), Nat.sub(Cn, Nat.add(17n, Nat.sub(N, bS(b)))), F.KR(z, I, N, hzI, hE, zn, hzn, W, hW, hz, inb, hi, n, hn, cin, Cn, hc, hC, hCk, b, P, hb, hP, hK)))

def F.N2z(+z: List<&2, U32>, +I: Nat, +N: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == False{} : Bool}, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +hz: {Nat.is_lt(Pk.lenn(z), W) == True{} : Bool}, +inb: U64.U64, +hi: {U64.to_nat(inb) == I : Nat}, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +cin: U32, +Cn: Nat, +hc: {U32.to_nat(cin) == Cn : Nat}, +hC: {Nat.is_lt(Nat.add(17n, N), 1n+Cn) == True{} : Bool}, +hCk: {Nat.is_lt(1045n, 1n+Cn) == True{} : Bool}, +b: U32, +P: Nat, +hb: {U32.to_nat(b) == P : Nat}, +hP: {Nat.is_lt(N, P) == False{} : Bool}, +hK: {Nat.is_lt(Nat.sub(N, P), 1024n) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin)), 1n+Pk.lenn(z)) == True{} : Bool}:
  Nt.le.trans(Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin)), Nat.add(Nat.add(I, bS(b)), Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin))), Pk.lenn(z), Nt.le.addl(Nat.add(I, bS(b)), Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin))), Nt.nlt.le(Nat.add(Nat.add(I, bS(b)), Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin))), Pk.lenn(z), F.zI2(z, I, N, hzI, hE, zn, hzn, W, hW, hz, inb, hi, n, hn, cin, Cn, hc, hC, hCk, b, P, hb, hP, hK)))

# Exported: the new window's size as a U32
def F.n2(+z: List<&2, U32>, +I: Nat, +N: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == False{} : Bool}, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +hz: {Nat.is_lt(Pk.lenn(z), W) == True{} : Bool}, +inb: U64.U64, +hi: {U64.to_nat(inb) == I : Nat}, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +cin: U32, +Cn: Nat, +hc: {U32.to_nat(cin) == Cn : Nat}, +hC: {Nat.is_lt(Nat.add(17n, N), 1n+Cn) == True{} : Bool}, +hCk: {Nat.is_lt(1045n, 1n+Cn) == True{} : Bool}, +b: U32, +P: Nat, +hb: {U32.to_nat(b) == P : Nat}, +hP: {Nat.is_lt(N, P) == False{} : Bool}, +hK: {Nat.is_lt(Nat.sub(N, P), 1024n) == True{} : Bool}) -> {U32.to_nat((fn1(n, b) + fk(zn, inb, n, b, cin) : U32)) == Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin)) : Nat}:
  +hCU = RWL(Cn, U32.to_nat(cin), Arr.C4.Nat.up(32n, 1n), True{}, Equal.sym(Nat, U32.to_nat(cin), Cn, hc), Nt.u.val(cin))
  UADD(fn1(n, b), fk(zn, inb, n, b, cin), Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin), F.n1(n, N, hn, b, P, hb, hP), {==}, Nt.lelt(Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin)), Cn, Arr.C4.Nat.up(32n, 1n), Nt.le.trans(Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin)), Nat.add(17n, Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin))), Cn, Nt.le.addl(17n, Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin))), F.C2(z, I, N, hzI, hE, zn, hzn, W, hW, hz, inb, hi, n, hn, cin, Cn, hc, hC, hCk, b, P, hb, hP, hK)), hCU))

def F.all(+z: List<&2, U32>, +I: Nat, +N: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == False{} : Bool}, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +hz: {Nat.is_lt(Pk.lenn(z), W) == True{} : Bool}, +inb: U64.U64, +hi: {U64.to_nat(inb) == I : Nat}, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +cin: U32, +Cn: Nat, +hc: {U32.to_nat(cin) == Cn : Nat}, +hC: {Nat.is_lt(Nat.add(17n, N), 1n+Cn) == True{} : Bool}, +hCk: {Nat.is_lt(1045n, 1n+Cn) == True{} : Bool}, +b: U32, +P: Nat, +hb: {U32.to_nat(b) == P : Nat}, +hP: {Nat.is_lt(N, P) == False{} : Bool}, +hK: {Nat.is_lt(Nat.sub(N, P), 1024n) == True{} : Bool}) -> {U64.to_nat(U64.add_u32(goff(inb, n, b), fk(zn, inb, n, b, cin))) == Nat.add(Nat.add(Nat.add(I, bS(b)), Nat.sub(N, bS(b))), bK(zn, inb, n, b, cin)) : Nat}:
  Wu.ADD32(goff(inb, n, b), fk(zn, inb, n, b, cin), Nat.add(Nat.add(I, bS(b)), Nat.sub(N, bS(b))), F.ox(z, I, N, hzI, hE, zn, hzn, W, hW, hz, inb, hi, n, hn, cin, Cn, hc, hC, hCk, b, P, hb, hP, hK), W, hW, Nt.lelt(Nat.add(Nat.add(Nat.add(I, bS(b)), Nat.sub(N, bS(b))), bK(zn, inb, n, b, cin)), Pk.lenn(z), W, F.le2(z, I, N, hzI, hE, zn, hzn, W, hW, hz, inb, hi, n, hn, cin, Cn, hc, hC, hCk, b, P, hb, hP, hK), hz))

# Exported: the new eof is the new window reaching z's end
def F.eof(+z: List<&2, U32>, +I: Nat, +N: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == False{} : Bool}, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +hz: {Nat.is_lt(Pk.lenn(z), W) == True{} : Bool}, +inb: U64.U64, +hi: {U64.to_nat(inb) == I : Nat}, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +cin: U32, +Cn: Nat, +hc: {U32.to_nat(cin) == Cn : Nat}, +hC: {Nat.is_lt(Nat.add(17n, N), 1n+Cn) == True{} : Bool}, +hCk: {Nat.is_lt(1045n, 1n+Cn) == True{} : Bool}, +b: U32, +P: Nat, +hb: {U32.to_nat(b) == P : Nat}, +hP: {Nat.is_lt(N, P) == False{} : Bool}, +hK: {Nat.is_lt(Nat.sub(N, P), 1024n) == True{} : Bool}) -> {U64.eq(U64.add_u32(goff(inb, n, b), fk(zn, inb, n, b, cin)), zn) == Nat.is_eq(Nat.add(Nat.add(I, bS(b)), Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin))), Pk.lenn(z)) : Bool}:
  +eA = Equal.trans(Nat, U64.to_nat(U64.add_u32(goff(inb, n, b), fk(zn, inb, n, b, cin))), Nat.add(Nat.add(Nat.add(I, bS(b)), Nat.sub(N, bS(b))), bK(zn, inb, n, b, cin)), Nat.add(Nat.add(I, bS(b)), Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin))), F.all(z, I, N, hzI, hE, zn, hzn, W, hW, hz, inb, hi, n, hn, cin, Cn, hc, hC, hCk, b, P, hb, hP, hK), Arr.C4.Nat.add_assoc(Nat.add(I, bS(b)), Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin)))
  Wu.EQ(U64.add_u32(goff(inb, n, b), fk(zn, inb, n, b, cin)), zn, Nat.add(Nat.add(I, bS(b)), Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin))), Pk.lenn(z), eA, hzn)

# Exported: the window's end moved on by K
def F.sum(+z: List<&2, U32>, +I: Nat, +N: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == False{} : Bool}, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +hz: {Nat.is_lt(Pk.lenn(z), W) == True{} : Bool}, +inb: U64.U64, +hi: {U64.to_nat(inb) == I : Nat}, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +cin: U32, +Cn: Nat, +hc: {U32.to_nat(cin) == Cn : Nat}, +hC: {Nat.is_lt(Nat.add(17n, N), 1n+Cn) == True{} : Bool}, +hCk: {Nat.is_lt(1045n, 1n+Cn) == True{} : Bool}, +b: U32, +P: Nat, +hb: {U32.to_nat(b) == P : Nat}, +hP: {Nat.is_lt(N, P) == False{} : Bool}, +hK: {Nat.is_lt(Nat.sub(N, P), 1024n) == True{} : Bool}) -> {Nat.add(Nat.add(I, bS(b)), Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin))) == Nat.add(Nat.add(I, N), bK(zn, inb, n, b, cin)) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(I, bS(b)), Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin))), Nat.add(Nat.add(Nat.add(I, bS(b)), Nat.sub(N, bS(b))), bK(zn, inb, n, b, cin)), Nat.add(Nat.add(I, N), bK(zn, inb, n, b, cin)), Equal.sym(Nat, Nat.add(Nat.add(Nat.add(I, bS(b)), Nat.sub(N, bS(b))), bK(zn, inb, n, b, cin)), Nat.add(Nat.add(I, bS(b)), Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin))), Arr.C4.Nat.add_assoc(Nat.add(I, bS(b)), Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin))),
    Equal.cong(Nat, Nat, v => Nat.add(v, bK(zn, inb, n, b, cin)), Nat.add(Nat.add(I, bS(b)), Nat.sub(N, bS(b))), Nat.add(I, N), E1(I, bS(b), N, F.SN(b, P, N, hb, hP))))

# Exported: the view's end within the array, eof or not
def F.Ed(eof2: Bool, +z: List<&2, U32>, +I: Nat, +N: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == False{} : Bool}, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +hz: {Nat.is_lt(Pk.lenn(z), W) == True{} : Bool}, +inb: U64.U64, +hi: {U64.to_nat(inb) == I : Nat}, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +cin: U32, +Cn: Nat, +hc: {U32.to_nat(cin) == Cn : Nat}, +hC: {Nat.is_lt(Nat.add(17n, N), 1n+Cn) == True{} : Bool}, +hCk: {Nat.is_lt(1045n, 1n+Cn) == True{} : Bool}, +b: U32, +P: Nat, +hb: {U32.to_nat(b) == P : Nat}, +hP: {Nat.is_lt(N, P) == False{} : Bool}, +hK: {Nat.is_lt(Nat.sub(N, P), 1024n) == True{} : Bool}, +d: Nat, +hCB: {Nat.is_lt(Cn, 1n+Lk.Bd(d)) == True{} : Bool}) -> {Nat.is_lt(Wr.ew(16n, eof2, Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin))), Lk.Bd(d)) == True{} : Bool}:
  match eof2:
    case True{}:
      RWL(Nat.add(Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin)), 16n), Nat.add(16n, Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin))), Lk.Bd(d), True{}, Arr.C4.Nat.add_comm(Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin)), 16n), Nt.LTLE(Nat.add(16n, Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin))), Cn, Lk.Bd(d), F.C2(z, I, N, hzI, hE, zn, hzn, W, hW, hz, inb, hi, n, hn, cin, Cn, hc, hC, hCk, b, P, hb, hP, hK), hCB))
    case False{}:
      Nt.lt.k(16n, Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin)), Lk.Bd(d), Nt.LTLE(Nat.add(16n, Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin))), Cn, Lk.Bd(d), F.C2(z, I, N, hzI, hE, zn, hzn, W, hW, hz, inb, hi, n, hn, cin, Cn, hc, hC, hCk, b, P, hb, hP, hK), hCB))

# Exported: the moved reader within the new window
def F.P2(+z: List<&2, U32>, +I: Nat, +N: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == False{} : Bool}, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +hz: {Nat.is_lt(Pk.lenn(z), W) == True{} : Bool}, +inb: U64.U64, +hi: {U64.to_nat(inb) == I : Nat}, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +cin: U32, +Cn: Nat, +hc: {U32.to_nat(cin) == Cn : Nat}, +hC: {Nat.is_lt(Nat.add(17n, N), 1n+Cn) == True{} : Bool}, +hCk: {Nat.is_lt(1045n, 1n+Cn) == True{} : Bool}, +b: U32, +P: Nat, +hb: {U32.to_nat(b) == P : Nat}, +hP: {Nat.is_lt(N, P) == False{} : Bool}, +hK: {Nat.is_lt(Nat.sub(N, P), 1024n) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin)), Nat.sub(P, bS(b))) == False{} : Bool}:
  Nt.le.nlt(Nat.sub(P, bS(b)), Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin)), Nt.le.trans(Nat.sub(P, bS(b)), Nat.sub(N, bS(b)), Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin)), Nt.nlt.le(Nat.sub(P, bS(b)), Nat.sub(N, bS(b)), SUBM(P, N, bS(b), hP)), Nt.le.addr(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin))))

# Exported: the moved reader reads the same input byte
def F.eV(+I: Nat, +b: U32, +P: Nat, +hb: {U32.to_nat(b) == P : Nat}) -> {Nat.add(Nat.add(I, bS(b)), Nat.sub(P, bS(b))) == Nat.add(I, P) : Nat}:
  E1(I, bS(b), P, F.PNS(b, P, hb))

# The new input window
# --------------------

def F.N3(+z: List<&2, U32>, +I: Nat, +N: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == False{} : Bool}, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +hz: {Nat.is_lt(Pk.lenn(z), W) == True{} : Bool}, +inb: U64.U64, +hi: {U64.to_nat(inb) == I : Nat}, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +cin: U32, +Cn: Nat, +hc: {U32.to_nat(cin) == Cn : Nat}, +hC: {Nat.is_lt(Nat.add(17n, N), 1n+Cn) == True{} : Bool}, +hCk: {Nat.is_lt(1045n, 1n+Cn) == True{} : Bool}, +b: U32, +P: Nat, +hb: {U32.to_nat(b) == P : Nat}, +hP: {Nat.is_lt(N, P) == False{} : Bool}, +hK: {Nat.is_lt(Nat.sub(N, P), 1024n) == True{} : Bool}, +d: Nat, +hCB: {Nat.is_lt(Cn, 1n+Lk.Bd(d)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(N, 3n), Lk.Bd(d)) == True{} : Bool}:
  RWL(Nat.add(N, 3n), Nat.add(3n, N), Lk.Bd(d), True{}, Arr.C4.Nat.add_comm(N, 3n), Nt.LTLE(Nat.add(3n, N), Cn, Lk.Bd(d), Nt.lt.k(13n, Nat.add(3n, N), Cn, hC), hCB))

# Exported: the slid and filled input window holds z's bytes from I + S
def F.arr(+z: List<&2, U32>, +I: Nat, +N: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == False{} : Bool}, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +hz: {Nat.is_lt(Pk.lenn(z), W) == True{} : Bool}, +inb: U64.U64, +hi: {U64.to_nat(inb) == I : Nat}, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +cin: U32, +Cn: Nat, +hc: {U32.to_nat(cin) == Cn : Nat}, +hC: {Nat.is_lt(Nat.add(17n, N), 1n+Cn) == True{} : Bool}, +hCk: {Nat.is_lt(1045n, 1n+Cn) == True{} : Bool}, +b: U32, +P: Nat, +hb: {U32.to_nat(b) == P : Nat}, +hP: {Nat.is_lt(N, P) == False{} : Bool}, +hK: {Nat.is_lt(Nat.sub(N, P), 1024n) == True{} : Bool}, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hCB: {Nat.is_lt(Cn, 1n+Lk.Bd(d)) == True{} : Bool})
    -> {Wd.put_bytes(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(goff(inb, n, b))), bK(zn, inb, n, b, cin)), W.shift(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), fsw(b), n), fn1(n, b)) == Arr.AR.toArr(Pk.packr(d, Wp.win(z, Nat.add(I, bS(b)), Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin))))) : Array<U32>}:
  +wl = Wr.wlen(z, I, N, hzI)
  +eS = F.S0(b, P, hb)
  +hSN = F.SN(b, P, N, hb, hP)
  +hp = Equal.trans(Nat, U32.to_nat(n), N, Pk.lenn(Wp.win(z, I, N)), hn, Equal.sym(Nat, Pk.lenn(Wp.win(z, I, N)), N, wl))
  +hQ = RWL(Pk.lenn(Wp.win(z, I, N)), N, Nat.double(Nat.double(Pk.q4(P))), False{}, wl, RWR(N, Nat.double(Nat.double(Pk.q4(P))), bS(b), False{}, Equal.sym(Nat, bS(b), Nat.double(Nat.double(Pk.q4(P))), eS), hSN))
  +hl = RWL(Nat.add(Pk.lenn(Wp.win(z, I, N)), 3n), Nat.add(N, 3n), Lk.Bd(d), True{}, Equal.cong(Nat, Nat, v => Nat.add(v, 3n), Pk.lenn(Wp.win(z, I, N)), N, wl), F.N3(z, I, N, hzI, hE, zn, hzn, W, hW, hz, inb, hi, n, hn, cin, Cn, hc, hC, hCk, b, P, hb, hP, hK, d, hCB))
  +sh1 = Wo.SHIFT(d, h2, Wp.win(z, I, N), n, fsw(b), Pk.q4(P), hp, eS, hQ, hl)
  +eK = Equal.trans(Nat, Nat.sub(Pk.lenn(Wp.win(z, I, N)), Nat.double(Nat.double(Pk.q4(P)))), Nat.sub(N, Nat.double(Nat.double(Pk.q4(P)))), Nat.sub(N, bS(b)), Equal.cong(Nat, Nat, v => Nat.sub(v, Nat.double(Nat.double(Pk.q4(P)))), Pk.lenn(Wp.win(z, I, N)), N, wl), Equal.cong(Nat, Nat, v => Nat.sub(N, v), Nat.double(Nat.double(Pk.q4(P))), bS(b), Equal.sym(Nat, bS(b), Nat.double(Nat.double(Pk.q4(P))), eS)))
  +sh2 = Equal.trans(List<&2, U32>, Wo.tk(Nat.sub(Pk.lenn(Wp.win(z, I, N)), Nat.double(Nat.double(Pk.q4(P)))), Wp.win(z, I, N)), Wo.tk(Nat.sub(N, bS(b)), Wp.win(z, I, N)), Wo.tk(Nat.sub(N, bS(b)), Wp.win(z, I, Nat.add(bS(b), Nat.sub(N, bS(b))))),
    Equal.cong(Nat, List<&2, U32>, k => Wo.tk(k, Wp.win(z, I, N)), Nat.sub(Pk.lenn(Wp.win(z, I, N)), Nat.double(Nat.double(Pk.q4(P)))), Nat.sub(N, bS(b)), eK),
    Equal.cong(Nat, List<&2, U32>, m => Wo.tk(Nat.sub(N, bS(b)), Wp.win(z, I, m)), N, Nat.add(bS(b), Nat.sub(N, bS(b))), Equal.sym(Nat, Nat.add(bS(b), Nat.sub(N, bS(b))), N, DM.add_sub(bS(b), N, hSN))))
  +sh3 = Wp.SL1(z, I, bS(b), Nat.sub(N, bS(b)), F.zl(z, I, N, hzI, hE, zn, hzn, W, hW, hz, inb, hi, n, hn, cin, Cn, hc, hC, hCk, b, P, hb, hP, hK))
  +a1 = Equal.trans(Array<U32>, W.shift(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), fsw(b), n), Arr.AR.toArr(Pk.packr(d, Wo.tk(Nat.sub(Pk.lenn(Wp.win(z, I, N)), Nat.double(Nat.double(Pk.q4(P)))), Wp.win(z, I, N)))), Arr.AR.toArr(Pk.packr(d, Wp.win(z, Nat.add(I, bS(b)), Nat.sub(N, bS(b))))), sh1,
    Equal.cong(List<&2, U32>, Array<U32>, l => Arr.AR.toArr(Pk.packr(d, l)), Wo.tk(Nat.sub(Pk.lenn(Wp.win(z, I, N)), Nat.double(Nat.double(Pk.q4(P)))), Wp.win(z, I, N)), Wp.win(z, Nat.add(I, bS(b)), Nat.sub(N, bS(b))), Equal.trans(List<&2, U32>, Wo.tk(Nat.sub(Pk.lenn(Wp.win(z, I, N)), Nat.double(Nat.double(Pk.q4(P)))), Wp.win(z, I, N)), Wo.tk(Nat.sub(N, bS(b)), Wp.win(z, I, Nat.add(bS(b), Nat.sub(N, bS(b))))), Wp.win(z, Nat.add(I, bS(b)), Nat.sub(N, bS(b))), sh2, sh3)))
  +eW = Equal.trans(List<&2, U32>, Lk.rev_onto(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(goff(inb, n, b))), bK(zn, inb, n, b, cin)), Wp.win(z, Nat.add(I, bS(b)), Nat.sub(N, bS(b)))), Lk.rev_onto(List.take(&2, U32, List.drop(&2, U32, z, Nat.add(Nat.add(I, bS(b)), Nat.sub(N, bS(b)))), bK(zn, inb, n, b, cin)), Wp.win(z, Nat.add(I, bS(b)), Nat.sub(N, bS(b)))), Wp.win(z, Nat.add(I, bS(b)), Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin))),
    Equal.cong(Nat, List<&2, U32>, j => Lk.rev_onto(List.take(&2, U32, List.drop(&2, U32, z, j), bK(zn, inb, n, b, cin)), Wp.win(z, Nat.add(I, bS(b)), Nat.sub(N, bS(b)))), U64.to_nat(goff(inb, n, b)), Nat.add(Nat.add(I, bS(b)), Nat.sub(N, bS(b))), F.ox(z, I, N, hzI, hE, zn, hzn, W, hW, hz, inb, hi, n, hn, cin, Cn, hc, hC, hCk, b, P, hb, hP, hK)),
    Wp.FILL(z, Nat.add(I, bS(b)), Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin)))
  +hj = Equal.trans(Nat, U32.to_nat(fn1(n, b)), Nat.sub(N, bS(b)), Pk.lenn(Wp.win(z, Nat.add(I, bS(b)), Nat.sub(N, bS(b)))), F.n1(n, N, hn, b, P, hb, hP), Equal.sym(Nat, Pk.lenn(Wp.win(z, Nat.add(I, bS(b)), Nat.sub(N, bS(b)))), Nat.sub(N, bS(b)), Wr.wlen(z, Nat.add(I, bS(b)), Nat.sub(N, bS(b)), F.zl(z, I, N, hzI, hE, zn, hzn, W, hW, hz, inb, hi, n, hn, cin, Cn, hc, hC, hCk, b, P, hb, hP, hK))))
  +el = Equal.trans(Nat, Pk.lenn(Lk.rev_onto(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(goff(inb, n, b))), bK(zn, inb, n, b, cin)), Wp.win(z, Nat.add(I, bS(b)), Nat.sub(N, bS(b))))), Pk.lenn(Wp.win(z, Nat.add(I, bS(b)), Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin)))), Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin)), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), Lk.rev_onto(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(goff(inb, n, b))), bK(zn, inb, n, b, cin)), Wp.win(z, Nat.add(I, bS(b)), Nat.sub(N, bS(b)))), Wp.win(z, Nat.add(I, bS(b)), Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin))), eW), Wr.wlen(z, Nat.add(I, bS(b)), Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin)), F.zI2(z, I, N, hzI, hE, zn, hzn, W, hW, hz, inb, hi, n, hn, cin, Cn, hc, hC, hCk, b, P, hb, hP, hK)))
  +hbd = RWL(Pk.lenn(Lk.rev_onto(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(goff(inb, n, b))), bK(zn, inb, n, b, cin)), Wp.win(z, Nat.add(I, bS(b)), Nat.sub(N, bS(b))))), Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin)), Lk.Bd(d), True{}, el, F.Ed(False{}, z, I, N, hzI, hE, zn, hzn, W, hW, hz, inb, hi, n, hn, cin, Cn, hc, hC, hCk, b, P, hb, hP, hK, d, hCB))
  +pb = Wp.PBS(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(goff(inb, n, b))), bK(zn, inb, n, b, cin)), d, hd, h2, Wp.win(z, Nat.add(I, bS(b)), Nat.sub(N, bS(b))), fn1(n, b), hj, hbd)
  Equal.trans(Array<U32>, Wd.put_bytes(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(goff(inb, n, b))), bK(zn, inb, n, b, cin)), W.shift(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), fsw(b), n), fn1(n, b)), Wd.put_bytes(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(goff(inb, n, b))), bK(zn, inb, n, b, cin)), Arr.AR.toArr(Pk.packr(d, Wp.win(z, Nat.add(I, bS(b)), Nat.sub(N, bS(b))))), fn1(n, b)), Arr.AR.toArr(Pk.packr(d, Wp.win(z, Nat.add(I, bS(b)), Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin))))),
    Equal.cong(Array<U32>, Array<U32>, a => Wd.put_bytes(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(goff(inb, n, b))), bK(zn, inb, n, b, cin)), a, fn1(n, b)), W.shift(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), fsw(b), n), Arr.AR.toArr(Pk.packr(d, Wp.win(z, Nat.add(I, bS(b)), Nat.sub(N, bS(b))))), a1),
    Equal.trans(Array<U32>, Wd.put_bytes(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(goff(inb, n, b))), bK(zn, inb, n, b, cin)), Arr.AR.toArr(Pk.packr(d, Wp.win(z, Nat.add(I, bS(b)), Nat.sub(N, bS(b))))), fn1(n, b)), Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(goff(inb, n, b))), bK(zn, inb, n, b, cin)), Wp.win(z, Nat.add(I, bS(b)), Nat.sub(N, bS(b)))))), Arr.AR.toArr(Pk.packr(d, Wp.win(z, Nat.add(I, bS(b)), Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin))))), pb,
      Equal.cong(List<&2, U32>, Array<U32>, l => Arr.AR.toArr(Pk.packr(d, l)), Lk.rev_onto(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(goff(inb, n, b))), bK(zn, inb, n, b, cin)), Wp.win(z, Nat.add(I, bS(b)), Nat.sub(N, bS(b)))), Wp.win(z, Nat.add(I, bS(b)), Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin))), eW)))

# Exported: the input short (not at its end), the drive slides its input
# window to the reader's word and fills it: a live snapshot over z's
# bytes from I + S, the reader moved back (b the reader's byte)
def DSI(+z: List<&2, U32>, +I: Nat, +N: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == False{} : Bool}, +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +hz: {Nat.is_lt(Pk.lenn(z), W) == True{} : Bool}, +inb: U64.U64, +hi: {U64.to_nat(inb) == I : Nat}, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +cin: U32, +Cn: Nat, +hc: {U32.to_nat(cin) == Cn : Nat}, +hC: {Nat.is_lt(Nat.add(17n, N), 1n+Cn) == True{} : Bool}, +hCk: {Nat.is_lt(1045n, 1n+Cn) == True{} : Bool}, +b: U32, +P: Nat, +hb: {U32.to_nat(b) == P : Nat}, +hP: {Nat.is_lt(N, P) == False{} : Bool}, +hK: {Nat.is_lt(Nat.sub(N, P), 1024n) == True{} : Bool}, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hCB: {Nat.is_lt(Cn, 1n+Lk.Bd(d)) == True{} : Bool},
    +e: Nat, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +eb: {Hb.rpos(Ws.srd(s)) == b : U32}, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Wd.Wv>)
    -> {Wd.dw_after(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KI{}), inb, False{}, z, zn, cin, ss, base, acc) == Wd.DQ{Ws.wz(d, Wp.win(z, Nat.add(I, bS(b)), Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin))), (fn1(n, b) + fk(zn, inb, n, b, cin) : U32), e, os, pos, ssh(s, fsw(b), bS(b)), Ws.KL{}), gi1(inb, b), U64.eq(U64.add_u32(goff(inb, n, b), fk(zn, inb, n, b, cin)), zn), ss, base, acc} : Wd.Ds}:
  +B = Hb.rpos(Ws.srd(s))
  +t1 = Equal.cong(U32, Wd.Ds, x => Wd.DQ{W.Wz{D.Br{Wd.put_bytes(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(goff(inb, n, x))), U32.to_nat(fk(zn, inb, n, x, cin))), W.shift(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), fsw(x), n), fn1(n, x)), (B - fsw(x) : U32), (fn1(n, x) + fk(zn, inb, n, x, cin) : U32), Hb.rbuf(Ws.srd(s)), Hb.rcnt(Ws.srd(s))}, Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.sph(s), Ws.slast(s)}, gi1(inb, x), U64.eq(U64.add_u32(goff(inb, n, x), fk(zn, inb, n, x, cin)), zn), ss, base, acc}, B, b, eb)
  +t2 = Equal.cong(Array<U32>, Wd.Ds, a => Wd.DQ{W.Wz{D.Br{a, (B - fsw(b) : U32), (fn1(n, b) + fk(zn, inb, n, b, cin) : U32), Hb.rbuf(Ws.srd(s)), Hb.rcnt(Ws.srd(s))}, Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.sph(s), Ws.slast(s)}, gi1(inb, b), U64.eq(U64.add_u32(goff(inb, n, b), fk(zn, inb, n, b, cin)), zn), ss, base, acc},
    Wd.put_bytes(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(goff(inb, n, b))), bK(zn, inb, n, b, cin)), W.shift(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), fsw(b), n), fn1(n, b)), Arr.AR.toArr(Pk.packr(d, Wp.win(z, Nat.add(I, bS(b)), Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin))))), F.arr(z, I, N, hzI, hE, zn, hzn, W, hW, hz, inb, hi, n, hn, cin, Cn, hc, hC, hCk, b, P, hb, hP, hK, d, hd, h2, hCB))
  +t3 = Equal.cong(W.Wz, Wd.Ds, y => Wd.DQ{y, gi1(inb, b), U64.eq(U64.add_u32(goff(inb, n, b), fk(zn, inb, n, b, cin)), zn), ss, base, acc}, W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, Nat.add(I, bS(b)), Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin))))), (B - fsw(b) : U32), (fn1(n, b) + fk(zn, inb, n, b, cin) : U32), Hb.rbuf(Ws.srd(s)), Hb.rcnt(Ws.srd(s))}, Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.sph(s), Ws.slast(s)},
    Ws.wz(d, Wp.win(z, Nat.add(I, bS(b)), Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin))), (fn1(n, b) + fk(zn, inb, n, b, cin) : U32), e, os, pos, ssh(s, fsw(b), bS(b)), Ws.KL{}), Equal.sym(W.Wz, Ws.wz(d, Wp.win(z, Nat.add(I, bS(b)), Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin))), (fn1(n, b) + fk(zn, inb, n, b, cin) : U32), e, os, pos, ssh(s, fsw(b), bS(b)), Ws.KL{}), W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, Nat.add(I, bS(b)), Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin))))), (B - fsw(b) : U32), (fn1(n, b) + fk(zn, inb, n, b, cin) : U32), Hb.rbuf(Ws.srd(s)), Hb.rcnt(Ws.srd(s))}, Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.sph(s), Ws.slast(s)}, WZS(d, Wp.win(z, Nat.add(I, bS(b)), Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin))), (fn1(n, b) + fk(zn, inb, n, b, cin) : U32), e, os, pos, s, fsw(b), bS(b))))
  Equal.trans(Wd.Ds, Wd.dw_after(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KI{}), inb, False{}, z, zn, cin, ss, base, acc),
    Wd.DQ{W.Wz{D.Br{Wd.put_bytes(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(goff(inb, n, B))), U32.to_nat(fk(zn, inb, n, B, cin))), W.shift(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), fsw(B), n), fn1(n, B)), (B - fsw(B) : U32), (fn1(n, B) + fk(zn, inb, n, B, cin) : U32), Hb.rbuf(Ws.srd(s)), Hb.rcnt(Ws.srd(s))}, Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.sph(s), Ws.slast(s)}, gi1(inb, B), U64.eq(U64.add_u32(goff(inb, n, B), fk(zn, inb, n, B, cin)), zn), ss, base, acc},
    Wd.DQ{Ws.wz(d, Wp.win(z, Nat.add(I, bS(b)), Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin))), (fn1(n, b) + fk(zn, inb, n, b, cin) : U32), e, os, pos, ssh(s, fsw(b), bS(b)), Ws.KL{}), gi1(inb, b), U64.eq(U64.add_u32(goff(inb, n, b), fk(zn, inb, n, b, cin)), zn), ss, base, acc},
    DSI0(d, Wp.win(z, I, N), n, e, os, pos, s, inb, z, zn, cin, ss, base, acc),
    Equal.trans(Wd.Ds, Wd.DQ{W.Wz{D.Br{Wd.put_bytes(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(goff(inb, n, B))), U32.to_nat(fk(zn, inb, n, B, cin))), W.shift(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), fsw(B), n), fn1(n, B)), (B - fsw(B) : U32), (fn1(n, B) + fk(zn, inb, n, B, cin) : U32), Hb.rbuf(Ws.srd(s)), Hb.rcnt(Ws.srd(s))}, Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.sph(s), Ws.slast(s)}, gi1(inb, B), U64.eq(U64.add_u32(goff(inb, n, B), fk(zn, inb, n, B, cin)), zn), ss, base, acc},
      Wd.DQ{W.Wz{D.Br{Wd.put_bytes(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(goff(inb, n, b))), bK(zn, inb, n, b, cin)), W.shift(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), fsw(b), n), fn1(n, b)), (B - fsw(b) : U32), (fn1(n, b) + fk(zn, inb, n, b, cin) : U32), Hb.rbuf(Ws.srd(s)), Hb.rcnt(Ws.srd(s))}, Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.sph(s), Ws.slast(s)}, gi1(inb, b), U64.eq(U64.add_u32(goff(inb, n, b), fk(zn, inb, n, b, cin)), zn), ss, base, acc},
      Wd.DQ{Ws.wz(d, Wp.win(z, Nat.add(I, bS(b)), Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin))), (fn1(n, b) + fk(zn, inb, n, b, cin) : U32), e, os, pos, ssh(s, fsw(b), bS(b)), Ws.KL{}), gi1(inb, b), U64.eq(U64.add_u32(goff(inb, n, b), fk(zn, inb, n, b, cin)), zn), ss, base, acc},
      t1,
      Equal.trans(Wd.Ds, Wd.DQ{W.Wz{D.Br{Wd.put_bytes(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(goff(inb, n, b))), bK(zn, inb, n, b, cin)), W.shift(Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), fsw(b), n), fn1(n, b)), (B - fsw(b) : U32), (fn1(n, b) + fk(zn, inb, n, b, cin) : U32), Hb.rbuf(Ws.srd(s)), Hb.rcnt(Ws.srd(s))}, Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.sph(s), Ws.slast(s)}, gi1(inb, b), U64.eq(U64.add_u32(goff(inb, n, b), fk(zn, inb, n, b, cin)), zn), ss, base, acc},
        Wd.DQ{W.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, Nat.add(I, bS(b)), Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin))))), (B - fsw(b) : U32), (fn1(n, b) + fk(zn, inb, n, b, cin) : U32), Hb.rbuf(Ws.srd(s)), Hb.rcnt(Ws.srd(s))}, Arr.AR.toArr(Pk.packr(e, os)), pos, Ws.sph(s), Ws.slast(s)}, gi1(inb, b), U64.eq(U64.add_u32(goff(inb, n, b), fk(zn, inb, n, b, cin)), zn), ss, base, acc},
        Wd.DQ{Ws.wz(d, Wp.win(z, Nat.add(I, bS(b)), Nat.add(Nat.sub(N, bS(b)), bK(zn, inb, n, b, cin))), (fn1(n, b) + fk(zn, inb, n, b, cin) : U32), e, os, pos, ssh(s, fsw(b), bS(b)), Ws.KL{}), gi1(inb, b), U64.eq(U64.add_u32(goff(inb, n, b), fk(zn, inb, n, b, cin)), zn), ss, base, acc}, t2, t3)))

# The invariant after a fill
# --------------------------

def PF(+eof2: Bool, +N2: Nat, +X: Nat, +h: {Nat.is_lt(N2, X) == False{} : Bool}) -> {Bool.and(Bool.not(eof2), Nat.is_lt(N2, X)) == False{} : Bool}:
  Equal.trans(Bool, Bool.and(Bool.not(eof2), Nat.is_lt(N2, X)), Bool.and(Bool.not(eof2), False{}), False{}, Equal.cong(Bool, Bool, v => Bool.and(Bool.not(eof2), v), Nat.is_lt(N2, X), False{}, h), Nt.andF(Bool.not(eof2)))

# the moved reader keeps rinv
def RINV(+r: Hb.RS, +sw: U32, +Sx: Nat, +hi: {Hb.rinv(r) == True{} : Bool}, +hs: {U32.to_nat((Hb.rpos(r) - sw : U32)) == Nat.sub(Hb.rP(r), Sx) : Nat}) -> {Hb.rinv(rsh(r, sw, Sx)) == True{} : Bool}:
  +hrest = Arr.BP.and.r(Nat.is_eq(U32.to_nat(Hb.rpos(r)), Hb.rP(r)), Bool.and(Nat.is_eq(U32.to_nat(Hb.rcnt(r)), Hb.rC(r)), Bool.and(U32.is_eq(U32.shrn(Hb.rbuf(r), Hb.rC(r)), 0), Nat.is_lt(Hb.rC(r), 33n))), hi)
  +e1 = Equal.trans(Bool, Nat.is_eq(U32.to_nat((Hb.rpos(r) - sw : U32)), Nat.sub(Hb.rP(r), Sx)), Nat.is_eq(Nat.sub(Hb.rP(r), Sx), Nat.sub(Hb.rP(r), Sx)), True{},
    Equal.cong(Nat, Bool, v => Nat.is_eq(v, Nat.sub(Hb.rP(r), Sx)), U32.to_nat((Hb.rpos(r) - sw : U32)), Nat.sub(Hb.rP(r), Sx), hs),
    Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Nat.cmp(Nat.sub(Hb.rP(r), Sx), Nat.sub(Hb.rP(r), Sx)), EQ{}, Nt.ncmp(Nat.sub(Hb.rP(r), Sx))))
  Equal.trans(Bool, Bool.and(Nat.is_eq(U32.to_nat((Hb.rpos(r) - sw : U32)), Nat.sub(Hb.rP(r), Sx)), Bool.and(Nat.is_eq(U32.to_nat(Hb.rcnt(r)), Hb.rC(r)), Bool.and(U32.is_eq(U32.shrn(Hb.rbuf(r), Hb.rC(r)), 0), Nat.is_lt(Hb.rC(r), 33n)))),
    Bool.and(True{}, Bool.and(Nat.is_eq(U32.to_nat(Hb.rcnt(r)), Hb.rC(r)), Bool.and(U32.is_eq(U32.shrn(Hb.rbuf(r), Hb.rC(r)), 0), Nat.is_lt(Hb.rC(r), 33n)))), True{},
    Equal.cong(Bool, Bool, v => Bool.and(v, Bool.and(Nat.is_eq(U32.to_nat(Hb.rcnt(r)), Hb.rC(r)), Bool.and(U32.is_eq(U32.shrn(Hb.rbuf(r), Hb.rC(r)), 0), Nat.is_lt(Hb.rC(r), 33n)))), Nat.is_eq(U32.to_nat((Hb.rpos(r) - sw : U32)), Nat.sub(Hb.rP(r), Sx)), True{}, e1),
    hrest)

# GI after a fill: the reader moved back by Sx, the window from I2 = I + Sx
def GIF(+mfl: U32, +z: List<&2, U32>, +I: Nat, +N: Nat, +I2: Nat, +N2: Nat, +eof2: Bool, +T: List<&2, Bool>, +Q: Nat, +F: List<&2, U32>, +m: Wm.Mp, +r: Hb.RS, +sw: U32, +Sx: Nat, +os: List<&2, U32>, +G: List<&2, U32>, +pos: U32,
    +g: Wh.GI(mfl, 16n, z, I, N, False{}, T, Q, F, m, r, os, G, pos), +hs: {U32.to_nat((Hb.rpos(r) - sw : U32)) == Nat.sub(Hb.rP(r), Sx) : Nat}, +hP2: {Nat.is_lt(N2, Nat.sub(Hb.rP(r), Sx)) == False{} : Bool}, +eV: {Nat.add(I2, Nat.sub(Hb.rP(r), Sx)) == Nat.add(I, Hb.rP(r)) : Nat})
    -> Wh.GI(mfl, 16n, z, I2, N2, eof2, T, Q, F, m, rsh(r, sw, Sx), os, G, pos):
  match g:
    case (+hi, +g1):
      match g1:
        case (+hP, +g2):
          match g2:
            case (+hV, +g3):
              (RINV(r, sw, Sx, hi, hs), (PF(eof2, N2, Nat.sub(Hb.rP(r), Sx), hP2), (Equal.trans(List<&2, Bool>, Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), 16n), Nat.add(I2, Nat.sub(Hb.rP(r), Sx)), Hb.rC(r), Hb.rbuf(r)), Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), 16n), Nat.add(I, Hb.rP(r)), Hb.rC(r), Hb.rbuf(r)), S.app(Wm.menc(m), T),
                Equal.cong(Nat, List<&2, Bool>, v => Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), 16n), v, Hb.rC(r), Hb.rbuf(r)), Nat.add(I2, Nat.sub(Hb.rP(r), Sx)), Nat.add(I, Hb.rP(r)), eV), hV), g3)))

# Exported: INV after a fill, at any eof
def INV.F(+mfl: U32, +z: List<&2, U32>, +I: Nat, +N: Nat, +I2: Nat, +N2: Nat, +eof2: Bool, +T: List<&2, Bool>, +Q: Nat, +F: List<&2, U32>, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +sw: U32, +Sx: Nat, +s: Ws.Sp,
    +hI: Ws.INV(mfl, 16n, z, I, N, False{}, T, Q, F, G, os, pos, s), +hs: {U32.to_nat((Hb.rpos(Ws.srd(s)) - sw : U32)) == Nat.sub(Hb.rP(Ws.srd(s)), Sx) : Nat}, +hP2: {Nat.is_lt(N2, Nat.sub(Hb.rP(Ws.srd(s)), Sx)) == False{} : Bool}, +eV: {Nat.add(I2, Nat.sub(Hb.rP(Ws.srd(s)), Sx)) == Nat.add(I, Hb.rP(Ws.srd(s))) : Nat})
    -> Ws.INV(mfl, 16n, z, I2, N2, eof2, T, Q, F, G, os, pos, ssh(s, sw, Sx)):
  match s:
    case Ws.SH{+r, +o, +fs, +ps, +last}:
      match hI:
        case (+g, +q):
          (GIF(mfl, z, I, N, I2, N2, eof2, T, Q, F, Wm.MH{o, fs, ps}, r, sw, Sx, os, G, pos, g, hs, hP2, eV), q)
    case Ws.SU{+r, +l1, +l2, +ts, +fin, +o, +fs, +ps, +dl1, +Lt1, +nU1, +dl2, +Lt2, +nU2}:
      match hI:
        case (+g, +q):
          (GIF(mfl, z, I, N, I2, N2, eof2, T, Q, F, Wm.MU{l1, l2, ts, fin, o, fs, ps}, r, sw, Sx, os, G, pos, g, hs, hP2, eV), q)
    case Ws.SS{+p, +P, +bs, +fin, +o, +fs, +ps, +left}:
      match hI:
        case (+g, +q):
          (GIF(mfl, z, I, N, I2, N2, eof2, T, Q, F, Wm.MS{bs, fin, o, fs, ps}, Hb.RS{p, 0, 0, P, 0n}, sw, Sx, os, G, pos, g, hs, hP2, eV), q)
    case Ws.SE{+r, +o, +ps}:
      match hI:
        case (+g, +q):
          (GIF(mfl, z, I, N, I2, N2, eof2, T, Q, F, Wm.MH{o, [], ps}, r, sw, Sx, os, G, pos, g, hs, hP2, eV), q)
