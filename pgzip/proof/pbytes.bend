# The accept step's planes are bytes: plane 1 of anything, plane 2 of the
# markers below 32768 (planes.bend), what rmap makes of them, and every
# window that is a suffix (sfx.bend's ACC3 form), so accr.bend's ACCR
# applies to the planes' windows.
import Base
import ../../deflate/SPEC.bend as S
import ../specx.bend as X
import ../planes.bend as Pl
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/divmod.bend as Dm
import ./lst.bend as Ls
import ./plst.bend as Ps
import ./planes.bend as Pn
import ./valid.bend as Va

def u256(+m: U32, +h: {Nat.is_lt(U32.to_nat(m), 256n) == True{} : Bool}) -> {U32.is_lt(m, 256) == True{} : Bool}:
  Equal.trans(Bool, U32.is_lt(m, 256), Nat.is_lt(U32.to_nat(m), U32.to_nat(256)), True{}, Arr.AR.u32.lt(m, 256), h)

def pl1.b(+k: U32) -> {U32.is_lt(Pl.pl1(k), 256) == True{} : Bool}:
  u256(U32.mod(k, 256), Nt.ud.lt(k, 256, Dm.div.ok(k, 256, {==}, {==})))

def pl2.c(c: Bool, +x: U32, +hq: {Nat.is_lt(U32.to_nat(x), 128n) == True{} : Bool}) -> {U32.is_lt(Pl.pl2s(c, x), 256) == True{} : Bool}:
  match c:
    case True{}:
      +ey = Arr.BP.U.add(128, x, Nt.lelt(Nat.add(U32.to_nat(128), U32.to_nat(x)), Nat.add(128n, 128n), Arr.C4.Nat.up(32n, 1n), Nt.lt.succ(U32.to_nat(x), 128n, hq), Pn.B256()))
      u256((128 + x : U32), Equal.trans(Bool, Nat.is_lt(U32.to_nat((128 + x : U32)), 256n), Nat.is_lt(Nat.add(U32.to_nat(128), U32.to_nat(x)), 256n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 256n), U32.to_nat((128 + x : U32)), Nat.add(U32.to_nat(128), U32.to_nat(x)), ey), hq))
    case False{}:
      u256(x, Arr.BP.lt.trans(U32.to_nat(x), 128n, 256n, hq, {==}))

def pl2.b(+k: U32, +N: Nat, +hN: {Nat.mul(128n, 256n) == N : Nat}, +hK: {Nat.is_lt(U32.to_nat(k), N) == True{} : Bool}) -> {U32.is_lt(Pl.pl2(k), 256) == True{} : Bool}:
  +e = Nt.ud.eq(k, 256, Dm.div.ok(k, 256, {==}, {==}))
  +Q = U32.to_nat(U32.div(k, 256))
  +R = U32.to_nat(U32.mod(k, 256))
  +hq = Pn.Q128(Q, R, U32.to_nat(k), N, hN, e, hK, Nat.is_lt(Q, 128n), {==})
  pl2.c(U32.is_lt(U32.mod(k, 256), 128), U32.div(k, 256), hq)

# Exported: plane 1 is bytes
def isb.p1(xs: List<&2, U32>) -> {S.is_bytes(X.plane1(xs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Arr.BP.and.mk(U32.is_lt(Pl.pl1(x), 256), S.is_bytes(X.plane1(t)), pl1.b(x), isb.p1(t))

def isb.p2.go(n: Nat, +c: U32, +N: Nat, +hN: {Nat.mul(128n, 256n) == N : Nat}, +hup: {Nat.is_lt(N, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(U32.to_nat(c), n), 1n+N) == True{} : Bool}) -> {S.is_bytes(X.plane2(X.marks_go(n, c))) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+(+k):
      +tc = U32.to_nat(c)
      +ea = Ls.add.succ(tc, k)
      +hb0 = Equal.trans(Bool, Nat.is_lt(1n+Nat.add(tc, k), 1n+N), Nat.is_lt(Nat.add(tc, 1n+k), 1n+N), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+N), 1n+Nat.add(tc, k), Nat.add(tc, 1n+k), Equal.sym(Nat, Nat.add(tc, 1n+k), 1n+Nat.add(tc, k), ea)), hb)
      +hK = Nt.lelt(tc, Nat.add(tc, k), N, Nt.le.addr(tc, k), hb0)
      +hU = Nt.lelt(1n+tc, N, Arr.C4.Nat.up(32n, 1n), hK, hup)
      +ec = Nt.succ.gen(c, tc, {==}, hU)
      +hb1 = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat((c + 1 : U32)), k), 1n+N), Nat.is_lt(1n+Nat.add(tc, k), 1n+N), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+N), Nat.add(U32.to_nat((c + 1 : U32)), k), 1n+Nat.add(tc, k), Equal.cong(Nat, Nat, z => Nat.add(z, k), U32.to_nat((c + 1 : U32)), 1n+tc, ec)), hb0)
      Arr.BP.and.mk(U32.is_lt(Pl.pl2(c), 256), S.is_bytes(X.plane2(X.marks_go(k, (c + 1 : U32)))), pl2.b(c, N, hN, hK), isb.p2.go(k, (c + 1 : U32), N, hN, hup, hb1))

# Exported: plane 2 of the 32768 markers is bytes
def isb.p2(+N: Nat, +hN: {Nat.mul(128n, 256n) == N : Nat}) -> {S.is_bytes(X.plane2(X.marks_go(N, 0))) == True{} : Bool}:
  +hup = Equal.trans(Bool, Nat.is_lt(N, Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(Nat.mul(128n, 256n), Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), N, Nat.mul(128n, 256n), Equal.sym(Nat, Nat.mul(128n, 256n), N, hN)), Equal.trans(Bool, Nat.is_lt(Nat.mul(128n, 256n), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(32768n, Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.mul(128n, 256n), 32768n, Ps.M128()), {==}))
  isb.p2.go(N, 0, N, hN, hup, Nt.lt.self2(N))

def res.b(+w: List<&2, U32>, +y: U32, c: Bool, +ec: {U32.is_lt(y, 256) == c : Bool}, +hw: {S.is_bytes(w) == True{} : Bool}) -> {U32.is_lt(X.res.if(w, y, c), 256) == True{} : Bool}:
  match c:
    case True{}:
      ec
    case False{}:
      Va.isb.at(w, Nat.sub(U32.to_nat(y), 256n), hw)

# Exported: rmap through bytes is bytes
def isb.rmap(+w: List<&2, U32>, ys: List<&2, U32>, +hw: {S.is_bytes(w) == True{} : Bool}) -> {S.is_bytes(X.rmap(w, ys)) == True{} : Bool}:
  match ys:
    case Nil{}:
      {==}
    case Con{+y, +t}:
      Arr.BP.and.mk(U32.is_lt(X.res(w, y), 256), S.is_bytes(X.rmap(w, t)), res.b(w, y, U32.is_lt(y, 256), {==}, hw), isb.rmap(w, t, hw))

def isb.lappr(a: List<&2, U32>, +b: List<&2, U32>, +h: {S.is_bytes(Lk.lapp(a, b)) == True{} : Bool}) -> {S.is_bytes(b) == True{} : Bool}:
  match a:
    case Nil{}:
      h
    case Con{+x, +t}:
      isb.lappr(t, b, Arr.BP.and.r(U32.is_lt(x, 256), S.is_bytes(Lk.lapp(t, b)), h))

# Exported: a window that is a suffix of rmap(P, Y), P bytes, is bytes
def isb.win(+P: List<&2, U32>, +hP: {S.is_bytes(P) == True{} : Bool}, +Y: List<&2, U32>, +os: List<&2, U32>, +d: List<&2, U32>, +e: {Lk.lapp(X.rmap(P, Y), []) == Lk.lapp(d, Lk.lapp(os, [])) : List<&2, U32>}) -> {S.is_bytes(os) == True{} : Bool}:
  +r = X.rmap(P, Y)
  +h0 = Equal.trans(Bool, S.is_bytes(Lk.lapp(r, [])), S.is_bytes(r), True{}, Equal.cong(List<&2, U32>, Bool, z => S.is_bytes(z), Lk.lapp(r, []), r, Lk.lapp.nil(r)), isb.rmap(P, Y, hP))
  +h1 = Equal.trans(Bool, S.is_bytes(Lk.lapp(d, Lk.lapp(os, []))), S.is_bytes(Lk.lapp(r, [])), True{}, Equal.cong(List<&2, U32>, Bool, z => S.is_bytes(z), Lk.lapp(d, Lk.lapp(os, [])), Lk.lapp(r, []), Equal.sym(List<&2, U32>, Lk.lapp(r, []), Lk.lapp(d, Lk.lapp(os, [])), e)), h0)
  +h2 = isb.lappr(d, Lk.lapp(os, []), h1)
  Equal.trans(Bool, S.is_bytes(os), S.is_bytes(Lk.lapp(os, [])), True{}, Equal.cong(List<&2, U32>, Bool, z => S.is_bytes(z), os, Lk.lapp(os, []), Equal.sym(List<&2, U32>, Lk.lapp(os, []), os, Lk.lapp.nil(os))), h2)
