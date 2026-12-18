# The size fact S5's far walk needs (wfar's DWE through fwalk's FDV): the
# end byte inb + rpos stays below 2^64. fwalk takes it as I + E < 2^64
# (I = inb, I + N = |z|, E = Bd(d) + 2^17 the far view's end); either
# candidate bound for window_sound (PROOF-PLAN xsd 22) gives it:
# SZ1 from |z| < 2^63 and d < 29 (inputs_ok), SZ2 from |z| + Bd(d) +
# 2^17 < 2^64. No closed powers are compared: only abstract exponents.
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/lists.bend as Lk
import ../../u64/u64.bend as U64

# u64.bend's up is the proof kit's
def UPEQ(k: Nat, +v: Nat) -> {U64.up(k, v) == Arr.C4.Nat.up(k, v) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, x => Nat.double(x), U64.up(p, v), Arr.C4.Nat.up(p, v), UPEQ(p, v))

# I <= I + N = Z: I + E <= Z + E
def IZE(+Z: Nat, +I: Nat, +N: Nat, +eZ: {Nat.add(I, N) == Z : Nat}, +E: Nat) -> {Nat.is_lt(Nat.add(I, E), 1n+Nat.add(Z, E)) == True{} : Bool}:
  Nt.add.le.l(I, Z, E, Nt.le.rwb(I, Nat.add(I, N), Z, eZ, Nt.le.addr(I, N)))

# Exported: |z| + Bd(d) + 2^17 < 2^64
def SZ2(+Z: Nat, +I: Nat, +N: Nat, +eZ: {Nat.add(I, N) == Z : Nat}, +d: Nat, +hb: {Nat.is_lt(Nat.add(Z, Nat.add(Lk.Bd(d), Arr.AR.P2(17n))), U64.up(64n, 1n)) == True{} : Bool}, +Wn: Nat, +hW: {U64.up(64n, 1n) == Wn : Nat})
    -> {Nat.is_lt(Nat.add(I, Nat.add(Lk.Bd(d), Arr.AR.P2(17n))), Wn) == True{} : Bool}:
  +E = Nat.add(Lk.Bd(d), Arr.AR.P2(17n))
  Nt.lelt(Nat.add(I, E), Nat.add(Z, E), Wn, IZE(Z, I, N, eZ, E), Nt.lt.sub2(Nat.add(Z, E), Wn, U64.up(64n, 1n), Equal.sym(Nat, U64.up(64n, 1n), Wn, hW), hb))

def BDP(+d: Nat) -> {Lk.Bd(d) == Arr.AR.P2(2n+d) : Nat}:
  {==}

def L1(+d: Nat, +hd: {Nat.is_lt(d, 29n) == True{} : Bool}) -> {Nat.is_lt(Lk.Bd(d), 1n+Arr.C4.Nat.up(62n, 1n)) == True{} : Bool}:
  Nt.lt.le1(Lk.Bd(d), Arr.C4.Nat.up(62n, 1n), Nt.lt.rw(Lk.Bd(d), Arr.AR.P2(2n+d), Arr.C4.Nat.up(62n, 1n), BDP(d), Nt.p2up(2n+d, 62n, Nt.lt.le(29n, d, 60n, hd, {==}))))

def L2() -> {Nat.is_lt(Arr.AR.P2(17n), Arr.C4.Nat.up(62n, 1n)) == True{} : Bool}:
  Nt.p2up(17n, 62n, {==})

# up(1 + k, v) is twice up(k, v)
def UPS(+k: Nat, +v: Nat) -> {Arr.C4.Nat.up(1n+k, v) == Nat.double(Arr.C4.Nat.up(k, v)) : Nat}:
  {==}

def L3(+d: Nat, +hd: {Nat.is_lt(d, 29n) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Lk.Bd(d), Arr.AR.P2(17n)), Arr.C4.Nat.up(63n, 1n)) == True{} : Bool}:
  Nt.lt.sub2(Nat.add(Lk.Bd(d), Arr.AR.P2(17n)), Arr.C4.Nat.up(63n, 1n), Nat.double(Arr.C4.Nat.up(62n, 1n)), UPS(62n, 1n), Nt.addlt(Lk.Bd(d), Arr.AR.P2(17n), Arr.C4.Nat.up(62n, 1n), L1(d, hd), L2()))

def L4(+Z: Nat, +hb: {Nat.is_lt(Z, U64.up(63n, 1n)) == True{} : Bool}) -> {Nat.is_lt(Z, Arr.C4.Nat.up(63n, 1n)) == True{} : Bool}:
  Nt.lt.sub2(Z, Arr.C4.Nat.up(63n, 1n), U64.up(63n, 1n), Equal.sym(Nat, U64.up(63n, 1n), Arr.C4.Nat.up(63n, 1n), UPEQ(63n, 1n)), hb)

# Exported: |z| < 2^63, d < 29
def SZ1(+Z: Nat, +I: Nat, +N: Nat, +eZ: {Nat.add(I, N) == Z : Nat}, +d: Nat, +hd: {Nat.is_lt(d, 29n) == True{} : Bool}, +hb: {Nat.is_lt(Z, U64.up(63n, 1n)) == True{} : Bool}, +Wn: Nat, +hW: {U64.up(64n, 1n) == Wn : Nat})
    -> {Nat.is_lt(Nat.add(I, Nat.add(Lk.Bd(d), Arr.AR.P2(17n))), Wn) == True{} : Bool}:
  Nt.lt.sub2(Nat.add(I, Nat.add(Lk.Bd(d), Arr.AR.P2(17n))), Wn, Nat.double(Arr.C4.Nat.up(63n, 1n)),
    Equal.trans(Nat, Wn, U64.up(64n, 1n), Nat.double(Arr.C4.Nat.up(63n, 1n)), Equal.sym(Nat, U64.up(64n, 1n), Wn, hW), Equal.trans(Nat, U64.up(64n, 1n), Arr.C4.Nat.up(64n, 1n), Nat.double(Arr.C4.Nat.up(63n, 1n)), UPEQ(64n, 1n), UPS(63n, 1n))),
    Nt.addlt(I, Nat.add(Lk.Bd(d), Arr.AR.P2(17n)), Arr.C4.Nat.up(63n, 1n), Nt.lt.le1(I, Arr.C4.Nat.up(63n, 1n), Nt.lelt(I, Z, Arr.C4.Nat.up(63n, 1n), Nt.le.rwb(I, Nat.add(I, N), Z, eZ, Nt.le.addr(I, N)), L4(Z, hb))), L3(d, hd)))
