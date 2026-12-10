# Step 5 of PROOF-PLAN.md's "Streaming", the numbers window_complete gives
# the drive: the output window's limit out_lim() = 2^20 - 16 against Bd(18)
# and Q = 2^15 (LIM3, LIM, LIMQ), and the fuel measure's room, qm(2^15,
# 2^20) above any output under 2^30 (QBIG). No closed big Nat is ever
# compared: U32 comparisons of the constants, then their values by
# subtraction (BP.U.sub) and pow.val.
import Base
import ./spec.bend as S
import ./hufflens.bend as Hl
import ./wacc.bend as Wc
import ./wfill.bend as Wf
import ../wdrive.bend as Wd
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/divmod.bend as DM

# Bd(d) is 2^(d + 2)
def BDP(+d: Nat) -> {Lk.Bd(d) == Arr.AR.P2(2n+d) : Nat}:
  {==}

# b - a's value, a <= b
def USB(+a: U32, +b: U32, +h: {U32.is_lt(b, a) == False{} : Bool}) -> {Nat.add(U32.to_nat(a), U32.to_nat((b - a : U32))) == U32.to_nat(b) : Nat}:
  +hn = Nt.u.nlt(b, a, h)
  Equal.trans(Nat, Nat.add(U32.to_nat(a), U32.to_nat((b - a : U32))), Nat.add(U32.to_nat(a), Nat.sub(U32.to_nat(b), U32.to_nat(a))), U32.to_nat(b),
    Equal.cong(Nat, Nat, x => Nat.add(U32.to_nat(a), x), U32.to_nat((b - a : U32)), Nat.sub(U32.to_nat(b), U32.to_nat(a)), Arr.BP.U.sub(b, a, hn)),
    DM.add_sub(U32.to_nat(a), U32.to_nat(b), hn))

# Exported: lim + 3 < Bd(18)
def LIM3() -> {Nat.is_lt(Nat.add(U32.to_nat(Wd.out_lim()), 3n), Lk.Bd(18n)) == True{} : Bool}:
  +L = U32.to_nat(Wd.out_lim())
  +pw = Arr.AR.A.pow(20n)
  +D = U32.to_nat((pw - Wd.out_lim() : U32))
  +eP = Equal.trans(Nat, U32.to_nat(pw), Arr.AR.P2(20n), Lk.Bd(18n), Arr.AR.pow.val(20n, {==}), Equal.sym(Nat, Lk.Bd(18n), Arr.AR.P2(20n), BDP(18n)))
  +e1 = Equal.trans(Nat, Nat.add(L, D), U32.to_nat(pw), Lk.Bd(18n), USB(Wd.out_lim(), pw, {==}), eP)
  +h3 = Equal.trans(Bool, Nat.is_lt(3n, D), Nat.is_lt(U32.to_nat(3), D), True{}, {==}, Equal.trans(Bool, Nat.is_lt(U32.to_nat(3), D), U32.is_lt(3, (pw - Wd.out_lim() : U32)), True{}, Equal.sym(Bool, U32.is_lt(3, (pw - Wd.out_lim() : U32)), Nat.is_lt(U32.to_nat(3), D), Arr.AR.u32.lt(3, (pw - Wd.out_lim() : U32))), {==}))
  Wf.RWR(Nat.add(L, 3n), Lk.Bd(18n), Nat.add(L, D), True{}, Equal.sym(Nat, Nat.add(L, D), Lk.Bd(18n), e1), Equal.trans(Bool, Nat.is_lt(Nat.add(L, 3n), Nat.add(L, D)), Nat.is_lt(3n, D), True{}, Wc.ADDLT(L, 3n, D), h3))

# Exported: lim < Bd(18)
def LIM() -> {Nat.is_lt(U32.to_nat(Wd.out_lim()), Lk.Bd(18n)) == True{} : Bool}:
  Nt.lelt(U32.to_nat(Wd.out_lim()), Nat.add(U32.to_nat(Wd.out_lim()), 3n), Lk.Bd(18n), Nt.le.addr(U32.to_nat(Wd.out_lim()), 3n), LIM3())

# Exported: 2Q + 3 + 258 < lim, Q = 2^15
def LIMQ(+Q: Nat, +hQ: {S.p2(15n) == Q : Nat}) -> {Nat.is_lt(Nat.add(Nat.add(Q, Nat.add(Q, 3n)), 258n), U32.to_nat(Wd.out_lim())) == True{} : Bool}:
  +eq = Hl.e32768(Q, hQ)
  +R1 = (Wd.out_lim() - 32768 : U32)
  +R2 = (R1 - 32768 : U32)
  +L = U32.to_nat(Wd.out_lim())
  +e1 = Equal.trans(Nat, Nat.add(Q, U32.to_nat(R1)), Nat.add(U32.to_nat(32768), U32.to_nat(R1)), L, Equal.cong(Nat, Nat, x => Nat.add(x, U32.to_nat(R1)), Q, U32.to_nat(32768), Equal.sym(Nat, U32.to_nat(32768), Q, eq)), USB(32768, Wd.out_lim(), {==}))
  +e2 = Equal.trans(Nat, Nat.add(Q, U32.to_nat(R2)), Nat.add(U32.to_nat(32768), U32.to_nat(R2)), U32.to_nat(R1), Equal.cong(Nat, Nat, x => Nat.add(x, U32.to_nat(R2)), Q, U32.to_nat(32768), Equal.sym(Nat, U32.to_nat(32768), Q, eq)), USB(32768, R1, {==}))
  +eL = Equal.trans(Nat, Nat.add(Q, Nat.add(Q, U32.to_nat(R2))), Nat.add(Q, U32.to_nat(R1)), L, Equal.cong(Nat, Nat, x => Nat.add(Q, x), Nat.add(Q, U32.to_nat(R2)), U32.to_nat(R1), e2), e1)
  +eA = Equal.trans(Nat, Nat.add(Nat.add(Q, Nat.add(Q, 3n)), 258n), Nat.add(Q, Nat.add(Nat.add(Q, 3n), 258n)), Nat.add(Q, Nat.add(Q, 261n)), Arr.C4.Nat.add_assoc(Q, Nat.add(Q, 3n), 258n),
    Equal.cong(Nat, Nat, x => Nat.add(Q, x), Nat.add(Nat.add(Q, 3n), 258n), Nat.add(Q, 261n), Arr.C4.Nat.add_assoc(Q, 3n, 258n)))
  +h3 = Equal.trans(Bool, Nat.is_lt(261n, U32.to_nat(R2)), Nat.is_lt(U32.to_nat(261), U32.to_nat(R2)), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, U32.to_nat(R2)), 261n, U32.to_nat(261), {==}), Equal.trans(Bool, Nat.is_lt(U32.to_nat(261), U32.to_nat(R2)), U32.is_lt(261, R2), True{}, Equal.sym(Bool, U32.is_lt(261, R2), Nat.is_lt(U32.to_nat(261), U32.to_nat(R2)), Arr.AR.u32.lt(261, R2)), {==}))
  +h4 = Equal.trans(Bool, Nat.is_lt(Nat.add(Q, Nat.add(Q, 261n)), Nat.add(Q, Nat.add(Q, U32.to_nat(R2)))), Nat.is_lt(Nat.add(Q, 261n), Nat.add(Q, U32.to_nat(R2))), True{}, Wc.ADDLT(Q, Nat.add(Q, 261n), Nat.add(Q, U32.to_nat(R2))),
    Equal.trans(Bool, Nat.is_lt(Nat.add(Q, 261n), Nat.add(Q, U32.to_nat(R2))), Nat.is_lt(261n, U32.to_nat(R2)), True{}, Wc.ADDLT(Q, 261n, U32.to_nat(R2)), h3))
  Wf.RWL(Nat.add(Nat.add(Q, Nat.add(Q, 3n)), 258n), Nat.add(Q, Nat.add(Q, 261n)), L, True{}, eA, Wf.RWR(Nat.add(Q, Nat.add(Q, 261n)), L, Nat.add(Q, Nat.add(Q, U32.to_nat(R2))), True{}, Equal.sym(Nat, Nat.add(Q, Nat.add(Q, U32.to_nat(R2))), L, eL), h4))

# The fuel measure's room
# -----------------------

def QADD(+Q: Nat, a: Nat, +b: Nat) -> {Wc.qm(Q, Nat.add(a, b)) == Nat.add(Wc.qm(Q, a), Wc.qm(Q, b)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Nat, Nat.add(Q, Wc.qm(Q, Nat.add(p, b))), Nat.add(Q, Nat.add(Wc.qm(Q, p), Wc.qm(Q, b))), Nat.add(Nat.add(Q, Wc.qm(Q, p)), Wc.qm(Q, b)),
        Equal.cong(Nat, Nat, x => Nat.add(Q, x), Wc.qm(Q, Nat.add(p, b)), Nat.add(Wc.qm(Q, p), Wc.qm(Q, b)), QADD(Q, p, b)),
        Equal.sym(Nat, Nat.add(Nat.add(Q, Wc.qm(Q, p)), Wc.qm(Q, b)), Nat.add(Q, Nat.add(Wc.qm(Q, p), Wc.qm(Q, b))), Arr.C4.Nat.add_assoc(Q, Wc.qm(Q, p), Wc.qm(Q, b))))

def QDB(+Q: Nat, +x: Nat) -> {Wc.qm(Q, Nat.double(x)) == Nat.double(Wc.qm(Q, x)) : Nat}:
  Equal.trans(Nat, Wc.qm(Q, Nat.double(x)), Wc.qm(Q, Nat.add(x, x)), Nat.double(Wc.qm(Q, x)), Equal.cong(Nat, Nat, y => Wc.qm(Q, y), Nat.double(x), Nat.add(x, x), Nt.dbl.add(x)),
    Equal.trans(Nat, Wc.qm(Q, Nat.add(x, x)), Nat.add(Wc.qm(Q, x), Wc.qm(Q, x)), Nat.double(Wc.qm(Q, x)), QADD(Q, x, x), Equal.sym(Nat, Nat.double(Wc.qm(Q, x)), Nat.add(Wc.qm(Q, x), Wc.qm(Q, x)), Nt.dbl.add(Wc.qm(Q, x)))))

# Q 2^k
def QUP(+Q: Nat, k: Nat) -> {Wc.qm(Q, Arr.C4.Nat.up(k, 1n)) == Arr.C4.Nat.up(k, Q) : Nat}:
  match k:
    case 0n:
      Arr.C4.Nat.add_zero(Q)
    case 1n+(+p):
      Equal.trans(Nat, Wc.qm(Q, Nat.double(Arr.C4.Nat.up(p, 1n))), Nat.double(Wc.qm(Q, Arr.C4.Nat.up(p, 1n))), Nat.double(Arr.C4.Nat.up(p, Q)), QDB(Q, Arr.C4.Nat.up(p, 1n)),
        Equal.cong(Nat, Nat, y => Nat.double(y), Wc.qm(Q, Arr.C4.Nat.up(p, 1n)), Arr.C4.Nat.up(p, Q), QUP(Q, p)))

def UPL(k: Nat, +a: Nat, +b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(Arr.C4.Nat.up(k, a), Arr.C4.Nat.up(k, b)) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n+(+p):
      Equal.trans(Bool, Nat.is_lt(Nat.double(Arr.C4.Nat.up(p, a)), Nat.double(Arr.C4.Nat.up(p, b))), Nat.is_lt(Arr.C4.Nat.up(p, a), Arr.C4.Nat.up(p, b)), True{},
        Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Nat.cmp(Nat.double(Arr.C4.Nat.up(p, a)), Nat.double(Arr.C4.Nat.up(p, b))), Nat.cmp(Arr.C4.Nat.up(p, a), Arr.C4.Nat.up(p, b)), Nt.dbl.cmp(Arr.C4.Nat.up(p, a), Arr.C4.Nat.up(p, b))),
        UPL(p, a, b, h))

def P2U(+d: Nat) -> {Arr.AR.P2(d) == Arr.C4.Nat.up(d, 1n) : Nat}:
  {==}

# Exported: an output under 2^30 bytes is below qm(2^15, 2^20)
def QBIG(+X: Nat, +hX: {Nat.is_lt(X, 1n+Arr.AR.P2(30n)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}) -> {Nat.is_lt(X, Wc.qm(Q, Arr.AR.P2(20n))) == True{} : Bool}:
  +u10 = Arr.C4.Nat.up(10n, 1n)
  +u15 = Arr.C4.Nat.up(10n, Arr.C4.Nat.up(5n, 1n))
  +eQ = Equal.trans(Nat, u15, Arr.C4.Nat.up(15n, 1n), Q, Equal.trans(Nat, u15, Arr.C4.Nat.up(Nat.add(10n, 5n), 1n), Arr.C4.Nat.up(15n, 1n), Nt.upa(10n, 5n, 1n), Equal.cong(Nat, Nat, k => Arr.C4.Nat.up(k, 1n), Nat.add(10n, 5n), 15n, {==})),
    Equal.trans(Nat, Arr.C4.Nat.up(15n, 1n), Arr.AR.P2(15n), Q, Equal.sym(Nat, Arr.AR.P2(15n), Arr.C4.Nat.up(15n, 1n), P2U(15n)), Equal.trans(Nat, Arr.AR.P2(15n), S.p2(15n), Q, Hl.PP(15n), hQ)))
  +e30 = Equal.trans(Nat, Arr.AR.P2(30n), Arr.C4.Nat.up(30n, 1n), Arr.C4.Nat.up(20n, u10), P2U(30n), Equal.trans(Nat, Arr.C4.Nat.up(30n, 1n), Arr.C4.Nat.up(Nat.add(20n, 10n), 1n), Arr.C4.Nat.up(20n, u10), Equal.cong(Nat, Nat, k => Arr.C4.Nat.up(k, 1n), 30n, Nat.add(20n, 10n), {==}), Equal.sym(Nat, Arr.C4.Nat.up(20n, u10), Arr.C4.Nat.up(Nat.add(20n, 10n), 1n), Nt.upa(20n, 10n, 1n))))
  +hlt = UPL(20n, u10, u15, UPL(10n, 1n, Arr.C4.Nat.up(5n, 1n), {==}))
  +h1 = Nt.lelt(X, Arr.AR.P2(30n), Arr.C4.Nat.up(20n, u15), hX, Wf.RWL(Arr.AR.P2(30n), Arr.C4.Nat.up(20n, u10), Arr.C4.Nat.up(20n, u15), True{}, e30, hlt))
  +eR = Equal.trans(Nat, Arr.C4.Nat.up(20n, u15), Arr.C4.Nat.up(20n, Q), Wc.qm(Q, Arr.AR.P2(20n)), Equal.cong(Nat, Nat, y => Arr.C4.Nat.up(20n, y), u15, Q, eQ),
    Equal.trans(Nat, Arr.C4.Nat.up(20n, Q), Wc.qm(Q, Arr.C4.Nat.up(20n, 1n)), Wc.qm(Q, Arr.AR.P2(20n)), Equal.sym(Nat, Wc.qm(Q, Arr.C4.Nat.up(20n, 1n)), Arr.C4.Nat.up(20n, Q), QUP(Q, 20n)),
      Equal.cong(Nat, Nat, y => Wc.qm(Q, y), Arr.C4.Nat.up(20n, 1n), Arr.AR.P2(20n), Equal.sym(Nat, Arr.AR.P2(20n), Arr.C4.Nat.up(20n, 1n), P2U(20n)))))
  Wf.RWR(X, Wc.qm(Q, Arr.AR.P2(20n)), Arr.C4.Nat.up(20n, u15), True{}, Equal.sym(Nat, Arr.C4.Nat.up(20n, u15), Wc.qm(Q, Arr.AR.P2(20n)), eR), h1)
