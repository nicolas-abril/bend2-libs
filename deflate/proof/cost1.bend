# Cost, part 1 (PROOF-PLAN.md, "Cost"): the exact bit lengths of
# stream.bend's blocks. A dynamic block is 17 header bits, 3 per sent
# code-length length, the run-length tokens' code and extra bits, and the
# tokens' code and extra bits with the end of block: the sum df_cost
# computes as dyn. A stored block is 35 bits, the pad and 8 per byte.
import Base
import ./spec.bend as S
import ./stream.bend as St
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ./topa.bend as Ta
import ../deflate.bend as D

# Models
# ------

def tkN(+lit: List<&2, Nat>, +dst: List<&2, Nat>, +t: St.Tk) -> Nat:
  match t:
    case St.TL{+b}:
      S.nth(lit, U32.to_nat(b))
    case St.TC{+lc, +lx, +dc, +dx}:
      Nat.add(S.nth(lit, Nat.add(257n, U32.to_nat(lc))), Nat.add(U32.to_nat(D.len_extra(lc)), Nat.add(S.nth(dst, U32.to_nat(dc)), U32.to_nat(D.dist_extra(dc)))))

# the tokens' bits, end of block included
def tsN(+lit: List<&2, Nat>, +dst: List<&2, Nat>, +ts: List<&2, St.Tk>) -> Nat:
  match ts:
    case Nil{}:
      S.nth(lit, 256n)
    case Con{+t, +r}:
      Nat.add(tkN(lit, dst, t), tsN(lit, dst, r))

# the run-length tokens' bits
def rtN(+cl: List<&2, Nat>, +rs: List<&2, St.Rt>) -> Nat:
  match rs:
    case Nil{}:
      0n
    case Con{+r, +t}:
      match r:
        case St.Rt{+s, +x}:
          Nat.add(Nat.add(S.nth(cl, U32.to_nat(s)), St.rbits(s)), rtN(cl, t))

def m3(k: Nat) -> Nat:
  match k:
    case 0n:
      0n
    case 1n+(+p):
      3n+m3(p)

# Lengths
# -------

def bl2(+xs: List<&2, Bool>, +ys: List<&2, Bool>, +n: Nat, +m: Nat, +ex: {S.blen(xs) == n : Nat}, +ey: {S.blen(ys) == m : Nat}) -> {S.blen(S.app(xs, ys)) == Nat.add(n, m) : Nat}:
  %ex : {S.blen(S.app(xs, ys)) == Nat.add(_, m) : Nat}
  %ey : {S.blen(S.app(xs, ys)) == Nat.add(S.blen(xs), _) : Nat}
  Ta.blen.app(xs, ys)

def blen.bitsn(k: Nat, +v: U32) -> {S.blen(S.bitsn(k, v)) == k : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => 1n+z, S.blen(S.bitsn(p, U32.shrn(v, 1n))), p, blen.bitsn(p, U32.shrn(v, 1n)))

def blen.zeros(k: Nat) -> {S.blen(S.zeros(k)) == k : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => 1n+z, S.blen(S.zeros(p)), p, blen.zeros(p))

def blen.hb(+l: List<&2, Nat>, +s: Nat) -> {S.blen(S.hbits(l, s)) == S.nth(l, s) : Nat}:
  Ta.blen.msb(S.nth(l, s), S.hcode(l, s))

def BL.enct(+lit: List<&2, Nat>, +dst: List<&2, Nat>, +t: St.Tk) -> {S.blen(St.enct(lit, dst, t)) == tkN(lit, dst, t) : Nat}:
  match t:
    case St.TL{+b}:
      blen.hb(lit, U32.to_nat(b))
    case St.TC{+lc, +lx, +dc, +dx}:
      +E1 = U32.to_nat(D.len_extra(lc))
      +E2 = U32.to_nat(D.dist_extra(dc))
      +H2 = S.hbits(dst, U32.to_nat(dc))
      +B2 = S.bitsn(E2, dx)
      +B1 = S.bitsn(E1, lx)
      bl2(S.hbits(lit, Nat.add(257n, U32.to_nat(lc))), S.app(B1, S.app(H2, B2)), S.nth(lit, Nat.add(257n, U32.to_nat(lc))), Nat.add(E1, Nat.add(S.nth(dst, U32.to_nat(dc)), E2)), blen.hb(lit, Nat.add(257n, U32.to_nat(lc))),
        bl2(B1, S.app(H2, B2), E1, Nat.add(S.nth(dst, U32.to_nat(dc)), E2), blen.bitsn(E1, lx),
          bl2(H2, B2, S.nth(dst, U32.to_nat(dc)), E2, blen.hb(dst, U32.to_nat(dc)), blen.bitsn(E2, dx))))

def BL.encts(+lit: List<&2, Nat>, +dst: List<&2, Nat>, +ts: List<&2, St.Tk>) -> {S.blen(St.encts(lit, dst, ts)) == tsN(lit, dst, ts) : Nat}:
  match ts:
    case Nil{}:
      blen.hb(lit, 256n)
    case Con{+t, +r}:
      bl2(St.enct(lit, dst, t), St.encts(lit, dst, r), tkN(lit, dst, t), tsN(lit, dst, r), BL.enct(lit, dst, t), BL.encts(lit, dst, r))

def BL.encr(+cl: List<&2, Nat>, +rs: List<&2, St.Rt>) -> {S.blen(St.encr(cl, rs)) == rtN(cl, rs) : Nat}:
  match rs:
    case Nil{}:
      {==}
    case Con{+r, +t}:
      match r:
        case St.Rt{+s, +x}:
          bl2(S.app(S.hbits(cl, U32.to_nat(s)), S.bitsn(St.rbits(s), x)), St.encr(cl, t), Nat.add(S.nth(cl, U32.to_nat(s)), St.rbits(s)), rtN(cl, t),
            bl2(S.hbits(cl, U32.to_nat(s)), S.bitsn(St.rbits(s), x), S.nth(cl, U32.to_nat(s)), St.rbits(s), blen.hb(cl, U32.to_nat(s)), blen.bitsn(St.rbits(s), x)),
            BL.encr(cl, t))

def BL.enccl(k: Nat, +i: Nat, +cl: List<&2, Nat>) -> {S.blen(St.enccl(k, i, cl)) == m3(k) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      bl2(S.bitsn(3n, U32.from_nat(S.nth(cl, U32.to_nat(D.cl_order(U32.from_nat(i)))))), St.enccl(p, 1n+i, cl), 3n, m3(p), blen.bitsn(3n, U32.from_nat(S.nth(cl, U32.to_nat(D.cl_order(U32.from_nat(i)))))), BL.enccl(p, 1n+i, cl))

# a dynamic block: 17 + 3 ncl + run-length bits + token bits
def BL.dyn(+fin: Bool, +o: Nat, +nl: Nat, +nd: Nat, +nc: Nat, +cl: List<&2, Nat>, +rle: List<&2, St.Rt>, +lit: List<&2, Nat>, +dst: List<&2, Nat>, +ts: List<&2, St.Tk>) -> {S.blen(St.encb(fin, o, St.BD{nl, nd, nc, cl, rle, lit, dst, ts})) == Nat.add(17n, Nat.add(m3(nc), Nat.add(rtN(cl, rle), tsN(lit, dst, ts)))) : Nat}:
  +R = St.encr(cl, rle)
  +X = St.encts(lit, dst, ts)
  +C = St.enccl(nc, 0n, cl)
  +b4 = S.bitsn(4n, U32.from_nat(Nat.sub(nc, 4n)))
  +b5d = S.bitsn(5n, U32.from_nat(Nat.sub(nd, 1n)))
  +b5l = S.bitsn(5n, U32.from_nat(Nat.sub(nl, 257n)))
  +N = Nat.add(m3(nc), Nat.add(rtN(cl, rle), tsN(lit, dst, ts)))
  +eA = bl2(C, S.app(R, X), m3(nc), Nat.add(rtN(cl, rle), tsN(lit, dst, ts)), BL.enccl(nc, 0n, cl), bl2(R, X, rtN(cl, rle), tsN(lit, dst, ts), BL.encr(cl, rle), BL.encts(lit, dst, ts)))
  +eB = bl2(b4, S.app(C, S.app(R, X)), 4n, N, blen.bitsn(4n, U32.from_nat(Nat.sub(nc, 4n))), eA)
  +eC = bl2(b5d, S.app(b4, S.app(C, S.app(R, X))), 5n, Nat.add(4n, N), blen.bitsn(5n, U32.from_nat(Nat.sub(nd, 1n))), eB)
  +eD = bl2(b5l, S.app(b5d, S.app(b4, S.app(C, S.app(R, X)))), 5n, Nat.add(5n, Nat.add(4n, N)), blen.bitsn(5n, U32.from_nat(Nat.sub(nl, 257n))), eC)
  bl2([fin, False{}, True{}], S.app(b5l, S.app(b5d, S.app(b4, S.app(C, S.app(R, X))))), 3n, Nat.add(5n, Nat.add(5n, Nat.add(4n, N))), {==}, eD)

# a stored block: 35 + pad + 8 per byte
def BL.sto(+fin: Bool, +o: Nat, +bs: List<&2, U32>) -> {S.blen(St.encb(fin, o, St.BS{bs})) == Nat.add(35n, Nat.add(St.pad(Nat.add(o, 3n)), Ta.d8(Pk.lenn(bs)))) : Nat}:
  +n = St.lenb(bs)
  +P = St.pad(Nat.add(o, 3n))
  +L1 = S.bitsn(16n, U32.from_nat(n))
  +L2 = S.bitsn(16n, U32.xor(U32.from_nat(n), 65535))
  +B = S.bbits(bs)
  +D8 = Ta.d8(Pk.lenn(bs))
  +e1 = bl2(L2, B, 16n, D8, blen.bitsn(16n, U32.xor(U32.from_nat(n), 65535)), Ta.blen.bb(bs))
  +e2 = bl2(L1, S.app(L2, B), 16n, Nat.add(16n, D8), blen.bitsn(16n, U32.from_nat(n)), e1)
  +e3 = bl2(S.zeros(P), S.app(L1, S.app(L2, B)), P, Nat.add(16n, Nat.add(16n, D8)), blen.zeros(P), e2)
  +e4 = bl2([fin, False{}, False{}], S.app(S.zeros(P), S.app(L1, S.app(L2, B))), 3n, Nat.add(P, Nat.add(16n, Nat.add(16n, D8))), {==}, e3)
  Equal.trans(Nat, S.blen(St.encb(fin, o, St.BS{bs})), Nat.add(3n, Nat.add(P, Nat.add(16n, Nat.add(16n, D8)))), Nat.add(35n, Nat.add(P, D8)), e4,
    Equal.cong(Nat, Nat, z => 3n+z, Nat.add(P, Nat.add(16n, Nat.add(16n, D8))), Nat.add(32n, Nat.add(P, D8)),
      Equal.trans(Nat, Nat.add(P, Nat.add(16n, Nat.add(16n, D8))), Nat.add(P, Nat.add(32n, D8)), Nat.add(32n, Nat.add(P, D8)),
        {==},
        Equal.trans(Nat, Nat.add(P, Nat.add(32n, D8)), Nat.add(Nat.add(P, 32n), D8), Nat.add(32n, Nat.add(P, D8)),
          Equal.sym(Nat, Nat.add(Nat.add(P, 32n), D8), Nat.add(P, Nat.add(32n, D8)), Arr.C4.Nat.add_assoc(P, 32n, D8)),
          Equal.trans(Nat, Nat.add(Nat.add(P, 32n), D8), Nat.add(Nat.add(32n, P), D8), Nat.add(32n, Nat.add(P, D8)),
            Equal.cong(Nat, Nat, z => Nat.add(z, D8), Nat.add(P, 32n), Nat.add(32n, P), Arr.C4.Nat.add_comm(P, 32n)),
            Arr.C4.Nat.add_assoc(32n, P, D8))))))
