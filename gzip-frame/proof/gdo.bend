# Law output_bound: gdz's GRAT (a Gzip's output is at most qm(Q, |z|)
# bytes, Q = 2^15) in a public form: qm(Q, n) is Nat.mul(n, Q), and
# S.p2(15n) is U64.up(15n, 1n). Hand-written; every step generic in its
# Nats (no closed 2^15 is compared).
import Base
import ../SPEC.bend as G
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/wacc.bend as Wc
import ../../u64/u64.bend as U64
import ./gdz.bend as Gz
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/nat.bend as Nt

# qm(Q, n) == n * Q (both recurse on n)
def QMUL(+Q: Nat, n: Nat) -> {Wc.qm(Q, n) == Nat.mul(n, Q) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, v => Nat.add(Q, v), Wc.qm(Q, p), Nat.mul(p, Q), QMUL(Q, p))

# 2^k two ways
def P2UP(k: Nat) -> {S.p2(k) == U64.up(k, 1n) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, v => Nat.double(v), S.p2(p), U64.up(p, 1n), P2UP(p))

# the law
def OB(+z: List<&2, U32>, +out: List<&2, U32>, v: G.Gzip<z, out>) -> {Nat.is_lt(Pk.lenn(out), 1n+Nat.mul(Pk.lenn(z), U64.up(15n, 1n))) == True{} : Bool}:
  +r = Gz.GRAT(1n+Pk.lenn(z), z, out, S.p2(15n), {==}, Nt.le.refl(Pk.lenn(z)), v)
  +e1 = QMUL(S.p2(15n), Pk.lenn(z))
  +e2 = Equal.cong(Nat, Nat, q => Nat.mul(Pk.lenn(z), q), S.p2(15n), U64.up(15n, 1n), P2UP(15n))
  +e = Equal.trans(Nat, Wc.qm(S.p2(15n), Pk.lenn(z)), Nat.mul(Pk.lenn(z), S.p2(15n)), Nat.mul(Pk.lenn(z), U64.up(15n, 1n)), e1, e2)
  Nt.le.rwb(Pk.lenn(out), Wc.qm(S.p2(15n), Pk.lenn(z)), Nat.mul(Pk.lenn(z), U64.up(15n, 1n)), e, r)
