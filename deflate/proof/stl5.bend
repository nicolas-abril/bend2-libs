# The stream law, part 5 (PROOF-PLAN.md, "Top laws 2"): generic power-of-two
# lemmas for stl4's two closed bounds (still to do, see the end).
import Base
import ./spec.bend as Sp
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ./chunks2.bend as C2
import ./stl1.bend as F
import ./stl2.bend as B2
import ./stl3.bend as B3
import ./stl4.bend as B4
import ../roundtrip.bend as R
import ../../proof-kit/nat.bend as Nt

def up(+a: Nat, +v: Nat) -> Nat:
  Arr.C4.Nat.up(a, v)

# c + (c + x) = 2 c + x
def AA(+c: Nat, +x: Nat) -> {Nat.add(c, Nat.add(c, x)) == Nat.add(Nat.double(c), x) : Nat}:
  Equal.trans(Nat, Nat.add(c, Nat.add(c, x)), Nat.add(Nat.add(c, c), x), Nat.add(Nat.double(c), x), Equal.sym(Nat, Nat.add(Nat.add(c, c), x), Nat.add(c, Nat.add(c, x)), Arr.C4.Nat.add_assoc(c, c, x)),
    Equal.cong(Nat, Nat, k => Nat.add(k, x), Nat.add(c, c), Nat.double(c), Equal.sym(Nat, Nat.double(c), Nat.add(c, c), B3.DA(c))))

def CBD(n: Nat, +c: Nat) -> {B2.CB(Nat.double(n), c) == Nat.double(B2.CB(n, c)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Nat, Nat.add(c, Nat.add(c, B2.CB(Nat.double(p), c))), Nat.add(c, Nat.add(c, Nat.double(B2.CB(p, c)))), Nat.double(Nat.add(c, B2.CB(p, c))),
        Equal.cong(Nat, Nat, k => Nat.add(c, Nat.add(c, k)), B2.CB(Nat.double(p), c), Nat.double(B2.CB(p, c)), CBD(p, c)),
        Equal.trans(Nat, Nat.add(c, Nat.add(c, Nat.double(B2.CB(p, c)))), Nat.add(Nat.double(c), Nat.double(B2.CB(p, c))), Nat.double(Nat.add(c, B2.CB(p, c))),
          AA(c, Nat.double(B2.CB(p, c))), Equal.sym(Nat, Nat.double(Nat.add(c, B2.CB(p, c))), Nat.add(Nat.double(c), Nat.double(B2.CB(p, c))), Arr.C4.Nat.double_add(c, B2.CB(p, c)))))

# 2^a batches' overhead is c shifted by a
def CBU(a: Nat, +c: Nat) -> {B2.CB(Arr.AR.P2(a), c) == Arr.C4.Nat.up(a, c) : Nat}:
  match a:
    case 0n:
      Arr.C4.Nat.add_zero(c)
    case 1n+(+p):
      Equal.trans(Nat, B2.CB(Nat.double(Arr.AR.P2(p)), c), Nat.double(B2.CB(Arr.AR.P2(p), c)), Nat.double(Arr.C4.Nat.up(p, c)),
        CBD(Arr.AR.P2(p), c), Equal.cong(Nat, Nat, k => Nat.double(k), B2.CB(Arr.AR.P2(p), c), Arr.C4.Nat.up(p, c), CBU(p, c)))

# 2^a <= 2^(k + a)
def PMN(k: Nat, +a: Nat) -> {Nat.is_lt(Arr.AR.P2(a), 1n+Arr.AR.P2(Nat.add(k, a))) == True{} : Bool}:
  match k:
    case 0n:
      Nt.le.refl(Arr.AR.P2(a))
    case 1n+(+p):
      Nt.le.trans(Arr.AR.P2(a), Arr.AR.P2(Nat.add(p, a)), Nat.double(Arr.AR.P2(Nat.add(p, a))), PMN(p, a), Nt.LE2(Arr.AR.P2(Nat.add(p, a))))


# Done in stl6 (HC, H1023, STREAM.t): generic in e = 3 + k with d = 3 + 2e by
# equations, instantiated by {==} on small Nats only.
