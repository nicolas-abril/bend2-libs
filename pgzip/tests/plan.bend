# The planner on a scripted run of a 40 MiB input, against the plan
# worked out by hand (SPEC batches as 100 + units):
# - batch 0's finders find no key: rule 2, batch 1 SEQ, k = 1, the next
#   SPEC attempt at batch 3;
# - batch 0 dense and covered: k back to 0, batch 2 still waits (SEQ);
# - batch 1 not judged: batch 3 SPEC;
# - batch 2 sparse: rule 1, batch 4 SEQ; its ratio 2:1 (r16 32) doubles
#   the chunks (units 12);
# - batch 3 SPEC and uncovered: rule 3, batch 5 SEQ, next attempt 7;
# - batches 7 to 12 SPEC; 13 batches reach 40 MiB.
import Base
import ../plan.bend as P

def MI(+n: Nat) -> Nat:
  Nat.mul(n, 1048576n)

def show(+bt: P.Batch) -> String:
  match bt:
    case P.Batch{+b, +spec, +beg, +units, +r16}:
      "b " ++ Nat.show(b) ++ " spec " ++ Bool.show(spec) ++ " beg " ++ Nat.show(beg) ++ " units " ++ Nat.show(units) ++ " r16 " ++ Nat.show(r16)

def shows(bs: List<&2, P.Batch>) -> String:
  match bs:
    case Nil{}:
      ""
    case Con{+h, t}:
      show(h) ++ "\n" ++ shows(t)

def key(bs: List<&2, P.Batch>) -> List<&2, Nat>:
  match bs:
    case Nil{}:
      []
    case Con{+h, t}:
      Con{Bool.pick(Nat, P.Batch.spec(h), Nat.add(100n, P.Batch.units(h)), P.Batch.units(h)), key(t)}

def eqs(xs: List<&2, Nat>, ys: List<&2, Nat>) -> Bool:
  match xs ys:
    case Nil{} Nil{}:
      True{}
    case Con{+x, xt} Con{+y, yt}:
      Bool.and(Nat.is_eq(x, y), eqs(xt, yt))
    case xs ys:
      False{}

def obs() -> List<&2, P.Seen>:
  [P.Seen{True{}, MI(3n), MI(12n), 0n, MI(12n)}, P.Seen{False{}, MI(3n), MI(12n), 0n, 0n}, P.Seen{False{}, MI(3n), MI(6n), MI(3n), 0n}, P.Seen{True{}, MI(3n), MI(12n), 0n, MI(2n)}, P.Seen{False{}, MI(3n), MI(12n), 0n, 0n}, P.Seen{False{}, MI(3n), MI(12n), 0n, 0n}, P.Seen{False{}, MI(3n), MI(12n), 0n, 0n}, P.Seen{False{}, MI(3n), MI(12n), 0n, 0n}, P.Seen{False{}, MI(3n), MI(12n), 0n, 0n}, P.Seen{False{}, MI(3n), MI(12n), 0n, 0n}, P.Seen{False{}, MI(3n), MI(12n), 0n, 0n}]

def fnd() -> List<&2, P.Found>:
  [P.Found{7n, 0n}, P.Found{8n, 8n}, P.Found{8n, 8n}, P.Found{8n, 8n}, P.Found{8n, 8n}, P.Found{8n, 8n}, P.Found{8n, 8n}, P.Found{8n, 8n}, P.Found{8n, 8n}, P.Found{8n, 8n}, P.Found{8n, 8n}, P.Found{8n, 8n}]

def report(p: P.Pl) -> IO(Unit):
  match p:
    case P.Pl{bs, +ok}:
      +bs2 = bs
      IO.print(shows(bs2) ++ "ok " ++ Bool.show(ok) ++ " match " ++ Bool.show(eqs(key(bs2), [106n, 6n, 6n, 106n, 12n, 6n, 6n, 106n, 106n, 106n, 106n, 106n, 106n])))

def main() -> IO(Unit):
  report(P.plans(P.T16(), MI(40n), obs(), fnd()))
