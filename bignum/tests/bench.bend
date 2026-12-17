# Timing: bench OP N REPS runs an operation REPS times on numbers of N limbs
# from tests/gen.bend and prints a checksum; tests/twin.c is its C and GMP
# twin (cc -O3 twin.c -lgmp). Each read gets a different first digit, so it
# is not computed once.
# OP: 0 addmul (addmul_1 over N limbs), 1 mul (N x N), 2 sqr, 3 divmod
# (2N / N), 4 div1 (N + 1 / N: a one-limb quotient), 5 show, 6 read.
import Base
import ../limbs.bend as L
import ../nat.bend as N
import ../dec.bend as D
import ./gen.bend as G

def num(+n: U32, +s: U32) -> N.Big:
  G.gen.x(G.big.fin(G.limbs(U32.to_nat(n), s, [])))

def cs(r: N.Big & U32) -> U32:
  (x, +v) = r
  v

def low(x: N.Big) -> U32:
  cs(N.low(x))

def two(r: L.Two) -> U32:
  L.Two{a, x, +c} = r
  c

def addmul.go(f: Nat, +n: U32, +acc: U32, r: L.Two) -> U32:
  match f:
    case 0n:
      (acc + two(r) : U32)
    case 1n+p:
      L.Two{a, x, +c} = r
      addmul.go(p, n, (acc + c : U32), L.addmul_1(a, 0, x, 0, n, (c .|. 7 : U32)))

type St is Type:
  St{acc: U32, x: N.Big, y: N.Big}

def st.acc(r: St) -> U32:
  St{+acc, x, y} = r
  acc

def mul.y(+acc: U32, x: N.Big, x1: N.Big, r: N.Big & N.Big) -> St:
  (y1, y2) = r
  St{(acc + low(N.mul(x1, y1)) : U32), x, y2}

def mul.x(+acc: U32, y: N.Big, r: N.Big & N.Big) -> St:
  (x1, x2) = r
  mul.y(acc, x2, x1, N.clone(y))

def mul.go(f: Nat, s: St) -> St:
  match f s:
    case 0n _:
      s
    case 1n+p St{+acc, x, y}:
      mul.go(p, mul.x(acc, y, N.clone(x)))

def sqr.at(+acc: U32, y: N.Big, r: N.Big & N.Big) -> St:
  (q, x) = r
  St{(acc + low(q) : U32), x, y}

def sqr.go(f: Nat, s: St) -> St:
  match f s:
    case 0n _:
      s
    case 1n+p St{+acc, x, y}:
      sqr.go(p, sqr.at(acc, y, N.sqr_keep(x)))

def dm.fin(+acc: U32, x: N.Big, r: N.DivMod) -> St:
  N.DivMod{q, r2, y} = r
  St{(acc + low(q) + low(r2) : U32), x, y}

def dm.at(+acc: U32, y: N.Big, r: N.Big & N.Big) -> St:
  (x1, x2) = r
  dm.fin(acc, x2, N.divmod_by(x1, y))

def dm.go(f: Nat, s: St) -> St:
  match f s:
    case 0n _:
      s
    case 1n+p St{+acc, x, y}:
      dm.go(p, dm.at(acc, y, N.clone(x)))

def slen(s: String) -> U32:
  U32.from_nat(String.length(s))

def show.at(+acc: U32, y: N.Big, r: N.Big & N.Big) -> St:
  (x1, x2) = r
  St{(acc + slen(D.show(x1)) : U32), x2, y}

def show.go(f: Nat, s: St) -> St:
  match f s:
    case 0n _:
      s
    case 1n+p St{+acc, x, y}:
      show.go(p, show.at(acc, y, N.clone(x)))

def rmay(m: Maybe<N.Big>) -> U32:
  match m:
    case Some{x}:
      low(x)
    case None{}:
      0

def read.go(f: Nat, +acc: U32, +s: String) -> U32:
  match f:
    case 0n:
      acc
    case 1n+p:
      read.go(p, (acc + rmay(D.read(String.append(U32.show(U32.and(acc, 7)), s))) : U32), s)

def addmul.start(+n: U32, f: Nat, x: N.Big, y: N.Big) -> U32:
  N.Big{a, k} = x
  N.Big{b, m} = y
  addmul.go(f, n, 0, L.addmul_1(a, 0, b, 0, n, 3))

def run6(op: Nat, +n: U32, f: Nat) -> U32:
  match op:
    case 0n:
      read.go(f, 0, D.show(num(n, 1)))
    case 1n+p:
      0

def run5(op: Nat, +n: U32, f: Nat) -> U32:
  match op:
    case 0n:
      st.acc(show.go(f, St{0, num(n, 1), N.zero()}))
    case 1n+p:
      run6(p, n, f)

def run4(op: Nat, +n: U32, f: Nat) -> U32:
  match op:
    case 0n:
      st.acc(dm.go(f, St{0, num((n + 1 : U32), 1), num(n, 2)}))
    case 1n+p:
      run5(p, n, f)

def run3(op: Nat, +n: U32, f: Nat) -> U32:
  match op:
    case 0n:
      st.acc(dm.go(f, St{0, num((n + n : U32), 1), num(n, 2)}))
    case 1n+p:
      run4(p, n, f)

def run2(op: Nat, +n: U32, f: Nat) -> U32:
  match op:
    case 0n:
      st.acc(sqr.go(f, St{0, num(n, 1), N.zero()}))
    case 1n+p:
      run3(p, n, f)

def run1(op: Nat, +n: U32, f: Nat) -> U32:
  match op:
    case 0n:
      st.acc(mul.go(f, St{0, num(n, 1), num(n, 2)}))
    case 1n+p:
      run2(p, n, f)

# OP: 0 addmul, 1 mul, 2 sqr, 3 divmod, 4 div1, 5 show, 6 read
def run(op: Nat, +n: U32, f: Nat) -> U32:
  match op:
    case 0n:
      addmul.start(n, f, num(n, 1), num(n, 2))
    case 1n+p:
      run1(p, n, f)

def arg.r(m: Maybe<&2, U32>) -> U32:
  match m:
    case Some{v}:
      v
    case None{}:
      0

def arg(t: String) -> U32:
  arg.r(U32.read(t))

def go(xs: List<String>) -> String:
  match xs:
    case Con{_, Con{op, Con{a, Con{b, _}}}}:
      U32.show(run(U32.to_nat(arg(op)), arg(a), U32.to_nat(arg(b))))
    case _:
      "usage: bench OP N REPS"

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    IO.print(go(args))
