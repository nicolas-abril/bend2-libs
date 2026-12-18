# Each operation on numbers from tests/gen.bend, printed in hexadecimal;
# tests/ref.py prints the same lines from Python's integers.
import Base
import ../nat.bend as N
import ./gen.bend as G
import ../dec.bend as D
import ../int.bend as I
import ../limbs.bend as L

def hx(x: N.Big) -> String:
  N.to_hex(x)

def b2(r: N.Big & N.Big) -> String:
  (x, y) = r
  hx(x)

def bb(r: N.Big & Bool) -> String:
  (x, f) = r
  match f:
    case True{}:
      hx(x) ++ " neg"
    case False{}:
      hx(x) ++ " pos"

def bu(r: N.Big & U32) -> String:
  (x, +v) = r
  hx(x) ++ " " ++ U32.show(v)

def cmps(r: (N.Big & N.Big) & Cmp) -> String:
  (p, o) = r
  match o:
    case LT{}:
      "lt"
    case EQ{}:
      "eq"
    case GT{}:
      "gt"

def low(r: N.Big & U32) -> U32:
  (x, +v) = r
  v

def line(op: String, s: String) -> String:
  op ++ " " ++ s ++ "\n"

def ops(+s: U32, +t: U32, +m: U32, +k: U32) -> String:
  +v = (low(N.low(G.num(s, m))) .&. k : U32)
  +b = (k % 100 : U32)
  String.concat(
    [ line("add", hx(N.add(G.num(s, m), G.num(t, m))))
    , line("diff", bb(N.diff(G.num(s, m), G.num(t, m))))
    , line("cmp", cmps(N.cmp(G.num(s, m), G.num(t, m))))
    , line("cmpself", cmps(N.cmp(G.num(s, m), G.num(s, m))))
    , line("mul_u32", hx(N.mul_u32(G.num(s, m), k)))
    , line("add_u32", hx(N.add_u32(G.num(s, m), k)))
    , line("sub_u32", hx(N.sub_u32(G.num(s, m), v)))
    , line("addmul", b2(N.addmul_u32(G.num(s, m), G.num(t, m), k)))
    , line("submul", b2(N.submul_u32(N.fst(N.addmul_u32(G.num(s, m), G.num(t, m), k)), G.num(t, m), (k >> 1n : U32))))
    , line("lincomb", b2(N.lincomb(G.num(s, m), (k >> 1n : U32), G.num(t, m), (U32.not(k) >> 1n : U32))))
    , line("divmod_u32", bu(N.divmod_u32(G.num(s, m), (k .|. 1 : U32))))
    , line("divmod_u32s", bu(N.divmod_u32(G.num(s, m), ((k >> 24n : U32) .|. 1 : U32))))
    , line("shl", hx(N.shl(G.num(s, m), b)))
    , line("shr", hx(N.shr(G.num(s, m), b)))
    , line("mul", hx(N.mul(G.num(s, m), G.num(t, m))))
    , line("sqr", hx(N.mul(G.num(s, m), G.num(s, m))))
    ])

def dm(r: N.Big & N.Big) -> String:
  (q, r2) = r
  hx(q) ++ " " ++ hx(r2)

def dops(+s: U32, +t: U32, +m: U32) -> String:
  line("divmod", dm(N.divmod(G.num(s, m), G.num(t, m))))
  ++ line("divmod2", dm(N.divmod(N.add_u32(N.mul(G.num(s, m), G.num(t, m)), s), G.num(t, m))))
  ++ line("divmod3", dm(N.divmod(N.mul(G.num(s, m), G.num(s, m)), G.num(t, m))))
  ++ line("divmod4", dm(N.divmod(N.add_u32(N.mul_u32(G.num(t, m), (s .&. 15 : U32)), t), G.num(t, m))))
  ++ line("divmod5", dm(N.divmod(N.add_u32(N.mul_u32(G.num(t, m), s), t), G.num(t, m))))

def dcases(n: Nat, +s: U32, +m: U32) -> String:
  match n:
    case 0n:
      ""
    case 1n+p:
      +t = G.after(s, m)
      dops(s, t, m) ++ dcases(p, G.after(t, m), m)

def fixed() -> String:
  line("fixed", dm(N.divmod(N.from_list([3, 0, 2147483648]), N.from_list([1, 0, 536870912]))))
  ++ line("fixed", dm(N.divmod(N.from_list([3, 0, 32768]), N.from_list([1, 0, 8192]))))
  ++ line("fixed", dm(N.divmod(N.from_list([0, 0, 32768, 32767]), N.from_list([1, 0, 32768]))))
  ++ line("fixed", dm(N.divmod(N.from_list([0, 4294836224, 0, 32768]), N.from_list([65535, 0, 32768]))))
  ++ line("fixed", dm(N.divmod(N.from_list([0, 0, 0, 4294967295, 4294967295]), N.from_list([4294967295, 4294967295]))))

def rd(m: Maybe<N.Big>) -> String:
  match m:
    case Some{x}:
      hx(x)
    case None{}:
      "none"

def sops(+s: U32, +m: U32) -> String:
  line("show", D.show(G.num(s, m))) ++ line("read", rd(D.read(D.show(G.num(s, m)))))

def scases(n: Nat, +s: U32, +m: U32) -> String:
  match n:
    case 0n:
      ""
    case 1n+p:
      sops(s, m) ++ scases(p, G.after(s, m), m)

def rfixed() -> String:
  line("rd", rd(D.read("0"))) ++ line("rd", rd(D.read("000123"))) ++ line("rd", rd(D.read("")))
  ++ line("rd", rd(D.read("12a4"))) ++ line("rd", rd(D.read("4294967296"))) ++ line("rd", rd(D.read("-5")))
  ++ line("rd", rd(D.read("1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000")))

def int(+s: U32, +m: U32, +neg: U32) -> I.Int:
  I.mk(Bool.not(U32.is_zero(neg)), G.num(s, m))

def ii(r: I.Int & I.Int) -> String:
  (q, r2) = r
  I.show(q) ++ " " ++ I.show(r2)

def cmpi(o: Cmp) -> String:
  match o:
    case LT{}:
      "lt"
    case EQ{}:
      "eq"
    case GT{}:
      "gt"

def rdi(m: Maybe<I.Int>) -> String:
  match m:
    case Some{x}:
      I.show(x)
    case None{}:
      "none"

def ib(r: I.Int & N.Big) -> String:
  (x, y) = r
  I.show(x)

def iops(+s: U32, +t: U32, +m: U32) -> String:
  +a = (s .&. 1 : U32)
  +b = (t .&. 2 : U32)
  line("iadd", I.show(I.add(int(s, m, a), int(t, m, b))))
  ++ line("isub", I.show(I.sub(int(s, m, a), int(t, m, b))))
  ++ line("imul", I.show(I.mul(int(s, m, a), int(t, m, b))))
  ++ line("icmp", cmpi(I.cmp(int(s, m, a), int(t, m, b))))
  ++ line("tdiv", ii(I.tdiv(int(s, m, a), I.add(int(t, m, b), I.from_u32(1)))))
  ++ line("fdiv", ii(I.fdiv(int(s, m, a), I.add(int(t, m, b), I.from_u32(1)))))
  ++ line("iread", rdi(I.read(I.show(int(s, m, a)))))
  ++ line("iaddmul", ib(I.addmul_u32(int(s, m, a), G.num(t, m), (t .&. 7 : U32))))
  ++ line("isubmul", ib(I.submul_u32(int(s, m, a), G.num(t, m), (t .&. 7 : U32))))
  ++ line("itdivn", ib(I.tdiv_n(int(s, m, a), N.add_u32(G.num(t, m), 1))))
  ++ line("gcd", hx(N.gcd(G.num(s, m), G.num(t, m))))
  ++ line("gcd2", hx(N.gcd(N.mul(G.num(s, m), G.num(G.next(t), m)), N.mul(G.num(t, m), G.num(G.next(t), m)))))

def icases(n: Nat, +s: U32, +m: U32) -> String:
  match n:
    case 0n:
      ""
    case 1n+p:
      +t = G.after(s, m)
      iops(s, t, m) ++ icases(p, G.after(t, m), m)

def mops(+s: U32, +t: U32, +m: U32) -> String:
  line("mul", hx(N.mul(G.num(s, m), G.num(t, m)))) ++ line("sqr", hx(N.mul(G.num(s, m), G.num(s, m))))

def mcases(n: Nat, +s: U32, +m: U32) -> String:
  match n:
    case 0n:
      ""
    case 1n+p:
      +t = G.after(s, m)
      mops(s, t, m) ++ mcases(p, G.after(t, m), m)

# exactly n limbs from s
def numn(+n: U32, +s: U32) -> N.Big:
  G.gen.x(G.big.fin(G.limbs(U32.to_nat(n), s, [])))

def bops(+n: U32, +m: U32, +s: U32) -> String:
  line("bmul", hx(N.mul(numn(n, s), numn(m, (s + 1 : U32)))))
  ++ line("bdiv", dm(N.divmod(N.add_u32(N.mul(numn(n, s), numn(m, (s + 1 : U32))), s), numn(m, (s + 2 : U32)))))

def bcases(xs: List<&2, U32>) -> String:
  match xs:
    case Nil{}:
      ""
    case Con{+n, t}:
      bops(n, n, n) ++ bops(n, (n - 1 : U32), (n + 7 : U32)) ++ bops(n, ((n + n) / 3 + 1 : U32), (n + 9 : U32)) ++ bcases(t)

def cases(n: Nat, +s: U32, +m: U32) -> String:
  match n:
    case 0n:
      ""
    case 1n+p:
      +t = G.after(s, m)
      +k = G.next(G.after(t, m))
      ops(s, t, m, k) ++ cases(p, G.next(k), m)

def qrs(r: L.QR) -> String:
  L.QR{+q, +r2} = r
  U32.show(q) ++ " " ++ U32.show(r2)

# the word operations: the high word of a product, two-by-one divisions
def wops(+a: U32, +b: U32, +c: U32) -> String:
  +d = (b .|. 2147483648 : U32)
  +n1 = (a % d : U32)
  line("mulhi", U32.show(L.mul_hi(a, b)) ++ " " ++ U32.show((a * b : U32)))
  ++ line("udiv", qrs(L.udiv(n1, c, d)) ++ " " ++ qrs(L.udiv_inv(n1, c, d, L.inv(d))))

def wcases(n: Nat, +s: U32) -> String:
  match n:
    case 0n:
      ""
    case 1n+p:
      +t = G.next(s)
      +u = G.next(t)
      wops(G.limb(s), G.limb(t), G.limb(u)) ++ wcases(p, G.next(u))

def main() -> IO(Unit):
  do IO<Unit>:
    IO.print(bcases([40, 100, 160, 161, 200, 333, 500, 1000, 2000, 4500, 12000]) ++ wcases(3000n, 1) ++ cases(40n, 12345, 6) ++ cases(40n, 777, 40) ++ mcases(30n, 4242, 300) ++ mcases(6n, 99, 1200) ++ fixed() ++ dcases(60n, 31337, 5) ++ dcases(60n, 5150, 60) ++ dcases(10n, 2024, 400) ++ rfixed() ++ scases(30n, 11, 30) ++ scases(10n, 12, 400) ++ scases(3n, 13, 3000) ++ icases(40n, 21, 3) ++ icases(40n, 22, 30))
