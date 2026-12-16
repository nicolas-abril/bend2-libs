# Generates fview.bend: python3 gen_fview.py > fview.bend (run from this
# directory)
from gen_lib import *
A = lambda a, b: f"S.app({a}, {b})"
bn = lambda k, v: f"S.bitsn({k}, {v})"
C = lambda f, a, b, p: cong(LB, LB, f, a, b, p)
CN = lambda f, a, b, p: cong("Nat", "Nat", f, a, b, p)
add = lambda a, b: f"Nat.add({a}, {b})"
bl = lambda x: f"S.blen({x})"
asc = lambda a, b, c: f"RB.app.assoc({a}, {b}, {c})"
byt = lambda P: f"byt(rs, E, {P})"
sb = lambda k, P: f"S.bbits(Rd.seg({k}, rs, {P}))"
o = []
w = o.append
w('''# The fast loop's reader (fast.bend: the input's next word ip, the buffer
# hi:lo of bc bits) as a view of the input's bits, hblock's way: WF says it
# views V. TK takes bits off it, RF puts a word in, OUT gives a plain
# reader of the same view back (what fl_out returns), IN makes one of a
# plain reader (fl_in).
import Base
import ./spec.bend as S
import ./rbits.bend as RB
import ./fbits.bend as Fb
import ./reader.bend as Rd
import ./hblock.bend as Hb
import ./outbuf.bend as Ob
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/divmod.bend as DM
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../fast.bend as F
import ../deflate.bend as D

# The input's bits
# ----------------

# the bits of the bytes from P to E
def byt(+rs: List<&2, U32>, +E: Nat, +P: Nat) -> List<&2, Bool>:
  S.bbits(Rd.seg(Nat.sub(E, P), rs, P))

def BY8(+y: U32) -> {S.bitsn(8n, U32.and(y, 255)) == S.bitsn(8n, y) : List<&2, Bool>}:
  Equal.trans(List<&2, Bool>, S.bitsn(8n, U32.and(y, 255)), RB.zand(S.bitsn(8n, y), S.bitsn(8n, 255)), S.bitsn(8n, y), RB.bits.and(8n, y, 255), RB.zand.ones1(S.bitsn(8n, y)))

''')
at = "Arr.AR.A.at(d, Pk.packr(d, rs), Q)"
w(f'''# byte i of word Q
''')
for i in range(4):
    k = f"{i}n+Ob.dd(Q)"
    w(f'''def SW{i}(+d: Nat, +rs: {LU}, +Q: Nat, +hQ: {lt("Q", "Arr.AR.P2(d)")}, +hl: {lt("Pk.lenn(rs)", "Lk.Bd(d)")}) -> {eq(bn("8n", f"Pk.Sp(rs, {k})"), bn("8n", f"U32.shrn({at}, {8*i}n)"), LB)}:
  +rd = Pk.Read(d, rs, {k}, Nt.lt.rw(Pk.q4({k}), Q, Arr.AR.P2(d), Pk.q4.c{i}(Q), hQ), hl)
  ''' + chain(LB, bn("8n", f"Pk.Sp(rs, {k})"),
      (cong("U32", LB, "y => S.bitsn(8n, y)", f"Pk.Sp(rs, {k})", f"Pk.M.byte(d, Pk.packr(d, rs), {k})", sym("U32", f"Pk.M.byte(d, Pk.packr(d, rs), {k})", f"Pk.Sp(rs, {k})", "rd")), bn("8n", f"Pk.M.byte(d, Pk.packr(d, rs), {k})")),
      (cong("U32", LB, "y => S.bitsn(8n, y)", f"Pk.M.byte(d, Pk.packr(d, rs), {k})", f"U32.and(U32.shrn({at}, {8*i}n), 255)", f"Ob.mb.eq(d, Pk.packr(d, rs), {k}, Q, {i}n, Pk.q4.c{i}(Q), Pk.r4.c{i}(Q))"), bn("8n", f"U32.and(U32.shrn({at}, {8*i}n), 255)")),
      (f"BY8(U32.shrn({at}, {8*i}n))", bn("8n", f"U32.shrn({at}, {8*i}n)"))) + "\n\n")
P = lambda i: f"{i}n+Ob.dd(Q)"
S_ = [bn("8n", f"Pk.Sp(rs, {P(i)})") for i in range(4)]
W_ = [bn("8n", f"U32.shrn({at}, {8*i}n)") for i in range(4)]
def four(i, k):  # bytes i.. of a word, k terms taken from W_
    r = "[]"
    for j in range(3, i - 1, -1): r = A(W_[j] if j < k else S_[j], r)
    return r
for i in range(4):
    n = 4 - i
    steps = [(C("y => " + four(i, j).replace(S_[j], "y", 1), S_[j], W_[j], f"SW{j}(d, rs, Q, hQ, hl)"), four(i, j + 1)) for j in range(i, 4)]
    w(f'''# bytes {i}..3 of word Q are its bits from {8*i} on
def WB{i}(+d: Nat, +rs: {LU}, +Q: Nat, +hQ: {lt("Q", "Arr.AR.P2(d)")}, +hl: {lt("Pk.lenn(rs)", "Lk.Bd(d)")}) -> {eq(sb(f"{n}n", P(i)), bn(f"{8*n}n", f"U32.shrn({at}, {8*i}n)"), LB)}:
  ''' + chain(LB, four(i, i), *steps, ("{==}", bn(f"{8*n}n", f"U32.shrn({at}, {8*i}n)"))) + "\n\n")
w(f'''def byt.s(+rs: {LU}, +E: Nat, +P: Nat, +h: {lt("P", "E")}) -> {eq(byt("P"), A(bn("8n", "Pk.Sp(rs, P)"), byt("1n+P")), LB)}:
  Equal.cong(Nat, List<&2, Bool>, m => S.bbits(Rd.seg(m, rs, P)), Nat.sub(E, P), 1n+Nat.sub(E, 1n+P), Rd.sub.s(E, P, h))

# K bytes, then the rest
def byt.k(+K: Nat, +rs: {LU}, +E: Nat, +P: Nat, +h: {lt("Nat.add(K, P)", "1n+E")}) -> {eq(byt("P"), A(sb("K", "P"), byt("Nat.add(K, P)")), LB)}:
  match K:
    case 0n:
      {{==}}
    case 1n+(+k):
      +hP = Nt.lt.k(k, P, E, h)
      +h2 = Nt.lt.rw(Nat.add(k, 1n+P), 1n+Nat.add(k, P), 1n+E, Arr.C4.Nat.add_succ(k, P), h)
      {chain(LB, byt("P"), ("byt.s(rs, E, P, hP)", A(bn("8n", "Pk.Sp(rs, P)"), byt("1n+P"))),
        (C("y => " + A(bn("8n", "Pk.Sp(rs, P)"), "y"), byt("1n+P"), A(sb("k", "1n+P"), byt("Nat.add(k, 1n+P)")), "byt.k(k, rs, E, 1n+P, h2)"), A(bn("8n", "Pk.Sp(rs, P)"), A(sb("k", "1n+P"), byt("Nat.add(k, 1n+P)")))),
        (C("y => " + A(bn("8n", "Pk.Sp(rs, P)"), A(sb("k", "1n+P"), "y")), byt("Nat.add(k, 1n+P)"), byt("1n+Nat.add(k, P)"), cong("Nat", LB, "y => " + byt("y"), "Nat.add(k, 1n+P)", "1n+Nat.add(k, P)", "Arr.C4.Nat.add_succ(k, P)")), A(bn("8n", "Pk.Sp(rs, P)"), A(sb("k", "1n+P"), byt("1n+Nat.add(k, P)")))),
        ("<" + asc(bn("8n", "Pk.Sp(rs, P)"), sb("k", "1n+P"), byt("1n+Nat.add(k, P)")), A(A(bn("8n", "Pk.Sp(rs, P)"), sb("k", "1n+P")), byt("1n+Nat.add(k, P)"))))}

def seg.len(+K: Nat, +rs: {LU}, +P: Nat) -> {eq(bl(sb("K", "P")), "Rd.e8(K)", "Nat")}:
  match K:
    case 0n:
      {{==}}
    case 1n+(+k):
      {chain("Nat", bl(A(bn("8n", "Pk.Sp(rs, P)"), sb("k", "1n+P"))), ("{==}", f"8n+{bl(sb('k', '1n+P'))}"), (CN("y => 8n+y", bl(sb("k", "1n+P")), "Rd.e8(k)", "seg.len(k, rs, 1n+P)"), "8n+Rd.e8(k)"), ("{==}", "Rd.e8(1n+k)"))}

''')
import sys
PART = sys.argv[1] if len(sys.argv) > 1 else "all"
exec(open("gen_fview2.py").read()) if PART == "all" and __import__("os").path.exists("gen_fview2.py") else None
print("".join(o), end="")
