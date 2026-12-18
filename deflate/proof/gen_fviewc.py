# Generates fviewc.bend: python3 gen_fviewc.py > fviewc.bend (run from
# this directory)
from gen_lib import *
o = []
w = o.append
w('''# The fast loop's reads past the input array, as a cyclic view (S5 of
# soundness). Array.get masks its index (amod's GET), so word I of the loop
# is the array's word I mod 2^d: past the array's Bd(d) bytes the loop reads
# its bytes again from the start. cy(d, rs, E) lists the bytes the loop
# reads below E (rs's and zeros to Bd(d), again and again), and
# RFc / INc are fview's RF / IN on that list: the WF view of the loop holds
# for any E, not only below the array's end. fview's other
# lemmas (TK, LK, OUT, ...) take any list, cy(d, rs, E) among them. Below
# Bd(d) the cyclic list and rs (zero padded) have the same bits (SG.lo).
import Base
import ./spec.bend as S
import ./rbits.bend as RB
import ./fbits.bend as Fb
import ./reader.bend as Rd
import ./outbuf.bend as Ob
import ./fview.bend as Fv
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/divmod.bend as DM
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/amod.bend as Am
import ../fast.bend as F

# The cyclic list
# ---------------

# byte j of rs read with period B: fuel f, as many periods as f
def cyf(f: Nat, +B: Nat, +rs: List<&2, U32>, +j: Nat) -> U32:
  match f:
    case 0n:
      Pk.Sp(rs, j)
    case 1n+(+g):
      Bool.pick(U32, Nat.is_lt(j, B), Pk.Sp(rs, j), cyf(g, B, rs, Nat.sub(j, B)))

# byte j the loop reads: rs's (zeros past rs) with period Bd(d)
def cyb(+d: Nat, +rs: List<&2, U32>, +j: Nat) -> U32:
  cyf(j, Lk.Bd(d), rs, j)

# q periods
def mB(+B: Nat, q: Nat) -> Nat:
  match q:
    case 0n:
      0n
    case 1n+(+p):
      Nat.add(B, mB(B, p))

# bytes 0 .. m - 1 of it (packed's lists hold their last byte first)
def cyg(+d: Nat, +rs: List<&2, U32>, +m: Nat) -> List<&2, U32>:
  match m:
    case 0n:
      []
    case 1n+(+k):
      Con{cyb(d, rs, k), cyg(d, rs, k)}

# Exported: the bytes below E
def cy(+d: Nat, +rs: List<&2, U32>, +E: Nat) -> List<&2, U32>:
  cyg(d, rs, E)

def cyg.len(+d: Nat, +rs: List<&2, U32>, m: Nat) -> {Pk.lenn(cyg(d, rs, m)) == m : Nat}:
  match m:
    case 0n:
      {==}
    case 1n+(+k):
      Equal.cong(Nat, Nat, y => 1n+y, Pk.lenn(cyg(d, rs, k)), k, cyg.len(d, rs, k))

# j below 1 + k and not k is below k
def lt.ne(+j: Nat, +k: Nat, +h: {Nat.is_lt(j, 1n+k) == True{} : Bool}, +e: {Nat.is_eq(j, k) == False{} : Bool}) -> {Nat.is_lt(j, k) == True{} : Bool}:
  match j k:
    case 0n 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(0n, 0n) == True{} : Bool}, e)
    case 0n 1n+(+q):
      {==}
    case 1n+(+i) 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(1n+i, 0n) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(i, 0n), True{}, Equal.sym(Bool, Nat.is_lt(i, 0n), False{}, Pk.lt0(i)), h))
    case 1n+(+i) 1n+(+q):
      lt.ne(i, q, h, e)

def SPT(+k: Nat, +d: Nat, +rs: List<&2, U32>, +j: Nat, +hj: {Nat.is_lt(j, 1n+k) == True{} : Bool}, +hc: {Nat.is_eq(j, Pk.lenn(cyg(d, rs, k))) == True{} : Bool}) -> {S.bitsn(8n, Bool.pick(U32, True{}, U32.and(cyb(d, rs, k), 255), Pk.Sp(cyg(d, rs, k), j))) == S.bitsn(8n, cyb(d, rs, j)) : List<&2, Bool>}:
  +e = Equal.trans(Nat, j, Pk.lenn(cyg(d, rs, k)), k, Pk.eq.true(j, Pk.lenn(cyg(d, rs, k)), hc), cyg.len(d, rs, k))
  Equal.trans(List<&2, Bool>, S.bitsn(8n, U32.and(cyb(d, rs, k), 255)), S.bitsn(8n, cyb(d, rs, k)), S.bitsn(8n, cyb(d, rs, j)), Fv.BY8(cyb(d, rs, k)), Equal.cong(Nat, List<&2, Bool>, y => S.bitsn(8n, cyb(d, rs, y)), k, j, Equal.sym(Nat, j, k, e)))

def SPC(k: Nat, c: Bool, +d: Nat, +rs: List<&2, U32>, +j: Nat, +hj: {Nat.is_lt(j, 1n+k) == True{} : Bool}, +hc: {Nat.is_eq(j, Pk.lenn(cyg(d, rs, k))) == c : Bool}) -> {S.bitsn(8n, Bool.pick(U32, c, U32.and(cyb(d, rs, k), 255), Pk.Sp(cyg(d, rs, k), j))) == S.bitsn(8n, cyb(d, rs, j)) : List<&2, Bool>}:
  match k c:
    case 0n True{}:
      SPT(0n, d, rs, j, hj, hc)
    case 0n False{}:
      +hc0 = Equal.trans(Bool, Nat.is_eq(j, 0n), Nat.is_eq(j, Pk.lenn(cyg(d, rs, 0n))), False{}, {==}, hc)
      Arr.C1.Bool.clash.ft({S.bitsn(8n, Pk.Sp(cyg(d, rs, 0n), j)) == S.bitsn(8n, cyb(d, rs, j)) : List<&2, Bool>}, Equal.trans(Bool, False{}, Nat.is_lt(j, 0n), True{}, Equal.sym(Bool, Nat.is_lt(j, 0n), False{}, Pk.lt0(j)), lt.ne(j, 0n, hj, hc0)))
    case 1n+(+k2) True{}:
      SPT(1n+k2, d, rs, j, hj, hc)
    case 1n+(+k2) False{}:
      +hl = Equal.trans(Bool, Nat.is_eq(j, 1n+k2), Nat.is_eq(j, 1n+Pk.lenn(cyg(d, rs, k2))), False{}, Equal.cong(Nat, Bool, y => Nat.is_eq(j, 1n+y), k2, Pk.lenn(cyg(d, rs, k2)), Equal.sym(Nat, Pk.lenn(cyg(d, rs, k2)), k2, cyg.len(d, rs, k2))), hc)
      SPC(k2, Nat.is_eq(j, Pk.lenn(cyg(d, rs, k2))), d, rs, j, lt.ne(j, 1n+k2, hj, hl), {==})

# a byte of the list below m is cyb's
def cyg.sp(+d: Nat, +rs: List<&2, U32>, m: Nat, +j: Nat, +hj: {Nat.is_lt(j, m) == True{} : Bool}) -> {S.bitsn(8n, Pk.Sp(cyg(d, rs, m), j)) == S.bitsn(8n, cyb(d, rs, j)) : List<&2, Bool>}:
  match m:
    case 0n:
      Nt.clash.lt0({S.bitsn(8n, Pk.Sp(cyg(d, rs, 0n), j)) == S.bitsn(8n, cyb(d, rs, j)) : List<&2, Bool>}, j, hj)
    case 1n+(+k):
      SPC(k, Nat.is_eq(j, Pk.lenn(cyg(d, rs, k))), d, rs, j, hj, {==})

def cyf.lo(f: Nat, +B: Nat, +rs: List<&2, U32>, +j: Nat, +h: {Nat.is_lt(j, B) == True{} : Bool}) -> {cyf(f, B, rs, j) == Pk.Sp(rs, j) : U32}:
  match f:
    case 0n:
      {==}
    case 1n+(+g):
      Equal.cong(Bool, U32, c => Bool.pick(U32, c, Pk.Sp(rs, j), cyf(g, B, rs, Nat.sub(j, B))), Nat.is_lt(j, B), True{}, h)

def cyb.lo(+d: Nat, +rs: List<&2, U32>, +j: Nat, +h: {Nat.is_lt(j, Lk.Bd(d)) == True{} : Bool}) -> {cyb(d, rs, j) == Pk.Sp(rs, j) : U32}:
  cyf.lo(j, Lk.Bd(d), rs, j, h)

# q periods on, with fuel for them
def CQ(q: Nat, f: Nat, +B: Nat, +rs: List<&2, U32>, +x: Nat, +hx: {Nat.is_lt(x, B) == True{} : Bool}, +hf: {Nat.is_lt(q, 1n+f) == True{} : Bool}) -> {cyf(f, B, rs, Nat.add(mB(B, q), x)) == Pk.Sp(rs, x) : U32}:
  match q f:
    case 0n f:
      cyf.lo(f, B, rs, x, hx)
    case 1n+(+p) 0n:
      Nt.clash.lt0({cyf(0n, B, rs, Nat.add(mB(B, 1n+p), x)) == Pk.Sp(rs, x) : U32}, p, hf)
    case 1n+(+p) 1n+(+g):
      +y = Nat.add(mB(B, p), x)
      +e1 = Equal.cong(Nat, U32, z => cyf(1n+g, B, rs, z), Nat.add(Nat.add(B, mB(B, p)), x), Nat.add(B, y), Fv.aas(B, mB(B, p), x))
      +e2 = Equal.cong(Bool, U32, c => Bool.pick(U32, c, Pk.Sp(rs, Nat.add(B, y)), cyf(g, B, rs, Nat.sub(Nat.add(B, y), B))), Nat.is_lt(Nat.add(B, y), B), False{}, DM.nlt_add(B, y))
      +e3 = Equal.cong(Nat, U32, z => cyf(g, B, rs, z), Nat.sub(Nat.add(B, y), B), y, Fb.sub.add(B, y))
      Equal.trans(U32, cyf(1n+g, B, rs, Nat.add(Nat.add(B, mB(B, p)), x)), cyf(1n+g, B, rs, Nat.add(B, y)), Pk.Sp(rs, x), e1, Equal.trans(U32, cyf(1n+g, B, rs, Nat.add(B, y)), cyf(g, B, rs, Nat.sub(Nat.add(B, y), B)), Pk.Sp(rs, x), e2, Equal.trans(U32, cyf(g, B, rs, Nat.sub(Nat.add(B, y), B)), cyf(g, B, rs, y), Pk.Sp(rs, x), e3, CQ(p, g, B, rs, x, hx, hf))))

def pos.add(B: Nat, +y: Nat, +hB: {Nat.is_lt(0n, B) == True{} : Bool}) -> {Nat.is_lt(y, Nat.add(B, y)) == True{} : Bool}:
  match B:
    case 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(y, Nat.add(0n, y)) == True{} : Bool}, hB)
    case 1n+(+c):
      Nt.le.addl(c, y)

# q periods take q of fuel at least
def FQ(+B: Nat, +hB: {Nat.is_lt(0n, B) == True{} : Bool}, q: Nat, +x: Nat) -> {Nat.is_lt(q, 1n+Nat.add(mB(B, q), x)) == True{} : Bool}:
  match q:
    case 0n:
      {==}
    case 1n+(+p):
      +y = Nat.add(mB(B, p), x)
      +h1 = Nt.lelt(p, y, Nat.add(B, y), FQ(B, hB, p, x), pos.add(B, y, hB))
      Equal.trans(Bool, Nat.is_lt(p, Nat.add(Nat.add(B, mB(B, p)), x)), Nat.is_lt(p, Nat.add(B, y)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(p, z), Nat.add(Nat.add(B, mB(B, p)), x), Nat.add(B, y), Fv.aas(B, mB(B, p), x)), h1)

def dpos(x: Nat, +h: {Nat.is_lt(0n, x) == True{} : Bool}) -> {Nat.is_lt(0n, Nat.double(x)) == True{} : Bool}:
  match x:
    case 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, Nat.double(0n)) == True{} : Bool}, h)
    case 1n+(+c):
      {==}

def Bpos(+d: Nat) -> {Nat.is_lt(0n, Lk.Bd(d)) == True{} : Bool}:
  dpos(Nat.double(Arr.AR.P2(d)), dpos(Arr.AR.P2(d), Am.p2pos(d)))

# Exported: byte x of rs, q periods on
def cyb.q(+d: Nat, +rs: List<&2, U32>, +q: Nat, +x: Nat, +hx: {Nat.is_lt(x, Lk.Bd(d)) == True{} : Bool}) -> {cyb(d, rs, Nat.add(mB(Lk.Bd(d), q), x)) == Pk.Sp(rs, x) : U32}:
  CQ(q, Nat.add(mB(Lk.Bd(d), q), x), Lk.Bd(d), rs, x, hx, FQ(Lk.Bd(d), Bpos(d), q, x))

# 2^d q words are q periods of bytes
def dbl.add(a: Nat, +b: Nat) -> {Nat.double(Nat.add(a, b)) == Nat.add(Nat.double(a), Nat.double(b)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+c):
      Equal.cong(Nat, Nat, z => 2n+z, Nat.double(Nat.add(c, b)), Nat.add(Nat.double(c), Nat.double(b)), dbl.add(c, b))

def up.add(k: Nat, +a: Nat, +b: Nat) -> {Arr.C4.Nat.up(k, Nat.add(a, b)) == Nat.add(Arr.C4.Nat.up(k, a), Arr.C4.Nat.up(k, b)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Nat, Nat.double(Arr.C4.Nat.up(p, Nat.add(a, b))), Nat.double(Nat.add(Arr.C4.Nat.up(p, a), Arr.C4.Nat.up(p, b))), Nat.add(Nat.double(Arr.C4.Nat.up(p, a)), Nat.double(Arr.C4.Nat.up(p, b))), Equal.cong(Nat, Nat, z => Nat.double(z), Arr.C4.Nat.up(p, Nat.add(a, b)), Nat.add(Arr.C4.Nat.up(p, a), Arr.C4.Nat.up(p, b)), up.add(p, a, b)), dbl.add(Arr.C4.Nat.up(p, a), Arr.C4.Nat.up(p, b)))

def UMB(+d: Nat, q: Nat) -> {Ob.dd(Arr.C4.Nat.up(d, q)) == mB(Lk.Bd(d), q) : Nat}:
  match q:
    case 0n:
      Equal.cong(Nat, Nat, z => Ob.dd(z), Arr.C4.Nat.up(d, 0n), 0n, Am.up0(d))
    case 1n+(+p):
      +e1 = Equal.cong(Nat, Nat, z => Ob.dd(z), Arr.C4.Nat.up(d, 1n+p), Nat.add(Arr.AR.P2(d), Arr.C4.Nat.up(d, p)), up.add(d, 1n, p))
      +e2 = Nt.DDA(Arr.AR.P2(d), Arr.C4.Nat.up(d, p))
      +e3 = Equal.cong(Nat, Nat, z => Nat.add(Lk.Bd(d), z), Ob.dd(Arr.C4.Nat.up(d, p)), mB(Lk.Bd(d), p), UMB(d, p))
      Equal.trans(Nat, Ob.dd(Arr.C4.Nat.up(d, 1n+p)), Ob.dd(Nat.add(Arr.AR.P2(d), Arr.C4.Nat.up(d, p))), mB(Lk.Bd(d), 1n+p), e1, Equal.trans(Nat, Ob.dd(Nat.add(Arr.AR.P2(d), Arr.C4.Nat.up(d, p))), Nat.add(Lk.Bd(d), Ob.dd(Arr.C4.Nat.up(d, p))), mB(Lk.Bd(d), 1n+p), e2, e3))

# a word below P2(d) has its 4 bytes below Bd(d)
def dd.lt(J: Nat, P: Nat, +h: {Nat.is_lt(J, P) == True{} : Bool}) -> {Nat.is_lt(3n+Ob.dd(J), Ob.dd(P)) == True{} : Bool}:
  match J P:
    case J 0n:
      Nt.clash.lt0({Nat.is_lt(3n+Ob.dd(J), Ob.dd(0n)) == True{} : Bool}, J, h)
    case 0n 1n+(+c):
      {==}
    case 1n+(+i) 1n+(+c):
      dd.lt(i, c, h)

def ix(+c: Nat, +M: Nat, +X: Nat) -> {Nat.add(M, Nat.add(c, X)) == Nat.add(c, Nat.add(M, X)) : Nat}:
  Equal.trans(Nat, Nat.add(M, Nat.add(c, X)), Nat.add(Nat.add(M, c), X), Nat.add(c, Nat.add(M, X)), Equal.sym(Nat, Nat.add(Nat.add(M, c), X), Nat.add(M, Nat.add(c, X)), Fv.aas(M, c, X)), Equal.trans(Nat, Nat.add(Nat.add(M, c), X), Nat.add(Nat.add(c, M), X), Nat.add(c, Nat.add(M, X)), Equal.cong(Nat, Nat, z => Nat.add(z, X), Nat.add(M, c), Nat.add(c, M), Nt.add.comm(M, c)), Fv.aas(c, M, X)))

# Exported: below Bd(d) (and E) the list's bits are rs's
def BC.lo(+d: Nat, +rs: List<&2, U32>, +E: Nat, +j: Nat, +hj: {Nat.is_lt(j, E) == True{} : Bool}, +hB: {Nat.is_lt(j, Lk.Bd(d)) == True{} : Bool}) -> {S.bitsn(8n, Pk.Sp(cy(d, rs, E), j)) == S.bitsn(8n, Pk.Sp(rs, j)) : List<&2, Bool>}:
  Equal.trans(List<&2, Bool>, S.bitsn(8n, Pk.Sp(cy(d, rs, E), j)), S.bitsn(8n, cyb(d, rs, j)), S.bitsn(8n, Pk.Sp(rs, j)), cyg.sp(d, rs, E, j, hj), Equal.cong(U32, List<&2, Bool>, y => S.bitsn(8n, y), cyb(d, rs, j), Pk.Sp(rs, j), cyb.lo(d, rs, j, hB)))

# Exported: m bytes from P below Bd(d) and E
def SG.lo(+d: Nat, +rs: List<&2, U32>, +E: Nat, m: Nat, +P: Nat, +h1: {Nat.is_lt(Nat.add(m, P), 1n+E) == True{} : Bool}, +h2: {Nat.is_lt(Nat.add(m, P), 1n+Lk.Bd(d)) == True{} : Bool}) -> {S.bbits(Rd.seg(m, cy(d, rs, E), P)) == S.bbits(Rd.seg(m, rs, P)) : List<&2, Bool>}:
  match m:
    case 0n:
      {==}
    case 1n+(+k):
      +g1 = Nt.lt.rw(Nat.add(k, 1n+P), 1n+Nat.add(k, P), 1n+E, Arr.C4.Nat.add_succ(k, P), h1)
      +g2 = Nt.lt.rw(Nat.add(k, 1n+P), 1n+Nat.add(k, P), 1n+Lk.Bd(d), Arr.C4.Nat.add_succ(k, P), h2)
      +e1 = BC.lo(d, rs, E, P, Nt.lt.k(k, P, E, h1), Nt.lt.k(k, P, Lk.Bd(d), h2))
      +e2 = SG.lo(d, rs, E, k, 1n+P, g1, g2)
      Equal.trans(List<&2, Bool>, S.app(S.bitsn(8n, Pk.Sp(cy(d, rs, E), P)), S.bbits(Rd.seg(k, cy(d, rs, E), 1n+P))), S.app(S.bitsn(8n, Pk.Sp(rs, P)), S.bbits(Rd.seg(k, cy(d, rs, E), 1n+P))), S.app(S.bitsn(8n, Pk.Sp(rs, P)), S.bbits(Rd.seg(k, rs, 1n+P))), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(y, S.bbits(Rd.seg(k, cy(d, rs, E), 1n+P))), S.bitsn(8n, Pk.Sp(cy(d, rs, E), P)), S.bitsn(8n, Pk.Sp(rs, P)), e1), Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(S.bitsn(8n, Pk.Sp(rs, P)), y), S.bbits(Rd.seg(k, cy(d, rs, E), 1n+P)), S.bbits(Rd.seg(k, rs, 1n+P)), e2))

''')
JJ = "U32.to_nat(U32.and(ip, U32.sub(Arr.AR.A.pow(d), 1)))"
WD = f"Arr.AR.A.at(d, Pk.packr(d, rs), {JJ})"
CY = "cy(d, rs, E)"
DI = "Ob.dd(I)"
P = lambda c, x: f"{c}n+{x}"
UPq = "Arr.C4.Nat.up(d, q)"
MB = "mB(Lk.Bd(d), q)"
X = "Ob.dd(J)"
BL = LB
b8 = lambda v: f"S.bitsn(8n, {v})"
CTX = [("d", "Nat"), ("hd", lt("d", "32n")), ("rs", LU), ("hl", lt("Pk.lenn(rs)", "Lk.Bd(d)")), ("E", "Nat"), ("ip", "U32"), ("I", "Nat"), ("hI", eq("U32.to_nat(ip)", "I", "Nat"))]
w("""# The loop's words
# ---------------

# Array.get's word at ip (its index masked to d bits) holds the bytes of the
# cyclic list from 4 ip
""")
for c in range(4):
    sh = f"U32.shrn({WD}, {8*c}n)"
    cx = P(c, X)
    steps = [
        (f"cyg.sp(d, rs, E, {P(c, DI)}, hE)", b8(f"cyb(d, rs, {P(c, DI)})")),
        (cong("Nat", BL, f"z => {b8('cyb(d, rs, z)')}", P(c, DI), f"Nat.add({MB}, {cx})", "idx"), b8(f"cyb(d, rs, Nat.add({MB}, {cx}))")),
        (cong("U32", BL, "y => S.bitsn(8n, y)", f"cyb(d, rs, Nat.add({MB}, {cx}))", f"Pk.Sp(rs, {cx})", f"cyb.q(d, rs, q, {cx}, hx)"), b8(f"Pk.Sp(rs, {cx})")),
        (f"Fv.SW{c}(d, rs, J, hJ, hl)", b8(sh))]
    idx = [
        (cong("Nat", "Nat", f"z => {P(c, 'Ob.dd(z)')}", "I", f"Nat.add(J, {UPq})", "eI"), P(c, f"Ob.dd(Nat.add(J, {UPq}))")),
        (cong("Nat", "Nat", f"z => {P(c, 'z')}", f"Ob.dd(Nat.add(J, {UPq}))", f"Nat.add({X}, Ob.dd({UPq}))", f"Nt.DDA(J, {UPq})"), P(c, f"Nat.add({X}, Ob.dd({UPq}))")),
        (cong("Nat", "Nat", f"z => {P(c, 'z')}", f"Nat.add({X}, Ob.dd({UPq}))", f"Nat.add(Ob.dd({UPq}), {X})", f"Nt.add.comm({X}, Ob.dd({UPq}))"), P(c, f"Nat.add(Ob.dd({UPq}), {X})")),
        (cong("Nat", "Nat", f"z => {P(c, f'Nat.add(z, {X})')}", f"Ob.dd({UPq})", MB, "UMB(d, q)"), P(c, f"Nat.add({MB}, {X})")),
        (f"<ix({c}n, {MB}, {X})", f"Nat.add({MB}, {cx})")]
    body = f"""  match u:
    case (+q, +s):
      match s:
        case (+eq, +hJ0):
          +J = {JJ}
          +hJ = hJ0
          +eI = {tr("Nat", "I", "U32.to_nat(ip)", f"Nat.add(J, {UPq})", sym("Nat", "U32.to_nat(ip)", "I", "hI"), "eq")}
          +idx = {chain("Nat", P(c, DI), *idx)}
          +hx = Nt.lt.k({3-c}n, {cx}, Lk.Bd(d), dd.lt(J, Arr.AR.P2(d), hJ))
{schain(BL, b8(f'Pk.Sp({CY}, {P(c, DI)})'), steps, 10)}"""
    cs = CTX + [("hE", lt(P(c, DI), "E"))]
    T = eq(b8(f"Pk.Sp({CY}, {P(c, DI)})"), b8(sh), BL)
    w(defn(f"SWc{c}.u", cs + [("!u", "Am.UT(ip, U32.sub(Arr.AR.A.pow(d), 1), d)")], T, body))
    w(defn(f"SWc{c}", cs, T, f"""  +hm = Arr.AR.msub(d, Arr.AR.A.pow(d), Arr.AR.pow.val(d, hd))
  {call(f"SWc{c}.u", cs, )[:-1]}, Am.UM(ip, U32.sub(Arr.AR.A.pow(d), 1), d, hm))"""))
def apps(xs): return xs[0] if len(xs) == 1 else f"S.app({xs[0]}, {apps(xs[1:])})"
for c in range(4):
    k = 4 - c
    orig = [b8(f"Pk.Sp({CY}, {P(i, DI)})") for i in range(c, 4)]
    new = [b8(f"U32.shrn({WD}, {8*i}n)") for i in range(c, 4)]
    ts = [apps(new[:j] + orig[j:] + ["[]"]) for j in range(k + 1)]
    steps = []
    for j in range(k):
        f = "y => " + apps(new[:j] + ["y"] + orig[j+1:] + ["[]"])
        steps.append((cong(BL, BL, f, orig[j], new[j], f"SWc{c+j}(d, hd, rs, hl, E, ip, I, hI, Nt.lt.k({7-c-j}n, {P(c+j, DI)}, E, rm))"), ts[j+1]))
    steps.append(("{==}", f"S.bitsn({8*k}n, U32.shrn({WD}, {8*c}n))"))
    w(defn(f"WBc{c}", CTX + [("rm", lt(f"8n+{DI}", "1n+E"))], eq(f"S.bbits(Rd.seg({k}n, {CY}, {P(c, DI)}))", f"S.bitsn({8*k}n, U32.shrn({WD}, {8*c}n))", BL), "  " + chain(BL, ts[0], *steps), f"Exported: bytes {c}..3 of the loop's word at ip" if c == 0 else None))

# RFc: fview's RF (gen_fview5.py's own code, run again) on the cyclic list,
# with the word Array.get reads at ip (its index masked) and ip + 1 kept
# below 2^32 by E
import re
fv = {"__name__": "fv", "print": lambda *a, **k: None}
_argv = __import__("sys").argv
__import__("sys").argv = ["gen_fview.py", "all"]
exec(open("gen_fview.py").read(), fv)
__import__("sys").argv = _argv
L = CY
U32B = "Arr.C4.Nat.up(32n, 1n)"
fv["byt"] = lambda P: f"Fv.byt({L}, E, {P})"
fv["sb"] = lambda k, P: f"S.bbits(Rd.seg({k}, {L}, {P}))"
fv["AT"] = lambda q: WD
fv["WF"] = lambda ip, lo, hi, bc, V: f"Fv.WF({L}, E, {ip}, {lo}, {hi}, {bc}, {V})"
fv["CD"] = [("d", "Nat"), ("hd", lt("d", "32n")), ("rs", LU), ("hl", lt("Pk.lenn(rs)", "Lk.Bd(d)")), ("E", "Nat"), ("hEu", lt("E", U32B))]
fv["o"] = []; fv["w"] = fv["o"].append
g5 = open("gen_fview5.py").read()
seg = g5[g5.index("# RF\n"):g5.index("s = o.pop()")]
def rep(a, b):
    global seg
    assert a in seg, a
    seg = seg.replace(a, b)
rep('w(defn("RF", ', 'w(defn("RFc", ')
rep("""f"Sigma<&2, &2, {lt('U32.to_nat(ip)', 'Arr.AR.P2(d)')}, _ => {WF(*RX(wd), 'V')}>\"""", """WF(*RX(wd), 'V')""")
rep('+hq = WR.q({args(CD)}, I, rm)\n', '')
rep('"Lk.succ.ok(d, h2, ip, I, hI, " + f"Nt.lelt(1n+I, 1n+{dd("I")}, Lk.Bd(d), LEI(I, {args(CD)}, rm), Nt.lt.le2(1n+{dd("I")}, E, Lk.Bd(d), Nt.lt.k(6n, 1n+{dd("I")}, E, rm), Nt.lt.le1(E, Lk.Bd(d), hEd)))" + ")"',
    '"Nt.succ.gen(ip, I, hI, " + f"Nt.lelt(1n+I, 1n+{dd("I")}, ' + U32B + ', Nt.le.trans(I, Nat.double(I), {dd("I")}, Nt.LE2(I), Nt.LE2(Nat.double(I))), Nt.lt.le2(1n+{dd("I")}, E, ' + U32B + ', Nt.lt.k(6n, 1n+{dd("I")}, E, rm), Nt.lt.le1(E, ' + U32B + ', hEu)))" + ")"')
rep('+ew = WB0(d, rs, I, hq, hl)', '+ew = WBc0(d, hd, rs, hl, E, ip, I, hI, rm)')
rep('byt.k(4n, rs, E, ', 'Fv.byt.k(4n, ' + L + ', E, ')
rep('(Nt.lt.rw(U32.to_nat(ip), I, Arr.AR.P2(d), hI, hq), (Wn{{1n+I, Nat.add(B, 32n), 1n+{m_}, P0, 4n+j, {A("X", b32)}, A}}, {tup(["q1", "q2", "qz", "q3", "q4", "q6", "hA", "q8", "q9", "h32"])}))',
    '(Wn{{1n+I, Nat.add(B, 32n), 1n+{m_}, P0, 4n+j, {A("X", b32)}, A}}, {tup(["q1", "q2", "qz", "q3", "q4", "q6", "hA", "q8", "q9", "h32"])})')
rep('ROOM(rs, E, ', 'Fv.ROOM(' + L + ', E, ')
rep('"Exported: a word put in when fewer than 32 bits wait: the same view"', '"Exported: RF on the cyclic list: a word put in, the same view"')
exec(seg, fv)
rf = fv["o"][-1]
rf = re.sub(r"(?<![.\w])(sub\.of|aas|ad3|C32\.u)\(", r"Fv.\1(", rf)
rf = re.sub(r"(?<![.\w])Wn\{", "Fv.Wn{", rf)
w(rf)

# INc: fview's IN (gen_fview6.py's code, run again) on the cyclic list
WDI = WD.replace("U32.and(ip, ", "U32.and(U32.shrn(bp, 2n), ")
fv["AT"] = lambda q: WDI
fv["o"] = []; fv["w"] = fv["o"].append
g6 = open("gen_fview6.py").read()
seg = g6[:g6.index('exec(open("gen_fview7.py")')]
rep("""INR = f"Sigma<&2, &2, {lt(QP, 'Arr.AR.P2(d)')}, _ => {WF('(U32.shrn(bp, 2n) + 1 : U32)', L1, H1, f'((cnt + 32) - {ss} : U32)', 'V')}>\"""",
    """INR = WF('(U32.shrn(bp, 2n) + 1 : U32)', L1, H1, f'((cnt + 32) - {ss} : U32)', 'V')""")
rep('f"ROOM(rs, E, P, C, ', 'f"Fv.ROOM(' + L + ', E, P, C, ')
rep('  +hq = WR.q({args(CD)}, Q, rq)\n', '')
rep('+q1 = Lk.succ.ok(d, h2, U32.shrn(bp, 2n), Q, hQ, Nt.lelt(1n+Q, 1n+{dd("Q")}, Lk.Bd(d), LEI(Q, {args(CD)}, rq), Nt.lt.le2(1n+{dd("Q")}, E, Lk.Bd(d), Nt.lt.k(6n, 1n+{dd("Q")}, E, rq), Nt.lt.le1(E, Lk.Bd(d), hEd))))',
    '+q1 = Nt.succ.gen(U32.shrn(bp, 2n), Q, hQ, Nt.lelt(1n+Q, 1n+{dd("Q")}, ' + U32B + ', Nt.le.trans(Q, Nat.double(Q), {dd("Q")}, Nt.LE2(Q), Nt.LE2(Nat.double(Q))), Nt.lt.le2(1n+{dd("Q")}, E, ' + U32B + ', Nt.lt.k(6n, 1n+{dd("Q")}, E, rq), Nt.lt.le1(E, ' + U32B + ', hEu))))')
rep('+ew = WB{c}(d, rs, Q, hq, hl)', '+ew = WBc{c}(d, hd, rs, hl, E, U32.shrn(bp, 2n), Q, hQ, rq)')
rep('f"byt.k({4-c}n, rs, E, ', 'f"Fv.byt.k({4-c}n, ' + L + ', E, ')
rep('(Nt.lt.rw({QP}, Q, Arr.AR.P2(d), hQ, hq), (Wn{{1n+Q, Nat.add(C, {bk}n), {zz}, {Pc}, {4-c}n, {A(X0, Bc)}, {X0}}}, {tup(["q1", "q2", "qz", "q3", "q4", "q6", "hA", "{==}", "q9", "q10"])}))',
    '(Wn{{1n+Q, Nat.add(C, {bk}n), {zz}, {Pc}, {4-c}n, {A(X0, Bc)}, {X0}}}, {tup(["q1", "q2", "qz", "q3", "q4", "q6", "hA", "{==}", "q9", "q10"])})')
rep('"Exported: the loop\'s reader from a plain one with fewer than 32 bits:\\n# the rest of the input word its byte is in comes in"', '"Exported: IN on the cyclic list"')
exec(seg, fv)
for t in fv["o"]:
    t = re.sub(r"(?<![.\w])(sub\.of|aas|ad3|C32\.u|IB[0-3])\(", r"Fv.\1(", t)
    t = re.sub(r"(?<![.\w])Wn\{", "Fv.Wn{", t)
    t = re.sub(r"(?<![.\w])IN(?=[0-3]\(|\.c\(|\()", "INc", t)
    w(t)

# OUTc: fview's OUT itself, on the cyclic list, with a depth D of room for E
# (OUT needs its list and E below Bd(D), and 4 ip from it below 2^32)
OT = re.sub(r"(?<![.\w])(kO|rO)\(", r"Fv.\1(", fv["OUTT"]).replace("byt(rs, E, P)", f"Fv.byt({L}, E, P)")
OCX = [("D", "Nat"), ("hD", lt("2n+D", "32n")), ("d", "Nat"), ("rs", LU), ("E", "Nat"), ("hED", lt("E", "Lk.Bd(D)")), ("ip", "U32"), ("lo", "U32"), ("hi", "U32"), ("bc", "U32"), ("V", LB), ("hR", eq("Nat.is_lt(S.blen(V), 128n)", "False{}", "Bool")), ("!h", f"Fv.WF({L}, E, ip, lo, hi, bc, V)")]
w(defn("OUTc", OCX, OT, f"  Fv.OUT(D, hD, {L}, Nt.lt.rw(Pk.lenn({L}), E, Lk.Bd(D), cyg.len(d, rs, E), hED), E, hED, ip, lo, hi, bc, V, hR, h)", "Exported: OUT on the cyclic list"))
print("".join(o).rstrip("\n"))
