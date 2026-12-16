# Writes lcut.bend: the chain's window copies (par/chain.bend's lw_loop).
# Run from its directory: python3 gen_lcut.py OUT
import sys

from genlib import F, LU, T, chain, cong, sym, w, write

N, U, W8 = "Nat", "U32", "Word(8n)"
AU = "Array<U32> & U32"
CW = "W.Cw"
Z8 = "Word.zero(8n)"
PERF = lambda d, t: f"{{Arr.AR.perf({d}, {t}) == {T}}}"
LT = lambda a, b: f"{{Nat.is_lt({a}, {b}) == {T}}}"
LE = lambda a, b: LT(a, "1n+" + b)
EQN = lambda a, b: f"{{{a} == {b} : Nat}}"
GET = lambda t, i: f"Arr.D.bt.get({t}, {i})"

w("""# The chain's window copies (par/chain.bend's lw_loop): the last 32 KiB of a
# window of any bytes (os, latest first) in a fresh packed array.
# CUT: at least 32 KiB of bytes: the array is packr of their last 32 KiB.
# WIN: at most 32 KiB: packr of them over as many other bytes as are missing
# (where the source wraps round: what the window of a file's first bytes
# holds before it; no history reaches there).
# The source is any array with the bytes (BA), so a resolved region's lanes
# are one. Written by gen_lcut.py.
import Base
import ../../../deflate/proof/reader.bend as Rd
import ../../../deflate/proof/outbuf.bend as Ob
import ../../../deflate/proof/fout.bend as Fo
import ../../../deflate/proof/lzb.bend as Lb
import ../../../deflate/proof/wout.bend as Wo
import ../../../deflate/SPEC.bend as Sp
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../gzip-frame/reader.bend as Rr
import ../../../byte-words/words.bend as Words
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/bits.bend as Bits
import ../../../proof-kit/bytes.bend as By
import ../../../proof-kit/gget.bend as Gg
import ../chain.bend as Cn
import ./lres.bend as Rs
import ./ltab.bend as Tb
import ./lnext.bend as Nx
import ./lcrc.bend as Cr
import ./lchk.bend as Ck

# Powers of two as U32s
# ---------------------
# (2^15 and 2^32 are never unfolded: their lemmas are for any exponent)

def hot(n: Nat, k: Nat) -> Word(n):
  match n k:
    case 0n k:
      WNil{}
    case 1n+(+p) 0n:
      WCon{True{}, Word.zero(p)}
    case 1n+(+p) 1n+k:
      WCon{False{}, hot(p, k)}

def HV(n: Nat, k: Nat, +h: {Nat.is_lt(k, n) == True{} : Bool}) -> {Word.to_nat(n, hot(n, k)) == Arr.AR.P2(k) : Nat}:
  match n k:
    case 0n k:
      Nt.nolt0({Word.to_nat(0n, hot(0n, k)) == Arr.AR.P2(k) : Nat}, k, h)
    case 1n+(+p) 0n:
      Equal.cong(Nat, Nat, z => 1n+Nat.double(z), Word.to_nat(p, Word.zero(p)), 0n, Arr.V.Val.zero(p))
    case 1n+(+p) 1n+(+k):
      Equal.cong(Nat, Nat, z => Nat.double(z), Word.to_nat(p, hot(p, k)), Arr.AR.P2(k), HV(p, k, h))

def H32(+k: Nat, +v: U32, +e: {U32{hot(32n, k)} == v : U32}, +h: {Nat.is_lt(k, 32n) == True{} : Bool}) -> {U32.to_nat(v) == Arr.AR.P2(k) : Nat}:
  %e : {U32.to_nat(_) == Arr.AR.P2(k) : Nat}
  Equal.trans(Nat, U32.to_nat(U32{hot(32n, k)}), Word.to_nat(32n, hot(32n, k)), Arr.AR.P2(k), Equal.sym(Nat, Word.to_nat(32n, hot(32n, k)), U32.to_nat(U32{hot(32n, k)}), Arr.BP.U.word(hot(32n, k))), HV(32n, k, h))

# Exported: the history's length and its words
def HIST() -> {U32.to_nat(Cn.hist()) == Arr.AR.P2(15n) : Nat}:
  H32(15n, Cn.hist(), {==}, {==})

def DBL(+k: Nat, +a: Nat, +b: Nat, +h: {a == Arr.AR.P2(k) : Nat}, +e: {Nat.double(a) == b : Nat}) -> {b == Arr.AR.P2(1n+k) : Nat}:
  Equal.trans(Nat, b, Nat.double(a), Arr.AR.P2(1n+k), Equal.sym(Nat, Nat.double(a), b, e), Equal.cong(Nat, Nat, z => Nat.double(z), a, Arr.AR.P2(k), h))

def HISTW() -> {8192n == Arr.AR.P2(13n) : Nat}:
  DBL(12n, 4096n, 8192n, DBL(11n, 2048n, 4096n, DBL(10n, 1024n, 2048n, {==}, {==}), {==}), {==})

def P2dd(+k: Nat) -> {Arr.AR.P2(2n+k) == Ob.dd(Arr.AR.P2(k)) : Nat}:
  {==}

# Bytes of words
# --------------

def PB(+x: Word(8n)) -> U32:
  By.b4(x, Word.zero(8n), Word.zero(8n), Word.zero(8n))
""")


def pat(v):
    s = "WNil{}"
    for i in reversed(range(8)):
        s = f"WCon{{+{v}{i}, {s}}}"
    return s


w(f"""def B4(+a: {W8}, +b: {W8}, +c: {W8}, +d: {W8}, i: Nat) -> {{Lb.WB(By.b4(a, b, c, d), i) == pk4(i, a, b, c, d) : {W8}}}:
  match a b c d:
    case {pat('a')} {pat('b')} {pat('c')} {pat('d')}:
      match i:
        case 0n:
          {{==}}
        case 1n:
          {{==}}
        case 2n:
          {{==}}
        case 3n:
          {{==}}
        case 4n+i:
          {{==}}

def pk4(i: Nat, +a: {W8}, +b: {W8}, +c: {W8}, +d: {W8}) -> {W8}:
  match i:
    case 0n:
      a
    case 1n:
      b
    case 2n:
      c
    case 3n:
      d
    case 4n+i:
      a

def PB255(+x: {W8}) -> {{U32.and(PB(x), 255) == PB(x) : U32}}:
  Equal.trans(U32, U32.and(PB(x), 255), PB(By.byte0(PB(x))), PB(x), Pk.mask.b4(PB(x)), Equal.cong({W8}, U32, z => PB(z), By.byte0(PB(x)), x, B4(x, {Z8}, {Z8}, {Z8}, 0n)))

def or0l(+x: U32) -> {{U32.or(0, x) == x : U32}}:
  Equal.trans(U32, U32.or(0, x), U32.or(x, 0), x, By.or_comm(0, x), Rd.or0(x))

# The word read at any byte
# -------------------------

def w2(+v: U32, +u: U32, +sh: U32) -> U32:
  U32.or(U32.shrn(v, U32.to_nat(sh)), U32.shln(U32.shln(u, U32.to_nat(U32.sub(24, sh))), 8n))

def lw(+y: Arr.D.BT, +s: U32) -> U32:
  w2({GET('y', 'U32.shrn(s, 2n)')}, {GET('y', '(U32.shrn(s, 2n) + 1 : U32)')}, U32.shln(U32.and(s, 3), 3n))

def GLE(+y: Arr.D.BT, +s: U32) -> {{Words.le32_at(Arr.AR.toArr(y), s) == (Arr.AR.toArr(y), lw(y, s)) : {AU}}}:
  +Q = U32.shrn(s, 2n)
  +SH = U32.shln(U32.and(s, 3), 3n)
  +v = {GET('y', 'Q')}
  Equal.trans({AU}, Words.w4_lo(Array.get(U32, Arr.AR.toArr(y), Q), Q, SH), Words.w4_lo((Arr.AR.toArr(y), v), Q, SH), (Arr.AR.toArr(y), lw(y, s)),
    Equal.cong({AU}, {AU}, r => Words.w4_lo(r, Q, SH), Array.get(U32, Arr.AR.toArr(y), Q), (Arr.AR.toArr(y), v), Gg.gget(y, Q)),
    Equal.cong({AU}, {AU}, r => Words.w4_hi(r, U32.shrn(v, U32.to_nat(SH)), SH), Array.get(U32, Arr.AR.toArr(y), (Q + 1 : U32)), (Arr.AR.toArr(y), {GET('y', '(Q + 1 : U32)')}), Gg.gget(y, (Q + 1 : U32))))

# byte t of two words
def by2(t: Nat, +v: U32, +u: U32) -> {W8}:
  match t:
    case 4n+t:
      Lb.WB(u, t)
    case t:
      Lb.WB(v, t)
""")
w(f"""# byte i of the word read at offset r is byte r + i of the two
def W2(r: Nat, i: Nat, +v: U32, +u: U32, +hr: {LT('r', '4n')}, +hi: {LT('i', '4n')}) -> {{Lb.WB(w2(v, u, U32.shln(Pk.c4(r), 3n)), i) == by2(Nat.add(r, i), v, u) : {W8}}}:
  match r i:
""" + "\n".join(
    f"""    case {r}n {i}n:
      +t : Arr.D.BT = Arr.BTN{{Arr.BTL{{v}}, Arr.BTL{{u}}}}
      Equal.trans({W8}, Lb.WB(w2(v, u, U32.shln(Pk.c4({r}n), 3n)), {i}n), Lb.WB(By.b4(Lb.Bt(1n, t, {r}n), Lb.Bt(1n, t, {r + 1}n), Lb.Bt(1n, t, {r + 2}n), Lb.Bt(1n, t, {r + 3}n)), {i}n), by2({r + i}n, v, u),
        Equal.cong(U32, {W8}, z => Lb.WB(z, {i}n), w2(v, u, U32.shln(Pk.c4({r}n), 3n)), By.b4(Lb.Bt(1n, t, {r}n), Lb.Bt(1n, t, {r + 1}n), Lb.Bt(1n, t, {r + 2}n), Lb.Bt(1n, t, {r + 3}n)), Lb.LVb(1n, t, {r}n)),
        B4(Lb.Bt(1n, t, {r}n), Lb.Bt(1n, t, {r + 1}n), Lb.Bt(1n, t, {r + 2}n), Lb.Bt(1n, t, {r + 3}n), {i}n))""" for r in range(4) for i in range(4)) + f"""
    case 4n+r i:
      Nt.nolt0({{Lb.WB(w2(v, u, U32.shln(Pk.c4(4n+r), 3n)), i) == by2(Nat.add(4n+r, i), v, u) : {W8}}}, r, hr)
    case r 4n+i:
      Nt.nolt0({{Lb.WB(w2(v, u, U32.shln(Pk.c4(r), 3n)), 4n+i) == by2(Nat.add(r, 4n+i), v, u) : {W8}}}, i, hi)
""")

w(f"""# Bytes of the mirror tree
# ------------------------

def q4m(m: Nat, +R: Nat, +h: {LT('m', '4n')}) -> {EQN('Pk.q4(Nat.add(m, Ob.dd(R)))', 'R')}:
  match m:
    case 0n:
      Pk.q4.c0(R)
    case 1n:
      Pk.q4.c1(R)
    case 2n:
      Pk.q4.c2(R)
    case 3n:
      Pk.q4.c3(R)
    case 4n+m:
      Nt.nolt0({EQN('Pk.q4(Nat.add(4n+m, Ob.dd(R)))', 'R')}, m, h)

def r4m(m: Nat, +R: Nat, +h: {LT('m', '4n')}) -> {EQN('Pk.r4(Nat.add(m, Ob.dd(R)))', 'm')}:
  match m:
    case 0n:
      Pk.r4.c0(R)
    case 1n:
      Pk.r4.c1(R)
    case 2n:
      Pk.r4.c2(R)
    case 3n:
      Pk.r4.c3(R)
    case 4n+m:
      Nt.nolt0({EQN('Pk.r4(Nat.add(4n+m, Ob.dd(R)))', '4n+m')}, m, h)

# byte m of word R
def BQ(+e: Nat, +y: Arr.D.BT, +m: Nat, +R: Nat, +h: {LT('m', '4n')}, +K: Nat, +eK: {EQN('K', 'Nat.add(m, Ob.dd(R))')}) -> {{Lb.Bt(e, y, K) == Lb.WB(Arr.AR.A.at(e, y, R), m) : {W8}}}:
  Equal.trans({W8}, Lb.Bt(e, y, K), Lb.WB(Arr.AR.A.at(e, y, R), Pk.r4(K)), Lb.WB(Arr.AR.A.at(e, y, R), m),
    Equal.cong(Nat, {W8}, z => Lb.WB(Arr.AR.A.at(e, y, z), Pk.r4(K)), Pk.q4(K), R, Equal.trans(Nat, Pk.q4(K), Pk.q4(Nat.add(m, Ob.dd(R))), R, Equal.cong(Nat, Nat, z => Pk.q4(z), K, Nat.add(m, Ob.dd(R)), eK), q4m(m, R, h))),
    Equal.cong(Nat, {W8}, z => Lb.WB(Arr.AR.A.at(e, y, R), z), Pk.r4(K), m, Equal.trans(Nat, Pk.r4(K), Pk.r4(Nat.add(m, Ob.dd(R))), m, Equal.cong(Nat, Nat, z => Pk.r4(z), K, Nat.add(m, Ob.dd(R)), eK), r4m(m, R, h))))

# its word is in the array
def BR.lt(+e: Nat, +m: Nat, +R: Nat, +h: {LT('m', '4n')}, +K: Nat, +eK: {EQN('K', 'Nat.add(m, Ob.dd(R))')}, +hK: {LT('K', 'Lk.Bd(e)')}) -> {LT('R', 'Arr.AR.P2(e)')}:
  Nt.lt.rw(R, Pk.q4(K), Arr.AR.P2(e), Equal.trans(Nat, R, Pk.q4(Nat.add(m, Ob.dd(R))), Pk.q4(K), Equal.sym(Nat, Pk.q4(Nat.add(m, Ob.dd(R))), R, q4m(m, R, h)), Equal.cong(Nat, Nat, z => Pk.q4(z), Nat.add(m, Ob.dd(R)), K, Equal.sym(Nat, K, Nat.add(m, Ob.dd(R)), eK))), Pk.q4.lt(K, Arr.AR.P2(e), hK))

def szv(r: Array<U32> & U32) -> U32:
  match r:
    case (a, v):
      v

def SZ(+e: Nat, +y: Arr.D.BT, +hy: {PERF('e', 'y')}) -> {{Arr.D.bt.size(y) == Arr.AR.A.pow(e) : U32}}:
  Equal.trans(U32, Arr.D.bt.size(y), szv(Array.size(U32, Arr.AR.toArr(y))), Arr.AR.A.pow(e),
    Equal.sym(U32, szv(Array.size(U32, Arr.AR.toArr(y))), Arr.D.bt.size(y), Equal.cong({AU}, U32, r => szv(r), Array.size(U32, Arr.AR.toArr(y)), (Arr.AR.toArr(y), Arr.D.bt.size(y)), Gg.gsize(y))),
    Equal.cong({AU}, U32, r => szv(r), Array.size(U32, Arr.AR.toArr(y)), (Arr.AR.toArr(y), Arr.AR.A.pow(e)), Arr.AR.size.perfect(e, y, hy)))

# 2^30 is index 0 of any array of at most 2^29 words
def POW0(e: Nat, +h2: {LT('2n+e', '32n')}) -> {{U32.and(1073741824, U32.sub(Arr.AR.A.pow(e), 1)) == U32.and(0, U32.sub(Arr.AR.A.pow(e), 1)) : U32}}:
  match e:
""" + "\n".join(f"    case {k}n:\n      {{==}}" for k in range(30)) + f"""
    case 30n+e:
      Nt.nolt0({{U32.and(1073741824, U32.sub(Arr.AR.A.pow(30n+e), 1)) == U32.and(0, U32.sub(Arr.AR.A.pow(30n+e), 1)) : U32}}, e, h2)

def gj(+y: Arr.D.BT, +n: U32, +j: U32) -> U32:
  Arr.D.bt.get.go(y, n, j, U32.is_lt(j, U32.shr(n)))

def WRAP0(+e: Nat, +h2: {LT('2n+e', '32n')}, +y: Arr.D.BT, +hy: {PERF('e', 'y')}, +i: U32, +hi: {EQN('U32.to_nat(i)', 'Arr.AR.P2(30n)')}) -> {{{GET('y', 'i')} == Arr.AR.A.at(e, y, 0n) : U32}}:
  +ei = Nt.uinj(i, 1073741824, Equal.trans(Nat, U32.to_nat(i), Arr.AR.P2(30n), U32.to_nat(1073741824), hi, Equal.sym(Nat, U32.to_nat(1073741824), Arr.AR.P2(30n), H32(30n, 1073741824, {{==}}, {{==}}))))
  +n = Arr.D.bt.size(y)
  +esz = SZ(e, y, hy)
  +m0 : {{U32.and(1073741824, U32.sub(n, 1)) == U32.and(0, U32.sub(n, 1)) : U32}} = (%Equal.sym(U32, n, Arr.AR.A.pow(e), esz) : {{U32.and(1073741824, U32.sub(_, 1)) == U32.and(0, U32.sub(_, 1)) : U32}}; POW0(e, h2))
  Equal.trans(U32, {GET('y', 'i')}, {GET('y', '0')}, Arr.AR.A.at(e, y, 0n),
    Equal.trans(U32, {GET('y', 'i')}, {GET('y', '1073741824')}, {GET('y', '0')}, Equal.cong(U32, U32, z => {GET('y', 'z')}, i, 1073741824, ei),
      Equal.cong(U32, U32, j => gj(y, n, j), U32.and(1073741824, U32.sub(n, 1)), U32.and(0, U32.sub(n, 1)), m0)),
    Ck.GAT(e, Nt.lt.k(2n, e, 32n, h2), y, hy, 0, 0n, {{==}}, Arr.AR.p2.pos(e)))
""")

# wrapped or not
w(f"""# Where a read wraps round 2^32
# -----------------------------

def cm(c: Bool, +M: Nat) -> Nat:
  match c:
    case True{{}}:
      M
    case False{{}}:
      0n

# m + 4 R is below 4 V for R below V
def below(+m: Nat, +R: Nat, +V: Nat, +h: {LT('m', '4n')}, +hR: {LT('R', 'V')}) -> {LT('Nat.add(m, Ob.dd(R))', 'Ob.dd(V)')}:
  Nt.lt.le2(Nat.add(m, Ob.dd(R)), Nat.add(4n, Ob.dd(R)), Ob.dd(V), Rd.add.lt(m, Ob.dd(R), 4n, h), Nt.DM(Nat.double(1n+R), Nat.double(V), Nt.DM(1n+R, V, hR)))

# byte m of the word below the wrap
def LO(c: Bool, +e: Nat, +h2: {LT('2n+e', '32n')}, +y: Arr.D.BT, +hy: {PERF('e', 'y')}, +q: U32, +Q: Nat, +hq: {EQN('U32.to_nat(q)', 'Q')}, +M: Nat, +V: Nat, +hM: {EQN('Ob.dd(V)', 'M')}, +hQ: {LT('Q', 'V')}, +m: Nat, +hm: {LT('m', '4n')}, +K: Nat, +hJ: {EQN('Nat.add(m, Ob.dd(Q))', 'Nat.add(K, cm(c, M))')}, +hK: {LT('K', 'Lk.Bd(e)')}) -> {{Lb.WB({GET('y', 'q')}, m) == Lb.Bt(e, y, K) : {W8}}}:
  match c:
    case True{{}}:
      +X = Nat.add(m, Ob.dd(Q))
      Arr.V.Wrap.no({{Lb.WB({GET('y', 'q')}, m) == Lb.Bt(e, y, K) : {W8}}}, K, M, X, Equal.sym(Nat, X, Nat.add(K, M), hJ), (%hM : {LT('X', '_')}; below(m, Q, V, hm, hQ)))
    case False{{}}:
      +eK = Equal.trans(Nat, K, Nat.add(K, 0n), Nat.add(m, Ob.dd(Q)), Equal.sym(Nat, Nat.add(K, 0n), K, Rs.ad0(K)), Equal.sym(Nat, Nat.add(m, Ob.dd(Q)), Nat.add(K, 0n), hJ))
      +g = Ck.GAT(e, Nt.lt.k(2n, e, 32n, h2), y, hy, q, Q, hq, BR.lt(e, m, Q, hm, K, eK, hK))
      Equal.trans({W8}, Lb.WB({GET('y', 'q')}, m), Lb.WB(Arr.AR.A.at(e, y, Q), m), Lb.Bt(e, y, K), Equal.cong(U32, {W8}, z => Lb.WB(z, m), {GET('y', 'q')}, Arr.AR.A.at(e, y, Q), g), Equal.sym({W8}, Lb.Bt(e, y, K), Lb.WB(Arr.AR.A.at(e, y, Q), m), BQ(e, y, m, Q, hm, K, eK)))

# byte m of the next word, wrapped: the array's first
def HI.w(g: Bool, +e: Nat, +h2: {LT('2n+e', '32n')}, +y: Arr.D.BT, +hy: {PERF('e', 'y')}, +q: U32, +Q: Nat, +hq: {EQN('U32.to_nat(q)', 'Q')}, +M: Nat, +V: Nat, +eV: {EQN('Arr.AR.P2(30n)', 'V')}, +hVU: {LT('V', 'Arr.C4.Nat.up(32n, 1n)')}, +hM: {EQN('Ob.dd(V)', 'M')}, +hQ: {LT('Q', 'V')}, +m: Nat, +hm: {LT('m', '4n')}, +K: Nat, +hJ: {EQN('Nat.add(m, Ob.dd(1n+Q))', 'Nat.add(K, M)')}, +hg: {{Nat.is_lt(1n+Q, V) == g : Bool}}) -> {{Lb.WB({GET('y', '(q + 1 : U32)')}, m) == Lb.Bt(e, y, K) : {W8}}}:
  match g:
    case True{{}}:
      +X = Nat.add(m, Ob.dd(1n+Q))
      Arr.V.Wrap.no({{Lb.WB({GET('y', '(q + 1 : U32)')}, m) == Lb.Bt(e, y, K) : {W8}}}, K, M, X, Equal.sym(Nat, X, Nat.add(K, M), hJ), (%hM : {LT('X', '_')}; below(m, 1n+Q, V, hm, hg)))
    case False{{}}:
      +eQ = Nt.antisym(1n+Q, V, hg, Nt.le.nlt(1n+Q, V, hQ))
      +mK : {EQN('m', 'K')} = Arr.V.Cancel(M, m, K, """ + chain(N, ["Nat.add(M, m)", "Nat.add(m, M)", "Nat.add(m, Ob.dd(V))", "Nat.add(m, Ob.dd(1n+Q))", "Nat.add(K, M)", "Nat.add(M, K)"], [
    "Nt.add.comm(M, m)",
    cong(N, N, "z => Nat.add(m, z)", "M", "Ob.dd(V)", sym(N, "Ob.dd(V)", "M", "hM")),
    cong(N, N, "z => Nat.add(m, Ob.dd(z))", "V", "1n+Q", sym(N, "1n+Q", "V", "eQ")),
    "hJ", "Nt.add.comm(K, M)"]) + f""")
      +hi = Equal.trans(Nat, U32.to_nat((q + 1 : U32)), 1n+Q, Arr.AR.P2(30n), Nt.succ.gen(q, Q, hq, Nt.lt.rw(1n+Q, V, Arr.C4.Nat.up(32n, 1n), eQ, hVU)), Equal.trans(Nat, 1n+Q, V, Arr.AR.P2(30n), eQ, Equal.sym(Nat, Arr.AR.P2(30n), V, eV)))
      Equal.trans({W8}, Lb.WB({GET('y', '(q + 1 : U32)')}, m), Lb.WB(Arr.AR.A.at(e, y, 0n), m), Lb.Bt(e, y, K), Equal.cong(U32, {W8}, z => Lb.WB(z, m), {GET('y', '(q + 1 : U32)')}, Arr.AR.A.at(e, y, 0n), WRAP0(e, h2, y, hy, (q + 1 : U32), hi)),
        Equal.sym({W8}, Lb.Bt(e, y, K), Lb.WB(Arr.AR.A.at(e, y, 0n), m), BQ(e, y, m, 0n, hm, K, Equal.trans(Nat, K, m, Nat.add(m, 0n), Equal.sym(Nat, m, K, mK), Equal.sym(Nat, Nat.add(m, 0n), m, Rs.ad0(m))))))

def HI(c: Bool, +e: Nat, +h2: {LT('2n+e', '32n')}, +y: Arr.D.BT, +hy: {PERF('e', 'y')}, +q: U32, +Q: Nat, +hq: {EQN('U32.to_nat(q)', 'Q')}, +M: Nat, +V: Nat, +eV: {EQN('Arr.AR.P2(30n)', 'V')}, +hVU: {LT('V', 'Arr.C4.Nat.up(32n, 1n)')}, +hM: {EQN('Ob.dd(V)', 'M')}, +hQ: {LT('Q', 'V')}, +m: Nat, +hm: {LT('m', '4n')}, +K: Nat, +hJ: {EQN('Nat.add(m, Ob.dd(1n+Q))', 'Nat.add(K, cm(c, M))')}, +hK: {LT('K', 'Lk.Bd(e)')}) -> {{Lb.WB({GET('y', '(q + 1 : U32)')}, m) == Lb.Bt(e, y, K) : {W8}}}:
  match c:
    case True{{}}:
      HI.w(Nat.is_lt(1n+Q, V), e, h2, y, hy, q, Q, hq, M, V, eV, hVU, hM, hQ, m, hm, K, hJ, {{==}})
    case False{{}}:
      +eK = Equal.trans(Nat, K, Nat.add(K, 0n), Nat.add(m, Ob.dd(1n+Q)), Equal.sym(Nat, Nat.add(K, 0n), K, Rs.ad0(K)), Equal.sym(Nat, Nat.add(m, Ob.dd(1n+Q)), Nat.add(K, 0n), hJ))
      +l = BR.lt(e, m, 1n+Q, hm, K, eK, hK)
      +hs = Nt.succ.gen(q, Q, hq, Arr.BP.lt.trans(1n+Q, Arr.AR.P2(e), Arr.C4.Nat.up(32n, 1n), l, Nt.p2up(e, 32n, Nt.lt.k(2n, e, 32n, h2))))
      +g = Ck.GAT(e, Nt.lt.k(2n, e, 32n, h2), y, hy, (q + 1 : U32), 1n+Q, hs, l)
      Equal.trans({W8}, Lb.WB({GET('y', '(q + 1 : U32)')}, m), Lb.WB(Arr.AR.A.at(e, y, 1n+Q), m), Lb.Bt(e, y, K), Equal.cong(U32, {W8}, z => Lb.WB(z, m), {GET('y', '(q + 1 : U32)')}, Arr.AR.A.at(e, y, 1n+Q), g), Equal.sym({W8}, Lb.Bt(e, y, K), Lb.WB(Arr.AR.A.at(e, y, 1n+Q), m), BQ(e, y, m, 1n+Q, hm, K, eK)))

# byte t of the two words from word Q on
def TWO(t: Nat, +ht: {LT('t', '8n')}, +c: Bool, +e: Nat, +h2: {LT('2n+e', '32n')}, +y: Arr.D.BT, +hy: {PERF('e', 'y')}, +q: U32, +Q: Nat, +hq: {EQN('U32.to_nat(q)', 'Q')}, +M: Nat, +V: Nat, +eV: {EQN('Arr.AR.P2(30n)', 'V')}, +hVU: {LT('V', 'Arr.C4.Nat.up(32n, 1n)')}, +hM: {EQN('Ob.dd(V)', 'M')}, +hQ: {LT('Q', 'V')}, +K: Nat, +hJ: {EQN('Nat.add(t, Ob.dd(Q))', 'Nat.add(K, cm(c, M))')}, +hK: {LT('K', 'Lk.Bd(e)')}) -> {{by2(t, {GET('y', 'q')}, {GET('y', '(q + 1 : U32)')}) == Lb.Bt(e, y, K) : {W8}}}:
  match t:
""" + "\n".join(f"    case {k}n:\n      LO(c, e, h2, y, hy, q, Q, hq, M, V, hM, hQ, {k}n, {{==}}, K, hJ, hK)" for k in range(4)) + f"""
    case 4n+(+m):
      HI(c, e, h2, y, hy, q, Q, hq, M, V, eV, hVU, hM, hQ, m, ht, K, Equal.trans(Nat, Nat.add(m, 4n+Ob.dd(Q)), 4n+Nat.add(m, Ob.dd(Q)), Nat.add(K, cm(c, M)), Lb.add4(m, Ob.dd(Q)), hJ), hK)
""")

MV = "+M: Nat, +V: Nat, +eV: {Arr.AR.P2(30n) == V : Nat}, +eM: {Arr.C4.Nat.up(32n, 1n) == M : Nat}"
w(f"""def UP2(+n: Nat) -> {EQN('Arr.C4.Nat.up(2n+n, 1n)', 'Ob.dd(Arr.AR.P2(n))')}:
  {{==}}

# Exported: byte i of the word read at byte s is the array's byte K, K the
# sum s + i or that less 2^32
def WK(+e: Nat, +h2: {LT('2n+e', '32n')}, +y: Arr.D.BT, +hy: {PERF('e', 'y')}, {MV}, +s: U32, +i: Nat, +hi: {LT('i', '4n')}, +K: Nat, +c: Bool, +hJ: {EQN('Nat.add(U32.to_nat(s), i)', 'Nat.add(K, cm(c, M))')}, +hK: {LT('K', 'Lk.Bd(e)')}) -> {{Lb.WB(lw(y, s), i) == Lb.Bt(e, y, K) : {W8}}}:
  +S = U32.to_nat(s)
  +Q = Pk.q4(S)
  +r = Pk.r4(S)
  +q = U32.shrn(s, 2n)
  +hM = Equal.trans(Nat, Ob.dd(V), Arr.C4.Nat.up(32n, 1n), M, Equal.trans(Nat, Ob.dd(V), Ob.dd(Arr.AR.P2(30n)), Arr.C4.Nat.up(32n, 1n), Equal.cong(Nat, Nat, z => Ob.dd(z), V, Arr.AR.P2(30n), Equal.sym(Nat, Arr.AR.P2(30n), V, eV)), Equal.sym(Nat, Arr.C4.Nat.up(32n, 1n), Ob.dd(Arr.AR.P2(30n)), UP2(30n))), eM)
  +hS : {LT('S', 'Ob.dd(V)')} = (%Equal.sym(Nat, Ob.dd(V), M, hM) : {LT('S', '_')}; (%eM : {LT('S', '_')}; Nt.u.val(s)))
  +hQ = Pk.q4.lt(S, V, hS)
  +hVU : {LT('V', 'Arr.C4.Nat.up(32n, 1n)')} = (%eV : {LT('_', 'Arr.C4.Nat.up(32n, 1n)')}; Nt.p2up(30n, 32n, {{==}}))
  +hr = Pk.r4.lt(S)
  +eJ = """ + chain(N, ["Nat.add(Nat.add(r, i), Ob.dd(Q))", "Nat.add(i, Nat.add(r, Ob.dd(Q)))", "Nat.add(i, S)", "Nat.add(S, i)", "Nat.add(K, cm(c, M))"], [
    "SW3(r, i, Ob.dd(Q))",
    cong(N, N, "z => Nat.add(i, z)", "Nat.add(r, Ob.dd(Q))", "S", sym(N, "S", "Nat.add(r, Ob.dd(Q))", "Lb.dec4(S)")),
    "Nt.add.comm(i, S)", "hJ"]) + f"""
  +v = {GET('y', 'q')}
  +u = {GET('y', '(q + 1 : U32)')}
  Equal.trans({W8}, Lb.WB(lw(y, s), i), Lb.WB(w2(v, u, U32.shln(Pk.c4(r), 3n)), i), Lb.Bt(e, y, K), Equal.cong(U32, {W8}, z => Lb.WB(w2(v, u, U32.shln(z, 3n)), i), U32.and(s, 3), Pk.c4(r), Pk.idx.r(s)),
    Equal.trans({W8}, Lb.WB(w2(v, u, U32.shln(Pk.c4(r), 3n)), i), by2(Nat.add(r, i), v, u), Lb.Bt(e, y, K), W2(r, i, v, u, hr, hi),
      TWO(Nat.add(r, i), Nt.lt.add2(r, 4n, i, 4n, hr, Nt.lt.le1(i, 4n, hi)), c, e, h2, y, hy, q, Q, Pk.idx.q(s), M, V, eV, hVU, hM, hQ, K, eJ, hK)))

# (r + i) + d is i + (r + d)
def SW3(+r: Nat, +i: Nat, +d: Nat) -> {EQN('Nat.add(Nat.add(r, i), d)', 'Nat.add(i, Nat.add(r, d))')}:
  Equal.trans(Nat, Nat.add(Nat.add(r, i), d), Nat.add(Nat.add(i, r), d), Nat.add(i, Nat.add(r, d)), Equal.cong(Nat, Nat, z => Nat.add(z, d), Nat.add(r, i), Nat.add(i, r), Nt.add.comm(r, i)), Arr.C4.Nat.add_assoc(i, r, d))
""")

w(f"""# The copy
# --------

# a word's four bytes, the last first
def T4(+v: U32) -> {LU}:
  Con{{PB(By.byte3(v)), Con{{PB(By.byte2(v)), Con{{PB(By.byte1(v)), Con{{PB(By.byte0(v)), []}}}}}}}}

# the bytes of n words read from byte s on, before acc
def EXT(n: Nat, +y: Arr.D.BT, +s: U32, +acc: {LU}) -> {LU}:
  match n:
    case 0n:
      acc
    case 1n+p:
      EXT(p, y, (s + 4 : U32), Lk.lapp(T4(lw(y, s)), acc))

def EXT.app(n: Nat, +y: Arr.D.BT, +s: U32, +acc: {LU}) -> {{EXT(n, y, s, acc) == Lk.lapp(EXT(n, y, s, []), acc) : {LU}}}:
  match n:
    case 0n:
      {{==}}
    case 1n+(+p):
      +t = T4(lw(y, s))
      +s2 = (s + 4 : U32)
      Equal.trans({LU}, EXT(p, y, s2, Lk.lapp(t, acc)), Lk.lapp(EXT(p, y, s2, []), Lk.lapp(t, acc)), Lk.lapp(EXT(p, y, s2, t), acc), EXT.app(p, y, s2, Lk.lapp(t, acc)),
        Equal.trans({LU}, Lk.lapp(EXT(p, y, s2, []), Lk.lapp(t, acc)), Lk.lapp(Lk.lapp(EXT(p, y, s2, []), t), acc), Lk.lapp(EXT(p, y, s2, t), acc), Equal.sym({LU}, Lk.lapp(Lk.lapp(EXT(p, y, s2, []), t), acc), Lk.lapp(EXT(p, y, s2, []), Lk.lapp(t, acc)), Lk.lapp.assoc(EXT(p, y, s2, []), t, acc)),
          Equal.cong({LU}, {LU}, z => Lk.lapp(z, acc), Lk.lapp(EXT(p, y, s2, []), t), EXT(p, y, s2, t), Equal.sym({LU}, EXT(p, y, s2, t), Lk.lapp(EXT(p, y, s2, []), t), EXT.app(p, y, s2, t)))))

def EXT.len(n: Nat, +y: Arr.D.BT, +s: U32, +acc: {LU}) -> {EQN('Pk.lenn(EXT(n, y, s, acc))', 'Nat.add(Ob.dd(n), Pk.lenn(acc))')}:
  match n:
    case 0n:
      {{==}}
    case 1n+(+p):
      Equal.trans(Nat, Pk.lenn(EXT(p, y, (s + 4 : U32), Lk.lapp(T4(lw(y, s)), acc))), Nat.add(Ob.dd(p), 4n+Pk.lenn(acc)), 4n+Nat.add(Ob.dd(p), Pk.lenn(acc)), EXT.len(p, y, (s + 4 : U32), Lk.lapp(T4(lw(y, s)), acc)), Lb.add4(Ob.dd(p), Pk.lenn(acc)))

# one word stored
def STW(+d: Nat, +hd: {LT('d', '32n')}, +acc: {LU}, +q: Nat, +hn: {EQN('Pk.lenn(acc)', 'Ob.dd(q)')}, +i: U32, +hi: {EQN('U32.to_nat(i)', 'q')}, +hq: {LT('q', 'Arr.AR.P2(d)')}, +v: U32) -> {{Array.set(U32, Arr.AR.toArr(Pk.packr(d, acc)), i, v) == Arr.AR.toArr(Pk.packr(d, Lk.lapp(T4(v), acc))) : Array<U32>}}:
  +t = Pk.packr(d, acc)
  +b0 = By.byte0(v)
  +b1 = By.byte1(v)
  +b2 = By.byte2(v)
  +b3 = By.byte3(v)
  +ew = """ + chain(U, ["U32.or(Arr.AR.A.at(d, t, q), By.b4(By.byte0(PB(b0)), By.byte0(PB(b1)), By.byte0(PB(b2)), By.byte0(PB(b3))))", "U32.or(0, By.b4(By.byte0(PB(b0)), By.byte0(PB(b1)), By.byte0(PB(b2)), By.byte0(PB(b3))))", "By.b4(By.byte0(PB(b0)), By.byte0(PB(b1)), By.byte0(PB(b2)), By.byte0(PB(b3)))", "By.b4(b0, By.byte0(PB(b1)), By.byte0(PB(b2)), By.byte0(PB(b3)))", "By.b4(b0, b1, By.byte0(PB(b2)), By.byte0(PB(b3)))", "By.b4(b0, b1, b2, By.byte0(PB(b3)))", "By.b4(b0, b1, b2, b3)", "v"], [
    cong(U, U, "z => U32.or(z, By.b4(By.byte0(PB(b0)), By.byte0(PB(b1)), By.byte0(PB(b2)), By.byte0(PB(b3))))", "Arr.AR.A.at(d, t, q)", "0", "Fo.wz(d, acc, q, hq, Nt.le.rw(Pk.lenn(acc), Ob.dd(q), Ob.dd(q), hn, Nt.le.refl(Ob.dd(q))))"),
    "or0l(By.b4(By.byte0(PB(b0)), By.byte0(PB(b1)), By.byte0(PB(b2)), By.byte0(PB(b3))))",
    cong(W8, U, "z => By.b4(z, By.byte0(PB(b1)), By.byte0(PB(b2)), By.byte0(PB(b3)))", "By.byte0(PB(b0))", "b0", f"B4(b0, {Z8}, {Z8}, {Z8}, 0n)"),
    cong(W8, U, "z => By.b4(b0, z, By.byte0(PB(b2)), By.byte0(PB(b3)))", "By.byte0(PB(b1))", "b1", f"B4(b1, {Z8}, {Z8}, {Z8}, 0n)"),
    cong(W8, U, "z => By.b4(b0, b1, z, By.byte0(PB(b3)))", "By.byte0(PB(b2))", "b2", f"B4(b2, {Z8}, {Z8}, {Z8}, 0n)"),
    cong(W8, U, "z => By.b4(b0, b1, b2, z)", "By.byte0(PB(b3))", "b3", f"B4(b3, {Z8}, {Z8}, {Z8}, 0n)"),
    sym(U, "v", "By.b4(b0, b1, b2, b3)", "By.split(v)")]) + f"""
  +e1 = Arr.AR.set.ok(d, Arr.AR.toArr(t), t, {{==}}, Pk.packr.perf(d, acc), hd, i, v, Nt.lt.rw(U32.to_nat(i), q, Arr.AR.P2(d), hi, hq))
  +e2 = Fo.PW0(d, acc, q, hq, hn, PB(b0), PB(b1), PB(b2), PB(b3))
  +e3 = Equal.trans(Arr.D.BT, Arr.AR.A.put(d, t, U32.to_nat(i), v), Arr.AR.A.put(d, t, q, v), Pk.packr(d, Lk.lapp(T4(v), acc)), Equal.cong(Nat, Arr.D.BT, z => Arr.AR.A.put(d, t, z, v), U32.to_nat(i), q, hi),
    Equal.sym(Arr.D.BT, Pk.packr(d, Lk.lapp(T4(v), acc)), Arr.AR.A.put(d, t, q, v), Equal.trans(Arr.D.BT, Pk.packr(d, Lk.lapp(T4(v), acc)), Arr.AR.A.put(d, t, q, U32.or(Arr.AR.A.at(d, t, q), By.b4(By.byte0(PB(b0)), By.byte0(PB(b1)), By.byte0(PB(b2)), By.byte0(PB(b3))))), Arr.AR.A.put(d, t, q, v), e2,
      Equal.cong(U32, Arr.D.BT, z => Arr.AR.A.put(d, t, q, z), U32.or(Arr.AR.A.at(d, t, q), By.b4(By.byte0(PB(b0)), By.byte0(PB(b1)), By.byte0(PB(b2)), By.byte0(PB(b3)))), v, ew))))
  Equal.trans(Array<U32>, Array.set(U32, Arr.AR.toArr(t), i, v), Arr.AR.toArr(Arr.AR.A.put(d, t, U32.to_nat(i), v)), Arr.AR.toArr(Pk.packr(d, Lk.lapp(T4(v), acc))), e1, Equal.cong(Arr.D.BT, Array<U32>, z => Arr.AR.toArr(z), Arr.AR.A.put(d, t, U32.to_nat(i), v), Pk.packr(d, Lk.lapp(T4(v), acc)), e3))

# Exported: the loop's result, whatever the source
def LOOP(n: Nat, +y: Arr.D.BT, +d: Nat, +hd: {LT('d', '32n')}, +s: U32, +i: U32, +acc: {LU}, +q: Nat, +hn: {EQN('Pk.lenn(acc)', 'Ob.dd(q)')}, +hi: {EQN('U32.to_nat(i)', 'q')}, +hq: {LE('Nat.add(n, q)', 'Arr.AR.P2(d)')}) -> {{Cn.lw_loop(n, W.Cw{{Arr.AR.toArr(y), Arr.AR.toArr(Pk.packr(d, acc))}}, s, i) == W.Cw{{Arr.AR.toArr(y), Arr.AR.toArr(Pk.packr(d, EXT(n, y, s, acc)))}} : W.Cw}}:
  match n:
    case 0n:
      {{==}}
    case 1n+(+p):
      +v = lw(y, s)
      +a2 = Lk.lapp(T4(v), acc)
      +hq1 : {LT('Nat.add(p, q)', 'Arr.AR.P2(d)')} = hq
      +hqp = Nt.lt.k(p, q, Arr.AR.P2(d), hq1)
      +hq2 = Nt.le.rw(Nat.add(p, 1n+q), 1n+Nat.add(p, q), Arr.AR.P2(d), Arr.C4.Nat.add_succ(p, q), hq1)
      +hi2 = Nt.succ.gen(i, q, hi, Nt.lelt(1n+q, Arr.AR.P2(d), Arr.C4.Nat.up(32n, 1n), hqp, Nt.p2up(d, 32n, hd)))
      Equal.trans(W.Cw, Cn.lw_loop(p, Cn.lw_put(Words.le32_at(Arr.AR.toArr(y), s), Arr.AR.toArr(Pk.packr(d, acc)), i), (s + 4 : U32), (i + 1 : U32)), Cn.lw_loop(p, W.Cw{{Arr.AR.toArr(y), Arr.AR.toArr(Pk.packr(d, a2))}}, (s + 4 : U32), (i + 1 : U32)), W.Cw{{Arr.AR.toArr(y), Arr.AR.toArr(Pk.packr(d, EXT(p, y, (s + 4 : U32), a2)))}},
        Equal.cong(W.Cw, W.Cw, k => Cn.lw_loop(p, k, (s + 4 : U32), (i + 1 : U32)), Cn.lw_put(Words.le32_at(Arr.AR.toArr(y), s), Arr.AR.toArr(Pk.packr(d, acc)), i), W.Cw{{Arr.AR.toArr(y), Arr.AR.toArr(Pk.packr(d, a2))}},
          Equal.trans(W.Cw, Cn.lw_put(Words.le32_at(Arr.AR.toArr(y), s), Arr.AR.toArr(Pk.packr(d, acc)), i), W.Cw{{Arr.AR.toArr(y), Array.set(U32, Arr.AR.toArr(Pk.packr(d, acc)), i, v)}}, W.Cw{{Arr.AR.toArr(y), Arr.AR.toArr(Pk.packr(d, a2))}},
            Equal.cong({AU}, W.Cw, r => Cn.lw_put(r, Arr.AR.toArr(Pk.packr(d, acc)), i), Words.le32_at(Arr.AR.toArr(y), s), (Arr.AR.toArr(y), v), GLE(y, s)),
            Equal.cong(Array<U32>, W.Cw, a => W.Cw{{Arr.AR.toArr(y), a}}, Array.set(U32, Arr.AR.toArr(Pk.packr(d, acc)), i, v), Arr.AR.toArr(Pk.packr(d, a2)), STW(d, hd, acc, q, hn, i, hi, hqp, v)))),
        LOOP(p, y, d, hd, (s + 4 : U32), (i + 1 : U32), a2, 1n+q, Equal.cong(Nat, Nat, z => 4n+z, Pk.lenn(acc), Ob.dd(q), hn), hi2, hq2))
""")

SC = "Sigma<&2, &2, Bool, c2 => {Nat.add(S2, j) == Nat.add(K, cm(c2, M)) : Nat}>"
w(f"""# The copy's bytes
# ----------------

def UADD.w(+x: Word(32n), +y: Word(32n)) -> Sigma<&2, &2, Bool, k => {EQN('Nat.add(U32.to_nat(U32.add(U32{x}, U32{y})), Arr.C4.Nat.up(32n, Arr.C4.Bit(k)))', 'Nat.add(U32.to_nat(U32{x}), U32.to_nat(U32{y}))')}>:
  +k = Arr.C4.Word.carry(32n, x, y, False{{}})
  (k, Equal.trans(Nat, Nat.add(U32.to_nat(U32{{Word.add(32n, x, y)}}), Arr.C4.Nat.up(32n, Arr.C4.Bit(k))), Nat.add(Nat.add(U32.to_nat(U32{{x}}), U32.to_nat(U32{{y}})), 0n), Nat.add(U32.to_nat(U32{{x}}), U32.to_nat(U32{{y}})),
    (%Arr.BP.U.word(Word.add(32n, x, y)) : {EQN('Nat.add(_, Arr.C4.Nat.up(32n, Arr.C4.Bit(k)))', 'Nat.add(Nat.add(U32.to_nat(U32{x}), U32.to_nat(U32{y})), 0n)')};
     %Arr.BP.U.word(x) : {EQN('Nat.add(Word.to_nat(32n, Word.add(32n, x, y)), Arr.C4.Nat.up(32n, Arr.C4.Bit(k)))', 'Nat.add(Nat.add(_, U32.to_nat(U32{y})), 0n)')};
     %Arr.BP.U.word(y) : {EQN('Nat.add(Word.to_nat(32n, Word.add(32n, x, y)), Arr.C4.Nat.up(32n, Arr.C4.Bit(k)))', 'Nat.add(Nat.add(Word.to_nat(32n, x), _), 0n)')};
     Arr.C4.Word.adc.val(32n, x, y, False{{}})),
    Rs.ad0(Nat.add(U32.to_nat(U32{{x}}), U32.to_nat(U32{{y}})))))

def UADD(+a: U32, +b: U32) -> Sigma<&2, &2, Bool, k => {EQN('Nat.add(U32.to_nat(U32.add(a, b)), Arr.C4.Nat.up(32n, Arr.C4.Bit(k)))', 'Nat.add(U32.to_nat(a), U32.to_nat(b))')}>:
  match a b:
    case U32{{+x}} U32{{+y}}:
      UADD.w(x, y)

def upcm(k: Bool, +n: Nat, +M: Nat, +hM: {EQN('Arr.C4.Nat.up(n, 1n)', 'M')}) -> {EQN('Arr.C4.Nat.up(n, Arr.C4.Bit(k))', 'cm(k, M)')}:
  match k:
    case True{{}}:
      hM
    case False{{}}:
      Arr.V.Up.zero(n)

# 4 further on
def MODJ(k: Bool, c: Bool, +M: Nat, +S: Nat, +S2: Nat, +j: Nat, +K: Nat, +hKM: {LT('K', 'M')}, +e2: {EQN('Nat.add(S2, cm(k, M))', 'Nat.add(S, 4n)')}, +hJ: {EQN('Nat.add(S, 4n+j)', 'Nat.add(K, cm(c, M))')}) -> {SC}:
  match k c:
    case False{{}} +c:
      (c, """ + chain(N, ["Nat.add(S2, j)", "Nat.add(Nat.add(S2, 0n), j)", "Nat.add(Nat.add(S, 4n), j)", "Nat.add(S, 4n+j)", "Nat.add(K, cm(c, M))"], [
    cong(N, N, "z => Nat.add(z, j)", "S2", "Nat.add(S2, 0n)", sym(N, "Nat.add(S2, 0n)", "S2", "Rs.ad0(S2)")),
    cong(N, N, "z => Nat.add(z, j)", "Nat.add(S2, 0n)", "Nat.add(S, 4n)", "e2"),
    "Arr.C4.Nat.add_assoc(S, 4n, j)", "hJ"]) + f""")
    case True{{}} +c:
      +X = Nat.add(S2, j)
      +e3 = """ + chain(N, ["Nat.add(X, M)", "Nat.add(S2, Nat.add(j, M))", "Nat.add(S2, Nat.add(M, j))", "Nat.add(Nat.add(S2, M), j)", "Nat.add(Nat.add(S, 4n), j)", "Nat.add(S, 4n+j)", "Nat.add(K, cm(c, M))"], [
    "Arr.C4.Nat.add_assoc(S2, j, M)",
    cong(N, N, "z => Nat.add(S2, z)", "Nat.add(j, M)", "Nat.add(M, j)", "Nt.add.comm(j, M)"),
    sym(N, "Nat.add(Nat.add(S2, M), j)", "Nat.add(S2, Nat.add(M, j))", "Arr.C4.Nat.add_assoc(S2, M, j)"),
    cong(N, N, "z => Nat.add(z, j)", "Nat.add(S2, M)", "Nat.add(S, 4n)", "e2"),
    "Arr.C4.Nat.add_assoc(S, 4n, j)", "hJ"]) + f"""
      MODJ.c(c, M, S2, j, K, hKM, e3)

def MODJ.c(c: Bool, +M: Nat, +S2: Nat, +j: Nat, +K: Nat, +hKM: {LT('K', 'M')}, +e: {EQN('Nat.add(Nat.add(S2, j), M)', 'Nat.add(K, cm(c, M))')}) -> {SC}:
  match c:
    case True{{}}:
      +X = Nat.add(S2, j)
      (False{{}}, Equal.trans(Nat, X, K, Nat.add(K, 0n), Arr.V.Cancel(M, X, K, Equal.trans(Nat, Nat.add(M, X), Nat.add(X, M), Nat.add(M, K), Nt.add.comm(M, X), Equal.trans(Nat, Nat.add(X, M), Nat.add(K, M), Nat.add(M, K), e, Nt.add.comm(K, M)))), Equal.sym(Nat, Nat.add(K, 0n), K, Rs.ad0(K))))
    case False{{}}:
      +X = Nat.add(S2, j)
      Arr.V.Wrap.no({SC}, X, M, K, Equal.trans(Nat, Nat.add(X, M), Nat.add(K, 0n), K, e, Rs.ad0(K)), hKM)

""")

ENV = f"+e: Nat, +h2: {LT('2n+e', '32n')}, +y: Arr.D.BT, +hy: {PERF('e', 'y')}, {MV}"
ENVA = "e, h2, y, hy, M, V, eV, eM"


def acs(i):
    """T4's bytes below byte i, over acc"""
    s = "acc"
    for k in range(i):
        s = f"Con{{PB(By.byte{k}(v)), {s}}}"
    return s


def top(i):
    s = "[]"
    for k in range(i + 1, 4):
        s = f"Con{{PB(By.byte{k}(v)), {s}}}"
    return s


w(f"""# byte i of a stored word
def PTi(i: Nat, {ENV}, +s: U32, +acc: {LU}, +E: {LU}, +hi: {LT('i', '4n')}, +K: Nat, +c: Bool, +hJ: {EQN('Nat.add(U32.to_nat(s), i)', 'Nat.add(K, cm(c, M))')}, +hK: {LT('K', 'Lk.Bd(e)')}) -> {{Pk.Sp(Lk.lapp(E, Lk.lapp(T4(lw(y, s)), acc)), Nat.add(i, Pk.lenn(acc))) == PB(Lb.Bt(e, y, K)) : U32}}:
  match i:
""" + "\n".join(f"""    case {i}n:
      +v = lw(y, s)
      +L = Pk.lenn(acc)
      +b = PB(By.byte{i}(v))
      +r : {LU} = {acs(i)}
      """ + chain(U, [f"Pk.Sp(Lk.lapp(E, Lk.lapp(T4(v), acc)), {i}n+L)", f"Pk.Sp(Lk.lapp(T4(v), acc), {i}n+L)", f"Pk.Sp(Con{{b, r}}, {i}n+L)", "U32.and(b, 255)", "b", "PB(Lb.Bt(e, y, K))"], [
    f"Cr.Sp.low(E, Lk.lapp(T4(v), acc), {i}n+L, Nt.le.addl({3 - i}n, L))",
    f"Cr.Sp.low({top(i)}, Con{{b, r}}, {i}n+L, Nt.le.addl(0n, L))",
    "Cr.Sp.top(b, r)",
    f"PB255(By.byte{i}(v))",
    cong(W8, U, "z => PB(z)", f"Lb.WB(v, {i}n)", "Lb.Bt(e, y, K)", f"WK({ENVA}, s, {i}n, hi, K, c, hJ, hK)")]) for i in range(4)) + f"""
    case 4n+i:
      Nt.nolt0({{Pk.Sp(Lk.lapp(E, Lk.lapp(T4(lw(y, s)), acc)), Nat.add(4n+i, Pk.lenn(acc))) == PB(Lb.Bt(e, y, K)) : U32}}, i, hi)

# Exported: byte j of the copy is byte K of the source, K the sum s + j or
# that less 2^32
def PT(n: Nat, j: Nat, {ENV}, +s: U32, +acc: {LU}, +hj: {LT('j', 'Ob.dd(n)')}, +K: Nat, +hKM: {LT('K', 'M')}, +hK: {LT('K', 'Lk.Bd(e)')}, sg: {SC.replace('S2', 'U32.to_nat(s)')}) -> {{Pk.Sp(EXT(n, y, s, acc), Nat.add(j, Pk.lenn(acc))) == PB(Lb.Bt(e, y, K)) : U32}}:
  match n j:
    case 0n j:
      Nt.nolt0({{Pk.Sp(EXT(0n, y, s, acc), Nat.add(j, Pk.lenn(acc))) == PB(Lb.Bt(e, y, K)) : U32}}, j, hj)
""" + "\n".join(f"""    case 1n+(+p) {i}n:
      match sg:
        case (+c, +hJ):
          +X = Lk.lapp(T4(lw(y, s)), acc)
          +s2 = (s + 4 : U32)
          Equal.trans(U32, Pk.Sp(EXT(p, y, s2, X), {i}n+Pk.lenn(acc)), Pk.Sp(Lk.lapp(EXT(p, y, s2, []), X), {i}n+Pk.lenn(acc)), PB(Lb.Bt(e, y, K)), Equal.cong({LU}, U32, z => Pk.Sp(z, {i}n+Pk.lenn(acc)), EXT(p, y, s2, X), Lk.lapp(EXT(p, y, s2, []), X), EXT.app(p, y, s2, X)), PTi({i}n, {ENVA}, s, acc, EXT(p, y, s2, []), {{==}}, K, c, hJ, hK))""" for i in range(4)) + f"""
    case 1n+(+p) 4n+(+j):
      match sg:
        case (+c, +hJ):
          +X = Lk.lapp(T4(lw(y, s)), acc)
          +s2 = (s + 4 : U32)
          Equal.trans(U32, Pk.Sp(EXT(p, y, s2, X), 4n+Nat.add(j, Pk.lenn(acc))), Pk.Sp(EXT(p, y, s2, X), Nat.add(j, 4n+Pk.lenn(acc))), PB(Lb.Bt(e, y, K)), Equal.cong(Nat, U32, z => Pk.Sp(EXT(p, y, s2, X), z), 4n+Nat.add(j, Pk.lenn(acc)), Nat.add(j, 4n+Pk.lenn(acc)), Equal.sym(Nat, Nat.add(j, 4n+Pk.lenn(acc)), 4n+Nat.add(j, Pk.lenn(acc)), Lb.add4(j, Pk.lenn(acc)))),
        PT(p, j, {ENVA}, s2, X, hj, K, hKM, hK, PT.m(M, eM, s, j, K, hKM, c, hJ, UADD(s, 4))))

def PT.m(+M: Nat, +eM: {EQN('Arr.C4.Nat.up(32n, 1n)', 'M')}, +s: U32, +j: Nat, +K: Nat, +hKM: {LT('K', 'M')}, +c: Bool, +hJ: {EQN('Nat.add(U32.to_nat(s), 4n+j)', 'Nat.add(K, cm(c, M))')}, u: Sigma<&2, &2, Bool, k => {EQN('Nat.add(U32.to_nat(U32.add(s, 4)), Arr.C4.Nat.up(32n, Arr.C4.Bit(k)))', 'Nat.add(U32.to_nat(s), U32.to_nat(4))')}>) -> {SC.replace('S2', 'U32.to_nat((s + 4 : U32))')}:
  match u:
    case (+k, +hk):
      +S2 = U32.to_nat((s + 4 : U32))
      MODJ(k, c, M, U32.to_nat(s), S2, j, K, hKM, Equal.trans(Nat, Nat.add(S2, cm(k, M)), Nat.add(S2, Arr.C4.Nat.up(32n, Arr.C4.Bit(k))), Nat.add(U32.to_nat(s), 4n), Equal.cong(Nat, Nat, z => Nat.add(S2, z), cm(k, M), Arr.C4.Nat.up(32n, Arr.C4.Bit(k)), Equal.sym(Nat, Arr.C4.Nat.up(32n, Arr.C4.Bit(k)), cm(k, M), upcm(k, 32n, M, eM))), hk), hJ)

""")
# os's bytes
w(f"""# The copy against the window's bytes
# -----------------------------------

# the array's byte is the list's
def SBA(+e: Nat, +y: Arr.D.BT, +os: {LU}, +h: {{Rs.BA(e, y, os) == {T}}}, +k: Nat, +hk: {LT('k', 'Pk.lenn(os)')}) -> {{PB(Lb.Bt(e, y, k)) == Pk.Sp(os, k) : U32}}:
  Equal.trans(U32, PB(Lb.Bt(e, y, k)), Pk.M.byte(e, y, k), Pk.Sp(os, k), Equal.sym(U32, Pk.M.byte(e, y, k), PB(Lb.Bt(e, y, k)), Lb.WBm(Arr.AR.A.at(e, y, Pk.q4(k)), Pk.r4(k), Pk.r4.lt(k))), Tb.BA.at(e, y, os, h, k, hk))

def lapp.len(xs: {LU}, +ys: {LU}) -> {EQN('Pk.lenn(Lk.lapp(xs, ys))', 'Nat.add(Pk.lenn(xs), Pk.lenn(ys))')}:
  match xs:
    case Nil{{}}:
      {{==}}
    case Con{{x, +r}}:
      Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(Lk.lapp(r, ys)), Nat.add(Pk.lenn(r), Pk.lenn(ys)), lapp.len(r, ys))

def lapp.snoc(+t: {LU}, +b: U32, +r: {LU}) -> {{Lk.lapp(t, Con{{b, r}}) == Lk.lapp(Lk.lapp(t, Con{{b, []}}), r) : {LU}}}:
  Equal.sym({LU}, Lk.lapp(Lk.lapp(t, Con{{b, []}}), r), Lk.lapp(t, Con{{b, r}}), Lk.lapp.assoc(t, Con{{b, []}}, r))

def BH(+d: Nat, +B: {LU}, +L: {LU}) -> Arr.D.BT:
  Pk.packr(d, Lk.lapp(L, B))

# a list's bytes over B are packed as another's, when the copy's byte
# |B| + j is the list's D + j for every j (PT)
def UNI(v1: {LU}, o1: {LU}, {ENV}, +hMB: {LE('Lk.Bd(e)', 'M')}, +n: Nat, +s: U32, +os: {LU}, +hb: {{Rs.BA(e, y, os) == {T}}}, +hO: {LE('Pk.lenn(os)', 'Lk.Bd(e)')}, +c: Bool, +B: {LU}, +O2: {LU}, +hs: {EQN('Nat.add(U32.to_nat(s), Pk.lenn(B))', 'Nat.add(Pk.lenn(O2), cm(c, M))')}, +d: Nat,
    +T1: {LU}, +T2: {LU}, +e1: {{EXT(n, y, s, []) == Lk.lapp(T1, Lk.lapp(v1, B)) : {LU}}}, +e2: {{os == Lk.lapp(T2, Lk.lapp(o1, O2)) : {LU}}}, +hl: {EQN('Pk.lenn(v1)', 'Pk.lenn(o1)')}) -> {{BH(d, B, v1) == BH(d, B, o1) : Arr.D.BT}}:
  match v1 o1:
    case Nil{{}} Nil{{}}:
      {{==}}
    case Nil{{}} Con{{b, +r}}:
      Nt.clash0({{BH(d, B, []) == BH(d, B, Con{{b, r}}) : Arr.D.BT}}, Pk.lenn(r), hl)
    case Con{{b, +r}} Nil{{}}:
      Nt.clash0({{BH(d, B, Con{{b, r}}) == BH(d, B, []) : Arr.D.BT}}, Pk.lenn(r), Equal.sym(Nat, 1n+Pk.lenn(r), 0n, hl))
    case Con{{+b, +r}} Con{{+b2, +r2}}:
      +hr : {EQN('Pk.lenn(r)', 'Pk.lenn(r2)')} = Arr.V.Cancel(1n, Pk.lenn(r), Pk.lenn(r2), hl)
      +l1 = Lk.lapp(r, B)
      +l2 = Lk.lapp(r2, B)
      +ih = UNI(r, r2, {ENVA}, hMB, n, s, os, hb, hO, c, B, O2, hs, d, Lk.lapp(T1, Con{{b, []}}), Lk.lapp(T2, Con{{b2, []}}),
        Equal.trans({LU}, EXT(n, y, s, []), Lk.lapp(T1, Con{{b, l1}}), Lk.lapp(Lk.lapp(T1, Con{{b, []}}), l1), e1, lapp.snoc(T1, b, l1)),
        Equal.trans({LU}, os, Lk.lapp(T2, Con{{b2, Lk.lapp(r2, O2)}}), Lk.lapp(Lk.lapp(T2, Con{{b2, []}}), Lk.lapp(r2, O2)), e2, lapp.snoc(T2, b2, Lk.lapp(r2, O2))), hr)
      +hll = Equal.trans(Nat, Pk.lenn(l1), Nat.add(Pk.lenn(r), Pk.lenn(B)), Pk.lenn(l2), lapp.len(r, B), Equal.trans(Nat, Nat.add(Pk.lenn(r), Pk.lenn(B)), Nat.add(Pk.lenn(r2), Pk.lenn(B)), Pk.lenn(l2), Equal.cong(Nat, Nat, z => Nat.add(z, Pk.lenn(B)), Pk.lenn(r), Pk.lenn(r2), hr), Equal.sym(Nat, Pk.lenn(l2), Nat.add(Pk.lenn(r2), Pk.lenn(B)), lapp.len(r2, B))))
      +hbb = UNIb({ENVA}, hMB, n, s, os, hb, hO, c, B, O2, hs, T1, T2, b, r, b2, r2, e1, e2, hr)
      Equal.trans(Arr.D.BT, Pk.M.put(d, Pk.packr(d, l1), Pk.lenn(l1), U32.and(b, 255)), Pk.M.put(d, Pk.packr(d, l2), Pk.lenn(l1), U32.and(b, 255)), Pk.M.put(d, Pk.packr(d, l2), Pk.lenn(l2), U32.and(b2, 255)), Equal.cong(Arr.D.BT, Arr.D.BT, z => Pk.M.put(d, z, Pk.lenn(l1), U32.and(b, 255)), Pk.packr(d, l1), Pk.packr(d, l2), ih),
        Equal.trans(Arr.D.BT, Pk.M.put(d, Pk.packr(d, l2), Pk.lenn(l1), U32.and(b, 255)), Pk.M.put(d, Pk.packr(d, l2), Pk.lenn(l2), U32.and(b, 255)), Pk.M.put(d, Pk.packr(d, l2), Pk.lenn(l2), U32.and(b2, 255)), Equal.cong(Nat, Arr.D.BT, z => Pk.M.put(d, Pk.packr(d, l2), z, U32.and(b, 255)), Pk.lenn(l1), Pk.lenn(l2), hll),
          Equal.cong(U32, Arr.D.BT, z => Pk.M.put(d, Pk.packr(d, l2), Pk.lenn(l2), z), U32.and(b, 255), U32.and(b2, 255), hbb)))

def UNIb({ENV}, +hMB: {LE('Lk.Bd(e)', 'M')}, +n: Nat, +s: U32, +os: {LU}, +hb: {{Rs.BA(e, y, os) == {T}}}, +hO: {LE('Pk.lenn(os)', 'Lk.Bd(e)')}, +c: Bool, +B: {LU}, +O2: {LU}, +hs: {EQN('Nat.add(U32.to_nat(s), Pk.lenn(B))', 'Nat.add(Pk.lenn(O2), cm(c, M))')}, +T1: {LU}, +T2: {LU}, +b: U32, +r: {LU}, +b2: U32, +r2: {LU}, +e1: {{EXT(n, y, s, []) == Lk.lapp(T1, Con{{b, Lk.lapp(r, B)}}) : {LU}}}, +e2: {{os == Lk.lapp(T2, Con{{b2, Lk.lapp(r2, O2)}}) : {LU}}}, +hr: {EQN('Pk.lenn(r)', 'Pk.lenn(r2)')}) -> {{U32.and(b, 255) == U32.and(b2, 255) : U32}}:
  +V1 = EXT(n, y, s, [])
  +l1 = Lk.lapp(r, B)
  +l2 = Lk.lapp(r2, O2)
  +j = Pk.lenn(l1)
  +K = Pk.lenn(l2)
  +jV = Nt.lt.le2(j, 1n+j, Pk.lenn(Lk.lapp(T1, Con{{b, l1}})), Nt.le.addl(0n, j), Cr.le.app(T1, Con{{b, l1}}))
  +j1 = Nt.lt.sub2(j, Pk.lenn(V1), Pk.lenn(Lk.lapp(T1, Con{{b, l1}})), Equal.cong({LU}, Nat, z => Pk.lenn(z), V1, Lk.lapp(T1, Con{{b, l1}}), e1), jV)
  +hjn = Nt.lt.sub2(j, Ob.dd(n), Pk.lenn(V1), Equal.sym(Nat, Pk.lenn(V1), Ob.dd(n), Equal.trans(Nat, Pk.lenn(V1), Nat.add(Ob.dd(n), 0n), Ob.dd(n), EXT.len(n, y, s, []), Rs.ad0(Ob.dd(n)))), j1)
  +KV = Nt.lt.le2(K, 1n+K, Pk.lenn(Lk.lapp(T2, Con{{b2, l2}})), Nt.le.addl(0n, K), Cr.le.app(T2, Con{{b2, l2}}))
  +hKo = Nt.lt.sub2(K, Pk.lenn(os), Pk.lenn(Lk.lapp(T2, Con{{b2, l2}})), Equal.cong({LU}, Nat, z => Pk.lenn(z), os, Lk.lapp(T2, Con{{b2, l2}}), e2), KV)
  +hKB = Nt.lt.le2(K, Pk.lenn(os), Lk.Bd(e), hKo, hO)
  +hJ = """ + chain(N, ["Nat.add(U32.to_nat(s), j)", "Nat.add(U32.to_nat(s), Nat.add(Pk.lenn(r), Pk.lenn(B)))", "Nat.add(U32.to_nat(s), Nat.add(Pk.lenn(B), Pk.lenn(r)))", "Nat.add(Nat.add(U32.to_nat(s), Pk.lenn(B)), Pk.lenn(r))", "Nat.add(Nat.add(Pk.lenn(O2), cm(c, M)), Pk.lenn(r))", "Nat.add(Nat.add(Pk.lenn(O2), cm(c, M)), Pk.lenn(r2))", "Nat.add(Pk.lenn(r2), Nat.add(Pk.lenn(O2), cm(c, M)))", "Nat.add(Nat.add(Pk.lenn(r2), Pk.lenn(O2)), cm(c, M))", "Nat.add(K, cm(c, M))"], [
    cong(N, N, "z => Nat.add(U32.to_nat(s), z)", "j", "Nat.add(Pk.lenn(r), Pk.lenn(B))", "lapp.len(r, B)"),
    cong(N, N, "z => Nat.add(U32.to_nat(s), z)", "Nat.add(Pk.lenn(r), Pk.lenn(B))", "Nat.add(Pk.lenn(B), Pk.lenn(r))", "Nt.add.comm(Pk.lenn(r), Pk.lenn(B))"),
    sym(N, "Nat.add(Nat.add(U32.to_nat(s), Pk.lenn(B)), Pk.lenn(r))", "Nat.add(U32.to_nat(s), Nat.add(Pk.lenn(B), Pk.lenn(r)))", "Arr.C4.Nat.add_assoc(U32.to_nat(s), Pk.lenn(B), Pk.lenn(r))"),
    cong(N, N, "z => Nat.add(z, Pk.lenn(r))", "Nat.add(U32.to_nat(s), Pk.lenn(B))", "Nat.add(Pk.lenn(O2), cm(c, M))", "hs"),
    cong(N, N, "z => Nat.add(Nat.add(Pk.lenn(O2), cm(c, M)), z)", "Pk.lenn(r)", "Pk.lenn(r2)", "hr"),
    "Nt.add.comm(Nat.add(Pk.lenn(O2), cm(c, M)), Pk.lenn(r2))",
    sym(N, "Nat.add(Nat.add(Pk.lenn(r2), Pk.lenn(O2)), cm(c, M))", "Nat.add(Pk.lenn(r2), Nat.add(Pk.lenn(O2), cm(c, M)))", "Arr.C4.Nat.add_assoc(Pk.lenn(r2), Pk.lenn(O2), cm(c, M))"),
    cong(N, N, "z => Nat.add(z, cm(c, M))", "Nat.add(Pk.lenn(r2), Pk.lenn(O2))", "K", sym(N, "K", "Nat.add(Pk.lenn(r2), Pk.lenn(O2))", "lapp.len(r2, O2)"))]) + """
  """ + chain(U, ["U32.and(b, 255)", "Pk.Sp(Con{b, l1}, j)", "Pk.Sp(Lk.lapp(T1, Con{b, l1}), j)", "Pk.Sp(V1, j)", "Pk.Sp(V1, Nat.add(j, 0n))", "PB(Lb.Bt(e, y, K))", "Pk.Sp(os, K)", "Pk.Sp(Lk.lapp(T2, Con{b2, l2}), K)", "Pk.Sp(Con{b2, l2}, K)", "U32.and(b2, 255)"], [
    sym(U, "Pk.Sp(Con{b, l1}, j)", "U32.and(b, 255)", "Cr.Sp.top(b, l1)"),
    sym(U, "Pk.Sp(Lk.lapp(T1, Con{b, l1}), j)", "Pk.Sp(Con{b, l1}, j)", "Cr.Sp.low(T1, Con{b, l1}, j, Nt.le.addl(0n, j))"),
    cong(LU, U, "z => Pk.Sp(z, j)", "Lk.lapp(T1, Con{b, l1})", "V1", sym(LU, "V1", "Lk.lapp(T1, Con{b, l1})", "e1")),
    cong(N, U, "z => Pk.Sp(V1, z)", "j", "Nat.add(j, 0n)", sym(N, "Nat.add(j, 0n)", "j", "Rs.ad0(j)")),
    f"PT(n, j, {ENVA}, s, [], hjn, K, Nt.lt.le2(K, Lk.Bd(e), M, hKB, hMB), hKB, (c, hJ))",
    "SBA(e, y, os, hb, K, hKo)",
    cong(LU, U, "z => Pk.Sp(z, K)", "os", "Lk.lapp(T2, Con{b2, l2})", "e2"),
    "Cr.Sp.low(T2, Con{b2, l2}, K, Nt.le.addl(0n, K))",
    "Cr.Sp.top(b2, l2)"]) + "\n")

W13 = "8192n"
NEW = "Array.new(U32, d, 0)"
SRC = f"+os: {LU}, +hb: {{Rs.BA(e, y, os) == {T}}}, +hO: {LE('Pk.lenn(os)', 'Lk.Bd(e)')}"
SRCA = "os, hb, hO"
PP = f"+P: Nat, +hP: {EQN('U32.to_nat(Cn.hist())', 'P')}, +hW: {EQN('Ob.dd(' + W13 + ')', 'P')}"
PPA = "P, hP, hW"
DST = f"+d: Nat, +hd: {LT('d', '32n')}, +hdW: {LE(W13, 'Arr.AR.P2(d)')}"
DSTA = "d, hd, hdW"
w(f"""# Exported: the copies
# --------------------

# the loop into a fresh array
def FRESH(+y: Arr.D.BT, +n: Nat, +d: Nat, +hd: {LT('d', '32n')}, +hn: {LE('n', 'Arr.AR.P2(d)')}, +s: U32) -> {{Cn.lw_loop(n, W.Cw{{Arr.AR.toArr(y), {NEW}}}, s, 0) == W.Cw{{Arr.AR.toArr(y), Arr.AR.toArr(Pk.packr(d, EXT(n, y, s, [])))}} : W.Cw}}:
  Equal.trans(W.Cw, Cn.lw_loop(n, W.Cw{{Arr.AR.toArr(y), {NEW}}}, s, 0), Cn.lw_loop(n, W.Cw{{Arr.AR.toArr(y), Arr.AR.toArr(Pk.packr(d, []))}}, s, 0), W.Cw{{Arr.AR.toArr(y), Arr.AR.toArr(Pk.packr(d, EXT(n, y, s, [])))}},
    Equal.cong(Array<U32>, W.Cw, a => Cn.lw_loop(n, W.Cw{{Arr.AR.toArr(y), a}}, s, 0), {NEW}, Arr.AR.toArr(Pk.Zt(d)), Pk.Zt.new(d)),
    LOOP(n, y, d, hd, s, 0, [], 0n, {{==}}, {{==}}, Nt.le.rw(Nat.add(n, 0n), n, Arr.AR.P2(d), Rs.ad0(n), hn)))

def EXT0(+n: Nat, +y: Arr.D.BT, +s: U32, +P: Nat, +h: {EQN('Ob.dd(n)', 'P')}) -> {EQN('Pk.lenn(EXT(n, y, s, []))', 'P')}:
  Equal.trans(Nat, Pk.lenn(EXT(n, y, s, [])), Nat.add(Ob.dd(n), 0n), P, EXT.len(n, y, s, []), Equal.trans(Nat, Nat.add(Ob.dd(n), 0n), Ob.dd(n), P, Rs.ad0(Ob.dd(n)), h))

# at least P = 32 KiB of bytes, the last P of them from byte s on
def CUTL({ENV}, +hMB: {LE('Lk.Bd(e)', 'M')}, {SRC}, +P: Nat, +n: Nat, +hn: {EQN('Ob.dd(n)', 'P')}, +hPO: {{Nat.is_lt(Pk.lenn(os), P) == {F}}}, +s: U32, +hs: {EQN('Nat.add(U32.to_nat(s), P)', 'Pk.lenn(os)')}, +d: Nat) -> {{Pk.packr(d, EXT(n, y, s, [])) == Pk.packr(d, Wo.tk(P, os)) : Arr.D.BT}}:
  +V1 = EXT(n, y, s, [])
  +A = Wo.tk(P, os)
  +D = Wo.dp(P, os)
  +lA = Wo.tk.len(P, os, hPO)
  +eD = """ + chain(N, ["Nat.add(P, U32.to_nat(s))", "Nat.add(U32.to_nat(s), P)", "Pk.lenn(os)", "Pk.lenn(Lk.lapp(A, D))", "Nat.add(Pk.lenn(A), Pk.lenn(D))", "Nat.add(P, Pk.lenn(D))"], [
    "Nt.add.comm(P, U32.to_nat(s))", "hs",
    cong(LU, N, "z => Pk.lenn(z)", "os", "Lk.lapp(A, D)", sym(LU, "Lk.lapp(A, D)", "os", "Wo.tk.dp(P, os)")),
    "lapp.len(A, D)", cong(N, N, "z => Nat.add(z, Pk.lenn(D))", "Pk.lenn(A)", "P", "lA")]) + f"""
  +h0 = Equal.cong(Nat, Nat, z => Nat.add(z, 0n), U32.to_nat(s), Pk.lenn(D), Arr.V.Cancel(P, U32.to_nat(s), Pk.lenn(D), eD))
  """ + chain("Arr.D.BT", ["Pk.packr(d, V1)", "Pk.packr(d, Lk.lapp(V1, []))", "Pk.packr(d, Lk.lapp(A, []))", "Pk.packr(d, A)"], [
    cong(LU, "Arr.D.BT", "z => Pk.packr(d, z)", "V1", "Lk.lapp(V1, [])", sym(LU, "Lk.lapp(V1, [])", "V1", "Lk.lapp.nil(V1)")),
    f"""UNI(V1, A, {ENVA}, hMB, n, s, os, hb, hO, False{{}}, [], D, h0, d, [], [], Equal.sym({LU}, Lk.lapp(V1, []), V1, Lk.lapp.nil(V1)), Equal.sym({LU}, Lk.lapp(A, D), os, Wo.tk.dp(P, os)), Equal.trans(Nat, Pk.lenn(V1), P, Pk.lenn(A), EXT0(n, y, s, P, hn), Equal.sym(Nat, Pk.lenn(A), P, lA)))""",
    cong(LU, "Arr.D.BT", "z => Pk.packr(d, z)", "Lk.lapp(A, [])", "A", "Lk.lapp.nil(A)")]) + f"""

# at most P bytes, from byte s = |os| - P, wrapped round: J before them
def WJ(+y: Arr.D.BT, +n: Nat, +s: U32, +os: {LU}) -> {LU}:
  Wo.dp(Pk.lenn(os), EXT(n, y, s, []))

def WJ.len(+y: Arr.D.BT, +n: Nat, +s: U32, +os: {LU}, +P: Nat, +hn: {EQN('Ob.dd(n)', 'P')}, +hOP: {LE('Pk.lenn(os)', 'P')}) -> {EQN('Nat.add(Pk.lenn(os), Pk.lenn(WJ(y, n, s, os)))', 'P')}:
  +V1 = EXT(n, y, s, [])
  +k = Pk.lenn(os)
  +lV = EXT0(n, y, s, P, hn)
  """ + chain(N, ["Nat.add(k, Pk.lenn(WJ(y, n, s, os)))", "Nat.add(Pk.lenn(Wo.tk(k, V1)), Pk.lenn(Wo.dp(k, V1)))", "Pk.lenn(Lk.lapp(Wo.tk(k, V1), Wo.dp(k, V1)))", "Pk.lenn(V1)", "P"], [
    cong(N, N, "z => Nat.add(z, Pk.lenn(Wo.dp(k, V1)))", "k", "Pk.lenn(Wo.tk(k, V1))", sym(N, "Pk.lenn(Wo.tk(k, V1))", "k", "WJ.tk(y, n, s, os, P, hn, hOP)")),
    sym(N, "Pk.lenn(Lk.lapp(Wo.tk(k, V1), Wo.dp(k, V1)))", "Nat.add(Pk.lenn(Wo.tk(k, V1)), Pk.lenn(Wo.dp(k, V1)))", "lapp.len(Wo.tk(k, V1), Wo.dp(k, V1))"),
    cong(LU, N, "z => Pk.lenn(z)", "Lk.lapp(Wo.tk(k, V1), Wo.dp(k, V1))", "V1", "Wo.tk.dp(k, V1)"), "lV"]) + f"""

def WJ.tk(+y: Arr.D.BT, +n: Nat, +s: U32, +os: {LU}, +P: Nat, +hn: {EQN('Ob.dd(n)', 'P')}, +hOP: {LE('Pk.lenn(os)', 'P')}) -> {EQN('Pk.lenn(Wo.tk(Pk.lenn(os), EXT(n, y, s, [])))', 'Pk.lenn(os)')}:
  Wo.tk.len(Pk.lenn(os), EXT(n, y, s, []), Nt.le.nlt(Pk.lenn(os), Pk.lenn(EXT(n, y, s, [])), Nt.le.rwr(Pk.lenn(EXT(n, y, s, [])), P, Pk.lenn(os), EXT0(n, y, s, P, hn), hOP)))

def WINL({ENV}, +hMB: {LE('Lk.Bd(e)', 'M')}, {SRC}, +P: Nat, +n: Nat, +hn: {EQN('Ob.dd(n)', 'P')}, +hOP: {LE('Pk.lenn(os)', 'P')}, +s: U32, +c: Bool, +hs: {EQN('Nat.add(U32.to_nat(s), P)', 'Nat.add(Pk.lenn(os), cm(c, M))')}, +d: Nat) -> {{Pk.packr(d, EXT(n, y, s, [])) == Pk.packr(d, Lk.lapp(os, WJ(y, n, s, os))) : Arr.D.BT}}:
  +V1 = EXT(n, y, s, [])
  +k = Pk.lenn(os)
  +A = Wo.tk(k, V1)
  +B = WJ(y, n, s, os)
  +h0 = Arr.V.Cancel(k, Nat.add(U32.to_nat(s), Pk.lenn(B)), cm(c, M), """ + chain(N, ["Nat.add(k, Nat.add(U32.to_nat(s), Pk.lenn(B)))", "Nat.add(Nat.add(k, U32.to_nat(s)), Pk.lenn(B))", "Nat.add(Nat.add(U32.to_nat(s), k), Pk.lenn(B))", "Nat.add(U32.to_nat(s), Nat.add(k, Pk.lenn(B)))", "Nat.add(U32.to_nat(s), P)", "Nat.add(k, cm(c, M))"], [
    sym(N, "Nat.add(Nat.add(k, U32.to_nat(s)), Pk.lenn(B))", "Nat.add(k, Nat.add(U32.to_nat(s), Pk.lenn(B)))", "Arr.C4.Nat.add_assoc(k, U32.to_nat(s), Pk.lenn(B))"),
    cong(N, N, "z => Nat.add(z, Pk.lenn(B))", "Nat.add(k, U32.to_nat(s))", "Nat.add(U32.to_nat(s), k)", "Nt.add.comm(k, U32.to_nat(s))"),
    "Arr.C4.Nat.add_assoc(U32.to_nat(s), k, Pk.lenn(B))",
    cong(N, N, "z => Nat.add(U32.to_nat(s), z)", "Nat.add(k, Pk.lenn(B))", "P", "WJ.len(y, n, s, os, P, hn, hOP)"), "hs"]) + f""")
  +eW = Equal.sym({LU}, Lk.lapp(A, B), V1, Wo.tk.dp(k, V1))
  Equal.trans(Arr.D.BT, Pk.packr(d, V1), Pk.packr(d, Lk.lapp(A, B)), Pk.packr(d, Lk.lapp(os, B)), Equal.cong({LU}, Arr.D.BT, z => Pk.packr(d, z), V1, Lk.lapp(A, B), eW),
    UNI(A, os, {ENVA}, hMB, n, s, os, hb, hO, c, B, [], h0, d, [], [], eW, Equal.sym({LU}, Lk.lapp(os, []), os, Lk.lapp.nil(os)), WJ.tk(y, n, s, os, P, hn, hOP)))

# its bytes are bytes
def PBlt(+x: {W8}) -> {{U32.is_lt(PB(x), 256) == {T}}}:
  Equal.trans(Bool, U32.is_lt(PB(x), 256), Nat.is_lt(U32.to_nat(PB(x)), 256n), {T[:-7]}, Arr.AR.u32.lt(PB(x), 256),
    Nt.lt.rw(U32.to_nat(PB(x)), U32.to_nat(U32.and(PB(x), 255)), 256n, Equal.cong(U32, Nat, z => U32.to_nat(z), PB(x), U32.and(PB(x), 255), Equal.sym(U32, U32.and(PB(x), 255), PB(x), PB255(x))), Tb.Sp.lt(Con{{PB(x), []}}, 0n)))

def IBA(xs: {LU}, +ys: {LU}, +hx: {{Sp.is_bytes(xs) == {T}}}, +hy: {{Sp.is_bytes(ys) == {T}}}) -> {{Sp.is_bytes(Lk.lapp(xs, ys)) == {T}}}:
  match xs:
    case Nil{{}}:
      hy
    case Con{{+b, +r}}:
      Arr.BP.and.mk(U32.is_lt(b, 256), Sp.is_bytes(Lk.lapp(r, ys)), Arr.BP.and.l(U32.is_lt(b, 256), Sp.is_bytes(r), hx), IBA(r, ys, Arr.BP.and.r(U32.is_lt(b, 256), Sp.is_bytes(r), hx), hy))

def IBT(+v: U32) -> {{Sp.is_bytes(T4(v)) == {T}}}:
  Arr.BP.and.mk(U32.is_lt(PB(By.byte3(v)), 256), Sp.is_bytes(Con{{PB(By.byte2(v)), Con{{PB(By.byte1(v)), Con{{PB(By.byte0(v)), []}}}}}}), PBlt(By.byte3(v)),
    Arr.BP.and.mk(U32.is_lt(PB(By.byte2(v)), 256), Sp.is_bytes(Con{{PB(By.byte1(v)), Con{{PB(By.byte0(v)), []}}}}), PBlt(By.byte2(v)),
      Arr.BP.and.mk(U32.is_lt(PB(By.byte1(v)), 256), Sp.is_bytes(Con{{PB(By.byte0(v)), []}}), PBlt(By.byte1(v)),
        Arr.BP.and.mk(U32.is_lt(PB(By.byte0(v)), 256), Sp.is_bytes([]), PBlt(By.byte0(v)), {{==}}))))

def IBE(n: Nat, +y: Arr.D.BT, +s: U32, +acc: {LU}, +h: {{Sp.is_bytes(acc) == {T}}}) -> {{Sp.is_bytes(EXT(n, y, s, acc)) == {T}}}:
  match n:
    case 0n:
      h
    case 1n+(+p):
      IBE(p, y, (s + 4 : U32), Lk.lapp(T4(lw(y, s)), acc), IBA(T4(lw(y, s)), acc, IBT(lw(y, s)), h))

def IBD(k: Nat, xs: {LU}, +h: {{Sp.is_bytes(xs) == {T}}}) -> {{Sp.is_bytes(Wo.dp(k, xs)) == {T}}}:
  match k xs:
    case 0n xs:
      h
    case 1n+k Nil{{}}:
      {{==}}
    case 1n+k Con{{+b, +r}}:
      IBD(k, r, Arr.BP.and.r(U32.is_lt(b, 256), Sp.is_bytes(r), h))

def WJ.b(+y: Arr.D.BT, +n: Nat, +s: U32, +os: {LU}) -> {{Sp.is_bytes(WJ(y, n, s, os)) == {T}}}:
  IBD(Pk.lenn(os), EXT(n, y, s, []), IBE(n, y, s, [], {{==}}))
""")

BRD = "-br: D.Br, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, -at: Rr.At, -eof: Bool, -st: Rr.Rs, +em: U32, -out: List<&1, Cn.Oc>"
RD = lambda a, pos, frm: f"Rr.Rd{{W.Wz{{br, {a}, {pos}, ph, last}}, crc, cnt, total, {frm}, at, eof, st}}"
TA = lambda t: f"Arr.AR.toArr({t})"
ENV0 = f"+e: Nat, +h2: {LT('2n+e', '32n')}, +y: Arr.D.BT, +hy: {PERF('e', 'y')}"
M0 = "Arr.C4.Nat.up(32n, 1n)"
ENV0A = f"e, h2, y, hy, {M0}, Arr.AR.P2(30n), {{==}}, {{==}}"
HMB = f"Nt.lt.le1(Lk.Bd(e), {M0}, Lk.Bd.lt(e, h2))"
w(f"""# Exported: the chain's functions
# -------------------------------

def SUBH(+P: Nat, +hP: {EQN('U32.to_nat(Cn.hist())', 'P')}, +pos: U32, +L: Nat, +hp: {EQN('U32.to_nat(pos)', 'L')}, +c: Bool, +hc: {{Nat.is_lt(L, P) == c : Bool}}, +M: Nat, +eM: {EQN(M0, 'M')}) -> {EQN('Nat.add(U32.to_nat((pos - Cn.hist() : U32)), P)', 'Nat.add(L, cm(c, M))')}:
  +s = (pos - Cn.hist() : U32)
  +g = Nat.is_lt(U32.to_nat(pos), U32.to_nat(Cn.hist()))
  +eg = Equal.trans(Bool, g, Nat.is_lt(L, U32.to_nat(Cn.hist())), c, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(Cn.hist())), U32.to_nat(pos), L, hp), Equal.trans(Bool, Nat.is_lt(L, U32.to_nat(Cn.hist())), Nat.is_lt(L, P), c, Equal.cong(Nat, Bool, z => Nat.is_lt(L, z), U32.to_nat(Cn.hist()), P, hP), hc))
  """ + chain(N, ["Nat.add(U32.to_nat(s), P)", "Nat.add(U32.to_nat(s), U32.to_nat(Cn.hist()))", "Nat.add(U32.to_nat(pos), Arr.C4.Nat.up(32n, Arr.C4.Bit(g)))", "Nat.add(L, Arr.C4.Nat.up(32n, Arr.C4.Bit(g)))", "Nat.add(L, Arr.C4.Nat.up(32n, Arr.C4.Bit(c)))", "Nat.add(L, cm(c, M))"], [
    cong(N, N, "z => Nat.add(U32.to_nat(s), z)", "P", "U32.to_nat(Cn.hist())", sym(N, "U32.to_nat(Cn.hist())", "P", "hP")),
    "Ck.USUB(pos, Cn.hist())",
    cong(N, N, "z => Nat.add(z, Arr.C4.Nat.up(32n, Arr.C4.Bit(g)))", "U32.to_nat(pos)", "L", "hp"),
    cong("Bool", N, "z => Nat.add(L, Arr.C4.Nat.up(32n, Arr.C4.Bit(z)))", "g", "c", "eg"),
    cong(N, N, "z => Nat.add(L, z)", "Arr.C4.Nat.up(32n, Arr.C4.Bit(c))", "cm(c, M)", "upcm(c, 32n, M, eM)")]) + f"""

# the last 32 KiB of at least as many, in a fresh array
def CUTS({ENV0}, {SRC}, {PP}, {DST}, +hPO: {{Nat.is_lt(Pk.lenn(os), P) == {F}}}, +s: U32, +hs: {EQN('Nat.add(U32.to_nat(s), P)', 'Pk.lenn(os)')}) -> {{Cn.lw_loop({W13}, W.Cw{{Arr.AR.toArr(y), {NEW}}}, s, 0) == W.Cw{{Arr.AR.toArr(y), Arr.AR.toArr(Pk.packr(d, Wo.tk(P, os)))}} : W.Cw}}:
  Equal.trans(W.Cw, Cn.lw_loop({W13}, W.Cw{{Arr.AR.toArr(y), {NEW}}}, s, 0), W.Cw{{Arr.AR.toArr(y), Arr.AR.toArr(Pk.packr(d, EXT({W13}, y, s, [])))}}, W.Cw{{Arr.AR.toArr(y), Arr.AR.toArr(Pk.packr(d, Wo.tk(P, os)))}}, FRESH(y, {W13}, d, hd, hdW, s),
    Equal.cong(Arr.D.BT, W.Cw, z => W.Cw{{Arr.AR.toArr(y), Arr.AR.toArr(z)}}, Pk.packr(d, EXT({W13}, y, s, [])), Pk.packr(d, Wo.tk(P, os)), CUTL({ENV0A}, {HMB}, {SRCA}, P, {W13}, hW, hPO, s, hs, d)))

# rebase: the window cut to its last 32 KiB, its bytes put out
def REBASE({ENV0}, {SRC}, {PP}, {DST}, {BRD}, +pos: U32, +hp: {EQN('U32.to_nat(pos)', 'Pk.lenn(os)')}, +from: U32, +hg: {{Bool.and(U32.is_lt(Cn.hist(), pos), U32.is_eq(from, pos)) == {T}}}) -> {{Cn.rebase(Cn.Ch{{{RD(TA('y'), 'pos', 'from')}, em, out}}, d) == Cn.Ch{{{RD(TA('Pk.packr(d, Wo.tk(P, os))'), 'Cn.hist()', 'Cn.hist()')}, Cn.hist(), Con{{Cn.Oc{{Arr.AR.toArr(y), em, (pos - em : U32)}}, out}}}} : Cn.Ch}}:
  +l1 = Nt.u.lt(Cn.hist(), pos, Arr.BP.and.l(U32.is_lt(Cn.hist(), pos), U32.is_eq(from, pos), hg))
  +hPO = Nt.le.flip(P, Pk.lenn(os), Nt.lt.le1(P, Pk.lenn(os), (%hP : {LT('_', 'Pk.lenn(os)')}; %hp : {LT('U32.to_nat(Cn.hist())', '_')}; l1)))
  +hs = Equal.trans(Nat, Nat.add(U32.to_nat((pos - Cn.hist() : U32)), P), Nat.add(Pk.lenn(os), 0n), Pk.lenn(os), SUBH(P, hP, pos, Pk.lenn(os), hp, False{{}}, hPO, {M0}, {{==}}), Rs.ad0(Pk.lenn(os)))
  Equal.trans(Cn.Ch, Cn.rb_go(Bool.and(U32.is_lt(Cn.hist(), pos), U32.is_eq(from, pos)), br, Arr.AR.toArr(y), pos, ph, last, crc, cnt, total, from, at, eof, st, em, out, d), Cn.rb_go(True{{}}, br, Arr.AR.toArr(y), pos, ph, last, crc, cnt, total, from, at, eof, st, em, out, d), Cn.Ch{{{RD(TA('Pk.packr(d, Wo.tk(P, os))'), 'Cn.hist()', 'Cn.hist()')}, Cn.hist(), Con{{Cn.Oc{{Arr.AR.toArr(y), em, (pos - em : U32)}}, out}}}},
    Equal.cong(Bool, Cn.Ch, g => Cn.rb_go(g, br, Arr.AR.toArr(y), pos, ph, last, crc, cnt, total, from, at, eof, st, em, out, d), Bool.and(U32.is_lt(Cn.hist(), pos), U32.is_eq(from, pos)), True{{}}, hg),
    Equal.cong(W.Cw, Cn.Ch, k => Cn.rb_fin(k, br, pos, ph, last, crc, cnt, total, at, eof, st, em, out), Cn.lw_loop({W13}, W.Cw{{Arr.AR.toArr(y), {NEW}}}, (pos - Cn.hist() : U32), 0), W.Cw{{Arr.AR.toArr(y), Arr.AR.toArr(Pk.packr(d, Wo.tk(P, os)))}}, CUTS({ENV0[0:0]}e, h2, y, hy, {SRCA}, {PPA}, {DSTA}, hPO, (pos - Cn.hist() : U32), hs)))

# else the chain is left as it is
def REBASE.no(-o: Array<U32>, {BRD}, +pos: U32, +from: U32, +d: Nat, +hg: {{Bool.and(U32.is_lt(Cn.hist(), pos), U32.is_eq(from, pos)) == {F}}}) -> {{Cn.rebase(Cn.Ch{{{RD('o', 'pos', 'from')}, em, out}}, d) == Cn.Ch{{{RD('o', 'pos', 'from')}, em, out}} : Cn.Ch}}:
  Equal.cong(Bool, Cn.Ch, g => Cn.rb_go(g, br, o, pos, ph, last, crc, cnt, total, from, at, eof, st, em, out, d), Bool.and(U32.is_lt(Cn.hist(), pos), U32.is_eq(from, pos)), False{{}}, hg)

# roomy: a window of exactly 32 KiB in a fresh array
def ROOMY({ENV0}, {SRC}, {PP}, {DST}, {BRD}, +from: U32, +hp: {EQN('Pk.lenn(os)', 'P')}) -> {{Cn.roomy(Cn.Ch{{{RD(TA('y'), 'Cn.hist()', 'from')}, em, out}}, d) == Cn.Ch{{{RD(TA('Pk.packr(d, Wo.tk(P, os))'), 'Cn.hist()', 'from')}, em, out}} : Cn.Ch}}:
  +hPO = Equal.trans(Bool, Nat.is_lt(Pk.lenn(os), P), Nat.is_lt(P, P), {F[:-7]}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, P), Pk.lenn(os), P, hp), Pk.lt.irrefl(P))
  Equal.cong(W.Cw, Cn.Ch, k => Cn.rm_fin(k, br, Cn.hist(), ph, last, crc, cnt, total, from, at, eof, st, em, out), Cn.lw_loop({W13}, W.Cw{{Arr.AR.toArr(y), {NEW}}}, 0, 0), W.Cw{{Arr.AR.toArr(y), Arr.AR.toArr(Pk.packr(d, Wo.tk(P, os)))}}, CUTS(e, h2, y, hy, {SRCA}, {PPA}, {DSTA}, hPO, 0, Equal.sym(Nat, Pk.lenn(os), P, hp)))

def ROOMY.no(-o: Array<U32>, {BRD}, +pos: U32, +from: U32, +d: Nat, +hg: {{U32.is_eq(pos, Cn.hist()) == {F}}}) -> {{Cn.roomy(Cn.Ch{{{RD('o', 'pos', 'from')}, em, out}}, d) == Cn.Ch{{{RD('o', 'pos', 'from')}, em, out}} : Cn.Ch}}:
  Equal.cong(Bool, Cn.Ch, g => Cn.rm_go(g, br, o, pos, ph, last, crc, cnt, total, from, at, eof, st, em, out, d), U32.is_eq(pos, Cn.hist()), False{{}}, hg)

# win_copy: the chain back, and its window over J (WJ.len, WJ.b: J fills it
# to 32 KiB, with bytes). wcp is win_copy with any size of array: the proof
# never makes one of 2^13 words.
def wcp(+n: Nat, +d: Nat, o: Array<U32>, {BRD.replace('-', '')}, +pos: U32, +from: U32) -> Cn.Ch & Array<U32>:
  Cn.win_put(Cn.lw_loop(n, W.Cw{{o, {NEW}}}, (pos - Cn.hist() : U32), 0), br, pos, ph, last, crc, cnt, total, from, at, eof, st, em, out)

def WCOPYd({ENV0}, {SRC}, +P: Nat, +hP: {EQN('U32.to_nat(Cn.hist())', 'P')}, +n: Nat, +hW: {EQN('Ob.dd(n)', 'P')}, +d: Nat, +hd: {LT('d', '32n')}, +hdW: {LE('n', 'Arr.AR.P2(d)')}, {BRD}, +pos: U32, +hp: {EQN('U32.to_nat(pos)', 'Pk.lenn(os)')}, +from: U32, +hOP: {LE('Pk.lenn(os)', 'P')}) -> {{wcp(n, d, Arr.AR.toArr(y), br, ph, last, crc, cnt, total, at, eof, st, em, out, pos, from) == (Cn.Ch{{{RD(TA('y'), 'pos', 'from')}, em, out}}, Arr.AR.toArr(Pk.packr(d, Lk.lapp(os, WJ(y, n, (pos - Cn.hist() : U32), os))))) : Cn.Ch & Array<U32>}}:
  +s = (pos - Cn.hist() : U32)
  +c = Nat.is_lt(Pk.lenn(os), P)
  Equal.trans(Cn.Ch & Array<U32>, Cn.win_put(Cn.lw_loop(n, W.Cw{{Arr.AR.toArr(y), {NEW}}}, s, 0), br, pos, ph, last, crc, cnt, total, from, at, eof, st, em, out), Cn.win_put(W.Cw{{Arr.AR.toArr(y), Arr.AR.toArr(Pk.packr(d, EXT(n, y, s, [])))}}, br, pos, ph, last, crc, cnt, total, from, at, eof, st, em, out), (Cn.Ch{{{RD(TA('y'), 'pos', 'from')}, em, out}}, Arr.AR.toArr(Pk.packr(d, Lk.lapp(os, WJ(y, n, s, os))))),
    Equal.cong(W.Cw, Cn.Ch & Array<U32>, k => Cn.win_put(k, br, pos, ph, last, crc, cnt, total, from, at, eof, st, em, out), Cn.lw_loop(n, W.Cw{{Arr.AR.toArr(y), {NEW}}}, s, 0), W.Cw{{Arr.AR.toArr(y), Arr.AR.toArr(Pk.packr(d, EXT(n, y, s, [])))}}, FRESH(y, n, d, hd, hdW, s)),
    Equal.cong(Arr.D.BT, Cn.Ch & Array<U32>, z => (Cn.Ch{{{RD(TA('y'), 'pos', 'from')}, em, out}}, Arr.AR.toArr(z)), Pk.packr(d, EXT(n, y, s, [])), Pk.packr(d, Lk.lapp(os, WJ(y, n, s, os))),
      WINL({ENV0A}, {HMB}, {SRCA}, P, n, hW, hOP, s, c, SUBH(P, hP, pos, Pk.lenn(os), hp, c, {{==}}, {M0}, {{==}}), d)))

def WCU(-o: Array<U32>, {BRD}, +pos: U32, +from: U32) -> {{Cn.win_copy(Cn.Ch{{{RD('o', 'pos', 'from')}, em, out}}) == wcp(8192n, 13n, o, br, ph, last, crc, cnt, total, at, eof, st, em, out, pos, from) : Cn.Ch & Array<U32>}}:
  {{==}}

# Exported: win_copy in the chain's own sizes
def WCOPY({ENV0}, {SRC}, +P: Nat, +hP: {EQN('U32.to_nat(Cn.hist())', 'P')}, {BRD}, +pos: U32, +hp: {EQN('U32.to_nat(pos)', 'Pk.lenn(os)')}, +from: U32, +hOP: {LE('Pk.lenn(os)', 'P')}) -> {{Cn.win_copy(Cn.Ch{{{RD(TA('y'), 'pos', 'from')}, em, out}}) == (Cn.Ch{{{RD(TA('y'), 'pos', 'from')}, em, out}}, Arr.AR.toArr(Pk.packr(13n, Lk.lapp(os, WJ(y, 8192n, (pos - Cn.hist() : U32), os))))) : Cn.Ch & Array<U32>}}:
  Equal.trans(Cn.Ch & Array<U32>, Cn.win_copy(Cn.Ch{{{RD(TA('y'), 'pos', 'from')}, em, out}}), wcp(8192n, 13n, Arr.AR.toArr(y), br, ph, last, crc, cnt, total, at, eof, st, em, out, pos, from), (Cn.Ch{{{RD(TA('y'), 'pos', 'from')}, em, out}}, Arr.AR.toArr(Pk.packr(13n, Lk.lapp(os, WJ(y, 8192n, (pos - Cn.hist() : U32), os))))),
    WCU(Arr.AR.toArr(y), br, ph, last, crc, cnt, total, at, eof, st, em, out, pos, from),
    WCOPYd(e, h2, y, hy, {SRCA}, P, hP, 8192n, Equal.trans(Nat, Ob.dd(8192n), U32.to_nat(Cn.hist()), P, HW(), hP), 13n, {{==}}, DW(13n, {{==}}), br, ph, last, crc, cnt, total, at, eof, st, em, out, pos, hp, from, hOP))

# the sizes: 32 KiB is 4 * 8192 bytes, and 8192 words fit in 2^13 and up
def HW() -> {EQN('Ob.dd(' + W13 + ')', 'U32.to_nat(Cn.hist())')}:
  Equal.trans(Nat, Ob.dd({W13}), Ob.dd(Arr.AR.P2(13n)), U32.to_nat(Cn.hist()), Equal.cong(Nat, Nat, z => Ob.dd(z), {W13}, Arr.AR.P2(13n), HISTW()),
    Equal.trans(Nat, Ob.dd(Arr.AR.P2(13n)), Arr.AR.P2(15n), U32.to_nat(Cn.hist()), Equal.sym(Nat, Arr.AR.P2(15n), Ob.dd(Arr.AR.P2(13n)), P2dd(13n)), Equal.sym(Nat, U32.to_nat(Cn.hist()), Arr.AR.P2(15n), HIST())))

def DW(+d: Nat, +h: {LT('12n', 'd')}) -> {LE(W13, 'Arr.AR.P2(d)')}:
  Nt.le.rw({W13}, Arr.AR.P2(13n), Arr.AR.P2(d), HISTW(), P2le(13n, d, h))

def P2le(a: Nat, b: Nat, +h: {LE('a', 'b')}) -> {LE('Arr.AR.P2(a)', 'Arr.AR.P2(b)')}:
  match a b:
    case 0n +b:
      Arr.AR.p2.pos(b)
    case 1n+a 0n:
      Nt.nolt0({LE('Arr.AR.P2(1n+a)', 'Arr.AR.P2(0n)')}, a, h)
    case 1n+(+a) 1n+(+b):
      Nt.DM(Arr.AR.P2(a), Arr.AR.P2(b), P2le(a, b, h))
""")
write(sys.argv[1] if len(sys.argv) > 1 else "lcut.bend")
