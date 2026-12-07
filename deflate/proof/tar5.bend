# tar laws, part 5: header_at on the packed archive (HDRM for a member's
# header, HDR0 for the trailer), hdr_step (STEPM), walk_go over the
# members (WALK), and the laws: TARd (unarchive(archive(ms)) == ms at
# pack_sized's depth Dsi.DZ, K = 29 as for gzip) and TGZ (through the
# gzip law). Md is a Data copy of a member, so that the members can be
# used more than once (MDUP, as stl4's DUP for batches).
import Base
import ./array.bend as Arr
import ./packed.bend as Pk
import ./link.bend as Lk
import ./divmod.bend as DM
import ./tar1.bend as T1
import ./tar2.bend as T2
import ./tar3.bend as T3
import ./tar4.bend as T4
import ./dsi.bend as Dsi
import ./topa.bend as Ta
import ./stl2.bend as B2
import ./stl3.bend as B3
import ./stl6.bend as B6
import ../tar.bend as T
import ../roundtrip.bend as R
import ../../ustar/ustar.bend as Ustar
import ../../byte-words/words.bend as Words
import ../../byte-words/words.bend as UW

# Members as Data
# ---------------

type Md is Data:
  Md{name: String, data: List<&2, U32>}

def mup(c: List<&2, Md>) -> List<&1, T.Member>:
  match c:
    case Nil{}:
      []
    case Con{Md{name, data}, t}:
      Con{T.Member{name, data}, mup(t)}

def MDC(+name: String, +data: List<&2, U32>, -t: List<&1, T.Member>, r: Sigma<&2, &2, List<&2, Md>, c => {mup(c) == t : List<&1, T.Member>}>) -> Sigma<&2, &2, List<&2, Md>, c => {mup(c) == Con{T.Member{name, data}, t} : List<&1, T.Member>}>:
  match r:
    case (+c, +e):
      (Con{Md{name, data}, c}, Equal.cong(List<&1, T.Member>, List<&1, T.Member>, l => Con{T.Member{name, data}, l}, mup(c), t, e))

def MDUP(ms: List<&1, T.Member>) -> Sigma<&2, &2, List<&2, Md>, c => {mup(c) == ms : List<&1, T.Member>}>:
  match ms:
    case Nil{}:
      ([], {==})
    case Con{T.Member{+name, +data}, t}:
      MDC(name, data, t, MDUP(t))

# Arithmetic
# ----------

def lt.addl(L: Nat, +a: Nat, +b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(Nat.add(L, a), Nat.add(L, b)) == True{} : Bool}:
  match L:
    case 0n:
      h
    case 1n+(+x):
      lt.addl(x, a, b, h)

def lt.addl.inv(K: Nat, +a: Nat, +b: Nat, +h: {Nat.is_lt(Nat.add(K, a), Nat.add(K, b)) == True{} : Bool}) -> {Nat.is_lt(a, b) == True{} : Bool}:
  match K:
    case 0n:
      h
    case 1n+(+x):
      lt.addl.inv(x, a, b, h)

def sh(k: Nat, +L: Nat, +i: Nat) -> {Nat.add(k, Nat.add(L, i)) == Nat.add(L, Nat.add(k, i)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+q):
      Equal.trans(Nat, 1n+Nat.add(q, Nat.add(L, i)), 1n+Nat.add(L, Nat.add(q, i)), Nat.add(L, 1n+Nat.add(q, i)),
        Equal.cong(Nat, Nat, z => 1n+z, Nat.add(q, Nat.add(L, i)), Nat.add(L, Nat.add(q, i)), sh(q, L, i)),
        Equal.sym(Nat, Nat.add(L, 1n+Nat.add(q, i)), 1n+Nat.add(L, Nat.add(q, i)), Arr.C4.Nat.add_succ(L, Nat.add(q, i))))

# X below 1 + Y below B
def ltB(+X: Nat, +Y: Nat, +B: Nat, +h1: {Nat.is_lt(X, 1n+Y) == True{} : Bool}, +h2: {Nat.is_lt(Y, B) == True{} : Bool}) -> {Nat.is_lt(X, B) == True{} : Bool}:
  DM.lt.le(X, 1n+Y, B, h1, h2)

# a prefix S of X, with 1 + X below B
def pref.lt(+X: Nat, +S: Nat, +Rr: Nat, +B: Nat, +e: {X == Nat.add(S, Rr) : Nat}, +hN: {Nat.is_lt(1n+X, B) == True{} : Bool}) -> {Nat.is_lt(S, B) == True{} : Bool}:
  ltB(S, X, B, T2.lt.sub2(S, 1n+X, 1n+Nat.add(S, Rr), Equal.cong(Nat, Nat, z => 1n+z, X, Nat.add(S, Rr), e), T4.le.addr(S, Rr)), Pk.lt.pred(X, B, hN))

def dd.lt(+X: Nat, +Y: Nat, +h: {Nat.is_lt(Nat.double(Nat.double(X)), Nat.double(Nat.double(Y))) == True{} : Bool}) -> {Nat.is_lt(X, Y) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(X, Y), Nat.is_lt(Nat.double(Nat.double(X)), Nat.double(Nat.double(Y))), True{},
    Equal.sym(Bool, Nat.is_lt(Nat.double(Nat.double(X)), Nat.double(Nat.double(Y))), Nat.is_lt(X, Y),
      Equal.trans(Bool, Nat.is_lt(Nat.double(Nat.double(X)), Nat.double(Nat.double(Y))), Nat.is_lt(Nat.double(X), Nat.double(Y)), Nat.is_lt(X, Y), Arr.BP.dbl.lt(Nat.double(X), Nat.double(Y)), Arr.BP.dbl.lt(X, Y))),
    h)

def le.mul(Q: Nat, +k: Nat) -> {Nat.is_lt(Q, 1n+Nat.mul(Q, 1n+k)) == True{} : Bool}:
  match Q:
    case 0n:
      {==}
    case 1n+(+q):
      ltB(q, Nat.mul(q, 1n+k), 1n+Nat.add(k, Nat.mul(q, 1n+k)), le.mul(q, k), T2.le.addl(k, Nat.mul(q, 1n+k)))

def uaeq(+a: U32, +b: U32, +Pa: Nat, +Pb: Nat, +ha: {U32.to_nat(a) == Pa : Nat}, +hb: {U32.to_nat(b) == Pb : Nat}) -> {Nat.add(U32.to_nat(a), U32.to_nat(b)) == Nat.add(Pa, Pb) : Nat}:
  Equal.trans(Nat, Nat.add(U32.to_nat(a), U32.to_nat(b)), Nat.add(Pa, U32.to_nat(b)), Nat.add(Pa, Pb), Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(b)), U32.to_nat(a), Pa, ha), Equal.cong(Nat, Nat, z => Nat.add(Pa, z), U32.to_nat(b), Pb, hb))

# a sum below Bd(d) does not wrap
def uadd(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +a: U32, +b: U32, +Pa: Nat, +Pb: Nat, +ha: {U32.to_nat(a) == Pa : Nat}, +hb: {U32.to_nat(b) == Pb : Nat}, +h: {Nat.is_lt(Nat.add(Pa, Pb), Lk.Bd(d)) == True{} : Bool}) -> {U32.to_nat((a + b : U32)) == Nat.add(Pa, Pb) : Nat}:
  Equal.trans(Nat, U32.to_nat((a + b : U32)), Nat.add(U32.to_nat(a), U32.to_nat(b)), Nat.add(Pa, Pb),
    Arr.BP.U.add(a, b, T2.lt.sub(Nat.add(U32.to_nat(a), U32.to_nat(b)), Nat.add(Pa, Pb), Arr.C4.Nat.up(32n, 1n), uaeq(a, b, Pa, Pb, ha, hb), Arr.BP.lt.trans(Nat.add(Pa, Pb), Lk.Bd(d), Arr.C4.Nat.up(32n, 1n), h, Lk.Bd.lt(d, h2)))),
    uaeq(a, b, Pa, Pb, ha, hb))

def cge(c: Cmp, +h: {Cmp.is_lt(c) == True{} : Bool}) -> {Cmp.is_ge(c) == False{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      Arr.C1.Bool.clash.ft({Cmp.is_ge(EQ{}) == False{} : Bool}, h)
    case GT{}:
      Arr.C1.Bool.clash.ft({Cmp.is_ge(GT{}) == False{} : Bool}, h)

def uge(+a: U32, +b: U32, +h: {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}) -> {U32.is_ge(a, b) == False{} : Bool}:
  Equal.trans(Bool, Cmp.is_ge(U32.cmp(a, b)), Cmp.is_ge(Nat.cmp(U32.to_nat(a), U32.to_nat(b))), False{},
    Equal.cong(Cmp, Bool, x => Cmp.is_ge(x), U32.cmp(a, b), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), Equal.sym(Cmp, Nat.cmp(U32.to_nat(a), U32.to_nat(b)), U32.cmp(a, b), Arr.BP.U.cmp(a, b))),
    cge(Nat.cmp(U32.to_nat(a), U32.to_nat(b)), h))

# off + 512 is not past n
def geb(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +off: U32, +n: U32, +L: Nat, +N: Nat, +hoff: {U32.to_nat(off) == L : Nat}, +hn: {U32.to_nat(n) == N : Nat}, +hN: {Nat.is_lt(1n+N, Lk.Bd(d)) == True{} : Bool}, +hM: {Nat.is_lt(Nat.add(L, 512n), 1n+N) == True{} : Bool}) -> {U32.is_ge((off + 512 : U32), (n + 1 : U32)) == False{} : Bool}:
  uge((off + 512 : U32), (n + 1 : U32), T2.lt.sub(U32.to_nat((off + 512 : U32)), Nat.add(L, 512n), U32.to_nat((n + 1 : U32)), uadd(d, h2, off, 512, L, 512n, hoff, {==}, ltB(Nat.add(L, 512n), N, Lk.Bd(d), hM, Pk.lt.pred(N, Lk.Bd(d), hN))),
    T2.lt.sub2(Nat.add(L, 512n), U32.to_nat((n + 1 : U32)), 1n+N, Lk.succ.ok(d, h2, n, N, hn, hN), hM)))

# off >> 2 is the word index
def qoff(+off: U32, +L: Nat, +Q: Nat, +hoff: {U32.to_nat(off) == L : Nat}, +hQ: {Nat.double(Nat.double(Q)) == L : Nat}) -> {U32.to_nat((off >> 2n : U32)) == Q : Nat}:
  Equal.trans(Nat, U32.to_nat(U32.shrn(off, 2n)), Pk.q4(U32.to_nat(off)), Q, Pk.idx.q(off),
    Equal.trans(Nat, Pk.q4(U32.to_nat(off)), Pk.q4(Nat.double(Nat.double(Q))), Q, Equal.cong(Nat, Nat, z => Pk.q4(z), U32.to_nat(off), Nat.double(Nat.double(Q)), Equal.trans(Nat, U32.to_nat(off), L, Nat.double(Nat.double(Q)), hoff, Equal.sym(Nat, Nat.double(Nat.double(Q)), L, hQ))), Pk.q4.c0(Q)))

# the header's 128 words fit
def hzb(+d: Nat, +L: Nat, +Q: Nat, +hQ: {Nat.double(Nat.double(Q)) == L : Nat}, +hB: {Nat.is_lt(Nat.add(L, 512n), Lk.Bd(d)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Q, 128n), Arr.AR.P2(d)) == True{} : Bool}:
  dd.lt(Nat.add(Q, 128n), Arr.AR.P2(d), T2.lt.sub(Nat.double(Nat.double(Nat.add(Q, 128n))), Nat.add(L, 512n), Lk.Bd(d),
    Equal.trans(Nat, Nat.double(Nat.double(Nat.add(Q, 128n))), Nat.add(Nat.double(Nat.double(Q)), 512n), Nat.add(L, 512n), T2.DDA(Q, 128n), Equal.cong(Nat, Nat, z => Nat.add(z, 512n), Nat.double(Nat.double(Q)), L, hQ)), hB))

# Lists
# -----

def lenx(+xs: List<&2, U32>, +pre: List<&2, U32>, +Z: List<&2, U32>, +hx: {xs == T.app(pre, Z) : List<&2, U32>}) -> {Pk.lenn(xs) == Nat.add(Pk.lenn(pre), Pk.lenn(Z)) : Nat}:
  Equal.trans(Nat, Pk.lenn(xs), Pk.lenn(T.app(pre, Z)), Nat.add(Pk.lenn(pre), Pk.lenn(Z)), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), xs, T.app(pre, Z), hx), T1.lenn.app(pre, Z))

def app.sb(+S1: String, +S2: String, +W: List<&2, U32>) -> {T.app(T.str_bytes(String.append(S1, S2)), W) == T.app(T.str_bytes(S1), T.app(T.str_bytes(S2), W)) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, T.app(T.str_bytes(String.append(S1, S2)), W), T.app(T.app(T.str_bytes(S1), T.str_bytes(S2)), W), T.app(T.str_bytes(S1), T.app(T.str_bytes(S2), W)),
    Equal.cong(List<&2, U32>, List<&2, U32>, l => T.app(l, W), T.str_bytes(String.append(S1, S2)), T.app(T.str_bytes(S1), T.str_bytes(S2)), T1.sb.app(S1, S2)),
    T1.app.assoc(T.str_bytes(S1), T.str_bytes(S2), W))

def lsbF(+name: String, +hl: {Nat.is_lt(String.length(name), 101n) == True{} : Bool}) -> {Pk.lenn(T.str_bytes(Ustar.field(100, name))) == 100n : Nat}:
  Equal.trans(Nat, Pk.lenn(T.str_bytes(Ustar.field(100, name))), String.length(Ustar.field(100, name)), 100n, T1.lenn.sb(Ustar.field(100, name)), T1.F.len(name, hl))

# a header's 512 bytes
def LHB(+name: String, +sz: U32, +hl: {Nat.is_lt(String.length(name), 101n) == True{} : Bool}) -> {Pk.lenn(T.str_bytes(Ustar.header(name, sz))) == 512n : Nat}:
  +H = T1.HT(Ustar.field(100, name), sz)
  Equal.trans(Nat, Pk.lenn(T.str_bytes(Ustar.header(name, sz))), Pk.lenn(T.str_bytes(String.append(Ustar.field(100, name), H))), 512n, Equal.cong(String, Nat, s => Pk.lenn(T.str_bytes(s)), Ustar.header(name, sz), String.append(Ustar.field(100, name), H), T1.HEQ(name, sz, hl)),
    Equal.trans(Nat, Pk.lenn(T.str_bytes(String.append(Ustar.field(100, name), H))), Pk.lenn(T.app(T.str_bytes(Ustar.field(100, name)), T.str_bytes(H))), 512n, Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), T.str_bytes(String.append(Ustar.field(100, name), H)), T.app(T.str_bytes(Ustar.field(100, name)), T.str_bytes(H)), T1.sb.app(Ustar.field(100, name), H)),
      Equal.trans(Nat, Pk.lenn(T.app(T.str_bytes(Ustar.field(100, name)), T.str_bytes(H))), Nat.add(Pk.lenn(T.str_bytes(Ustar.field(100, name))), Pk.lenn(T.str_bytes(H))), 512n, T1.lenn.app(T.str_bytes(Ustar.field(100, name)), T.str_bytes(H)),
        Equal.trans(Nat, Nat.add(Pk.lenn(T.str_bytes(Ustar.field(100, name))), Pk.lenn(T.str_bytes(H))), Nat.add(100n, Pk.lenn(T.str_bytes(H))), 512n, Equal.cong(Nat, Nat, z => Nat.add(z, Pk.lenn(T.str_bytes(H))), Pk.lenn(T.str_bytes(Ustar.field(100, name))), 100n, lsbF(name, hl)),
          Equal.cong(Nat, Nat, z => Nat.add(100n, z), Pk.lenn(T.str_bytes(H)), 412n, T1.HT.len(Ustar.field(100, name), sz))))))

# Reads at the list level
# -----------------------

def SPXh(+xs: List<&2, U32>, +pre: List<&2, U32>, +Z: List<&2, U32>, +hx: {xs == T.app(pre, Z) : List<&2, U32>}, +i: Nat) -> {Pk.Sp(Lk.rev_onto(xs, []), Nat.add(Pk.lenn(pre), i)) == T3.at(Z, i) : U32}:
  Equal.trans(U32, Pk.Sp(Lk.rev_onto(xs, []), Nat.add(Pk.lenn(pre), i)), Pk.Sp(Lk.rev_onto(T.app(pre, Z), []), Nat.add(Pk.lenn(pre), i)), T3.at(Z, i),
    Equal.cong(List<&2, U32>, U32, l => Pk.Sp(Lk.rev_onto(l, []), Nat.add(Pk.lenn(pre), i)), xs, T.app(pre, Z), hx),
    T3.SPX(pre, Z, i))

def BYT(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +Z: List<&2, U32>, +hx: {xs == T.app(pre, Z) : List<&2, U32>}, +i: Nat, +hq: {Nat.is_lt(Pk.q4(Nat.add(Pk.lenn(pre), i)), Arr.AR.P2(d)) == True{} : Bool}) -> {Pk.M.byte(d, Pk.packr(d, Lk.rev_onto(xs, [])), Nat.add(Pk.lenn(pre), i)) == T3.at(Z, i) : U32}:
  Equal.trans(U32, Pk.M.byte(d, Pk.packr(d, Lk.rev_onto(xs, [])), Nat.add(Pk.lenn(pre), i)), Pk.Sp(Lk.rev_onto(xs, []), Nat.add(Pk.lenn(pre), i)), T3.at(Z, i), Pk.Read(d, Lk.rev_onto(xs, []), Nat.add(Pk.lenn(pre), i), hq, hl), SPXh(xs, pre, Z, hx, i))

# The trailer
# -----------

# byte r of a word in the zeros
def wzr(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +K: Nat, +hx: {xs == T.app(pre, T.zeros(K)) : List<&2, U32>}, +Q: Nat, +i: Nat, +hQ: {Nat.double(Nat.double(Q)) == Nat.add(Pk.lenn(pre), i) : Nat}, +hq: {Nat.is_lt(Q, Arr.AR.P2(d)) == True{} : Bool}, +r: Nat, +eq4: {Pk.q4(Nat.add(r, Nat.double(Nat.double(Q)))) == Q : Nat}, +er4: {Pk.r4(Nat.add(r, Nat.double(Nat.double(Q)))) == r : Nat}) -> {U32.and(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, Lk.rev_onto(xs, [])), Q), U32.to_nat(U32.shln(Pk.c4(r), 3n))), 255) == 0 : U32}:
  +k = Nat.add(r, Nat.double(Nat.double(Q)))
  +L = Pk.lenn(pre)
  +j = Nat.add(r, i)
  +pos = Equal.trans(Nat, k, Nat.add(r, Nat.add(L, i)), Nat.add(L, j), Equal.cong(Nat, Nat, z => Nat.add(r, z), Nat.double(Nat.double(Q)), Nat.add(L, i), hQ), sh(r, L, i))
  +hq4 = T2.lt.sub(Pk.q4(Nat.add(L, j)), Q, Arr.AR.P2(d), Equal.trans(Nat, Pk.q4(Nat.add(L, j)), Pk.q4(k), Q, Equal.cong(Nat, Nat, z => Pk.q4(z), Nat.add(L, j), k, Equal.sym(Nat, k, Nat.add(L, j), pos)), eq4), hq)
  Equal.trans(U32, U32.and(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, Lk.rev_onto(xs, [])), Q), U32.to_nat(U32.shln(Pk.c4(r), 3n))), 255), Pk.M.byte(d, Pk.packr(d, Lk.rev_onto(xs, [])), k), 0, Equal.sym(U32, Pk.M.byte(d, Pk.packr(d, Lk.rev_onto(xs, [])), k), U32.and(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, Lk.rev_onto(xs, [])), Q), U32.to_nat(U32.shln(Pk.c4(r), 3n))), 255), T4.mb.eq(d, Pk.packr(d, Lk.rev_onto(xs, [])), k, Q, r, eq4, er4)),
    Equal.trans(U32, Pk.M.byte(d, Pk.packr(d, Lk.rev_onto(xs, [])), k), Pk.M.byte(d, Pk.packr(d, Lk.rev_onto(xs, [])), Nat.add(L, j)), 0, Equal.cong(Nat, U32, z => Pk.M.byte(d, Pk.packr(d, Lk.rev_onto(xs, [])), z), k, Nat.add(L, j), pos),
      Equal.trans(U32, Pk.M.byte(d, Pk.packr(d, Lk.rev_onto(xs, [])), Nat.add(L, j)), T3.at(T.zeros(K), j), 0, BYT(d, hd, h2, xs, hl, pre, T.zeros(K), hx, j, hq4), T3.at.zeros(K, j))))

# a word in the zeros is zero
def WZ(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +K: Nat, +hx: {xs == T.app(pre, T.zeros(K)) : List<&2, U32>}, +Q: Nat, +i: Nat, +hQ: {Nat.double(Nat.double(Q)) == Nat.add(Pk.lenn(pre), i) : Nat}, +hq: {Nat.is_lt(Q, Arr.AR.P2(d)) == True{} : Bool}) -> {Arr.AR.A.at(d, Pk.packr(d, Lk.rev_onto(xs, [])), Q) == 0 : U32}:
  T4.WZ4(Arr.AR.A.at(d, Pk.packr(d, Lk.rev_onto(xs, [])), Q),
    wzr(d, hd, h2, xs, hl, pre, K, hx, Q, i, hQ, hq, 0n, Pk.q4.c0(Q), Pk.r4.c0(Q)),
    wzr(d, hd, h2, xs, hl, pre, K, hx, Q, i, hQ, hq, 1n, Pk.q4.c1(Q), Pk.r4.c1(Q)),
    wzr(d, hd, h2, xs, hl, pre, K, hx, Q, i, hQ, hq, 2n, Pk.q4.c2(Q), Pk.r4.c2(Q)),
    wzr(d, hd, h2, xs, hl, pre, K, hx, Q, i, hQ, hq, 3n, Pk.q4.c3(Q), Pk.r4.c3(Q)))

# hz_loop over zeros stays True
def HZ.t(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +K: Nat, +hx: {xs == T.app(pre, T.zeros(K)) : List<&2, U32>}, k: Nat, +Q: Nat, +i: Nat, +hQ: {Nat.double(Nat.double(Q)) == Nat.add(Pk.lenn(pre), i) : Nat}, +hb: {Nat.is_lt(Nat.add(Q, k), Arr.AR.P2(d)) == True{} : Bool}) -> {T4.HZm(d, Pk.packr(d, Lk.rev_onto(xs, [])), k, True{}, Q) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +hq = T4.ab.p(Q, p, Arr.AR.P2(d), hb)
      +hQ2 = Equal.trans(Nat, Nat.double(Nat.double(1n+Q)), Nat.add(4n, Nat.add(Pk.lenn(pre), i)), Nat.add(Pk.lenn(pre), Nat.add(4n, i)), Equal.cong(Nat, Nat, z => Nat.add(4n, z), Nat.double(Nat.double(Q)), Nat.add(Pk.lenn(pre), i), hQ), sh(4n, Pk.lenn(pre), i))
      %Equal.sym(U32, Arr.AR.A.at(d, Pk.packr(d, Lk.rev_onto(xs, [])), Q), 0, WZ(d, hd, h2, xs, hl, pre, K, hx, Q, i, hQ, hq)) : {T4.HZm(d, Pk.packr(d, Lk.rev_onto(xs, [])), p, Bool.and(True{}, U32.is_eq(_, 0)), 1n+Q) == True{} : Bool}
      HZ.t(d, hd, h2, xs, hl, pre, K, hx, p, 1n+Q, Nat.add(4n, i), hQ2, T4.ab.lt(Q, p, Arr.AR.P2(d), hb))

# the trailer reads as the end
def HDR0(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +hx: {xs == T.app(pre, T.zeros(1024n)) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +Q: Nat, +hQ: {Nat.double(Nat.double(Q)) == Pk.lenn(pre) : Nat}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}) -> {Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}, 0, 0, off, True{}} : Ustar.Hdr}:
  +L = Pk.lenn(pre)
  +e = Equal.trans(Nat, 1n+Pk.lenn(xs), 1n+Nat.add(L, 1024n), Nat.add(L, 1n+1024n),
    Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(xs), Nat.add(L, 1024n), Equal.trans(Nat, Pk.lenn(xs), Nat.add(L, Pk.lenn(T.zeros(1024n))), Nat.add(L, 1024n), lenx(xs, pre, T.zeros(1024n), hx), Equal.cong(Nat, Nat, z => Nat.add(L, z), Pk.lenn(T.zeros(1024n)), 1024n, T1.lenn.zeros(1024n)))),
    Equal.sym(Nat, Nat.add(L, 1n+1024n), 1n+Nat.add(L, 1024n), Arr.C4.Nat.add_succ(L, 1024n)))
  +hM = T2.lt.sub2(Nat.add(L, 512n), 1n+Pk.lenn(xs), Nat.add(L, 1n+1024n), e, lt.addl(L, 512n, 1n+1024n, {==}))
  +hB = ltB(Nat.add(L, 512n), Pk.lenn(xs), Lk.Bd(d), hM, Pk.lt.pred(Pk.lenn(xs), Lk.Bd(d), hN))
  +hQ0 = Equal.trans(Nat, Nat.double(Nat.double(Q)), L, Nat.add(L, 0n), hQ, Equal.sym(Nat, Nat.add(L, 0n), L, Arr.C4.Nat.add_zero(L)))
  %Equal.sym(Bool, U32.is_ge((off + 512 : U32), (n + 1 : U32)), False{}, geb(d, h2, off, n, L, Pk.lenn(xs), hoff, hn, hN, hM)) : {Ustar.hdr_go(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, _) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}, 0, 0, off, True{}} : Ustar.Hdr}
  %Equal.sym(Ustar.Hz, Ustar.hz_loop(128n, Ustar.Hz{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), True{}}, (off >> 2n : U32)), Ustar.Hz{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), T4.HZm(d, Pk.packr(d, Lk.rev_onto(xs, [])), 128n, True{}, Q)}, T4.HZL(d, hd, h2, Lk.rev_onto(xs, []), 128n, True{}, (off >> 2n : U32), Q, qoff(off, L, Q, hoff, hQ), hzb(d, L, Q, hQ, hB))) : {Ustar.hdr_live(Ustar.hz_of(_), off) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}, 0, 0, off, True{}} : Ustar.Hdr}
  %Equal.sym(Bool, T4.HZm(d, Pk.packr(d, Lk.rev_onto(xs, [])), 128n, True{}, Q), True{}, HZ.t(d, hd, h2, xs, hl, pre, 1024n, hx, 128n, Q, 0n, hQ0, hzb(d, L, Q, hQ, hB))) : {Ustar.hdr_live(Ustar.hz_of(Ustar.Hz{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), _}), off) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}, 0, 0, off, True{}} : Ustar.Hdr}
  {==}

# A member's header
# -----------------

def E.name.t(+c: U32, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +name: String, +sz: U32, +W: List<&2, U32>, +hx: {xs == T.app(pre, T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +hs: {T.str_ok(name, 0) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(Pk.lenn(pre), 100n), Lk.Bd(d)) == True{} : Bool}) -> {Ustar.bytes_str(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, 100) == (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Ustar.field(100, name)) : Array<U32> & String}:
  +L = Pk.lenn(pre)
  +hln = T1.name.len(name, hs)
  +Y = T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)
  +cokF = Equal.trans(Bool, T2.cok(Ustar.field(100, name)), T2.cok(String.append(name, Ustar.sfill(T1.fsn(name), 0, SNil{}))), True{}, Equal.cong(String, Bool, s => T2.cok(s), Ustar.field(100, name), String.append(name, Ustar.sfill(T1.fsn(name), 0, SNil{})), T1.FLD(name, hln)), T2.cok.F(name, hs))
  +e1 = T4.HSL(d, hd, h2, Lk.rev_onto(xs, []), hl, 100n, L, SNil{}, off, hoff, hb)
  +e2 = Equal.trans(String, T3.RSp(Lk.rev_onto(xs, []), 100n, L, SNil{}), T3.RSp(Lk.rev_onto(T.app(pre, T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))), []), 100n, L, SNil{}), Ustar.srev(Ustar.field(100, name), SNil{}),
    Equal.cong(List<&2, U32>, String, l => T3.RSp(Lk.rev_onto(l, []), 100n, L, SNil{}), xs, T.app(pre, T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))), hx),
    Equal.trans(String, T3.RSp(Lk.rev_onto(T.app(pre, T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))), []), 100n, L, SNil{}), T3.RSp(Lk.rev_onto(T.app(pre, T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))), []), 100n, Nat.add(L, 0n), SNil{}), Ustar.srev(Ustar.field(100, name), SNil{}),
      Equal.cong(Nat, String, P => T3.RSp(Lk.rev_onto(T.app(pre, T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))), []), 100n, P, SNil{}), L, Nat.add(L, 0n), Equal.sym(Nat, Nat.add(L, 0n), L, Arr.C4.Nat.add_zero(L))),
      Equal.trans(String, T3.RSp(Lk.rev_onto(T.app(pre, T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))), []), 100n, Nat.add(L, 0n), SNil{}), T3.RSi(T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), 100n, 0n, SNil{}), Ustar.srev(Ustar.field(100, name), SNil{}), T3.RSE(pre, T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), 100n, 0n, SNil{}),
        Equal.trans(String, T3.RSi(T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), 100n, 0n, SNil{}), T3.RSi(T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), String.length(Ustar.field(100, name)), 0n, SNil{}), Ustar.srev(Ustar.field(100, name), SNil{}),
          Equal.cong(Nat, String, k => T3.RSi(T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), k, 0n, SNil{}), 100n, String.length(Ustar.field(100, name)), Equal.sym(Nat, String.length(Ustar.field(100, name)), 100n, T1.F.len(name, hln))),
          T3.RSs(Ustar.field(100, name), Y, SNil{}, cokF)))))
  Equal.trans(Array<U32> & String, Ustar.hs_of(Ustar.hs_loop(100n, Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}}, off)), Ustar.hs_of(Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Ustar.srev(Ustar.field(100, name), SNil{})}), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Ustar.field(100, name)),
    Equal.cong(Ustar.Hs2, Array<U32> & String, h => Ustar.hs_of(h), Ustar.hs_loop(100n, Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}}, off), Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Ustar.srev(Ustar.field(100, name), SNil{})},
      Equal.trans(Ustar.Hs2, Ustar.hs_loop(100n, Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}}, off), Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), T3.RSp(Lk.rev_onto(xs, []), 100n, L, SNil{})}, Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Ustar.srev(Ustar.field(100, name), SNil{})}, e1,
        Equal.cong(String, Ustar.Hs2, s => Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), s}, T3.RSp(Lk.rev_onto(xs, []), 100n, L, SNil{}), Ustar.srev(Ustar.field(100, name), SNil{}), e2))),
    Equal.cong(String, Array<U32> & String, s => (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), s), Ustar.srev(Ustar.srev(Ustar.field(100, name), SNil{}), SNil{}), Ustar.field(100, name), T3.srev2(Ustar.field(100, name))))

# the size field, 24 bytes into the tail
def RSHT.t(+c: U32, +F: String, +sz: U32, +W: List<&2, U32>) -> {T3.RSi(T.app(T.str_bytes(T1.HTt(c, F, sz)), W), 12n, 24n, SNil{}) == Ustar.srev(Ustar.octal(11n, sz, "\0"), SNil{}) : String}:
  +O = Ustar.octal(11n, sz, "\0")
  +M2 = String.append(Ustar.stake(12n, T1.C2t(c)), String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c))))
  +R1 = String.append(O, M2)
  +Z1 = T.app(T.str_bytes(T1.C1()), T.app(T.str_bytes(R1), W))
  +Z2 = T.app(T.str_bytes(O), T.app(T.str_bytes(M2), W))
  Equal.trans(String, T3.RSi(T.app(T.str_bytes(T1.HTt(c, F, sz)), W), 12n, 24n, SNil{}), T3.RSi(Z1, 12n, 24n, SNil{}), Ustar.srev(O, SNil{}),
    Equal.cong(List<&2, U32>, String, l => T3.RSi(l, 12n, 24n, SNil{}), T.app(T.str_bytes(String.append(T1.C1(), R1)), W), Z1, app.sb(T1.C1(), R1, W)),
    Equal.trans(String, T3.RSi(Z1, 12n, 24n, SNil{}), T3.RSi(Z1, 12n, Nat.add(Pk.lenn(T.str_bytes(T1.C1())), 0n), SNil{}), Ustar.srev(O, SNil{}),
      Equal.cong(Nat, String, i => T3.RSi(Z1, 12n, i, SNil{}), 24n, Nat.add(Pk.lenn(T.str_bytes(T1.C1())), 0n), {==}),
      Equal.trans(String, T3.RSi(Z1, 12n, Nat.add(Pk.lenn(T.str_bytes(T1.C1())), 0n), SNil{}), T3.RSi(T.app(T.str_bytes(R1), W), 12n, 0n, SNil{}), Ustar.srev(O, SNil{}),
        T3.RSi.app(T.str_bytes(T1.C1()), T.app(T.str_bytes(R1), W), 12n, 0n, SNil{}),
        Equal.trans(String, T3.RSi(T.app(T.str_bytes(R1), W), 12n, 0n, SNil{}), T3.RSi(Z2, 12n, 0n, SNil{}), Ustar.srev(O, SNil{}),
          Equal.cong(List<&2, U32>, String, l => T3.RSi(l, 12n, 0n, SNil{}), T.app(T.str_bytes(R1), W), Z2, app.sb(O, M2, W)),
          Equal.trans(String, T3.RSi(Z2, 12n, 0n, SNil{}), T3.RSi(Z2, String.length(O), 0n, SNil{}), Ustar.srev(O, SNil{}),
            Equal.cong(Nat, String, k => T3.RSi(Z2, k, 0n, SNil{}), 12n, String.length(O), {==}),
            T3.RSs(O, T.app(T.str_bytes(M2), W), SNil{}, T2.cok.oct(11n, sz, "\0", {==})))))))

def E.size.t(+c: U32, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +name: String, +sz: U32, +W: List<&2, U32>, +hx: {xs == T.app(pre, T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +hs: {T.str_ok(name, 0) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(Nat.add(Pk.lenn(pre), 124n), 12n), Lk.Bd(d)) == True{} : Bool}, +hb2: {Nat.is_lt(Nat.add(Pk.lenn(pre), 124n), Lk.Bd(d)) == True{} : Bool}) -> {Ustar.bytes_str(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), (off + 124 : U32), 12) == (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Ustar.octal(11n, sz, "\0")) : Array<U32> & String}:
  +L = Pk.lenn(pre)
  +hln = T1.name.len(name, hs)
  +O = Ustar.octal(11n, sz, "\0")
  +Y = T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)
  +P = Nat.add(L, 124n)
  +hj = uadd(d, h2, off, 124, L, 124n, hoff, {==}, hb2)
  +e1 = T4.HSL(d, hd, h2, Lk.rev_onto(xs, []), hl, 12n, P, SNil{}, (off + 124 : U32), hj, hb)
  +e2 = Equal.trans(String, T3.RSp(Lk.rev_onto(xs, []), 12n, P, SNil{}), T3.RSp(Lk.rev_onto(T.app(pre, T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))), []), 12n, P, SNil{}), Ustar.srev(O, SNil{}),
    Equal.cong(List<&2, U32>, String, l => T3.RSp(Lk.rev_onto(l, []), 12n, P, SNil{}), xs, T.app(pre, T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))), hx),
    Equal.trans(String, T3.RSp(Lk.rev_onto(T.app(pre, T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))), []), 12n, P, SNil{}), T3.RSi(T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), 12n, 124n, SNil{}), Ustar.srev(O, SNil{}), T3.RSE(pre, T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), 12n, 124n, SNil{}),
      Equal.trans(String, T3.RSi(T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), 12n, 124n, SNil{}), T3.RSi(T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), 12n, Nat.add(Pk.lenn(T.str_bytes(Ustar.field(100, name))), 24n), SNil{}), Ustar.srev(O, SNil{}),
        Equal.cong(Nat, String, i => T3.RSi(T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), 12n, i, SNil{}), 124n, Nat.add(Pk.lenn(T.str_bytes(Ustar.field(100, name))), 24n), Equal.sym(Nat, Nat.add(Pk.lenn(T.str_bytes(Ustar.field(100, name))), 24n), 124n, Equal.cong(Nat, Nat, z => Nat.add(z, 24n), Pk.lenn(T.str_bytes(Ustar.field(100, name))), 100n, lsbF(name, hln)))),
        Equal.trans(String, T3.RSi(T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), 12n, Nat.add(Pk.lenn(T.str_bytes(Ustar.field(100, name))), 24n), SNil{}), T3.RSi(Y, 12n, 24n, SNil{}), Ustar.srev(O, SNil{}), T3.RSi.app(T.str_bytes(Ustar.field(100, name)), Y, 12n, 24n, SNil{}),
          RSHT.t(c, Ustar.field(100, name), sz, W)))))
  Equal.trans(Array<U32> & String, Ustar.hs_of(Ustar.hs_loop(12n, Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}}, (off + 124 : U32))), Ustar.hs_of(Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Ustar.srev(O, SNil{})}), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), O),
    Equal.cong(Ustar.Hs2, Array<U32> & String, h => Ustar.hs_of(h), Ustar.hs_loop(12n, Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}}, (off + 124 : U32)), Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Ustar.srev(O, SNil{})},
      Equal.trans(Ustar.Hs2, Ustar.hs_loop(12n, Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}}, (off + 124 : U32)), Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), T3.RSp(Lk.rev_onto(xs, []), 12n, P, SNil{})}, Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Ustar.srev(O, SNil{})}, e1,
        Equal.cong(String, Ustar.Hs2, s => Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), s}, T3.RSp(Lk.rev_onto(xs, []), 12n, P, SNil{}), Ustar.srev(O, SNil{}), e2))),
    Equal.cong(String, Array<U32> & String, s => (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), s), Ustar.srev(Ustar.srev(O, SNil{}), SNil{}), O, T3.srev2(O)))

def E.kind.t(+c: U32, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +name: String, +sz: U32, +W: List<&2, U32>, +hx: {xs == T.app(pre, T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +hs: {T.str_ok(name, 0) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(Pk.lenn(pre), 156n), Lk.Bd(d)) == True{} : Bool}) -> {UW.byte_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), (off + 156 : U32)) == (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), U32.and(c, 255)) : Array<U32> & U32}:
  +L = Pk.lenn(pre)
  +hln = T1.name.len(name, hs)
  +Y = T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)
  +hj = uadd(d, h2, off, 156, L, 156n, hoff, {==}, hb)
  +e = Equal.trans(U32, Pk.Sp(Lk.rev_onto(xs, []), Nat.add(L, 156n)), T3.at(T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), 156n), U32.and(c, 255), SPXh(xs, pre, T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), hx, 156n),
    Equal.trans(U32, T3.at(T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), 156n), T3.at(T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), Nat.add(Pk.lenn(T.str_bytes(Ustar.field(100, name))), 56n)), U32.and(c, 255),
      Equal.cong(Nat, U32, i => T3.at(T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), i), 156n, Nat.add(Pk.lenn(T.str_bytes(Ustar.field(100, name))), 56n), Equal.sym(Nat, Nat.add(Pk.lenn(T.str_bytes(Ustar.field(100, name))), 56n), 156n, Equal.cong(Nat, Nat, z => Nat.add(z, 56n), Pk.lenn(T.str_bytes(Ustar.field(100, name))), 100n, lsbF(name, hln)))),
      Equal.trans(U32, T3.at(T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), Nat.add(Pk.lenn(T.str_bytes(Ustar.field(100, name))), 56n)), T3.at(Y, 56n), U32.and(c, 255), T3.at.app(T.str_bytes(Ustar.field(100, name)), Y, 56n), T3.K56t(c, Ustar.field(100, name), sz, W))))
  Equal.trans(Array<U32> & U32, UW.byte_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), (off + 156 : U32)), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Pk.Sp(Lk.rev_onto(xs, []), Nat.add(L, 156n))), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), U32.and(c, 255)), T4.RDU(d, hd, Lk.rev_onto(xs, []), hl, (off + 156 : U32), Nat.add(L, 156n), hj, hb),
    Equal.cong(U32, Array<U32> & U32, z => (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), z), Pk.Sp(Lk.rev_onto(xs, []), Nat.add(L, 156n)), U32.and(c, 255), e))

# the word holding byte 100 (the mode's first digit) is not zero
def HW.t(+c: U32, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +name: String, +sz: U32, +W: List<&2, U32>, +hx: {xs == T.app(pre, T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))) : List<&2, U32>}, +hs: {T.str_ok(name, 0) == True{} : Bool}, +Q: Nat, +hQ: {Nat.double(Nat.double(Q)) == Pk.lenn(pre) : Nat}, +hb: {Nat.is_lt(Nat.add(Pk.lenn(pre), 100n), Lk.Bd(d)) == True{} : Bool}) -> {U32.is_eq(Arr.AR.A.at(d, Pk.packr(d, Lk.rev_onto(xs, [])), Nat.add(Q, 25n)), 0) == False{} : Bool}:
  +L = Pk.lenn(pre)
  +hln = T1.name.len(name, hs)
  +Y = T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)
  +X = Nat.add(Q, 25n)
  +V = Arr.AR.A.at(d, Pk.packr(d, Lk.rev_onto(xs, [])), X)
  +pos = Equal.trans(Nat, Nat.double(Nat.double(X)), Nat.add(Nat.double(Nat.double(Q)), 100n), Nat.add(L, 100n), T2.DDA(Q, 25n), Equal.cong(Nat, Nat, z => Nat.add(z, 100n), Nat.double(Nat.double(Q)), L, hQ))
  +h48 = Equal.trans(U32, U32.and(U32.shrn(V, 0n), 255), Pk.M.byte(d, Pk.packr(d, Lk.rev_onto(xs, [])), Nat.double(Nat.double(X))), 48, Equal.sym(U32, Pk.M.byte(d, Pk.packr(d, Lk.rev_onto(xs, [])), Nat.double(Nat.double(X))), U32.and(U32.shrn(V, U32.to_nat(U32.shln(Pk.c4(0n), 3n))), 255), T4.mb.eq(d, Pk.packr(d, Lk.rev_onto(xs, [])), Nat.double(Nat.double(X)), X, 0n, Pk.q4.c0(X), Pk.r4.c0(X))),
    Equal.trans(U32, Pk.M.byte(d, Pk.packr(d, Lk.rev_onto(xs, [])), Nat.double(Nat.double(X))), Pk.M.byte(d, Pk.packr(d, Lk.rev_onto(xs, [])), Nat.add(L, 100n)), 48, Equal.cong(Nat, U32, k => Pk.M.byte(d, Pk.packr(d, Lk.rev_onto(xs, [])), k), Nat.double(Nat.double(X)), Nat.add(L, 100n), pos),
      Equal.trans(U32, Pk.M.byte(d, Pk.packr(d, Lk.rev_onto(xs, [])), Nat.add(L, 100n)), T3.at(T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), 100n), 48, BYT(d, hd, h2, xs, hl, pre, T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), hx, 100n, Pk.q4.lt(Nat.add(L, 100n), Arr.AR.P2(d), hb)),
        Equal.trans(U32, T3.at(T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), 100n), T3.at(T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), Nat.add(Pk.lenn(T.str_bytes(Ustar.field(100, name))), 0n)), 48,
          Equal.cong(Nat, U32, i => T3.at(T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), i), 100n, Nat.add(Pk.lenn(T.str_bytes(Ustar.field(100, name))), 0n), Equal.sym(Nat, Nat.add(Pk.lenn(T.str_bytes(Ustar.field(100, name))), 0n), 100n, Equal.cong(Nat, Nat, z => Nat.add(z, 0n), Pk.lenn(T.str_bytes(Ustar.field(100, name))), 100n, lsbF(name, hln)))),
          Equal.trans(U32, T3.at(T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), Nat.add(Pk.lenn(T.str_bytes(Ustar.field(100, name))), 0n)), T3.at(Y, 0n), 48, T3.at.app(T.str_bytes(Ustar.field(100, name)), Y, 0n), T3.B100t(c, Ustar.field(100, name), sz, W))))))
  T4.WNZ(V, h48)

def NAMEF(+name: String, +hs: {T.str_ok(name, 0) == True{} : Bool}) -> {Ustar.cstr(Ustar.field(100, name), SNil{}, Ustar.head_is(Ustar.field(100, name), 0)) == name : String}:
  +G = String.append(name, Ustar.sfill(T1.fsn(name), 0, SNil{}))
  Equal.trans(String, Ustar.cstr(Ustar.field(100, name), SNil{}, Ustar.head_is(Ustar.field(100, name), 0)), Ustar.cstr(G, SNil{}, Ustar.head_is(G, 0)), name,
    Equal.cong(String, String, s => Ustar.cstr(s, SNil{}, Ustar.head_is(s, 0)), Ustar.field(100, name), G, T1.FLD(name, T1.name.len(name, hs))),
    T3.NAME(name, hs))

# The checksum
# ------------
# hdr_live sums the header's bytes but the checksum field's (hk_loop over
# 0..147 and 156..511, eight spaces for the field): on the packed archive
# that is sumP over the list (HKL), sumI over the member's bytes (SPE,
# SIA), and ssum over the header's strings (SUMc), which is the sum
# header_t writes in the field (ck.SUM). The field reads back as that
# octal (E.ck.t), so sum_ok holds.

def sumP(k: Nat, +rs: List<&2, U32>, +P: Nat, +s: U32) -> U32:
  match k:
    case 0n:
      s
    case 1n+p:
      sumP(p, rs, 1n+P, (s + Pk.Sp(rs, P) : U32))

def HKL(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, k: Nat, +P: Nat, +s: U32, +j: U32, +hj: {U32.to_nat(j) == P : Nat}, +hb: {Nat.is_lt(Nat.add(P, k), Lk.Bd(d)) == True{} : Bool}) -> {Ustar.hk_loop(k, Ustar.Hk{Arr.AR.toArr(Pk.packr(d, rs)), s}, j) == Ustar.Hk{Arr.AR.toArr(Pk.packr(d, rs)), sumP(k, rs, P, s)} : Ustar.Hk}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +B = Lk.Bd(d)
      +v = Pk.Sp(rs, P)
      Equal.trans(Ustar.Hk, Ustar.hk_loop(p, Ustar.hk_add(UW.byte_at(Arr.AR.toArr(Pk.packr(d, rs)), j), s), (j + 1 : U32)), Ustar.hk_loop(p, Ustar.hk_add((Arr.AR.toArr(Pk.packr(d, rs)), v), s), (j + 1 : U32)), Ustar.Hk{Arr.AR.toArr(Pk.packr(d, rs)), sumP(p, rs, 1n+P, (s + v : U32))},
        Equal.cong(Array<U32> & U32, Ustar.Hk, r => Ustar.hk_loop(p, Ustar.hk_add(r, s), (j + 1 : U32)), UW.byte_at(Arr.AR.toArr(Pk.packr(d, rs)), j), (Arr.AR.toArr(Pk.packr(d, rs)), v), T4.RDU(d, hd, rs, hl, j, P, hj, T4.ab.p(P, p, B, hb))),
        HKL(d, hd, h2, rs, hl, p, 1n+P, (s + v : U32), (j + 1 : U32), Lk.succ.ok(d, h2, j, P, hj, T4.ab.s(P, p, B, hb)), T4.ab.lt(P, p, B, hb)))

def sumI(k: Nat, +zs: List<&2, U32>, +i: Nat, +s: U32) -> U32:
  match k:
    case 0n:
      s
    case 1n+p:
      sumI(p, zs, 1n+i, (s + T3.at(zs, i) : U32))

def SPE(k: Nat, +pre: List<&2, U32>, +zs: List<&2, U32>, +i: Nat, +s: U32) -> {sumP(k, Lk.rev_onto(T.app(pre, zs), []), Nat.add(Pk.lenn(pre), i), s) == sumI(k, zs, i, s) : U32}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +RS = Lk.rev_onto(T.app(pre, zs), [])
      +X = Nat.add(Pk.lenn(pre), i)
      +v = T3.at(zs, i)
      Equal.trans(U32, sumP(p, RS, 1n+X, (s + Pk.Sp(RS, X) : U32)), sumP(p, RS, 1n+X, (s + v : U32)), sumI(p, zs, 1n+i, (s + v : U32)),
        Equal.cong(U32, U32, z => sumP(p, RS, 1n+X, (s + z : U32)), Pk.Sp(RS, X), v, T3.SPX(pre, zs, i)),
        Equal.trans(U32, sumP(p, RS, 1n+X, (s + v : U32)), sumP(p, RS, Nat.add(Pk.lenn(pre), 1n+i), (s + v : U32)), sumI(p, zs, 1n+i, (s + v : U32)),
          Equal.cong(Nat, U32, z => sumP(p, RS, z, (s + v : U32)), 1n+X, Nat.add(Pk.lenn(pre), 1n+i), Equal.sym(Nat, Nat.add(Pk.lenn(pre), 1n+i), 1n+X, Arr.C4.Nat.add_succ(Pk.lenn(pre), i))),
          SPE(p, pre, zs, 1n+i, (s + v : U32))))

def SIA(k: Nat, +X: List<&2, U32>, +Y: List<&2, U32>, +i: Nat, +s: U32) -> {sumI(k, T.app(X, Y), Nat.add(Pk.lenn(X), i), s) == sumI(k, Y, i, s) : U32}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +Z = T.app(X, Y)
      +X0 = Nat.add(Pk.lenn(X), i)
      +v = T3.at(Y, i)
      Equal.trans(U32, sumI(p, Z, 1n+X0, (s + T3.at(Z, X0) : U32)), sumI(p, Z, 1n+X0, (s + v : U32)), sumI(p, Y, 1n+i, (s + v : U32)),
        Equal.cong(U32, U32, z => sumI(p, Z, 1n+X0, (s + z : U32)), T3.at(Z, X0), v, T3.at.app(X, Y, i)),
        Equal.trans(U32, sumI(p, Z, 1n+X0, (s + v : U32)), sumI(p, Z, Nat.add(Pk.lenn(X), 1n+i), (s + v : U32)), sumI(p, Y, 1n+i, (s + v : U32)),
          Equal.cong(Nat, U32, z => sumI(p, Z, z, (s + v : U32)), 1n+X0, Nat.add(Pk.lenn(X), 1n+i), Equal.sym(Nat, Nat.add(Pk.lenn(X), 1n+i), 1n+X0, Arr.C4.Nat.add_succ(Pk.lenn(X), i))),
          SIA(p, X, Y, 1n+i, (s + v : U32))))

# a string's bytes summed (its characters below 256)
def SUMc(S: String, +post: List<&2, U32>, +k: Nat, +acc: U32, +h: {T2.cok(S) == True{} : Bool}) -> {sumI(Nat.add(String.length(S), k), T.app(T.str_bytes(S), post), 0n, acc) == sumI(k, post, 0n, Ustar.ssum(S, acc)) : U32}:
  match S:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      +Z = T.app(T.str_bytes(t), post)
      +n = Nat.add(String.length(t), k)
      +e0 = SIA(n, [c], Z, 0n, (acc + U32.and(c, 255) : U32))
      +e1 = Equal.cong(U32, U32, x => sumI(n, Z, 0n, (acc + x : U32)), U32.and(c, 255), c, T2.M255(c, Arr.BP.and.l(U32.is_lt(c, 256), T2.cok(t), h)))
      Equal.trans(U32, sumI(n, Con{c, Z}, 1n, (acc + U32.and(c, 255) : U32)), sumI(n, Z, 0n, (acc + U32.and(c, 255) : U32)), sumI(k, post, 0n, Ustar.ssum(t, (acc + c : U32))), e0,
        Equal.trans(U32, sumI(n, Z, 0n, (acc + U32.and(c, 255) : U32)), sumI(n, Z, 0n, (acc + c : U32)), sumI(k, post, 0n, Ustar.ssum(t, (acc + c : U32))), e1,
          SUMc(t, post, k, (acc + c : U32), Arr.BP.and.r(U32.is_lt(c, 256), T2.cok(t), h))))

def SSA(a: String, +b: String, +acc: U32) -> {Ustar.ssum(String.append(a, b), acc) == Ustar.ssum(b, Ustar.ssum(a, acc)) : U32}:
  match a:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      SSA(t, b, (acc + c : U32))

# the type flag's field: the mtime's 12 bytes, 8 spaces, the rest
def SC2(+c: U32, +x: U32) -> {Ustar.ssum(T1.C2t(c), x) == Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), x))) : U32}:
  {==}

def ncmp(n: Nat) -> {Nat.cmp(n, n) == EQ{} : Cmp}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      ncmp(p)

def ueqr(+x: U32) -> {U32.is_eq(x, x) == True{} : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), U32.cmp(x, x), EQ{}, Equal.trans(Cmp, U32.cmp(x, x), Nat.cmp(U32.to_nat(x), U32.to_nat(x)), EQ{}, Equal.sym(Cmp, Nat.cmp(U32.to_nat(x), U32.to_nat(x)), U32.cmp(x, x), Arr.BP.U.cmp(x, x)), ncmp(U32.to_nat(x))))

def seq(s: String) -> {String.eq(s, s) == True{} : Bool}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+x}, +t}:
      Equal.trans(Bool, String.eq.go(t, t, U32.is_eq(x, x)), String.eq.go(t, t, True{}), True{},
        Equal.cong(Bool, Bool, c => String.eq.go(t, t, c), U32.is_eq(x, x), True{}, ueqr(x)), seq(t))

def ck.ZS(+c: U32, +F: String, +sz: U32, +W: List<&2, U32>) -> {T.app(T.str_bytes(F), T.app(T.str_bytes(T1.HTt(c, F, sz)), W)) == T.app(T.str_bytes(F), T.app(T.str_bytes(T1.C1()), T.app(T.str_bytes(Ustar.octal(11n, sz, "\0")), T.app(T.str_bytes(Ustar.stake(12n, T1.C2t(c))), T.app(T.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), T.app(T.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)))))) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, T.app(T.str_bytes(F), T.app(T.str_bytes(T1.HTt(c, F, sz)), W)), T.app(T.str_bytes(F), T.app(T.str_bytes(T1.C1()), T.app(T.str_bytes(String.append(Ustar.octal(11n, sz, "\0"), String.append(Ustar.stake(12n, T1.C2t(c)), String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c)))))), W))), T.app(T.str_bytes(F), T.app(T.str_bytes(T1.C1()), T.app(T.str_bytes(Ustar.octal(11n, sz, "\0")), T.app(T.str_bytes(Ustar.stake(12n, T1.C2t(c))), T.app(T.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), T.app(T.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)))))),
  Equal.cong(List<&2, U32>, List<&2, U32>, l => T.app(T.str_bytes(F), l), T.app(T.str_bytes(T1.HTt(c, F, sz)), W), T.app(T.str_bytes(T1.C1()), T.app(T.str_bytes(String.append(Ustar.octal(11n, sz, "\0"), String.append(Ustar.stake(12n, T1.C2t(c)), String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c)))))), W)), app.sb(T1.C1(), String.append(Ustar.octal(11n, sz, "\0"), String.append(Ustar.stake(12n, T1.C2t(c)), String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c))))), W)),
  Equal.trans(List<&2, U32>, T.app(T.str_bytes(F), T.app(T.str_bytes(T1.C1()), T.app(T.str_bytes(String.append(Ustar.octal(11n, sz, "\0"), String.append(Ustar.stake(12n, T1.C2t(c)), String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c)))))), W))), T.app(T.str_bytes(F), T.app(T.str_bytes(T1.C1()), T.app(T.str_bytes(Ustar.octal(11n, sz, "\0")), T.app(T.str_bytes(String.append(Ustar.stake(12n, T1.C2t(c)), String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c))))), W)))), T.app(T.str_bytes(F), T.app(T.str_bytes(T1.C1()), T.app(T.str_bytes(Ustar.octal(11n, sz, "\0")), T.app(T.str_bytes(Ustar.stake(12n, T1.C2t(c))), T.app(T.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), T.app(T.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)))))),
    Equal.cong(List<&2, U32>, List<&2, U32>, l => T.app(T.str_bytes(F), T.app(T.str_bytes(T1.C1()), l)), T.app(T.str_bytes(String.append(Ustar.octal(11n, sz, "\0"), String.append(Ustar.stake(12n, T1.C2t(c)), String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c)))))), W), T.app(T.str_bytes(Ustar.octal(11n, sz, "\0")), T.app(T.str_bytes(String.append(Ustar.stake(12n, T1.C2t(c)), String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c))))), W)), app.sb(Ustar.octal(11n, sz, "\0"), String.append(Ustar.stake(12n, T1.C2t(c)), String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c)))), W)),
    Equal.trans(List<&2, U32>, T.app(T.str_bytes(F), T.app(T.str_bytes(T1.C1()), T.app(T.str_bytes(Ustar.octal(11n, sz, "\0")), T.app(T.str_bytes(String.append(Ustar.stake(12n, T1.C2t(c)), String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c))))), W)))), T.app(T.str_bytes(F), T.app(T.str_bytes(T1.C1()), T.app(T.str_bytes(Ustar.octal(11n, sz, "\0")), T.app(T.str_bytes(Ustar.stake(12n, T1.C2t(c))), T.app(T.str_bytes(String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c)))), W))))), T.app(T.str_bytes(F), T.app(T.str_bytes(T1.C1()), T.app(T.str_bytes(Ustar.octal(11n, sz, "\0")), T.app(T.str_bytes(Ustar.stake(12n, T1.C2t(c))), T.app(T.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), T.app(T.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)))))),
      Equal.cong(List<&2, U32>, List<&2, U32>, l => T.app(T.str_bytes(F), T.app(T.str_bytes(T1.C1()), T.app(T.str_bytes(Ustar.octal(11n, sz, "\0")), l))), T.app(T.str_bytes(String.append(Ustar.stake(12n, T1.C2t(c)), String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c))))), W), T.app(T.str_bytes(Ustar.stake(12n, T1.C2t(c))), T.app(T.str_bytes(String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c)))), W)), app.sb(Ustar.stake(12n, T1.C2t(c)), String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c))), W)),
      Equal.cong(List<&2, U32>, List<&2, U32>, l => T.app(T.str_bytes(F), T.app(T.str_bytes(T1.C1()), T.app(T.str_bytes(Ustar.octal(11n, sz, "\0")), T.app(T.str_bytes(Ustar.stake(12n, T1.C2t(c))), l)))), T.app(T.str_bytes(String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c)))), W), T.app(T.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), T.app(T.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)), app.sb(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c)), W)))))

def ck.S148(+c: U32, +F: String, +sz: U32, +W: List<&2, U32>, +hF: {String.length(F) == 100n : Nat}, +cF: {T2.cok(F) == True{} : Bool}) -> {sumI(148n, T.app(T.str_bytes(F), T.app(T.str_bytes(T1.C1()), T.app(T.str_bytes(Ustar.octal(11n, sz, "\0")), T.app(T.str_bytes(Ustar.stake(12n, T1.C2t(c))), T.app(T.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), T.app(T.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)))))), 0n, 0) == Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(F, 0)))) : U32}:
  Equal.trans(U32, sumI(148n, T.app(T.str_bytes(F), T.app(T.str_bytes(T1.C1()), T.app(T.str_bytes(Ustar.octal(11n, sz, "\0")), T.app(T.str_bytes(Ustar.stake(12n, T1.C2t(c))), T.app(T.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), T.app(T.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)))))), 0n, 0), sumI(Nat.add(String.length(F), 48n), T.app(T.str_bytes(F), T.app(T.str_bytes(T1.C1()), T.app(T.str_bytes(Ustar.octal(11n, sz, "\0")), T.app(T.str_bytes(Ustar.stake(12n, T1.C2t(c))), T.app(T.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), T.app(T.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)))))), 0n, 0), Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(F, 0)))),
  Equal.cong(Nat, U32, k => sumI(Nat.add(k, 48n), T.app(T.str_bytes(F), T.app(T.str_bytes(T1.C1()), T.app(T.str_bytes(Ustar.octal(11n, sz, "\0")), T.app(T.str_bytes(Ustar.stake(12n, T1.C2t(c))), T.app(T.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), T.app(T.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)))))), 0n, 0), 100n, String.length(F), Equal.sym(Nat, String.length(F), 100n, hF)),
  Equal.trans(U32, sumI(Nat.add(String.length(F), 48n), T.app(T.str_bytes(F), T.app(T.str_bytes(T1.C1()), T.app(T.str_bytes(Ustar.octal(11n, sz, "\0")), T.app(T.str_bytes(Ustar.stake(12n, T1.C2t(c))), T.app(T.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), T.app(T.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)))))), 0n, 0), sumI(48n, T.app(T.str_bytes(T1.C1()), T.app(T.str_bytes(Ustar.octal(11n, sz, "\0")), T.app(T.str_bytes(Ustar.stake(12n, T1.C2t(c))), T.app(T.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), T.app(T.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W))))), 0n, Ustar.ssum(F, 0)), Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(F, 0)))),
    SUMc(F, T.app(T.str_bytes(T1.C1()), T.app(T.str_bytes(Ustar.octal(11n, sz, "\0")), T.app(T.str_bytes(Ustar.stake(12n, T1.C2t(c))), T.app(T.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), T.app(T.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W))))), 48n, 0, cF),
    Equal.trans(U32, sumI(48n, T.app(T.str_bytes(T1.C1()), T.app(T.str_bytes(Ustar.octal(11n, sz, "\0")), T.app(T.str_bytes(Ustar.stake(12n, T1.C2t(c))), T.app(T.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), T.app(T.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W))))), 0n, Ustar.ssum(F, 0)), sumI(24n, T.app(T.str_bytes(Ustar.octal(11n, sz, "\0")), T.app(T.str_bytes(Ustar.stake(12n, T1.C2t(c))), T.app(T.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), T.app(T.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)))), 0n, Ustar.ssum(T1.C1(), Ustar.ssum(F, 0))), Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(F, 0)))),
      SUMc(T1.C1(), T.app(T.str_bytes(Ustar.octal(11n, sz, "\0")), T.app(T.str_bytes(Ustar.stake(12n, T1.C2t(c))), T.app(T.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), T.app(T.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)))), 24n, Ustar.ssum(F, 0), {==}),
      Equal.trans(U32, sumI(24n, T.app(T.str_bytes(Ustar.octal(11n, sz, "\0")), T.app(T.str_bytes(Ustar.stake(12n, T1.C2t(c))), T.app(T.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), T.app(T.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)))), 0n, Ustar.ssum(T1.C1(), Ustar.ssum(F, 0))), sumI(12n, T.app(T.str_bytes(Ustar.stake(12n, T1.C2t(c))), T.app(T.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), T.app(T.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W))), 0n, Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(F, 0)))), Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(F, 0)))),
        SUMc(Ustar.octal(11n, sz, "\0"), T.app(T.str_bytes(Ustar.stake(12n, T1.C2t(c))), T.app(T.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), T.app(T.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W))), 12n, Ustar.ssum(T1.C1(), Ustar.ssum(F, 0)), T2.cok.oct(11n, sz, "\0", {==})),
        SUMc(Ustar.stake(12n, T1.C2t(c)), T.app(T.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), T.app(T.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)), 0n, Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(F, 0))), {==})))))

def ck.S356(+c: U32, +F: String, +sz: U32, +W: List<&2, U32>, +hF: {Pk.lenn(T.str_bytes(F)) == 100n : Nat}, +hc: {U32.is_lt(c, 256) == True{} : Bool}, +s2: U32) -> {sumI(356n, T.app(T.str_bytes(F), T.app(T.str_bytes(T1.C1()), T.app(T.str_bytes(Ustar.octal(11n, sz, "\0")), T.app(T.str_bytes(Ustar.stake(12n, T1.C2t(c))), T.app(T.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), T.app(T.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)))))), 156n, s2) == Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), s2) : U32}:
  +cP = Equal.cong(Bool, Bool, z => Bool.and(z, True{}), U32.is_lt(c, 256), True{}, hc)
  Equal.trans(U32, sumI(356n, T.app(T.str_bytes(F), T.app(T.str_bytes(T1.C1()), T.app(T.str_bytes(Ustar.octal(11n, sz, "\0")), T.app(T.str_bytes(Ustar.stake(12n, T1.C2t(c))), T.app(T.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), T.app(T.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)))))), 156n, s2), sumI(356n, T.app(T.str_bytes(F), T.app(T.str_bytes(T1.C1()), T.app(T.str_bytes(Ustar.octal(11n, sz, "\0")), T.app(T.str_bytes(Ustar.stake(12n, T1.C2t(c))), T.app(T.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), T.app(T.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)))))), Nat.add(Pk.lenn(T.str_bytes(F)), 56n), s2), Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), s2),
  Equal.cong(Nat, U32, k => sumI(356n, T.app(T.str_bytes(F), T.app(T.str_bytes(T1.C1()), T.app(T.str_bytes(Ustar.octal(11n, sz, "\0")), T.app(T.str_bytes(Ustar.stake(12n, T1.C2t(c))), T.app(T.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), T.app(T.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)))))), Nat.add(k, 56n), s2), 100n, Pk.lenn(T.str_bytes(F)), Equal.sym(Nat, Pk.lenn(T.str_bytes(F)), 100n, hF)),
  Equal.trans(U32, sumI(356n, T.app(T.str_bytes(F), T.app(T.str_bytes(T1.C1()), T.app(T.str_bytes(Ustar.octal(11n, sz, "\0")), T.app(T.str_bytes(Ustar.stake(12n, T1.C2t(c))), T.app(T.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), T.app(T.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)))))), Nat.add(Pk.lenn(T.str_bytes(F)), 56n), s2), sumI(356n, T.app(T.str_bytes(T1.C1()), T.app(T.str_bytes(Ustar.octal(11n, sz, "\0")), T.app(T.str_bytes(Ustar.stake(12n, T1.C2t(c))), T.app(T.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), T.app(T.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W))))), 56n, s2), Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), s2),
    SIA(356n, T.str_bytes(F), T.app(T.str_bytes(T1.C1()), T.app(T.str_bytes(Ustar.octal(11n, sz, "\0")), T.app(T.str_bytes(Ustar.stake(12n, T1.C2t(c))), T.app(T.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), T.app(T.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W))))), 56n, s2),
    Equal.trans(U32, sumI(356n, T.app(T.str_bytes(T1.C1()), T.app(T.str_bytes(Ustar.octal(11n, sz, "\0")), T.app(T.str_bytes(Ustar.stake(12n, T1.C2t(c))), T.app(T.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), T.app(T.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W))))), 56n, s2), sumI(356n, T.app(T.str_bytes(Ustar.octal(11n, sz, "\0")), T.app(T.str_bytes(Ustar.stake(12n, T1.C2t(c))), T.app(T.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), T.app(T.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)))), 32n, s2), Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), s2),
      SIA(356n, T.str_bytes(T1.C1()), T.app(T.str_bytes(Ustar.octal(11n, sz, "\0")), T.app(T.str_bytes(Ustar.stake(12n, T1.C2t(c))), T.app(T.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), T.app(T.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)))), 32n, s2),
      Equal.trans(U32, sumI(356n, T.app(T.str_bytes(Ustar.octal(11n, sz, "\0")), T.app(T.str_bytes(Ustar.stake(12n, T1.C2t(c))), T.app(T.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), T.app(T.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)))), 32n, s2), sumI(356n, T.app(T.str_bytes(Ustar.stake(12n, T1.C2t(c))), T.app(T.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), T.app(T.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W))), 20n, s2), Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), s2),
        SIA(356n, T.str_bytes(Ustar.octal(11n, sz, "\0")), T.app(T.str_bytes(Ustar.stake(12n, T1.C2t(c))), T.app(T.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), T.app(T.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W))), 20n, s2),
        Equal.trans(U32, sumI(356n, T.app(T.str_bytes(Ustar.stake(12n, T1.C2t(c))), T.app(T.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), T.app(T.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W))), 20n, s2), sumI(356n, T.app(T.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), T.app(T.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)), 8n, s2), Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), s2),
          SIA(356n, T.str_bytes(Ustar.stake(12n, T1.C2t(c))), T.app(T.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), T.app(T.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)), 8n, s2),
          Equal.trans(U32, sumI(356n, T.app(T.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), T.app(T.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)), 8n, s2), sumI(356n, T.app(T.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W), 0n, s2), Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), s2),
            SIA(356n, T.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), T.app(T.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W), 0n, s2),
            SUMc(Ustar.sdrop(20n, T1.C2t(c)), W, 0n, s2, cP)))))))

def ck.SUM(+c: U32, +F: String, +sz: U32) -> {Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(F, 0)))))) == Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0) : U32}:
  Equal.sym(U32, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(F, 0)))))), Equal.trans(U32, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), Ustar.ssum(T1.Ktt(c, sz), Ustar.ssum(F, 0)), Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(F, 0)))))),
    SSA(F, T1.Ktt(c, sz), 0),
    Equal.trans(U32, Ustar.ssum(T1.Ktt(c, sz), Ustar.ssum(F, 0)), Ustar.ssum(String.append(Ustar.octal(11n, sz, "\0"), T1.C2t(c)), Ustar.ssum(T1.C1(), Ustar.ssum(F, 0))), Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(F, 0)))))),
      SSA(T1.C1(), String.append(Ustar.octal(11n, sz, "\0"), T1.C2t(c)), Ustar.ssum(F, 0)),
      Equal.trans(U32, Ustar.ssum(String.append(Ustar.octal(11n, sz, "\0"), T1.C2t(c)), Ustar.ssum(T1.C1(), Ustar.ssum(F, 0))), Ustar.ssum(T1.C2t(c), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(F, 0)))), Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(F, 0)))))),
        SSA(Ustar.octal(11n, sz, "\0"), T1.C2t(c), Ustar.ssum(T1.C1(), Ustar.ssum(F, 0))),
        SC2(c, Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(F, 0))))))))

def ck.RS(+c: U32, +F: String, +sz: U32, +W: List<&2, U32>) -> {T3.RSi(T.app(T.str_bytes(T1.HTt(c, F, sz)), W), 8n, 48n, SNil{}) == Ustar.srev(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), SNil{}) : String}:
  Equal.trans(String, T3.RSi(T.app(T.str_bytes(T1.HTt(c, F, sz)), W), 8n, 48n, SNil{}), T3.RSi(T.app(T.str_bytes(T1.C1()), T.app(T.str_bytes(String.append(Ustar.octal(11n, sz, "\0"), String.append(Ustar.stake(12n, T1.C2t(c)), String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c)))))), W)), 8n, 48n, SNil{}), Ustar.srev(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), SNil{}),
  Equal.cong(List<&2, U32>, String, l => T3.RSi(l, 8n, 48n, SNil{}), T.app(T.str_bytes(T1.HTt(c, F, sz)), W), T.app(T.str_bytes(T1.C1()), T.app(T.str_bytes(String.append(Ustar.octal(11n, sz, "\0"), String.append(Ustar.stake(12n, T1.C2t(c)), String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c)))))), W)), app.sb(T1.C1(), String.append(Ustar.octal(11n, sz, "\0"), String.append(Ustar.stake(12n, T1.C2t(c)), String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c))))), W)),
  Equal.trans(String, T3.RSi(T.app(T.str_bytes(T1.C1()), T.app(T.str_bytes(String.append(Ustar.octal(11n, sz, "\0"), String.append(Ustar.stake(12n, T1.C2t(c)), String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c)))))), W)), 8n, 48n, SNil{}), T3.RSi(T.app(T.str_bytes(String.append(Ustar.octal(11n, sz, "\0"), String.append(Ustar.stake(12n, T1.C2t(c)), String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c)))))), W), 8n, 24n, SNil{}), Ustar.srev(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), SNil{}),
    T3.RSi.app(T.str_bytes(T1.C1()), T.app(T.str_bytes(String.append(Ustar.octal(11n, sz, "\0"), String.append(Ustar.stake(12n, T1.C2t(c)), String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c)))))), W), 8n, 24n, SNil{}),
    Equal.trans(String, T3.RSi(T.app(T.str_bytes(String.append(Ustar.octal(11n, sz, "\0"), String.append(Ustar.stake(12n, T1.C2t(c)), String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c)))))), W), 8n, 24n, SNil{}), T3.RSi(T.app(T.str_bytes(Ustar.octal(11n, sz, "\0")), T.app(T.str_bytes(String.append(Ustar.stake(12n, T1.C2t(c)), String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c))))), W)), 8n, 24n, SNil{}), Ustar.srev(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), SNil{}),
      Equal.cong(List<&2, U32>, String, l => T3.RSi(l, 8n, 24n, SNil{}), T.app(T.str_bytes(String.append(Ustar.octal(11n, sz, "\0"), String.append(Ustar.stake(12n, T1.C2t(c)), String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c)))))), W), T.app(T.str_bytes(Ustar.octal(11n, sz, "\0")), T.app(T.str_bytes(String.append(Ustar.stake(12n, T1.C2t(c)), String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c))))), W)), app.sb(Ustar.octal(11n, sz, "\0"), String.append(Ustar.stake(12n, T1.C2t(c)), String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c)))), W)),
      Equal.trans(String, T3.RSi(T.app(T.str_bytes(Ustar.octal(11n, sz, "\0")), T.app(T.str_bytes(String.append(Ustar.stake(12n, T1.C2t(c)), String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c))))), W)), 8n, 24n, SNil{}), T3.RSi(T.app(T.str_bytes(String.append(Ustar.stake(12n, T1.C2t(c)), String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c))))), W), 8n, 12n, SNil{}), Ustar.srev(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), SNil{}),
        T3.RSi.app(T.str_bytes(Ustar.octal(11n, sz, "\0")), T.app(T.str_bytes(String.append(Ustar.stake(12n, T1.C2t(c)), String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c))))), W), 8n, 12n, SNil{}),
        Equal.trans(String, T3.RSi(T.app(T.str_bytes(String.append(Ustar.stake(12n, T1.C2t(c)), String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c))))), W), 8n, 12n, SNil{}), T3.RSi(T.app(T.str_bytes(Ustar.stake(12n, T1.C2t(c))), T.app(T.str_bytes(String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c)))), W)), 8n, 12n, SNil{}), Ustar.srev(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), SNil{}),
          Equal.cong(List<&2, U32>, String, l => T3.RSi(l, 8n, 12n, SNil{}), T.app(T.str_bytes(String.append(Ustar.stake(12n, T1.C2t(c)), String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c))))), W), T.app(T.str_bytes(Ustar.stake(12n, T1.C2t(c))), T.app(T.str_bytes(String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c)))), W)), app.sb(Ustar.stake(12n, T1.C2t(c)), String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c))), W)),
          Equal.trans(String, T3.RSi(T.app(T.str_bytes(Ustar.stake(12n, T1.C2t(c))), T.app(T.str_bytes(String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c)))), W)), 8n, 12n, SNil{}), T3.RSi(T.app(T.str_bytes(String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c)))), W), 8n, 0n, SNil{}), Ustar.srev(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), SNil{}),
            T3.RSi.app(T.str_bytes(Ustar.stake(12n, T1.C2t(c))), T.app(T.str_bytes(String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c)))), W), 8n, 0n, SNil{}),
            Equal.trans(String, T3.RSi(T.app(T.str_bytes(String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c)))), W), 8n, 0n, SNil{}), T3.RSi(T.app(T.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), T.app(T.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)), 8n, 0n, SNil{}), Ustar.srev(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), SNil{}),
              Equal.cong(List<&2, U32>, String, l => T3.RSi(l, 8n, 0n, SNil{}), T.app(T.str_bytes(String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c)))), W), T.app(T.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), T.app(T.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)), app.sb(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c)), W)),
              T3.RSs(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), T.app(T.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W), SNil{}, T2.cok.oct(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ", {==})))))))))

# the checksum field, 148 bytes in
def E.ck.t(+c: U32, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +name: String, +sz: U32, +W: List<&2, U32>, +hx: {xs == T.app(pre, T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +hs: {T.str_ok(name, 0) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(Nat.add(Pk.lenn(pre), 148n), 8n), Lk.Bd(d)) == True{} : Bool}, +hb2: {Nat.is_lt(Nat.add(Pk.lenn(pre), 148n), Lk.Bd(d)) == True{} : Bool}) -> {Ustar.bytes_str(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), (off + 148 : U32), 8) == (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Ustar.octal(6n, Ustar.ssum(String.append(Ustar.field(100, name), T1.Ktt(c, sz)), 0), "\0 ")) : Array<U32> & String}:
  +L = Pk.lenn(pre)
  +hln = T1.name.len(name, hs)
  +O = Ustar.octal(6n, Ustar.ssum(String.append(Ustar.field(100, name), T1.Ktt(c, sz)), 0), "\0 ")
  +Y = T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)
  +P = Nat.add(L, 148n)
  +hj = uadd(d, h2, off, 148, L, 148n, hoff, {==}, hb2)
  +e1 = T4.HSL(d, hd, h2, Lk.rev_onto(xs, []), hl, 8n, P, SNil{}, (off + 148 : U32), hj, hb)
  +e2 = Equal.trans(String, T3.RSp(Lk.rev_onto(xs, []), 8n, P, SNil{}), T3.RSp(Lk.rev_onto(T.app(pre, T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))), []), 8n, P, SNil{}), Ustar.srev(O, SNil{}),
    Equal.cong(List<&2, U32>, String, l => T3.RSp(Lk.rev_onto(l, []), 8n, P, SNil{}), xs, T.app(pre, T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))), hx),
    Equal.trans(String, T3.RSp(Lk.rev_onto(T.app(pre, T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))), []), 8n, P, SNil{}), T3.RSi(T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), 8n, 148n, SNil{}), Ustar.srev(O, SNil{}), T3.RSE(pre, T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), 8n, 148n, SNil{}),
      Equal.trans(String, T3.RSi(T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), 8n, 148n, SNil{}), T3.RSi(T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), 8n, Nat.add(Pk.lenn(T.str_bytes(Ustar.field(100, name))), 48n), SNil{}), Ustar.srev(O, SNil{}),
        Equal.cong(Nat, String, i => T3.RSi(T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), 8n, i, SNil{}), 148n, Nat.add(Pk.lenn(T.str_bytes(Ustar.field(100, name))), 48n), Equal.sym(Nat, Nat.add(Pk.lenn(T.str_bytes(Ustar.field(100, name))), 48n), 148n, Equal.cong(Nat, Nat, z => Nat.add(z, 48n), Pk.lenn(T.str_bytes(Ustar.field(100, name))), 100n, lsbF(name, hln)))),
        Equal.trans(String, T3.RSi(T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), 8n, Nat.add(Pk.lenn(T.str_bytes(Ustar.field(100, name))), 48n), SNil{}), T3.RSi(Y, 8n, 48n, SNil{}), Ustar.srev(O, SNil{}), T3.RSi.app(T.str_bytes(Ustar.field(100, name)), Y, 8n, 48n, SNil{}),
          ck.RS(c, Ustar.field(100, name), sz, W)))))
  Equal.trans(Array<U32> & String, Ustar.hs_of(Ustar.hs_loop(8n, Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}}, (off + 148 : U32))), Ustar.hs_of(Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Ustar.srev(O, SNil{})}), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), O),
    Equal.cong(Ustar.Hs2, Array<U32> & String, h => Ustar.hs_of(h), Ustar.hs_loop(8n, Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}}, (off + 148 : U32)), Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Ustar.srev(O, SNil{})},
      Equal.trans(Ustar.Hs2, Ustar.hs_loop(8n, Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}}, (off + 148 : U32)), Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), T3.RSp(Lk.rev_onto(xs, []), 8n, P, SNil{})}, Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Ustar.srev(O, SNil{})}, e1,
        Equal.cong(String, Ustar.Hs2, s => Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), s}, T3.RSp(Lk.rev_onto(xs, []), 8n, P, SNil{}), Ustar.srev(O, SNil{}), e2))),
    Equal.cong(String, Array<U32> & String, s => (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), s), Ustar.srev(Ustar.srev(O, SNil{}), SNil{}), O, T3.srev2(O)))

# header_at on a member's header
def HDRM.t(+c: U32, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +name: String, +sz: U32, +W: List<&2, U32>, +hx: {xs == T.app(pre, T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +Q: Nat, +hQ: {Nat.double(Nat.double(Q)) == Pk.lenn(pre) : Nat}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +hs: {T.str_ok(name, 0) == True{} : Bool}, +hM: {Nat.is_lt(Nat.add(Pk.lenn(pre), 512n), 1n+Pk.lenn(xs)) == True{} : Bool}, +hc: {U32.is_lt(c, 256) == True{} : Bool}) -> {Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, sz, U32.and(c, 255), off, False{}} : Ustar.Hdr}:
  +L = Pk.lenn(pre)
  +B = Lk.Bd(d)
  +hB = ltB(Nat.add(L, 512n), Pk.lenn(xs), B, hM, Pk.lt.pred(Pk.lenn(xs), B, hN))
  +b100 = Arr.BP.lt.trans(Nat.add(L, 100n), Nat.add(L, 512n), B, lt.addl(L, 100n, 512n, {==}), hB)
  +b124 = Arr.BP.lt.trans(Nat.add(L, 124n), Nat.add(L, 512n), B, lt.addl(L, 124n, 512n, {==}), hB)
  +b136 = T2.lt.sub(Nat.add(Nat.add(L, 124n), 12n), Nat.add(L, 136n), B, Arr.C4.Nat.add_assoc(L, 124n, 12n), Arr.BP.lt.trans(Nat.add(L, 136n), Nat.add(L, 512n), B, lt.addl(L, 136n, 512n, {==}), hB))
  +b156 = Arr.BP.lt.trans(Nat.add(L, 156n), Nat.add(L, 512n), B, lt.addl(L, 156n, 512n, {==}), hB)
  +b148 = Arr.BP.lt.trans(Nat.add(L, 148n), Nat.add(L, 512n), B, lt.addl(L, 148n, 512n, {==}), hB)
  +b156s = T2.lt.sub(Nat.add(Nat.add(L, 156n), 356n), Nat.add(L, 512n), B, Arr.C4.Nat.add_assoc(L, 156n, 356n), hB)
  +b156c = T2.lt.sub(Nat.add(Nat.add(L, 148n), 8n), Nat.add(L, 156n), B, Arr.C4.Nat.add_assoc(L, 148n, 8n), b156)
  +hFl = T1.F.len(name, T1.name.len(name, hs))
  +cF = Equal.trans(Bool, T2.cok(Ustar.field(100, name)), T2.cok(String.append(name, Ustar.sfill(T1.fsn(name), 0, SNil{}))), True{}, Equal.cong(String, Bool, s => T2.cok(s), Ustar.field(100, name), String.append(name, Ustar.sfill(T1.fsn(name), 0, SNil{})), T1.FLD(name, T1.name.len(name, hs))), T2.cok.F(name, hs))
  +e148 = Equal.trans(Ustar.Hk, Ustar.hk_loop(148n, Ustar.Hk{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), 0}, off), Ustar.Hk{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), sumP(148n, Lk.rev_onto(xs, []), L, 0)}, Ustar.Hk{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0))))}, HKL(d, hd, h2, Lk.rev_onto(xs, []), hl, 148n, L, 0, off, hoff, b148), Equal.cong(U32, Ustar.Hk, v => Ustar.Hk{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), v}, sumP(148n, Lk.rev_onto(xs, []), L, 0), Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))), Equal.trans(U32, sumP(148n, Lk.rev_onto(xs, []), L, 0), sumP(148n, Lk.rev_onto(T.app(pre, T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))), []), L, 0), Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))),
      Equal.cong(List<&2, U32>, U32, l => sumP(148n, Lk.rev_onto(l, []), L, 0), xs, T.app(pre, T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))), hx),
      Equal.trans(U32, sumP(148n, Lk.rev_onto(T.app(pre, T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))), []), L, 0), sumP(148n, Lk.rev_onto(T.app(pre, T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))), []), Nat.add(L, 0n), 0), Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))),
        Equal.cong(Nat, U32, k => sumP(148n, Lk.rev_onto(T.app(pre, T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))), []), k, 0), L, Nat.add(L, 0n), Equal.sym(Nat, Nat.add(L, 0n), L, Arr.C4.Nat.add_zero(L))),
        Equal.trans(U32, sumP(148n, Lk.rev_onto(T.app(pre, T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))), []), Nat.add(L, 0n), 0), sumI(148n, T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), 0n, 0), Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))),
          SPE(148n, pre, T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), 0n, 0),
          Equal.trans(U32, sumI(148n, T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), 0n, 0), sumI(148n, T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.C1()), T.app(T.str_bytes(Ustar.octal(11n, sz, "\0")), T.app(T.str_bytes(Ustar.stake(12n, T1.C2t(c))), T.app(T.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(Ustar.field(100, name), T1.Ktt(c, sz)), 0), "\0 ")), T.app(T.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)))))), 0n, 0), Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))),
            Equal.cong(List<&2, U32>, U32, l => sumI(148n, l, 0n, 0), T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.C1()), T.app(T.str_bytes(Ustar.octal(11n, sz, "\0")), T.app(T.str_bytes(Ustar.stake(12n, T1.C2t(c))), T.app(T.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(Ustar.field(100, name), T1.Ktt(c, sz)), 0), "\0 ")), T.app(T.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)))))), ck.ZS(c, Ustar.field(100, name), sz, W)),
            ck.S148(c, Ustar.field(100, name), sz, W, hFl, cF)))))))
  +e356 = Equal.trans(Ustar.Hk, Ustar.hk_loop(356n, Ustar.Hk{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))}, (off + 156 : U32)), Ustar.Hk{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), sumP(356n, Lk.rev_onto(xs, []), Nat.add(L, 156n), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0))))))}, Ustar.Hk{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0))))))}, HKL(d, hd, h2, Lk.rev_onto(xs, []), hl, 356n, Nat.add(L, 156n), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0))))), (off + 156 : U32), uadd(d, h2, off, 156, L, 156n, hoff, {==}, b156), b156s), Equal.cong(U32, Ustar.Hk, v => Ustar.Hk{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), v}, sumP(356n, Lk.rev_onto(xs, []), Nat.add(L, 156n), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))), Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))), Equal.trans(U32, sumP(356n, Lk.rev_onto(xs, []), Nat.add(L, 156n), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))), sumP(356n, Lk.rev_onto(T.app(pre, T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))), []), Nat.add(L, 156n), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))), Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))),
      Equal.cong(List<&2, U32>, U32, l => sumP(356n, Lk.rev_onto(l, []), Nat.add(L, 156n), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))), xs, T.app(pre, T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))), hx),
      Equal.trans(U32, sumP(356n, Lk.rev_onto(T.app(pre, T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))), []), Nat.add(L, 156n), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))), sumI(356n, T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), 156n, Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))), Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))),
        SPE(356n, pre, T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), 156n, Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))),
        Equal.trans(U32, sumI(356n, T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), 156n, Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))), sumI(356n, T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.C1()), T.app(T.str_bytes(Ustar.octal(11n, sz, "\0")), T.app(T.str_bytes(Ustar.stake(12n, T1.C2t(c))), T.app(T.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(Ustar.field(100, name), T1.Ktt(c, sz)), 0), "\0 ")), T.app(T.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)))))), 156n, Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))), Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))),
          Equal.cong(List<&2, U32>, U32, l => sumI(356n, l, 156n, Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))), T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.C1()), T.app(T.str_bytes(Ustar.octal(11n, sz, "\0")), T.app(T.str_bytes(Ustar.stake(12n, T1.C2t(c))), T.app(T.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(Ustar.field(100, name), T1.Ktt(c, sz)), 0), "\0 ")), T.app(T.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)))))), ck.ZS(c, Ustar.field(100, name), sz, W)),
          ck.S356(c, Ustar.field(100, name), sz, W, lsbF(name, T1.name.len(name, hs)), hc, Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))))))))
  +eS = ck.SUM(c, Ustar.field(100, name), sz)
  +eCK = E.ck.t(c, d, hd, h2, xs, hl, pre, name, sz, W, hx, off, hoff, hs, b156c, b148)
  +eOK = Equal.cong(Bool, Bool, z => Bool.or(z, U32.is_eq(Ustar.unoctal(Ustar.skip_sp(Ustar.octal(6n, Ustar.ssum(String.append(Ustar.field(100, name), T1.Ktt(c, sz)), 0), "\0 ")), 0, Ustar.head_digit(Ustar.skip_sp(Ustar.octal(6n, Ustar.ssum(String.append(Ustar.field(100, name), T1.Ktt(c, sz)), 0), "\0 ")))), Ustar.ssum(String.append(Ustar.field(100, name), T1.Ktt(c, sz)), 0))), String.eq(Ustar.octal(6n, Ustar.ssum(String.append(Ustar.field(100, name), T1.Ktt(c, sz)), 0), "\0 "), Ustar.octal(6n, Ustar.ssum(String.append(Ustar.field(100, name), T1.Ktt(c, sz)), 0), "\0 ")), True{}, seq(Ustar.octal(6n, Ustar.ssum(String.append(Ustar.field(100, name), T1.Ktt(c, sz)), 0), "\0 ")))
  %Equal.sym(Bool, U32.is_ge((off + 512 : U32), (n + 1 : U32)), False{}, geb(d, h2, off, n, L, Pk.lenn(xs), hoff, hn, hN, hM)) : {Ustar.hdr_go(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, _) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, sz, U32.and(c, 255), off, False{}} : Ustar.Hdr}
  %Equal.sym(Ustar.Hz, Ustar.hz_loop(128n, Ustar.Hz{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), True{}}, (off >> 2n : U32)), Ustar.Hz{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), T4.HZm(d, Pk.packr(d, Lk.rev_onto(xs, [])), 128n, True{}, Q)}, T4.HZL(d, hd, h2, Lk.rev_onto(xs, []), 128n, True{}, (off >> 2n : U32), Q, qoff(off, L, Q, hoff, hQ), hzb(d, L, Q, hQ, hB))) : {Ustar.hdr_live(Ustar.hz_of(_), off) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, sz, U32.and(c, 255), off, False{}} : Ustar.Hdr}
  %Equal.sym(Bool, T4.HZm(d, Pk.packr(d, Lk.rev_onto(xs, [])), 128n, True{}, Q), False{}, T4.HZ.f(d, Pk.packr(d, Lk.rev_onto(xs, [])), 128n, True{}, Q, 25n, {==}, HW.t(c, d, hd, h2, xs, hl, pre, name, sz, W, hx, hs, Q, hQ, b100))) : {Ustar.hdr_live(Ustar.hz_of(Ustar.Hz{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), _}), off) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, sz, U32.and(c, 255), off, False{}} : Ustar.Hdr}
  %Equal.sym(Ustar.Hk, Ustar.hk_loop(148n, Ustar.Hk{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), 0}, off), Ustar.Hk{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0))))}, e148) : {Ustar.hdr_sum(Ustar.hk_of(Ustar.hk_loop(356n, Ustar.hk_field(_), (off + 156 : U32))), off) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, sz, U32.and(c, 255), off, False{}} : Ustar.Hdr}
  %Equal.sym(Ustar.Hk, Ustar.hk_loop(356n, Ustar.Hk{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))}, (off + 156 : U32)), Ustar.Hk{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0))))))}, e356) : {Ustar.hdr_sum(Ustar.hk_of(_), off) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, sz, U32.and(c, 255), off, False{}} : Ustar.Hdr}
  %Equal.sym(U32, Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))), Ustar.ssum(String.append(Ustar.field(100, name), T1.Ktt(c, sz)), 0), eS) : {Ustar.hdr_cmp(Ustar.bytes_str(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), (off + 148 : U32), 8), _, off) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, sz, U32.and(c, 255), off, False{}} : Ustar.Hdr}
  %Equal.sym(Array<U32> & String, Ustar.bytes_str(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), (off + 148 : U32), 8), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Ustar.octal(6n, Ustar.ssum(String.append(Ustar.field(100, name), T1.Ktt(c, sz)), 0), "\0 ")), eCK) : {Ustar.hdr_cmp(_, Ustar.ssum(String.append(Ustar.field(100, name), T1.Ktt(c, sz)), 0), off) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, sz, U32.and(c, 255), off, False{}} : Ustar.Hdr}
  %Equal.sym(Bool, Ustar.sum_ok(Ustar.octal(6n, Ustar.ssum(String.append(Ustar.field(100, name), T1.Ktt(c, sz)), 0), "\0 "), Ustar.ssum(String.append(Ustar.field(100, name), T1.Ktt(c, sz)), 0)), True{}, eOK) : {Ustar.hdr_ok(_, Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, sz, U32.and(c, 255), off, False{}} : Ustar.Hdr}
  %Equal.sym(Array<U32> & String, Ustar.bytes_str(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, 100), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Ustar.field(100, name)), E.name.t(c, d, hd, h2, xs, hl, pre, name, sz, W, hx, off, hoff, hs, b100)) : {Ustar.hdr_name(_, off) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, sz, U32.and(c, 255), off, False{}} : Ustar.Hdr}
  %Equal.sym(String, Ustar.cstr(Ustar.field(100, name), SNil{}, Ustar.head_is(Ustar.field(100, name), 0)), name, NAMEF(name, hs)) : {Ustar.hdr_size(Ustar.bytes_str(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), (off + 124 : U32), 12), _, off) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, sz, U32.and(c, 255), off, False{}} : Ustar.Hdr}
  %Equal.sym(Array<U32> & String, Ustar.bytes_str(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), (off + 124 : U32), 12), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Ustar.octal(11n, sz, "\0")), E.size.t(c, d, hd, h2, xs, hl, pre, name, sz, W, hx, off, hoff, hs, b136, b124)) : {Ustar.hdr_size(_, name, off) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, sz, U32.and(c, 255), off, False{}} : Ustar.Hdr}
  %Equal.sym(U32, Ustar.unoctal(Ustar.octal(11n, sz, "\0"), 0, Ustar.head_digit(Ustar.octal(11n, sz, "\0"))), sz, T2.UNO(sz)) : {Ustar.hdr_kind(UW.byte_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), (off + 156 : U32)), name, _, off) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, sz, U32.and(c, 255), off, False{}} : Ustar.Hdr}
  %Equal.sym(Array<U32> & U32, UW.byte_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), (off + 156 : U32)), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), U32.and(c, 255)), E.kind.t(c, d, hd, h2, xs, hl, pre, name, sz, W, hx, off, hoff, hs, b156)) : {Ustar.hdr_kind(_, name, sz, off) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, sz, U32.and(c, 255), off, False{}} : Ustar.Hdr}
  {==}

# header_at on a member's header ('0')
def HDRM(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +name: String, +sz: U32, +W: List<&2, U32>, +hx: {xs == T.app(pre, T.app(T.str_bytes(Ustar.field(100, name)), T.app(T.str_bytes(T1.HT(Ustar.field(100, name), sz)), W))) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +Q: Nat, +hQ: {Nat.double(Nat.double(Q)) == Pk.lenn(pre) : Nat}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +hs: {T.str_ok(name, 0) == True{} : Bool}, +hM: {Nat.is_lt(Nat.add(Pk.lenn(pre), 512n), 1n+Pk.lenn(xs)) == True{} : Bool}) -> {Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, sz, 48, off, False{}} : Ustar.Hdr}:
  HDRM.t(48, d, hd, h2, xs, hl, pre, name, sz, W, hx, off, hoff, Q, hQ, n, hn, hN, hs, hM, {==})

# A member's data
# ---------------

def rng.k(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre2: List<&2, U32>, +data: List<&2, U32>, +post: List<&2, U32>, +hx2: {xs == T.app(pre2, T.app(data, post)) : List<&2, U32>}, +start: U32, +hst: {U32.to_nat(start) == Pk.lenn(pre2) : Nat}, +sz: U32, +hsz: {U32.to_nat(sz) == Pk.lenn(data) : Nat}, +hbd: {T.bytes_ok(data) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(Pk.lenn(pre2), Pk.lenn(data)), Lk.Bd(d)) == True{} : Bool}, K: Nat, +hK: {Pk.lenn(data) == K : Nat}) -> {T.range(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), start, sz) == (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), data) : Array<U32> & List<&2, U32>}:
  match K:
    case 0n:
      +ed = Equal.trans(List<&2, U32>, [], T3.URz(T.app(data, post), Pk.lenn(data), []), data, Equal.sym(List<&2, U32>, T3.URz(T.app(data, post), Pk.lenn(data), []), T3.URz(T.app(data, post), 0n, []), Equal.cong(Nat, List<&2, U32>, k => T3.URz(T.app(data, post), k, []), Pk.lenn(data), 0n, hK)), T3.URD(data, post, hbd))
      Equal.trans(Array<U32> & List<&2, U32>, R.unpack_go(U32.to_nat(sz), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), []), (start + sz - 1 : U32)), R.unpack_go(0n, (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), []), (start + sz - 1 : U32)), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), data),
        Equal.cong(Nat, Array<U32> & List<&2, U32>, k => R.unpack_go(k, (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), []), (start + sz - 1 : U32)), U32.to_nat(sz), 0n, Equal.trans(Nat, U32.to_nat(sz), Pk.lenn(data), 0n, hsz, hK)),
        Equal.cong(List<&2, U32>, Array<U32> & List<&2, U32>, l => (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), l), [], data, ed))
    case 1n+(+p):
      +P = Pk.lenn(pre2)
      +e1 = Equal.trans(Nat, U32.to_nat(sz), Pk.lenn(data), 1n+p, hsz, hK)
      +hb1 = T2.lt.sub(Nat.add(P, 1n+p), Nat.add(P, Pk.lenn(data)), Lk.Bd(d), Equal.cong(Nat, Nat, z => Nat.add(P, z), 1n+p, Pk.lenn(data), Equal.sym(Nat, Pk.lenn(data), 1n+p, hK)), hb)
      +hs1 = uadd(d, h2, start, sz, P, 1n+p, hst, e1, hb1)
      +hj = Lk.dec.ok((start + sz : U32), Nat.add(P, p), Equal.trans(Nat, U32.to_nat((start + sz : U32)), Nat.add(P, 1n+p), 1n+Nat.add(P, p), hs1, Arr.C4.Nat.add_succ(P, p)))
      +R0 = Lk.rev_onto(T.app(pre2, T.app(data, post)), [])
      Equal.trans(Array<U32> & List<&2, U32>, R.unpack_go(U32.to_nat(sz), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), []), (start + sz - 1 : U32)), R.unpack_go(1n+p, (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), []), (start + sz - 1 : U32)), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), data),
        Equal.cong(Nat, Array<U32> & List<&2, U32>, k => R.unpack_go(k, (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), []), (start + sz - 1 : U32)), U32.to_nat(sz), 1n+p, e1),
        Equal.trans(Array<U32> & List<&2, U32>, R.unpack_go(1n+p, (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), []), (start + sz - 1 : U32)), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), T3.URp(Lk.rev_onto(xs, []), 1n+p, P, [])), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), data),
          T4.UGR(d, hd, Lk.rev_onto(xs, []), hl, P, p, [], (start + sz - 1 : U32), hj, Pk.lt.pred(Nat.add(P, p), Lk.Bd(d), T4.ab.lt(P, p, Lk.Bd(d), hb1))),
          Equal.cong(List<&2, U32>, Array<U32> & List<&2, U32>, l => (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), l), T3.URp(Lk.rev_onto(xs, []), 1n+p, P, []), data,
            Equal.trans(List<&2, U32>, T3.URp(Lk.rev_onto(xs, []), 1n+p, P, []), T3.URp(R0, 1n+p, P, []), data, Equal.cong(List<&2, U32>, List<&2, U32>, l => T3.URp(Lk.rev_onto(l, []), 1n+p, P, []), xs, T.app(pre2, T.app(data, post)), hx2),
              Equal.trans(List<&2, U32>, T3.URp(R0, 1n+p, P, []), T3.URz(T.app(data, post), 1n+p, []), data, T3.URE(pre2, T.app(data, post), 1n+p, []),
                Equal.trans(List<&2, U32>, T3.URz(T.app(data, post), 1n+p, []), T3.URz(T.app(data, post), Pk.lenn(data), []), data, Equal.cong(Nat, List<&2, U32>, k => T3.URz(T.app(data, post), k, []), 1n+p, Pk.lenn(data), Equal.sym(Nat, Pk.lenn(data), 1n+p, hK)), T3.URD(data, post, hbd)))))))

def RNG(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre2: List<&2, U32>, +data: List<&2, U32>, +post: List<&2, U32>, +hx2: {xs == T.app(pre2, T.app(data, post)) : List<&2, U32>}, +start: U32, +hst: {U32.to_nat(start) == Pk.lenn(pre2) : Nat}, +sz: U32, +hsz: {U32.to_nat(sz) == Pk.lenn(data) : Nat}, +hbd: {T.bytes_ok(data) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(Pk.lenn(pre2), Pk.lenn(data)), Lk.Bd(d)) == True{} : Bool}) -> {T.range(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), start, sz) == (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), data) : Array<U32> & List<&2, U32>}:
  rng.k(d, hd, h2, xs, hl, pre2, data, post, hx2, start, hst, sz, hsz, hbd, hb, Pk.lenn(data), {==})

# One member
# ----------

def padq.h(+n: U32, s: Sigma<&2, &2, Nat, z => {Nat.add(U32.to_nat(n), U32.to_nat(Ustar.padding(n))) == T2.ddN(z) : Nat}>) -> {Nat.double(Nat.double(Pk.q4(Nat.add(U32.to_nat(n), U32.to_nat(Ustar.padding(n)))))) == Nat.add(U32.to_nat(n), U32.to_nat(Ustar.padding(n))) : Nat}:
  match s:
    case (+z, +e):
      +X = Nat.add(U32.to_nat(n), U32.to_nat(Ustar.padding(n)))
      Equal.trans(Nat, Nat.double(Nat.double(Pk.q4(X))), Nat.double(Nat.double(Pk.q4(T2.ddN(z)))), X,
        Equal.cong(Nat, Nat, y => Nat.double(Nat.double(Pk.q4(y))), X, T2.ddN(z), e),
        Equal.trans(Nat, Nat.double(Nat.double(Pk.q4(T2.ddN(z)))), T2.ddN(z), X, Equal.cong(Nat, Nat, y => Nat.double(Nat.double(y)), Pk.q4(T2.ddN(z)), z, Pk.q4.c0(z)), Equal.sym(Nat, X, T2.ddN(z), e)))

# a size plus its padding, as a multiple of 4
def PADq(+n: U32) -> {Nat.double(Nat.double(Pk.q4(Nat.add(U32.to_nat(n), U32.to_nat(Ustar.padding(n)))))) == Nat.add(U32.to_nat(n), U32.to_nat(Ustar.padding(n))) : Nat}:
  padq.h(n, T2.PAD(n))

# the step at a member: its header read, its data read
def STEPM(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +name: String, +data: List<&2, U32>, +Rt: List<&2, U32>, +hx: {xs == T.app(pre, T.app(T.member_bytes(name, data), Rt)) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +Q: Nat, +hQ: {Nat.double(Nat.double(Q)) == Pk.lenn(pre) : Nat}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +hs: {T.str_ok(name, 0) == True{} : Bool}, +hbd: {T.bytes_ok(data) == True{} : Bool}, +hM: {Nat.is_lt(Nat.add(Pk.lenn(pre), 512n), 1n+Pk.lenn(xs)) == True{} : Bool}, +hsz: {U32.to_nat(R.len(data)) == Pk.lenn(data) : Nat}, +hB: {Nat.is_lt(Nat.add(Pk.lenn(pre), 512n), Lk.Bd(d)) == True{} : Bool}) -> {T.hdr_step(Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n)) == T.WStep{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), [T.Member{name, data}], (off + 512 + R.len(data) + Ustar.padding(R.len(data)) : U32)} : T.Ws}:
  +sz = R.len(data)
  +hln = T1.name.len(name, hs)
  +Hb = T.str_bytes(Ustar.header(name, sz))
  +PD = T.zeros(U32.to_nat(Ustar.padding(sz)))
  +DP = T.app(data, PD)
  +F = Ustar.field(100, name)
  +sF = T.str_bytes(F)
  +sH = T.str_bytes(T1.HT(F, sz))
  +eH = Equal.trans(List<&2, U32>, Hb, T.str_bytes(String.append(F, T1.HT(F, sz))), T.app(sF, sH), Equal.cong(String, List<&2, U32>, s => T.str_bytes(s), Ustar.header(name, sz), String.append(F, T1.HT(F, sz)), T1.HEQ(name, sz, hln)), T1.sb.app(F, T1.HT(F, sz)))
  +eZ = Equal.trans(List<&2, U32>, T.app(T.app(Hb, DP), Rt), T.app(Hb, T.app(DP, Rt)), T.app(sF, T.app(sH, T.app(DP, Rt))), T1.app.assoc(Hb, DP, Rt),
    Equal.trans(List<&2, U32>, T.app(Hb, T.app(DP, Rt)), T.app(T.app(sF, sH), T.app(DP, Rt)), T.app(sF, T.app(sH, T.app(DP, Rt))), Equal.cong(List<&2, U32>, List<&2, U32>, l => T.app(l, T.app(DP, Rt)), Hb, T.app(sF, sH), eH), T1.app.assoc(sF, sH, T.app(DP, Rt))))
  +hxH = Equal.trans(List<&2, U32>, xs, T.app(pre, T.app(T.app(Hb, DP), Rt)), T.app(pre, T.app(sF, T.app(sH, T.app(DP, Rt)))), hx, Equal.cong(List<&2, U32>, List<&2, U32>, l => T.app(pre, l), T.app(T.app(Hb, DP), Rt), T.app(sF, T.app(sH, T.app(DP, Rt))), eZ))
  +pre2 = T.app(pre, Hb)
  +eX2 = Equal.trans(List<&2, U32>, T.app(pre, T.app(T.app(Hb, DP), Rt)), T.app(pre, T.app(Hb, T.app(data, T.app(PD, Rt)))), T.app(pre2, T.app(data, T.app(PD, Rt))),
    Equal.cong(List<&2, U32>, List<&2, U32>, l => T.app(pre, l), T.app(T.app(Hb, DP), Rt), T.app(Hb, T.app(data, T.app(PD, Rt))), Equal.trans(List<&2, U32>, T.app(T.app(Hb, DP), Rt), T.app(Hb, T.app(DP, Rt)), T.app(Hb, T.app(data, T.app(PD, Rt))), T1.app.assoc(Hb, DP, Rt), Equal.cong(List<&2, U32>, List<&2, U32>, l => T.app(Hb, l), T.app(DP, Rt), T.app(data, T.app(PD, Rt)), T1.app.assoc(data, PD, Rt)))),
    Equal.sym(List<&2, U32>, T.app(pre2, T.app(data, T.app(PD, Rt))), T.app(pre, T.app(Hb, T.app(data, T.app(PD, Rt)))), T1.app.assoc(pre, Hb, T.app(data, T.app(PD, Rt)))))
  +hx2 = Equal.trans(List<&2, U32>, xs, T.app(pre, T.app(T.app(Hb, DP), Rt)), T.app(pre2, T.app(data, T.app(PD, Rt))), hx, eX2)
  +lp2 = Equal.trans(Nat, Pk.lenn(pre2), Nat.add(Pk.lenn(pre), Pk.lenn(Hb)), Nat.add(Pk.lenn(pre), 512n), T1.lenn.app(pre, Hb), Equal.cong(Nat, Nat, z => Nat.add(Pk.lenn(pre), z), Pk.lenn(Hb), 512n, LHB(name, sz, hln)))
  +hst = Equal.trans(Nat, U32.to_nat((off + 512 : U32)), Nat.add(Pk.lenn(pre), 512n), Pk.lenn(pre2), uadd(d, h2, off, 512, Pk.lenn(pre), 512n, hoff, {==}, hB), Equal.sym(Nat, Pk.lenn(pre2), Nat.add(Pk.lenn(pre), 512n), lp2))
  +S = Nat.add(Pk.lenn(pre2), Pk.lenn(data))
  +eS = Equal.trans(Nat, Pk.lenn(xs), Nat.add(Pk.lenn(pre2), Nat.add(Pk.lenn(data), Pk.lenn(T.app(PD, Rt)))), Nat.add(S, Pk.lenn(T.app(PD, Rt))),
    Equal.trans(Nat, Pk.lenn(xs), Nat.add(Pk.lenn(pre2), Pk.lenn(T.app(data, T.app(PD, Rt)))), Nat.add(Pk.lenn(pre2), Nat.add(Pk.lenn(data), Pk.lenn(T.app(PD, Rt)))), lenx(xs, pre2, T.app(data, T.app(PD, Rt)), hx2),
      Equal.cong(Nat, Nat, z => Nat.add(Pk.lenn(pre2), z), Pk.lenn(T.app(data, T.app(PD, Rt))), Nat.add(Pk.lenn(data), Pk.lenn(T.app(PD, Rt))), T1.lenn.app(data, T.app(PD, Rt)))),
    Equal.sym(Nat, Nat.add(S, Pk.lenn(T.app(PD, Rt))), Nat.add(Pk.lenn(pre2), Nat.add(Pk.lenn(data), Pk.lenn(T.app(PD, Rt)))), Arr.C4.Nat.add_assoc(Pk.lenn(pre2), Pk.lenn(data), Pk.lenn(T.app(PD, Rt)))))
  +hbr = pref.lt(Pk.lenn(xs), S, Pk.lenn(T.app(PD, Rt)), Lk.Bd(d), eS, hN)
  %Equal.sym(Ustar.Hdr, Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n), Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, sz, 48, off, False{}}, HDRM(d, hd, h2, xs, hl, pre, name, sz, T.app(DP, Rt), hxH, off, hoff, Q, hQ, n, hn, hN, hs, hM)) : {T.hdr_step(_) == T.WStep{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), [T.Member{name, data}], (off + 512 + R.len(data) + Ustar.padding(R.len(data)) : U32)} : T.Ws}
  %Equal.sym(Array<U32> & List<&2, U32>, T.range(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), (off + 512 : U32), sz), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), data), RNG(d, hd, h2, xs, hl, pre2, data, T.app(PD, Rt), hx2, (off + 512 : U32), hst, sz, hsz, hbd, hbr)) : {T.step_put(_, name, (off + 512 + R.len(data) + Ustar.padding(R.len(data)) : U32)) == T.WStep{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), [T.Member{name, data}], (off + 512 + R.len(data) + Ustar.padding(R.len(data)) : U32)} : T.Ws}
  {==}

# the member's bytes: 512, the data, the padding
def LMB(+name: String, +data: List<&2, U32>, +hl: {Nat.is_lt(String.length(name), 101n) == True{} : Bool}) -> {Pk.lenn(T.member_bytes(name, data)) == Nat.add(512n, Nat.add(Pk.lenn(data), Pk.lenn(T.zeros(U32.to_nat(Ustar.padding(R.len(data))))))) : Nat}:
  +sz = R.len(data)
  +Hb = T.str_bytes(Ustar.header(name, sz))
  +PD = T.zeros(U32.to_nat(Ustar.padding(sz)))
  Equal.trans(Nat, Pk.lenn(T.app(Hb, T.app(data, PD))), Nat.add(Pk.lenn(Hb), Pk.lenn(T.app(data, PD))), Nat.add(512n, Nat.add(Pk.lenn(data), Pk.lenn(PD))), T1.lenn.app(Hb, T.app(data, PD)),
    Equal.trans(Nat, Nat.add(Pk.lenn(Hb), Pk.lenn(T.app(data, PD))), Nat.add(512n, Pk.lenn(T.app(data, PD))), Nat.add(512n, Nat.add(Pk.lenn(data), Pk.lenn(PD))), Equal.cong(Nat, Nat, z => Nat.add(z, Pk.lenn(T.app(data, PD))), Pk.lenn(Hb), 512n, LHB(name, sz, hl)),
      Equal.cong(Nat, Nat, z => Nat.add(512n, z), Pk.lenn(T.app(data, PD)), Nat.add(Pk.lenn(data), Pk.lenn(PD)), T1.lenn.app(data, PD))))

# The walk
# --------

def WALK(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, c: List<&2, Md>, f: Nat, +pre: List<&2, U32>, +off: U32, +Q: Nat, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +hx: {xs == T.app(pre, T.archive(mup(c))) : List<&2, U32>}, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +hQ: {Nat.double(Nat.double(Q)) == Pk.lenn(pre) : Nat}, +ok: {T.members_ok(mup(c)) == True{} : Bool}, +hf: {Nat.is_lt(Pk.lenn(T.archive(mup(c))), Nat.mul(f, 512n)) == True{} : Bool}) -> {T.walk_go(f, T.hdr_step(Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n)), n) == mup(c) : List<&1, T.Member>}:
  match c:
    case Nil{}:
      match f:
        case 0n:
          %Equal.sym(Ustar.Hdr, Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n), Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}, 0, 0, off, True{}}, HDR0(d, hd, h2, xs, hl, pre, hx, off, hoff, Q, hQ, n, hn, hN)) : {T.walk_go(0n, T.hdr_step(_), n) == [] : List<&1, T.Member>}
          {==}
        case 1n+(+p):
          %Equal.sym(Ustar.Hdr, Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n), Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}, 0, 0, off, True{}}, HDR0(d, hd, h2, xs, hl, pre, hx, off, hoff, Q, hQ, n, hn, hN)) : {T.walk_go(1n+p, T.hdr_step(_), n) == [] : List<&1, T.Member>}
          {==}
    case Con{Md{+name, +data}, +t}:
      match f:
        case 0n:
          +X = Pk.lenn(T.archive(mup(Con{Md{name, data}, t})))
          Arr.C1.Bool.clash.ft({T.walk_go(0n, T.hdr_step(Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n)), n) == mup(Con{Md{name, data}, t}) : List<&1, T.Member>}, Equal.trans(Bool, False{}, Nat.is_lt(X, 0n), True{}, Equal.sym(Bool, Nat.is_lt(X, 0n), False{}, Arr.V.Lt.no0(X)), hf))
        case 1n+(+p):
          +sz = R.len(data)
          +L = Pk.lenn(pre)
          +B = Lk.Bd(d)
          +MB = T.member_bytes(name, data)
          +Rt = T.archive(mup(t))
          +PD = T.zeros(U32.to_nat(Ustar.padding(sz)))
          +ld = Pk.lenn(data)
          +lp = Pk.lenn(PD)
          +hs = Arr.BP.and.l(T.str_ok(name, 0), T.bytes_ok(data), Arr.BP.and.l(Bool.and(T.str_ok(name, 0), T.bytes_ok(data)), T.members_ok(mup(t)), ok))
          +hbd = Arr.BP.and.r(T.str_ok(name, 0), T.bytes_ok(data), Arr.BP.and.l(Bool.and(T.str_ok(name, 0), T.bytes_ok(data)), T.members_ok(mup(t)), ok))
          +okt = Arr.BP.and.r(Bool.and(T.str_ok(name, 0), T.bytes_ok(data)), T.members_ok(mup(t)), ok)
          +hln = T1.name.len(name, hs)
          +Y = Nat.add(ld, lp)
          +eM = Equal.trans(Nat, Pk.lenn(T.app(MB, Rt)), Nat.add(Pk.lenn(MB), Pk.lenn(Rt)), Nat.add(512n, Nat.add(Y, Pk.lenn(Rt))), T1.lenn.app(MB, Rt),
            Equal.trans(Nat, Nat.add(Pk.lenn(MB), Pk.lenn(Rt)), Nat.add(Nat.add(512n, Y), Pk.lenn(Rt)), Nat.add(512n, Nat.add(Y, Pk.lenn(Rt))), Equal.cong(Nat, Nat, z => Nat.add(z, Pk.lenn(Rt)), Pk.lenn(MB), Nat.add(512n, Y), LMB(name, data, hln)), Arr.C4.Nat.add_assoc(512n, Y, Pk.lenn(Rt))))
          +Z5 = Nat.add(Y, Pk.lenn(Rt))
          +eN = Equal.trans(Nat, 1n+Pk.lenn(xs), 1n+Nat.add(L, Nat.add(512n, Z5)), Nat.add(L, 1n+Nat.add(512n, Z5)),
            Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(xs), Nat.add(L, Nat.add(512n, Z5)), Equal.trans(Nat, Pk.lenn(xs), Nat.add(L, Pk.lenn(T.app(MB, Rt))), Nat.add(L, Nat.add(512n, Z5)), lenx(xs, pre, T.app(MB, Rt), hx), Equal.cong(Nat, Nat, z => Nat.add(L, z), Pk.lenn(T.app(MB, Rt)), Nat.add(512n, Z5), eM))),
            Equal.sym(Nat, Nat.add(L, 1n+Nat.add(512n, Z5)), 1n+Nat.add(L, Nat.add(512n, Z5)), Arr.C4.Nat.add_succ(L, Nat.add(512n, Z5))))
          +hM = T2.lt.sub2(Nat.add(L, 512n), 1n+Pk.lenn(xs), Nat.add(L, 1n+Nat.add(512n, Z5)), eN, lt.addl(L, 512n, 1n+Nat.add(512n, Z5), T4.le.addr(512n, Z5)))
          +hB = ltB(Nat.add(L, 512n), Pk.lenn(xs), B, hM, Pk.lt.pred(Pk.lenn(xs), B, hN))
          +pre1 = T.app(pre, MB)
          +hx1 = Equal.trans(List<&2, U32>, xs, T.app(pre, T.app(MB, Rt)), T.app(pre1, Rt), hx, Equal.sym(List<&2, U32>, T.app(pre1, Rt), T.app(pre, T.app(MB, Rt)), T1.app.assoc(pre, MB, Rt)))
          +lpre1 = Equal.trans(Nat, Pk.lenn(pre1), Nat.add(L, Pk.lenn(MB)), Nat.add(L, Nat.add(512n, Y)), T1.lenn.app(pre, MB), Equal.cong(Nat, Nat, z => Nat.add(L, z), Pk.lenn(MB), Nat.add(512n, Y), LMB(name, data, hln)))
          +hp1 = pref.lt(Pk.lenn(xs), Pk.lenn(pre1), Pk.lenn(Rt), B, lenx(xs, pre1, Rt, hx1), hN)
          +S1 = Nat.add(L, 512n)
          +S2 = Nat.add(S1, ld)
          +S3 = Nat.add(S2, lp)
          +e3 = Equal.trans(Nat, S3, Nat.add(S1, Y), Nat.add(L, Nat.add(512n, Y)), Arr.C4.Nat.add_assoc(S1, ld, lp), Arr.C4.Nat.add_assoc(L, 512n, Y))
          +e3p = Equal.trans(Nat, S3, Nat.add(L, Nat.add(512n, Y)), Pk.lenn(pre1), e3, Equal.sym(Nat, Pk.lenn(pre1), Nat.add(L, Nat.add(512n, Y)), lpre1))
          +hS3 = T2.lt.sub(S3, Pk.lenn(pre1), B, e3p, hp1)
          +hS2 = ltB(S2, S3, B, T4.le.addr(S2, lp), hS3)
          +hld = ltB(ld, S2, B, T2.le.addl(S1, ld), hS2)
          +hsz = T2.len.v(data, d, h2, hld)
          +u1 = uadd(d, h2, off, 512, L, 512n, hoff, {==}, hB)
          +u2 = uadd(d, h2, (off + 512 : U32), sz, S1, ld, u1, hsz, hS2)
          +u3 = uadd(d, h2, (off + 512 + sz : U32), Ustar.padding(sz), S2, lp, u2, Equal.sym(Nat, lp, U32.to_nat(Ustar.padding(sz)), T1.lenn.zeros(U32.to_nat(Ustar.padding(sz)))), hS3)
          +hoff1 = Equal.trans(Nat, U32.to_nat((off + 512 + R.len(data) + Ustar.padding(R.len(data)) : U32)), S3, Pk.lenn(pre1), u3, e3p)
          +Xp = Nat.add(U32.to_nat(sz), U32.to_nat(Ustar.padding(sz)))
          +Q1 = Nat.add(Q, Nat.add(128n, Pk.q4(Xp)))
          +eXp = uaeq(sz, Ustar.padding(sz), ld, lp, hsz, Equal.sym(Nat, lp, U32.to_nat(Ustar.padding(sz)), T1.lenn.zeros(U32.to_nat(Ustar.padding(sz)))))
          +hQ1 = Equal.trans(Nat, Nat.double(Nat.double(Q1)), Nat.add(Nat.double(Nat.double(Q)), Nat.double(Nat.double(Nat.add(128n, Pk.q4(Xp))))), Pk.lenn(pre1), T2.DDA(Q, Nat.add(128n, Pk.q4(Xp))),
            Equal.trans(Nat, Nat.add(Nat.double(Nat.double(Q)), Nat.double(Nat.double(Nat.add(128n, Pk.q4(Xp))))), Nat.add(L, Nat.double(Nat.double(Nat.add(128n, Pk.q4(Xp))))), Pk.lenn(pre1), Equal.cong(Nat, Nat, z => Nat.add(z, Nat.double(Nat.double(Nat.add(128n, Pk.q4(Xp))))), Nat.double(Nat.double(Q)), L, hQ),
              Equal.trans(Nat, Nat.add(L, Nat.double(Nat.double(Nat.add(128n, Pk.q4(Xp))))), Nat.add(L, Nat.add(512n, Nat.double(Nat.double(Pk.q4(Xp))))), Pk.lenn(pre1), Equal.cong(Nat, Nat, z => Nat.add(L, z), Nat.double(Nat.double(Nat.add(128n, Pk.q4(Xp)))), Nat.add(512n, Nat.double(Nat.double(Pk.q4(Xp)))), T2.DDA(128n, Pk.q4(Xp))),
                Equal.trans(Nat, Nat.add(L, Nat.add(512n, Nat.double(Nat.double(Pk.q4(Xp))))), Nat.add(L, Nat.add(512n, Y)), Pk.lenn(pre1), Equal.cong(Nat, Nat, z => Nat.add(L, Nat.add(512n, z)), Nat.double(Nat.double(Pk.q4(Xp))), Y, Equal.trans(Nat, Nat.double(Nat.double(Pk.q4(Xp))), Xp, Y, PADq(sz), eXp)),
                  Equal.sym(Nat, Pk.lenn(pre1), Nat.add(L, Nat.add(512n, Y)), lpre1)))))
          +hf1a = T2.lt.sub(Nat.add(512n, Z5), Pk.lenn(T.app(MB, Rt)), Nat.add(512n, Nat.mul(p, 512n)), Equal.sym(Nat, Pk.lenn(T.app(MB, Rt)), Nat.add(512n, Z5), eM), hf)
          +hf1 = ltB(Pk.lenn(Rt), Z5, Nat.mul(p, 512n), T2.le.addl(Y, Pk.lenn(Rt)), lt.addl.inv(512n, Z5, Nat.mul(p, 512n), hf1a))
          %Equal.sym(T.Ws, T.hdr_step(Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n)), T.WStep{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), [T.Member{name, data}], (off + 512 + R.len(data) + Ustar.padding(R.len(data)) : U32)}, STEPM(d, hd, h2, xs, hl, pre, name, data, Rt, hx, off, hoff, Q, hQ, n, hn, hN, hs, hbd, hM, hsz, hB)) : {T.walk_go(1n+p, _, n) == mup(Con{Md{name, data}, t}) : List<&1, T.Member>}
          Equal.cong(List<&1, T.Member>, List<&1, T.Member>, l => Con{T.Member{name, data}, l}, T.walk_go(p, T.hdr_step(Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), (off + 512 + R.len(data) + Ustar.padding(R.len(data)) : U32), n)), n), mup(t),
            WALK(d, hd, h2, xs, hl, t, p, pre1, (off + 512 + R.len(data) + Ustar.padding(R.len(data)) : U32), Q1, n, hn, hN, hx1, hoff1, hQ1, okt, hf1))

# The laws
# --------

# the fuel walk_of gives covers every member
def FUEL0(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +hN: {Nat.is_lt(1n+N, Lk.Bd(d)) == True{} : Bool}) -> {Nat.is_lt(N, Nat.mul(U32.to_nat((n / 512 + 1 : U32)), 512n)) == True{} : Bool}:
  +Qd = U32.to_nat((n / 512 : U32))
  +Rm = U32.to_nat((n % 512 : U32))
  +M = Nat.mul(Qd, 512n)
  +eN = Equal.trans(Nat, Nat.add(M, Rm), U32.to_nat(n), N, T2.d512.eq(n), hn)
  +hR = T2.d512.lt(n)
  +hMN = T2.lt.sub2(M, 1n+N, 1n+Nat.add(M, Rm), Equal.cong(Nat, Nat, z => 1n+z, N, Nat.add(M, Rm), Equal.sym(Nat, Nat.add(M, Rm), N, eN)), T4.le.addr(M, Rm))
  +hQd = ltB(Qd, M, 1n+N, le.mul(Qd, 511n), hMN)
  +ef = Lk.succ.ok(d, h2, (n / 512 : U32), Qd, {==}, DM.lt.le(1n+Qd, 2n+N, Lk.Bd(d), hQd, hN))
  +h1 = lt.addl(M, Rm, 512n, hR)
  +h2b = T2.lt.sub2(Nat.add(M, Rm), Nat.add(512n, M), Nat.add(M, 512n), T1.add.comm(512n, M), h1)
  +h3 = T2.lt.sub(N, Nat.add(M, Rm), Nat.add(512n, M), Equal.sym(Nat, Nat.add(M, Rm), N, eN), h2b)
  T2.lt.sub2(N, Nat.mul(U32.to_nat((n / 512 + 1 : U32)), 512n), Nat.mul(1n+Qd, 512n), Equal.cong(Nat, Nat, z => Nat.mul(z, 512n), U32.to_nat((n / 512 + 1 : U32)), 1n+Qd, ef), h3)

# unarchive(archive(ms)) at the depth pack_sized picks, for a K with
# 2^(1 + K) the large bound
def TARd(+c: List<&2, Md>, +K: Nat, +hK1: {Nat.is_lt(1n+K, 32n) == True{} : Bool}, +hq: {R.pow2(30n) == R.pow2(1n+K) : U32}, +hK2: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +h1023: {Nat.is_lt(1023n, Arr.AR.P2(1n+K)) == True{} : Bool}, +ok: {T.members_ok(mup(c)) == True{} : Bool}, +big: {R.large(T.archive(mup(c))) == True{} : Bool}) -> {T.unarchive(T.archive(mup(c))) == mup(c) : List<&1, T.Member>}:
  +xs = T.archive(mup(c))
  +hM0 = Ta.M1024(K, Pk.lenn(xs), B2.large.bd(K, hK1, hq, hK2, xs, big), h1023)
  +hB = B3.WKN(Pk.lenn(xs), 20n, 1024n, Lk.Bd(K), {==}, hM0)
  +D = Dsi.DZ(xs)
  +hd = Dsi.DZ.e(xs, K, hK2, hB)
  +h2 = Dsi.DZ.e2(xs, K, hK2, hB)
  +room = Dsi.DZ.room(xs, K, hK2, hB)
  +hl = Arr.V.Lt.mono(Pk.lenn(Lk.rev_onto(xs, [])), 16n, Lk.Bd(D), room)
  +hN = T2.lt.sub(1n+Pk.lenn(xs), 1n+Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(D), Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(xs), Pk.lenn(Lk.rev_onto(xs, [])), Equal.sym(Nat, Pk.lenn(Lk.rev_onto(xs, [])), Pk.lenn(xs), T3.ro.len0(xs))), T4.ab.s(Pk.lenn(Lk.rev_onto(xs, [])), 15n, Lk.Bd(D), room))
  +hn = T2.len.v(xs, D, h2, Pk.lt.pred(Pk.lenn(xs), Lk.Bd(D), hN))
  %Equal.sym(Words.Sink, R.pack_sized(xs), Words.Sink{Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(xs, []))), U32.shln(1, D), Lk.posn(xs, 0)}, Dsi.PS.eq(xs, K, hK2, hB)) : {T.walk_of(_, R.len(xs)) == mup(c) : List<&1, T.Member>}
  WALK(D, hd, h2, xs, hl, c, U32.to_nat((R.len(xs) / 512 + 1 : U32)), [], 0, 0n, R.len(xs), hn, hN, {==}, {==}, {==}, ok, FUEL0(D, h2, R.len(xs), Pk.lenn(xs), hn, hN))

def TARu(+c: List<&2, Md>, +ok: {T.members_ok(mup(c)) == True{} : Bool}, +big: {R.large(T.archive(mup(c))) == True{} : Bool}) -> {T.unarchive(T.archive(mup(c))) == mup(c) : List<&1, T.Member>}:
  TARd(c, 29n, {==}, {==}, {==}, B6.H1023(13n, 29n, 10n, {==}, {==}), ok, big)

# the tar law, on a copy of the members
def TARc(-ms: List<&1, T.Member>, r: Sigma<&2, &2, List<&2, Md>, c => {mup(c) == ms : List<&1, T.Member>}>, +ok: {T.members_ok(ms) == True{} : Bool}, +big: {R.large(T.archive(ms)) == True{} : Bool}) -> {T.unarchive(T.archive(ms)) == ms : List<&1, T.Member>}:
  match r:
    case (+c, +ec):
      +ok2 = Equal.trans(Bool, T.members_ok(mup(c)), T.members_ok(ms), True{}, Equal.cong(List<&1, T.Member>, Bool, l => T.members_ok(l), mup(c), ms, ec), ok)
      +big2 = Equal.trans(Bool, R.large(T.archive(mup(c))), R.large(T.archive(ms)), True{}, Equal.cong(List<&1, T.Member>, Bool, l => R.large(T.archive(l)), mup(c), ms, ec), big)
      Equal.trans(List<&1, T.Member>, T.unarchive(T.archive(ms)), T.unarchive(T.archive(mup(c))), ms,
        Equal.sym(List<&1, T.Member>, T.unarchive(T.archive(mup(c))), T.unarchive(T.archive(ms)), Equal.cong(List<&1, T.Member>, List<&1, T.Member>, l => T.unarchive(T.archive(l)), mup(c), ms, ec)),
        Equal.trans(List<&1, T.Member>, T.unarchive(T.archive(mup(c))), mup(c), ms, TARu(c, ok2, big2), ec))

# the archive is bytes
def ARB(c: List<&2, Md>, +ok: {T.members_ok(mup(c)) == True{} : Bool}) -> {R.bytes(T.archive(mup(c))) == T.archive(mup(c)) : List<&2, U32>}:
  match c:
    case Nil{}:
      T2.bytes.zeros(1024n)
    case Con{Md{+name, +data}, +t}:
      +sz = R.len(data)
      +hs = Arr.BP.and.l(T.str_ok(name, 0), T.bytes_ok(data), Arr.BP.and.l(Bool.and(T.str_ok(name, 0), T.bytes_ok(data)), T.members_ok(mup(t)), ok))
      +hbd = Arr.BP.and.r(T.str_ok(name, 0), T.bytes_ok(data), Arr.BP.and.l(Bool.and(T.str_ok(name, 0), T.bytes_ok(data)), T.members_ok(mup(t)), ok))
      +okt = Arr.BP.and.r(Bool.and(T.str_ok(name, 0), T.bytes_ok(data)), T.members_ok(mup(t)), ok)
      +hln = T1.name.len(name, hs)
      +F = Ustar.field(100, name)
      +Hs = Ustar.header(name, sz)
      +Hb = T.str_bytes(Hs)
      +PD = T.zeros(U32.to_nat(Ustar.padding(sz)))
      +DP = T.app(data, PD)
      +MB = T.app(Hb, DP)
      +Rt = T.archive(mup(t))
      +cokF = Equal.trans(Bool, T2.cok(F), T2.cok(String.append(name, Ustar.sfill(T1.fsn(name), 0, SNil{}))), True{}, Equal.cong(String, Bool, s => T2.cok(s), F, String.append(name, Ustar.sfill(T1.fsn(name), 0, SNil{})), T1.FLD(name, hln)), T2.cok.F(name, hs))
      +cokH = Equal.trans(Bool, T2.cok(Hs), T2.cok(String.append(F, T1.HT(F, sz))), True{}, Equal.cong(String, Bool, s => T2.cok(s), Hs, String.append(F, T1.HT(F, sz)), T1.HEQ(name, sz, hln)), T2.cok.app(F, T1.HT(F, sz), cokF, T2.cok.HT(F, sz)))
      +eHb = T2.bytes.sb(Hs, cokH)
      +eDP = Equal.trans(List<&2, U32>, R.bytes(DP), T.app(R.bytes(data), R.bytes(PD)), DP, T2.bytes.app(data, PD),
        Equal.trans(List<&2, U32>, T.app(R.bytes(data), R.bytes(PD)), T.app(data, R.bytes(PD)), DP, Equal.cong(List<&2, U32>, List<&2, U32>, l => T.app(l, R.bytes(PD)), R.bytes(data), data, T2.bytes.ok(data, hbd)), Equal.cong(List<&2, U32>, List<&2, U32>, l => T.app(data, l), R.bytes(PD), PD, T2.bytes.zeros(U32.to_nat(Ustar.padding(sz))))))
      +eMB = Equal.trans(List<&2, U32>, R.bytes(MB), T.app(R.bytes(Hb), R.bytes(DP)), MB, T2.bytes.app(Hb, DP),
        Equal.trans(List<&2, U32>, T.app(R.bytes(Hb), R.bytes(DP)), T.app(Hb, R.bytes(DP)), MB, Equal.cong(List<&2, U32>, List<&2, U32>, l => T.app(l, R.bytes(DP)), R.bytes(Hb), Hb, eHb), Equal.cong(List<&2, U32>, List<&2, U32>, l => T.app(Hb, l), R.bytes(DP), DP, eDP)))
      Equal.trans(List<&2, U32>, R.bytes(T.app(MB, Rt)), T.app(R.bytes(MB), R.bytes(Rt)), T.app(MB, Rt), T2.bytes.app(MB, Rt),
        Equal.trans(List<&2, U32>, T.app(R.bytes(MB), R.bytes(Rt)), T.app(MB, R.bytes(Rt)), T.app(MB, Rt), Equal.cong(List<&2, U32>, List<&2, U32>, l => T.app(l, R.bytes(Rt)), R.bytes(MB), MB, eMB), Equal.cong(List<&2, U32>, List<&2, U32>, l => T.app(MB, l), R.bytes(Rt), Rt, ARB(t, okt))))

# the tgz law from the gzip law's instance hg
def TGZu(+level: U32, +crc: U32, +c: List<&2, Md>, -bs: List<&1, List<&2, U32>>, +same: {R.all_bytes(bs) == T.archive(mup(c)) : List<&2, U32>}, +mok: {T.members_ok(mup(c)) == True{} : Bool}, +big: {R.large(T.archive(mup(c))) == True{} : Bool}, +hg: {R.gunzip(R.gz_stream(level, crc, bs, R.len(R.all_bytes(bs)))) == R.bytes(R.all_bytes(bs)) : List<&2, U32>}) -> {T.unarchive(R.gunzip(R.gz_stream(level, crc, bs, R.len(T.archive(mup(c)))))) == mup(c) : List<&1, T.Member>}:
  +XA = T.archive(mup(c))
  +e1 = Equal.trans(List<&2, U32>, R.gunzip(R.gz_stream(level, crc, bs, R.len(XA))), R.gunzip(R.gz_stream(level, crc, bs, R.len(R.all_bytes(bs)))), XA,
    Equal.cong(List<&2, U32>, List<&2, U32>, l => R.gunzip(R.gz_stream(level, crc, bs, R.len(l))), XA, R.all_bytes(bs), Equal.sym(List<&2, U32>, R.all_bytes(bs), XA, same)),
    Equal.trans(List<&2, U32>, R.gunzip(R.gz_stream(level, crc, bs, R.len(R.all_bytes(bs)))), R.bytes(R.all_bytes(bs)), XA, hg,
      Equal.trans(List<&2, U32>, R.bytes(R.all_bytes(bs)), R.bytes(XA), XA, Equal.cong(List<&2, U32>, List<&2, U32>, l => R.bytes(l), R.all_bytes(bs), XA, same), ARB(c, mok))))
  Equal.trans(List<&1, T.Member>, T.unarchive(R.gunzip(R.gz_stream(level, crc, bs, R.len(XA)))), T.unarchive(XA), mup(c),
    Equal.cong(List<&2, U32>, List<&1, T.Member>, l => T.unarchive(l), R.gunzip(R.gz_stream(level, crc, bs, R.len(XA))), XA, e1),
    TARu(c, mok, big))

def TGZ(+level: U32, +crc: U32, -ms: List<&1, T.Member>, r: Sigma<&2, &2, List<&2, Md>, c => {mup(c) == ms : List<&1, T.Member>}>, -bs: List<&1, List<&2, U32>>, +same: {R.all_bytes(bs) == T.archive(ms) : List<&2, U32>}, +mok: {T.members_ok(ms) == True{} : Bool}, +big: {R.large(T.archive(ms)) == True{} : Bool}, +hg: {R.gunzip(R.gz_stream(level, crc, bs, R.len(R.all_bytes(bs)))) == R.bytes(R.all_bytes(bs)) : List<&2, U32>}) -> {T.unarchive(R.gunzip(R.gz_stream(level, crc, bs, R.len(T.archive(ms))))) == ms : List<&1, T.Member>}:
  match r:
    case (+c, +ec):
      +same2 = Equal.trans(List<&2, U32>, R.all_bytes(bs), T.archive(ms), T.archive(mup(c)), same, Equal.cong(List<&1, T.Member>, List<&2, U32>, l => T.archive(l), ms, mup(c), Equal.sym(List<&1, T.Member>, mup(c), ms, ec)))
      +mok2 = Equal.trans(Bool, T.members_ok(mup(c)), T.members_ok(ms), True{}, Equal.cong(List<&1, T.Member>, Bool, l => T.members_ok(l), mup(c), ms, ec), mok)
      +big2 = Equal.trans(Bool, R.large(T.archive(mup(c))), R.large(T.archive(ms)), True{}, Equal.cong(List<&1, T.Member>, Bool, l => R.large(T.archive(l)), mup(c), ms, ec), big)
      Equal.trans(List<&1, T.Member>, T.unarchive(R.gunzip(R.gz_stream(level, crc, bs, R.len(T.archive(ms))))), T.unarchive(R.gunzip(R.gz_stream(level, crc, bs, R.len(T.archive(mup(c)))))), ms,
        Equal.sym(List<&1, T.Member>, T.unarchive(R.gunzip(R.gz_stream(level, crc, bs, R.len(T.archive(mup(c)))))), T.unarchive(R.gunzip(R.gz_stream(level, crc, bs, R.len(T.archive(ms))))), Equal.cong(List<&1, T.Member>, List<&1, T.Member>, l => T.unarchive(R.gunzip(R.gz_stream(level, crc, bs, R.len(T.archive(l))))), mup(c), ms, ec)),
        Equal.trans(List<&1, T.Member>, T.unarchive(R.gunzip(R.gz_stream(level, crc, bs, R.len(T.archive(mup(c)))))), mup(c), ms, TGZu(level, crc, c, bs, same2, mok2, big2, hg), ec))
