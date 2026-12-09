# tar laws, part 5: header_at on the packed archive (HDRM for a member's
# header, HDR0 for the trailer), hdr_step (STEPM), walk_go over the
# members (WALK), and the laws: TARd (unarchive(archive(ms)) == ms at
# pack_sized's depth Lk.DZ, K = 29 as for gzip) and TGZ (through the
# gzip law). Md is a Data copy of a member, so that the members can be
# used more than once (MDUP, as stl4's DUP for batches).
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ./tar1.bend as T1
import ./tar2.bend as T2
import ./tar3.bend as T3
import ./tar4.bend as T4
import ../tar.bend as T
import ../ustar.bend as Ustar
import ../../byte-words/words.bend as Words
import ../../byte-words/words.bend as UW
import ../../byte-words/lists.bend as BL
import ../../proof-kit/nat.bend as Nt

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

def sh(k: Nat, +L: Nat, +i: Nat) -> {Nat.add(k, Nat.add(L, i)) == Nat.add(L, Nat.add(k, i)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+q):
      Equal.trans(Nat, 1n+Nat.add(q, Nat.add(L, i)), 1n+Nat.add(L, Nat.add(q, i)), Nat.add(L, 1n+Nat.add(q, i)),
        Equal.cong(Nat, Nat, z => 1n+z, Nat.add(q, Nat.add(L, i)), Nat.add(L, Nat.add(q, i)), sh(q, L, i)),
        Equal.sym(Nat, Nat.add(L, 1n+Nat.add(q, i)), 1n+Nat.add(L, Nat.add(q, i)), Arr.C4.Nat.add_succ(L, Nat.add(q, i))))

def dd.lt(+X: Nat, +Y: Nat, +h: {Nat.is_lt(Nat.double(Nat.double(X)), Nat.double(Nat.double(Y))) == True{} : Bool}) -> {Nat.is_lt(X, Y) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(X, Y), Nat.is_lt(Nat.double(Nat.double(X)), Nat.double(Nat.double(Y))), True{},
    Equal.sym(Bool, Nat.is_lt(Nat.double(Nat.double(X)), Nat.double(Nat.double(Y))), Nat.is_lt(X, Y),
      Equal.trans(Bool, Nat.is_lt(Nat.double(Nat.double(X)), Nat.double(Nat.double(Y))), Nat.is_lt(Nat.double(X), Nat.double(Y)), Nat.is_lt(X, Y), Arr.BP.dbl.lt(Nat.double(X), Nat.double(Y)), Arr.BP.dbl.lt(X, Y))),
    h)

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
  uge((off + 512 : U32), (n + 1 : U32), Nt.lt.sub(U32.to_nat((off + 512 : U32)), Nat.add(L, 512n), U32.to_nat((n + 1 : U32)), Lk.uadd(d, h2, off, 512, L, 512n, hoff, {==}, Nt.ltB(Nat.add(L, 512n), N, Lk.Bd(d), hM, Pk.lt.pred(N, Lk.Bd(d), hN))),
    Nt.lt.sub2(Nat.add(L, 512n), U32.to_nat((n + 1 : U32)), 1n+N, Lk.succ.ok(d, h2, n, N, hn, hN), hM)))

# off >> 2 is the word index
def qoff(+off: U32, +L: Nat, +Q: Nat, +hoff: {U32.to_nat(off) == L : Nat}, +hQ: {Nat.double(Nat.double(Q)) == L : Nat}) -> {U32.to_nat((off >> 2n : U32)) == Q : Nat}:
  Equal.trans(Nat, U32.to_nat(U32.shrn(off, 2n)), Pk.q4(U32.to_nat(off)), Q, Pk.idx.q(off),
    Equal.trans(Nat, Pk.q4(U32.to_nat(off)), Pk.q4(Nat.double(Nat.double(Q))), Q, Equal.cong(Nat, Nat, z => Pk.q4(z), U32.to_nat(off), Nat.double(Nat.double(Q)), Equal.trans(Nat, U32.to_nat(off), L, Nat.double(Nat.double(Q)), hoff, Equal.sym(Nat, Nat.double(Nat.double(Q)), L, hQ))), Pk.q4.c0(Q)))

# the header's 128 words fit
def hzb(+d: Nat, +L: Nat, +Q: Nat, +hQ: {Nat.double(Nat.double(Q)) == L : Nat}, +hB: {Nat.is_lt(Nat.add(L, 512n), Lk.Bd(d)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Q, 128n), Arr.AR.P2(d)) == True{} : Bool}:
  dd.lt(Nat.add(Q, 128n), Arr.AR.P2(d), Nt.lt.sub(Nat.double(Nat.double(Nat.add(Q, 128n))), Nat.add(L, 512n), Lk.Bd(d),
    Equal.trans(Nat, Nat.double(Nat.double(Nat.add(Q, 128n))), Nat.add(Nat.double(Nat.double(Q)), 512n), Nat.add(L, 512n), Nt.DDA(Q, 128n), Equal.cong(Nat, Nat, z => Nat.add(z, 512n), Nat.double(Nat.double(Q)), L, hQ)), hB))

# Lists
# -----

def app.sb(+S1: String, +S2: String, +W: List<&2, U32>) -> {BL.app(BL.str_bytes(String.append(S1, S2)), W) == BL.app(BL.str_bytes(S1), BL.app(BL.str_bytes(S2), W)) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, BL.app(BL.str_bytes(String.append(S1, S2)), W), BL.app(BL.app(BL.str_bytes(S1), BL.str_bytes(S2)), W), BL.app(BL.str_bytes(S1), BL.app(BL.str_bytes(S2), W)),
    Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(l, W), BL.str_bytes(String.append(S1, S2)), BL.app(BL.str_bytes(S1), BL.str_bytes(S2)), Lk.sb.app(S1, S2)),
    Lk.app.assoc(BL.str_bytes(S1), BL.str_bytes(S2), W))

def lsbF(+name: String, +hl: {Nat.is_lt(String.length(name), 101n) == True{} : Bool}) -> {Pk.lenn(BL.str_bytes(Ustar.field(100, name))) == 100n : Nat}:
  Equal.trans(Nat, Pk.lenn(BL.str_bytes(Ustar.field(100, name))), String.length(Ustar.field(100, name)), 100n, Lk.lenn.sb(Ustar.field(100, name)), T1.F.len(name, hl))

# a header's 512 bytes
def LHB(+name: String, +sz: U32, +hl: {Nat.is_lt(String.length(name), 101n) == True{} : Bool}) -> {Pk.lenn(BL.str_bytes(Ustar.header(name, sz))) == 512n : Nat}:
  +H = T1.HT(Ustar.field(100, name), sz)
  Equal.trans(Nat, Pk.lenn(BL.str_bytes(Ustar.header(name, sz))), Pk.lenn(BL.str_bytes(String.append(Ustar.field(100, name), H))), 512n, Equal.cong(String, Nat, s => Pk.lenn(BL.str_bytes(s)), Ustar.header(name, sz), String.append(Ustar.field(100, name), H), T1.HEQ(name, sz, hl)),
    Equal.trans(Nat, Pk.lenn(BL.str_bytes(String.append(Ustar.field(100, name), H))), Pk.lenn(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.str_bytes(H))), 512n, Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), BL.str_bytes(String.append(Ustar.field(100, name), H)), BL.app(BL.str_bytes(Ustar.field(100, name)), BL.str_bytes(H)), Lk.sb.app(Ustar.field(100, name), H)),
      Equal.trans(Nat, Pk.lenn(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.str_bytes(H))), Nat.add(Pk.lenn(BL.str_bytes(Ustar.field(100, name))), Pk.lenn(BL.str_bytes(H))), 512n, Lk.lenn.app(BL.str_bytes(Ustar.field(100, name)), BL.str_bytes(H)),
        Equal.trans(Nat, Nat.add(Pk.lenn(BL.str_bytes(Ustar.field(100, name))), Pk.lenn(BL.str_bytes(H))), Nat.add(100n, Pk.lenn(BL.str_bytes(H))), 512n, Equal.cong(Nat, Nat, z => Nat.add(z, Pk.lenn(BL.str_bytes(H))), Pk.lenn(BL.str_bytes(Ustar.field(100, name))), 100n, lsbF(name, hl)),
          Equal.cong(Nat, Nat, z => Nat.add(100n, z), Pk.lenn(BL.str_bytes(H)), 412n, T1.HT.len(Ustar.field(100, name), sz))))))

# Reads at the list level
# -----------------------

def SPXh(+xs: List<&2, U32>, +pre: List<&2, U32>, +Z: List<&2, U32>, +hx: {xs == BL.app(pre, Z) : List<&2, U32>}, +i: Nat) -> {Pk.Sp(Lk.rev_onto(xs, []), Nat.add(Pk.lenn(pre), i)) == Lk.at(Z, i) : U32}:
  Equal.trans(U32, Pk.Sp(Lk.rev_onto(xs, []), Nat.add(Pk.lenn(pre), i)), Pk.Sp(Lk.rev_onto(BL.app(pre, Z), []), Nat.add(Pk.lenn(pre), i)), Lk.at(Z, i),
    Equal.cong(List<&2, U32>, U32, l => Pk.Sp(Lk.rev_onto(l, []), Nat.add(Pk.lenn(pre), i)), xs, BL.app(pre, Z), hx),
    Lk.SPX(pre, Z, i))

def BYT(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +Z: List<&2, U32>, +hx: {xs == BL.app(pre, Z) : List<&2, U32>}, +i: Nat, +hq: {Nat.is_lt(Pk.q4(Nat.add(Pk.lenn(pre), i)), Arr.AR.P2(d)) == True{} : Bool}) -> {Pk.M.byte(d, Pk.packr(d, Lk.rev_onto(xs, [])), Nat.add(Pk.lenn(pre), i)) == Lk.at(Z, i) : U32}:
  Equal.trans(U32, Pk.M.byte(d, Pk.packr(d, Lk.rev_onto(xs, [])), Nat.add(Pk.lenn(pre), i)), Pk.Sp(Lk.rev_onto(xs, []), Nat.add(Pk.lenn(pre), i)), Lk.at(Z, i), Pk.Read(d, Lk.rev_onto(xs, []), Nat.add(Pk.lenn(pre), i), hq, hl), SPXh(xs, pre, Z, hx, i))

# The trailer
# -----------

# byte r of a word in the zeros
def wzr(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +K: Nat, +hx: {xs == BL.app(pre, BL.zeros(K)) : List<&2, U32>}, +Q: Nat, +i: Nat, +hQ: {Nat.double(Nat.double(Q)) == Nat.add(Pk.lenn(pre), i) : Nat}, +hq: {Nat.is_lt(Q, Arr.AR.P2(d)) == True{} : Bool}, +r: Nat, +eq4: {Pk.q4(Nat.add(r, Nat.double(Nat.double(Q)))) == Q : Nat}, +er4: {Pk.r4(Nat.add(r, Nat.double(Nat.double(Q)))) == r : Nat}) -> {U32.and(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, Lk.rev_onto(xs, [])), Q), U32.to_nat(U32.shln(Pk.c4(r), 3n))), 255) == 0 : U32}:
  +k = Nat.add(r, Nat.double(Nat.double(Q)))
  +L = Pk.lenn(pre)
  +j = Nat.add(r, i)
  +pos = Equal.trans(Nat, k, Nat.add(r, Nat.add(L, i)), Nat.add(L, j), Equal.cong(Nat, Nat, z => Nat.add(r, z), Nat.double(Nat.double(Q)), Nat.add(L, i), hQ), sh(r, L, i))
  +hq4 = Nt.lt.sub(Pk.q4(Nat.add(L, j)), Q, Arr.AR.P2(d), Equal.trans(Nat, Pk.q4(Nat.add(L, j)), Pk.q4(k), Q, Equal.cong(Nat, Nat, z => Pk.q4(z), Nat.add(L, j), k, Equal.sym(Nat, k, Nat.add(L, j), pos)), eq4), hq)
  Equal.trans(U32, U32.and(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, Lk.rev_onto(xs, [])), Q), U32.to_nat(U32.shln(Pk.c4(r), 3n))), 255), Pk.M.byte(d, Pk.packr(d, Lk.rev_onto(xs, [])), k), 0, Equal.sym(U32, Pk.M.byte(d, Pk.packr(d, Lk.rev_onto(xs, [])), k), U32.and(U32.shrn(Arr.AR.A.at(d, Pk.packr(d, Lk.rev_onto(xs, [])), Q), U32.to_nat(U32.shln(Pk.c4(r), 3n))), 255), T4.mb.eq(d, Pk.packr(d, Lk.rev_onto(xs, [])), k, Q, r, eq4, er4)),
    Equal.trans(U32, Pk.M.byte(d, Pk.packr(d, Lk.rev_onto(xs, [])), k), Pk.M.byte(d, Pk.packr(d, Lk.rev_onto(xs, [])), Nat.add(L, j)), 0, Equal.cong(Nat, U32, z => Pk.M.byte(d, Pk.packr(d, Lk.rev_onto(xs, [])), z), k, Nat.add(L, j), pos),
      Equal.trans(U32, Pk.M.byte(d, Pk.packr(d, Lk.rev_onto(xs, [])), Nat.add(L, j)), Lk.at(BL.zeros(K), j), 0, BYT(d, hd, h2, xs, hl, pre, BL.zeros(K), hx, j, hq4), T3.at.zeros(K, j))))

# a word in the zeros is zero
def WZ(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +K: Nat, +hx: {xs == BL.app(pre, BL.zeros(K)) : List<&2, U32>}, +Q: Nat, +i: Nat, +hQ: {Nat.double(Nat.double(Q)) == Nat.add(Pk.lenn(pre), i) : Nat}, +hq: {Nat.is_lt(Q, Arr.AR.P2(d)) == True{} : Bool}) -> {Arr.AR.A.at(d, Pk.packr(d, Lk.rev_onto(xs, [])), Q) == 0 : U32}:
  T4.WZ4(Arr.AR.A.at(d, Pk.packr(d, Lk.rev_onto(xs, [])), Q),
    wzr(d, hd, h2, xs, hl, pre, K, hx, Q, i, hQ, hq, 0n, Pk.q4.c0(Q), Pk.r4.c0(Q)),
    wzr(d, hd, h2, xs, hl, pre, K, hx, Q, i, hQ, hq, 1n, Pk.q4.c1(Q), Pk.r4.c1(Q)),
    wzr(d, hd, h2, xs, hl, pre, K, hx, Q, i, hQ, hq, 2n, Pk.q4.c2(Q), Pk.r4.c2(Q)),
    wzr(d, hd, h2, xs, hl, pre, K, hx, Q, i, hQ, hq, 3n, Pk.q4.c3(Q), Pk.r4.c3(Q)))

# hz_loop over zeros stays True
def HZ.t(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +K: Nat, +hx: {xs == BL.app(pre, BL.zeros(K)) : List<&2, U32>}, k: Nat, +Q: Nat, +i: Nat, +hQ: {Nat.double(Nat.double(Q)) == Nat.add(Pk.lenn(pre), i) : Nat}, +hb: {Nat.is_lt(Nat.add(Q, k), Arr.AR.P2(d)) == True{} : Bool}) -> {T4.HZm(d, Pk.packr(d, Lk.rev_onto(xs, [])), k, True{}, Q) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +hq = Nt.ab.p(Q, p, Arr.AR.P2(d), hb)
      +hQ2 = Equal.trans(Nat, Nat.double(Nat.double(1n+Q)), Nat.add(4n, Nat.add(Pk.lenn(pre), i)), Nat.add(Pk.lenn(pre), Nat.add(4n, i)), Equal.cong(Nat, Nat, z => Nat.add(4n, z), Nat.double(Nat.double(Q)), Nat.add(Pk.lenn(pre), i), hQ), sh(4n, Pk.lenn(pre), i))
      %Equal.sym(U32, Arr.AR.A.at(d, Pk.packr(d, Lk.rev_onto(xs, [])), Q), 0, WZ(d, hd, h2, xs, hl, pre, K, hx, Q, i, hQ, hq)) : {T4.HZm(d, Pk.packr(d, Lk.rev_onto(xs, [])), p, Bool.and(True{}, U32.is_eq(_, 0)), 1n+Q) == True{} : Bool}
      HZ.t(d, hd, h2, xs, hl, pre, K, hx, p, 1n+Q, Nat.add(4n, i), hQ2, Nt.ab.lt(Q, p, Arr.AR.P2(d), hb))

# the trailer reads as the end
def HDR0(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +hx: {xs == BL.app(pre, BL.zeros(1024n)) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +Q: Nat, +hQ: {Nat.double(Nat.double(Q)) == Pk.lenn(pre) : Nat}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}) -> {Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}, 0, 0, off, True{}} : Ustar.Hdr}:
  +L = Pk.lenn(pre)
  +e = Equal.trans(Nat, 1n+Pk.lenn(xs), 1n+Nat.add(L, 1024n), Nat.add(L, 1n+1024n),
    Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(xs), Nat.add(L, 1024n), Equal.trans(Nat, Pk.lenn(xs), Nat.add(L, Pk.lenn(BL.zeros(1024n))), Nat.add(L, 1024n), Lk.lenx(xs, pre, BL.zeros(1024n), hx), Equal.cong(Nat, Nat, z => Nat.add(L, z), Pk.lenn(BL.zeros(1024n)), 1024n, Lk.lenn.zeros(1024n)))),
    Equal.sym(Nat, Nat.add(L, 1n+1024n), 1n+Nat.add(L, 1024n), Arr.C4.Nat.add_succ(L, 1024n)))
  +hM = Nt.lt.sub2(Nat.add(L, 512n), 1n+Pk.lenn(xs), Nat.add(L, 1n+1024n), e, Nt.lt.addl(L, 512n, 1n+1024n, {==}))
  +hB = Nt.ltB(Nat.add(L, 512n), Pk.lenn(xs), Lk.Bd(d), hM, Pk.lt.pred(Pk.lenn(xs), Lk.Bd(d), hN))
  +hQ0 = Equal.trans(Nat, Nat.double(Nat.double(Q)), L, Nat.add(L, 0n), hQ, Equal.sym(Nat, Nat.add(L, 0n), L, Arr.C4.Nat.add_zero(L)))
  %Equal.sym(Bool, U32.is_ge((off + 512 : U32), (n + 1 : U32)), False{}, geb(d, h2, off, n, L, Pk.lenn(xs), hoff, hn, hN, hM)) : {Ustar.hdr_go(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, _) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}, 0, 0, off, True{}} : Ustar.Hdr}
  %Equal.sym(Ustar.Hz, Ustar.hz_loop(128n, Ustar.Hz{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), True{}}, (off >> 2n : U32)), Ustar.Hz{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), T4.HZm(d, Pk.packr(d, Lk.rev_onto(xs, [])), 128n, True{}, Q)}, T4.HZL(d, hd, h2, Lk.rev_onto(xs, []), 128n, True{}, (off >> 2n : U32), Q, qoff(off, L, Q, hoff, hQ), hzb(d, L, Q, hQ, hB))) : {Ustar.hdr_live(Ustar.hz_of(_), off) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}, 0, 0, off, True{}} : Ustar.Hdr}
  %Equal.sym(Bool, T4.HZm(d, Pk.packr(d, Lk.rev_onto(xs, [])), 128n, True{}, Q), True{}, HZ.t(d, hd, h2, xs, hl, pre, 1024n, hx, 128n, Q, 0n, hQ0, hzb(d, L, Q, hQ, hB))) : {Ustar.hdr_live(Ustar.hz_of(Ustar.Hz{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), _}), off) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}, 0, 0, off, True{}} : Ustar.Hdr}
  {==}

# A member's header
# -----------------

def E.name.t(+c: U32, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +name: String, +sz: U32, +W: List<&2, U32>, +hx: {xs == BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +hs: {T.str_ok(name, 0) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(Pk.lenn(pre), 100n), Lk.Bd(d)) == True{} : Bool}) -> {Ustar.bytes_str(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, 100) == (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Ustar.field(100, name)) : Array<U32> & String}:
  +L = Pk.lenn(pre)
  +hln = T1.name.len(name, hs)
  +Y = BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)
  +cokF = Equal.trans(Bool, BL.chars_ok(Ustar.field(100, name)), BL.chars_ok(String.append(name, Ustar.sfill(T1.fsn(name), 0, SNil{}))), True{}, Equal.cong(String, Bool, s => BL.chars_ok(s), Ustar.field(100, name), String.append(name, Ustar.sfill(T1.fsn(name), 0, SNil{})), T1.FLD(name, hln)), T2.cok.F(name, hs))
  +e1 = T4.HSL(d, hd, h2, Lk.rev_onto(xs, []), hl, 100n, L, SNil{}, off, hoff, hb)
  +e2 = Equal.trans(String, T3.RSp(Lk.rev_onto(xs, []), 100n, L, SNil{}), T3.RSp(Lk.rev_onto(BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))), []), 100n, L, SNil{}), Ustar.srev(Ustar.field(100, name), SNil{}),
    Equal.cong(List<&2, U32>, String, l => T3.RSp(Lk.rev_onto(l, []), 100n, L, SNil{}), xs, BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))), hx),
    Equal.trans(String, T3.RSp(Lk.rev_onto(BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))), []), 100n, L, SNil{}), T3.RSp(Lk.rev_onto(BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))), []), 100n, Nat.add(L, 0n), SNil{}), Ustar.srev(Ustar.field(100, name), SNil{}),
      Equal.cong(Nat, String, P => T3.RSp(Lk.rev_onto(BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))), []), 100n, P, SNil{}), L, Nat.add(L, 0n), Equal.sym(Nat, Nat.add(L, 0n), L, Arr.C4.Nat.add_zero(L))),
      Equal.trans(String, T3.RSp(Lk.rev_onto(BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))), []), 100n, Nat.add(L, 0n), SNil{}), T3.RSi(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), 100n, 0n, SNil{}), Ustar.srev(Ustar.field(100, name), SNil{}), T3.RSE(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), 100n, 0n, SNil{}),
        Equal.trans(String, T3.RSi(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), 100n, 0n, SNil{}), T3.RSi(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), String.length(Ustar.field(100, name)), 0n, SNil{}), Ustar.srev(Ustar.field(100, name), SNil{}),
          Equal.cong(Nat, String, k => T3.RSi(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), k, 0n, SNil{}), 100n, String.length(Ustar.field(100, name)), Equal.sym(Nat, String.length(Ustar.field(100, name)), 100n, T1.F.len(name, hln))),
          T3.RSs(Ustar.field(100, name), Y, SNil{}, cokF)))))
  Equal.trans(Array<U32> & String, Ustar.hs_of(Ustar.hs_loop(100n, Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}}, off)), Ustar.hs_of(Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Ustar.srev(Ustar.field(100, name), SNil{})}), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Ustar.field(100, name)),
    Equal.cong(Ustar.Hs2, Array<U32> & String, h => Ustar.hs_of(h), Ustar.hs_loop(100n, Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}}, off), Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Ustar.srev(Ustar.field(100, name), SNil{})},
      Equal.trans(Ustar.Hs2, Ustar.hs_loop(100n, Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}}, off), Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), T3.RSp(Lk.rev_onto(xs, []), 100n, L, SNil{})}, Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Ustar.srev(Ustar.field(100, name), SNil{})}, e1,
        Equal.cong(String, Ustar.Hs2, s => Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), s}, T3.RSp(Lk.rev_onto(xs, []), 100n, L, SNil{}), Ustar.srev(Ustar.field(100, name), SNil{}), e2))),
    Equal.cong(String, Array<U32> & String, s => (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), s), Ustar.srev(Ustar.srev(Ustar.field(100, name), SNil{}), SNil{}), Ustar.field(100, name), T3.srev2(Ustar.field(100, name))))

# the size field, 24 bytes into the tail
def RSHT.t(+c: U32, +F: String, +sz: U32, +W: List<&2, U32>) -> {T3.RSi(BL.app(BL.str_bytes(T1.HTt(c, F, sz)), W), 12n, 24n, SNil{}) == Ustar.srev(Ustar.octal(11n, sz, "\0"), SNil{}) : String}:
  +O = Ustar.octal(11n, sz, "\0")
  +M2 = String.append(Ustar.stake(12n, T1.C2t(c)), String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c))))
  +R1 = String.append(O, M2)
  +Z1 = BL.app(BL.str_bytes(T1.C1()), BL.app(BL.str_bytes(R1), W))
  +Z2 = BL.app(BL.str_bytes(O), BL.app(BL.str_bytes(M2), W))
  Equal.trans(String, T3.RSi(BL.app(BL.str_bytes(T1.HTt(c, F, sz)), W), 12n, 24n, SNil{}), T3.RSi(Z1, 12n, 24n, SNil{}), Ustar.srev(O, SNil{}),
    Equal.cong(List<&2, U32>, String, l => T3.RSi(l, 12n, 24n, SNil{}), BL.app(BL.str_bytes(String.append(T1.C1(), R1)), W), Z1, app.sb(T1.C1(), R1, W)),
    Equal.trans(String, T3.RSi(Z1, 12n, 24n, SNil{}), T3.RSi(Z1, 12n, Nat.add(Pk.lenn(BL.str_bytes(T1.C1())), 0n), SNil{}), Ustar.srev(O, SNil{}),
      Equal.cong(Nat, String, i => T3.RSi(Z1, 12n, i, SNil{}), 24n, Nat.add(Pk.lenn(BL.str_bytes(T1.C1())), 0n), {==}),
      Equal.trans(String, T3.RSi(Z1, 12n, Nat.add(Pk.lenn(BL.str_bytes(T1.C1())), 0n), SNil{}), T3.RSi(BL.app(BL.str_bytes(R1), W), 12n, 0n, SNil{}), Ustar.srev(O, SNil{}),
        T3.RSi.app(BL.str_bytes(T1.C1()), BL.app(BL.str_bytes(R1), W), 12n, 0n, SNil{}),
        Equal.trans(String, T3.RSi(BL.app(BL.str_bytes(R1), W), 12n, 0n, SNil{}), T3.RSi(Z2, 12n, 0n, SNil{}), Ustar.srev(O, SNil{}),
          Equal.cong(List<&2, U32>, String, l => T3.RSi(l, 12n, 0n, SNil{}), BL.app(BL.str_bytes(R1), W), Z2, app.sb(O, M2, W)),
          Equal.trans(String, T3.RSi(Z2, 12n, 0n, SNil{}), T3.RSi(Z2, String.length(O), 0n, SNil{}), Ustar.srev(O, SNil{}),
            Equal.cong(Nat, String, k => T3.RSi(Z2, k, 0n, SNil{}), 12n, String.length(O), {==}),
            T3.RSs(O, BL.app(BL.str_bytes(M2), W), SNil{}, T2.cok.oct(11n, sz, "\0", {==})))))))

def E.size.t(+c: U32, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +name: String, +sz: U32, +W: List<&2, U32>, +hx: {xs == BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +hs: {T.str_ok(name, 0) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(Nat.add(Pk.lenn(pre), 124n), 12n), Lk.Bd(d)) == True{} : Bool}, +hb2: {Nat.is_lt(Nat.add(Pk.lenn(pre), 124n), Lk.Bd(d)) == True{} : Bool}) -> {Ustar.bytes_str(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), (off + 124 : U32), 12) == (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Ustar.octal(11n, sz, "\0")) : Array<U32> & String}:
  +L = Pk.lenn(pre)
  +hln = T1.name.len(name, hs)
  +O = Ustar.octal(11n, sz, "\0")
  +Y = BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)
  +P = Nat.add(L, 124n)
  +hj = Lk.uadd(d, h2, off, 124, L, 124n, hoff, {==}, hb2)
  +e1 = T4.HSL(d, hd, h2, Lk.rev_onto(xs, []), hl, 12n, P, SNil{}, (off + 124 : U32), hj, hb)
  +e2 = Equal.trans(String, T3.RSp(Lk.rev_onto(xs, []), 12n, P, SNil{}), T3.RSp(Lk.rev_onto(BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))), []), 12n, P, SNil{}), Ustar.srev(O, SNil{}),
    Equal.cong(List<&2, U32>, String, l => T3.RSp(Lk.rev_onto(l, []), 12n, P, SNil{}), xs, BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))), hx),
    Equal.trans(String, T3.RSp(Lk.rev_onto(BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))), []), 12n, P, SNil{}), T3.RSi(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), 12n, 124n, SNil{}), Ustar.srev(O, SNil{}), T3.RSE(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), 12n, 124n, SNil{}),
      Equal.trans(String, T3.RSi(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), 12n, 124n, SNil{}), T3.RSi(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), 12n, Nat.add(Pk.lenn(BL.str_bytes(Ustar.field(100, name))), 24n), SNil{}), Ustar.srev(O, SNil{}),
        Equal.cong(Nat, String, i => T3.RSi(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), 12n, i, SNil{}), 124n, Nat.add(Pk.lenn(BL.str_bytes(Ustar.field(100, name))), 24n), Equal.sym(Nat, Nat.add(Pk.lenn(BL.str_bytes(Ustar.field(100, name))), 24n), 124n, Equal.cong(Nat, Nat, z => Nat.add(z, 24n), Pk.lenn(BL.str_bytes(Ustar.field(100, name))), 100n, lsbF(name, hln)))),
        Equal.trans(String, T3.RSi(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), 12n, Nat.add(Pk.lenn(BL.str_bytes(Ustar.field(100, name))), 24n), SNil{}), T3.RSi(Y, 12n, 24n, SNil{}), Ustar.srev(O, SNil{}), T3.RSi.app(BL.str_bytes(Ustar.field(100, name)), Y, 12n, 24n, SNil{}),
          RSHT.t(c, Ustar.field(100, name), sz, W)))))
  Equal.trans(Array<U32> & String, Ustar.hs_of(Ustar.hs_loop(12n, Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}}, (off + 124 : U32))), Ustar.hs_of(Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Ustar.srev(O, SNil{})}), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), O),
    Equal.cong(Ustar.Hs2, Array<U32> & String, h => Ustar.hs_of(h), Ustar.hs_loop(12n, Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}}, (off + 124 : U32)), Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Ustar.srev(O, SNil{})},
      Equal.trans(Ustar.Hs2, Ustar.hs_loop(12n, Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}}, (off + 124 : U32)), Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), T3.RSp(Lk.rev_onto(xs, []), 12n, P, SNil{})}, Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Ustar.srev(O, SNil{})}, e1,
        Equal.cong(String, Ustar.Hs2, s => Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), s}, T3.RSp(Lk.rev_onto(xs, []), 12n, P, SNil{}), Ustar.srev(O, SNil{}), e2))),
    Equal.cong(String, Array<U32> & String, s => (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), s), Ustar.srev(Ustar.srev(O, SNil{}), SNil{}), O, T3.srev2(O)))

def E.kind.t(+c: U32, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +name: String, +sz: U32, +W: List<&2, U32>, +hx: {xs == BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +hs: {T.str_ok(name, 0) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(Pk.lenn(pre), 156n), Lk.Bd(d)) == True{} : Bool}) -> {UW.byte_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), (off + 156 : U32)) == (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), U32.and(c, 255)) : Array<U32> & U32}:
  +L = Pk.lenn(pre)
  +hln = T1.name.len(name, hs)
  +Y = BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)
  +hj = Lk.uadd(d, h2, off, 156, L, 156n, hoff, {==}, hb)
  +e = Equal.trans(U32, Pk.Sp(Lk.rev_onto(xs, []), Nat.add(L, 156n)), Lk.at(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), 156n), U32.and(c, 255), SPXh(xs, pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), hx, 156n),
    Equal.trans(U32, Lk.at(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), 156n), Lk.at(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), Nat.add(Pk.lenn(BL.str_bytes(Ustar.field(100, name))), 56n)), U32.and(c, 255),
      Equal.cong(Nat, U32, i => Lk.at(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), i), 156n, Nat.add(Pk.lenn(BL.str_bytes(Ustar.field(100, name))), 56n), Equal.sym(Nat, Nat.add(Pk.lenn(BL.str_bytes(Ustar.field(100, name))), 56n), 156n, Equal.cong(Nat, Nat, z => Nat.add(z, 56n), Pk.lenn(BL.str_bytes(Ustar.field(100, name))), 100n, lsbF(name, hln)))),
      Equal.trans(U32, Lk.at(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), Nat.add(Pk.lenn(BL.str_bytes(Ustar.field(100, name))), 56n)), Lk.at(Y, 56n), U32.and(c, 255), T3.at.app(BL.str_bytes(Ustar.field(100, name)), Y, 56n), T3.K56t(c, Ustar.field(100, name), sz, W))))
  Equal.trans(Array<U32> & U32, UW.byte_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), (off + 156 : U32)), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Pk.Sp(Lk.rev_onto(xs, []), Nat.add(L, 156n))), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), U32.and(c, 255)), T4.RDU(d, hd, Lk.rev_onto(xs, []), hl, (off + 156 : U32), Nat.add(L, 156n), hj, hb),
    Equal.cong(U32, Array<U32> & U32, z => (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), z), Pk.Sp(Lk.rev_onto(xs, []), Nat.add(L, 156n)), U32.and(c, 255), e))

# the word holding byte 100 (the mode's first digit) is not zero
def HW.t(+c: U32, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +name: String, +sz: U32, +W: List<&2, U32>, +hx: {xs == BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))) : List<&2, U32>}, +hs: {T.str_ok(name, 0) == True{} : Bool}, +Q: Nat, +hQ: {Nat.double(Nat.double(Q)) == Pk.lenn(pre) : Nat}, +hb: {Nat.is_lt(Nat.add(Pk.lenn(pre), 100n), Lk.Bd(d)) == True{} : Bool}) -> {U32.is_eq(Arr.AR.A.at(d, Pk.packr(d, Lk.rev_onto(xs, [])), Nat.add(Q, 25n)), 0) == False{} : Bool}:
  +L = Pk.lenn(pre)
  +hln = T1.name.len(name, hs)
  +Y = BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)
  +X = Nat.add(Q, 25n)
  +V = Arr.AR.A.at(d, Pk.packr(d, Lk.rev_onto(xs, [])), X)
  +pos = Equal.trans(Nat, Nat.double(Nat.double(X)), Nat.add(Nat.double(Nat.double(Q)), 100n), Nat.add(L, 100n), Nt.DDA(Q, 25n), Equal.cong(Nat, Nat, z => Nat.add(z, 100n), Nat.double(Nat.double(Q)), L, hQ))
  +h48 = Equal.trans(U32, U32.and(U32.shrn(V, 0n), 255), Pk.M.byte(d, Pk.packr(d, Lk.rev_onto(xs, [])), Nat.double(Nat.double(X))), 48, Equal.sym(U32, Pk.M.byte(d, Pk.packr(d, Lk.rev_onto(xs, [])), Nat.double(Nat.double(X))), U32.and(U32.shrn(V, U32.to_nat(U32.shln(Pk.c4(0n), 3n))), 255), T4.mb.eq(d, Pk.packr(d, Lk.rev_onto(xs, [])), Nat.double(Nat.double(X)), X, 0n, Pk.q4.c0(X), Pk.r4.c0(X))),
    Equal.trans(U32, Pk.M.byte(d, Pk.packr(d, Lk.rev_onto(xs, [])), Nat.double(Nat.double(X))), Pk.M.byte(d, Pk.packr(d, Lk.rev_onto(xs, [])), Nat.add(L, 100n)), 48, Equal.cong(Nat, U32, k => Pk.M.byte(d, Pk.packr(d, Lk.rev_onto(xs, [])), k), Nat.double(Nat.double(X)), Nat.add(L, 100n), pos),
      Equal.trans(U32, Pk.M.byte(d, Pk.packr(d, Lk.rev_onto(xs, [])), Nat.add(L, 100n)), Lk.at(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), 100n), 48, BYT(d, hd, h2, xs, hl, pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), hx, 100n, Pk.q4.lt(Nat.add(L, 100n), Arr.AR.P2(d), hb)),
        Equal.trans(U32, Lk.at(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), 100n), Lk.at(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), Nat.add(Pk.lenn(BL.str_bytes(Ustar.field(100, name))), 0n)), 48,
          Equal.cong(Nat, U32, i => Lk.at(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), i), 100n, Nat.add(Pk.lenn(BL.str_bytes(Ustar.field(100, name))), 0n), Equal.sym(Nat, Nat.add(Pk.lenn(BL.str_bytes(Ustar.field(100, name))), 0n), 100n, Equal.cong(Nat, Nat, z => Nat.add(z, 0n), Pk.lenn(BL.str_bytes(Ustar.field(100, name))), 100n, lsbF(name, hln)))),
          Equal.trans(U32, Lk.at(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), Nat.add(Pk.lenn(BL.str_bytes(Ustar.field(100, name))), 0n)), Lk.at(Y, 0n), 48, T3.at.app(BL.str_bytes(Ustar.field(100, name)), Y, 0n), T3.B100t(c, Ustar.field(100, name), sz, W))))))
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
        Equal.cong(Array<U32> & U32, Ustar.Hk, r => Ustar.hk_loop(p, Ustar.hk_add(r, s), (j + 1 : U32)), UW.byte_at(Arr.AR.toArr(Pk.packr(d, rs)), j), (Arr.AR.toArr(Pk.packr(d, rs)), v), T4.RDU(d, hd, rs, hl, j, P, hj, Nt.ab.p(P, p, B, hb))),
        HKL(d, hd, h2, rs, hl, p, 1n+P, (s + v : U32), (j + 1 : U32), Lk.succ.ok(d, h2, j, P, hj, Nt.ab.s(P, p, B, hb)), Nt.ab.lt(P, p, B, hb)))

def sumI(k: Nat, +zs: List<&2, U32>, +i: Nat, +s: U32) -> U32:
  match k:
    case 0n:
      s
    case 1n+p:
      sumI(p, zs, 1n+i, (s + Lk.at(zs, i) : U32))

def SPE(k: Nat, +pre: List<&2, U32>, +zs: List<&2, U32>, +i: Nat, +s: U32) -> {sumP(k, Lk.rev_onto(BL.app(pre, zs), []), Nat.add(Pk.lenn(pre), i), s) == sumI(k, zs, i, s) : U32}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +RS = Lk.rev_onto(BL.app(pre, zs), [])
      +X = Nat.add(Pk.lenn(pre), i)
      +v = Lk.at(zs, i)
      Equal.trans(U32, sumP(p, RS, 1n+X, (s + Pk.Sp(RS, X) : U32)), sumP(p, RS, 1n+X, (s + v : U32)), sumI(p, zs, 1n+i, (s + v : U32)),
        Equal.cong(U32, U32, z => sumP(p, RS, 1n+X, (s + z : U32)), Pk.Sp(RS, X), v, Lk.SPX(pre, zs, i)),
        Equal.trans(U32, sumP(p, RS, 1n+X, (s + v : U32)), sumP(p, RS, Nat.add(Pk.lenn(pre), 1n+i), (s + v : U32)), sumI(p, zs, 1n+i, (s + v : U32)),
          Equal.cong(Nat, U32, z => sumP(p, RS, z, (s + v : U32)), 1n+X, Nat.add(Pk.lenn(pre), 1n+i), Equal.sym(Nat, Nat.add(Pk.lenn(pre), 1n+i), 1n+X, Arr.C4.Nat.add_succ(Pk.lenn(pre), i))),
          SPE(p, pre, zs, 1n+i, (s + v : U32))))

def SIA(k: Nat, +X: List<&2, U32>, +Y: List<&2, U32>, +i: Nat, +s: U32) -> {sumI(k, BL.app(X, Y), Nat.add(Pk.lenn(X), i), s) == sumI(k, Y, i, s) : U32}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +Z = BL.app(X, Y)
      +X0 = Nat.add(Pk.lenn(X), i)
      +v = Lk.at(Y, i)
      Equal.trans(U32, sumI(p, Z, 1n+X0, (s + Lk.at(Z, X0) : U32)), sumI(p, Z, 1n+X0, (s + v : U32)), sumI(p, Y, 1n+i, (s + v : U32)),
        Equal.cong(U32, U32, z => sumI(p, Z, 1n+X0, (s + z : U32)), Lk.at(Z, X0), v, T3.at.app(X, Y, i)),
        Equal.trans(U32, sumI(p, Z, 1n+X0, (s + v : U32)), sumI(p, Z, Nat.add(Pk.lenn(X), 1n+i), (s + v : U32)), sumI(p, Y, 1n+i, (s + v : U32)),
          Equal.cong(Nat, U32, z => sumI(p, Z, z, (s + v : U32)), 1n+X0, Nat.add(Pk.lenn(X), 1n+i), Equal.sym(Nat, Nat.add(Pk.lenn(X), 1n+i), 1n+X0, Arr.C4.Nat.add_succ(Pk.lenn(X), i))),
          SIA(p, X, Y, 1n+i, (s + v : U32))))

# SIA at an index j given as its value
def SIA2(+k: Nat, +X: List<&2, U32>, +Y: List<&2, U32>, +i: Nat, +j: Nat, +hj: {Nat.add(Pk.lenn(X), i) == j : Nat}, +s: U32) -> {sumI(k, BL.app(X, Y), j, s) == sumI(k, Y, i, s) : U32}:
  Equal.trans(U32, sumI(k, BL.app(X, Y), j, s), sumI(k, BL.app(X, Y), Nat.add(Pk.lenn(X), i), s), sumI(k, Y, i, s),
    Equal.cong(Nat, U32, z => sumI(k, BL.app(X, Y), z, s), j, Nat.add(Pk.lenn(X), i), Equal.sym(Nat, Nat.add(Pk.lenn(X), i), j, hj)),
    SIA(k, X, Y, i, s))

# a string's bytes summed (its characters below 256)
def SUMc(S: String, +post: List<&2, U32>, +k: Nat, +acc: U32, +h: {BL.chars_ok(S) == True{} : Bool}) -> {sumI(Nat.add(String.length(S), k), BL.app(BL.str_bytes(S), post), 0n, acc) == sumI(k, post, 0n, Ustar.ssum(S, acc)) : U32}:
  match S:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      +Z = BL.app(BL.str_bytes(t), post)
      +n = Nat.add(String.length(t), k)
      +e0 = SIA(n, [c], Z, 0n, (acc + U32.and(c, 255) : U32))
      +e1 = Equal.cong(U32, U32, x => sumI(n, Z, 0n, (acc + x : U32)), U32.and(c, 255), c, Nt.M255(c, Arr.BP.and.l(U32.is_lt(c, 256), BL.chars_ok(t), h)))
      Equal.trans(U32, sumI(n, Con{c, Z}, 1n, (acc + U32.and(c, 255) : U32)), sumI(n, Z, 0n, (acc + U32.and(c, 255) : U32)), sumI(k, post, 0n, Ustar.ssum(t, (acc + c : U32))), e0,
        Equal.trans(U32, sumI(n, Z, 0n, (acc + U32.and(c, 255) : U32)), sumI(n, Z, 0n, (acc + c : U32)), sumI(k, post, 0n, Ustar.ssum(t, (acc + c : U32))), e1,
          SUMc(t, post, k, (acc + c : U32), Arr.BP.and.r(U32.is_lt(c, 256), BL.chars_ok(t), h))))

def SSA(a: String, +b: String, +acc: U32) -> {Ustar.ssum(String.append(a, b), acc) == Ustar.ssum(b, Ustar.ssum(a, acc)) : U32}:
  match a:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      SSA(t, b, (acc + c : U32))

# the type flag's field: the mtime's 12 bytes, 8 spaces, the rest
def SC2(+c: U32, +x: U32) -> {Ustar.ssum(T1.C2t(c), x) == Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), x))) : U32}:
  {==}

def seq(s: String) -> {String.eq(s, s) == True{} : Bool}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+x}, +t}:
      Equal.trans(Bool, String.eq.go(t, t, U32.is_eq(x, x)), String.eq.go(t, t, True{}), True{},
        Equal.cong(Bool, Bool, c => String.eq.go(t, t, c), U32.is_eq(x, x), True{}, Nt.ueqr(x)), seq(t))

# The checksum steps over variables: A..D stand for the header's pieces
# (C1, the size field, the first 12 bytes of C2t, the checksum field O, the
# rest of C2t), so no conversion here evaluates them; ck.* instantiate.

# the five pieces' bytes are each piece's bytes in turn
def SPL5(+A: String, +B: String, +C: String, +O: String, +D: String, +W: List<&2, U32>) -> {BL.app(BL.str_bytes(String.append(A, String.append(B, String.append(C, String.append(O, D))))), W) == BL.app(BL.str_bytes(A), BL.app(BL.str_bytes(B), BL.app(BL.str_bytes(C), BL.app(BL.str_bytes(O), BL.app(BL.str_bytes(D), W))))) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, BL.app(BL.str_bytes(String.append(A, String.append(B, String.append(C, String.append(O, D))))), W), BL.app(BL.str_bytes(A), BL.app(BL.str_bytes(String.append(B, String.append(C, String.append(O, D)))), W)), BL.app(BL.str_bytes(A), BL.app(BL.str_bytes(B), BL.app(BL.str_bytes(C), BL.app(BL.str_bytes(O), BL.app(BL.str_bytes(D), W))))), app.sb(A, String.append(B, String.append(C, String.append(O, D))), W),
    Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(BL.str_bytes(A), l), BL.app(BL.str_bytes(String.append(B, String.append(C, String.append(O, D)))), W), BL.app(BL.str_bytes(B), BL.app(BL.str_bytes(C), BL.app(BL.str_bytes(O), BL.app(BL.str_bytes(D), W)))),
      Equal.trans(List<&2, U32>, BL.app(BL.str_bytes(String.append(B, String.append(C, String.append(O, D)))), W), BL.app(BL.str_bytes(B), BL.app(BL.str_bytes(String.append(C, String.append(O, D))), W)), BL.app(BL.str_bytes(B), BL.app(BL.str_bytes(C), BL.app(BL.str_bytes(O), BL.app(BL.str_bytes(D), W)))), app.sb(B, String.append(C, String.append(O, D)), W),
        Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(BL.str_bytes(B), l), BL.app(BL.str_bytes(String.append(C, String.append(O, D))), W), BL.app(BL.str_bytes(C), BL.app(BL.str_bytes(O), BL.app(BL.str_bytes(D), W))),
          Equal.trans(List<&2, U32>, BL.app(BL.str_bytes(String.append(C, String.append(O, D))), W), BL.app(BL.str_bytes(C), BL.app(BL.str_bytes(String.append(O, D)), W)), BL.app(BL.str_bytes(C), BL.app(BL.str_bytes(O), BL.app(BL.str_bytes(D), W))), app.sb(C, String.append(O, D), W),
            Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(BL.str_bytes(C), l), BL.app(BL.str_bytes(String.append(O, D)), W), BL.app(BL.str_bytes(O), BL.app(BL.str_bytes(D), W)), app.sb(O, D, W)))))))

# RSi past a prefix X whose length closes the gap i -> j
def RSI.st(+X: List<&2, U32>, +Y: List<&2, U32>, +k: Nat, +i: Nat, +j: Nat, +h: {Nat.add(Pk.lenn(X), i) == j : Nat}, +acc: String) -> {T3.RSi(BL.app(X, Y), k, j, acc) == T3.RSi(Y, k, i, acc) : String}:
  Equal.trans(String, T3.RSi(BL.app(X, Y), k, j, acc), T3.RSi(BL.app(X, Y), k, Nat.add(Pk.lenn(X), i), acc), T3.RSi(Y, k, i, acc),
    Equal.cong(Nat, String, n => T3.RSi(BL.app(X, Y), k, n, acc), j, Nat.add(Pk.lenn(X), i), Equal.sym(Nat, Nat.add(Pk.lenn(X), i), j, h)),
    T3.RSi.app(X, Y, k, i, acc))

def RS.v(+A: String, +B: String, +C: String, +O: String, +D: String, +W: List<&2, U32>, +hA: {Nat.add(Pk.lenn(BL.str_bytes(A)), 24n) == 48n : Nat}, +hB: {Nat.add(Pk.lenn(BL.str_bytes(B)), 12n) == 24n : Nat}, +hC: {Nat.add(Pk.lenn(BL.str_bytes(C)), 0n) == 12n : Nat}, +hO: {String.length(O) == 8n : Nat}, +cO: {BL.chars_ok(O) == True{} : Bool}) -> {T3.RSi(BL.app(BL.str_bytes(A), BL.app(BL.str_bytes(B), BL.app(BL.str_bytes(C), BL.app(BL.str_bytes(O), BL.app(BL.str_bytes(D), W))))), 8n, 48n, SNil{}) == Ustar.srev(O, SNil{}) : String}:
  Equal.trans(String, T3.RSi(BL.app(BL.str_bytes(A), BL.app(BL.str_bytes(B), BL.app(BL.str_bytes(C), BL.app(BL.str_bytes(O), BL.app(BL.str_bytes(D), W))))), 8n, 48n, SNil{}), T3.RSi(BL.app(BL.str_bytes(B), BL.app(BL.str_bytes(C), BL.app(BL.str_bytes(O), BL.app(BL.str_bytes(D), W)))), 8n, 24n, SNil{}), Ustar.srev(O, SNil{}), RSI.st(BL.str_bytes(A), BL.app(BL.str_bytes(B), BL.app(BL.str_bytes(C), BL.app(BL.str_bytes(O), BL.app(BL.str_bytes(D), W)))), 8n, 24n, 48n, hA, SNil{}),
    Equal.trans(String, T3.RSi(BL.app(BL.str_bytes(B), BL.app(BL.str_bytes(C), BL.app(BL.str_bytes(O), BL.app(BL.str_bytes(D), W)))), 8n, 24n, SNil{}), T3.RSi(BL.app(BL.str_bytes(C), BL.app(BL.str_bytes(O), BL.app(BL.str_bytes(D), W))), 8n, 12n, SNil{}), Ustar.srev(O, SNil{}), RSI.st(BL.str_bytes(B), BL.app(BL.str_bytes(C), BL.app(BL.str_bytes(O), BL.app(BL.str_bytes(D), W))), 8n, 12n, 24n, hB, SNil{}),
      Equal.trans(String, T3.RSi(BL.app(BL.str_bytes(C), BL.app(BL.str_bytes(O), BL.app(BL.str_bytes(D), W))), 8n, 12n, SNil{}), T3.RSi(BL.app(BL.str_bytes(O), BL.app(BL.str_bytes(D), W)), 8n, 0n, SNil{}), Ustar.srev(O, SNil{}), RSI.st(BL.str_bytes(C), BL.app(BL.str_bytes(O), BL.app(BL.str_bytes(D), W)), 8n, 0n, 12n, hC, SNil{}),
        Equal.trans(String, T3.RSi(BL.app(BL.str_bytes(O), BL.app(BL.str_bytes(D), W)), 8n, 0n, SNil{}), T3.RSi(BL.app(BL.str_bytes(O), BL.app(BL.str_bytes(D), W)), String.length(O), 0n, SNil{}), Ustar.srev(O, SNil{}),
          Equal.cong(Nat, String, n => T3.RSi(BL.app(BL.str_bytes(O), BL.app(BL.str_bytes(D), W)), n, 0n, SNil{}), 8n, String.length(O), Equal.sym(Nat, String.length(O), 8n, hO)),
          T3.RSs(O, BL.app(BL.str_bytes(D), W), SNil{}, cO)))))

# the sum past a checked prefix S whose length closes the gap k -> j
def SUMs(S: String, +post: List<&2, U32>, +k: Nat, +j: Nat, +hj: {Nat.add(String.length(S), k) == j : Nat}, +acc: U32, +h: {BL.chars_ok(S) == True{} : Bool}) -> {sumI(j, BL.app(BL.str_bytes(S), post), 0n, acc) == sumI(k, post, 0n, Ustar.ssum(S, acc)) : U32}:
  Equal.trans(U32, sumI(j, BL.app(BL.str_bytes(S), post), 0n, acc), sumI(Nat.add(String.length(S), k), BL.app(BL.str_bytes(S), post), 0n, acc), sumI(k, post, 0n, Ustar.ssum(S, acc)),
    Equal.cong(Nat, U32, n => sumI(n, BL.app(BL.str_bytes(S), post), 0n, acc), j, Nat.add(String.length(S), k), Equal.sym(Nat, Nat.add(String.length(S), k), j, hj)),
    SUMc(S, post, k, acc, h))

def S148.v(+F: String, +A: String, +B: String, +C: String, +O: String, +D: String, +W: List<&2, U32>, +hF: {Nat.add(String.length(F), 48n) == 148n : Nat}, +cF: {BL.chars_ok(F) == True{} : Bool}, +hA: {Nat.add(String.length(A), 24n) == 48n : Nat}, +cA: {BL.chars_ok(A) == True{} : Bool}, +hB: {Nat.add(String.length(B), 12n) == 24n : Nat}, +cB: {BL.chars_ok(B) == True{} : Bool}, +hC: {Nat.add(String.length(C), 0n) == 12n : Nat}, +cC: {BL.chars_ok(C) == True{} : Bool}) -> {sumI(148n, BL.app(BL.str_bytes(F), BL.app(BL.str_bytes(A), BL.app(BL.str_bytes(B), BL.app(BL.str_bytes(C), BL.app(BL.str_bytes(O), BL.app(BL.str_bytes(D), W)))))), 0n, 0) == Ustar.ssum(C, Ustar.ssum(B, Ustar.ssum(A, Ustar.ssum(F, 0)))) : U32}:
  Equal.trans(U32, sumI(148n, BL.app(BL.str_bytes(F), BL.app(BL.str_bytes(A), BL.app(BL.str_bytes(B), BL.app(BL.str_bytes(C), BL.app(BL.str_bytes(O), BL.app(BL.str_bytes(D), W)))))), 0n, 0), sumI(48n, BL.app(BL.str_bytes(A), BL.app(BL.str_bytes(B), BL.app(BL.str_bytes(C), BL.app(BL.str_bytes(O), BL.app(BL.str_bytes(D), W))))), 0n, Ustar.ssum(F, 0)), Ustar.ssum(C, Ustar.ssum(B, Ustar.ssum(A, Ustar.ssum(F, 0)))), SUMs(F, BL.app(BL.str_bytes(A), BL.app(BL.str_bytes(B), BL.app(BL.str_bytes(C), BL.app(BL.str_bytes(O), BL.app(BL.str_bytes(D), W))))), 48n, 148n, hF, 0, cF),
    Equal.trans(U32, sumI(48n, BL.app(BL.str_bytes(A), BL.app(BL.str_bytes(B), BL.app(BL.str_bytes(C), BL.app(BL.str_bytes(O), BL.app(BL.str_bytes(D), W))))), 0n, Ustar.ssum(F, 0)), sumI(24n, BL.app(BL.str_bytes(B), BL.app(BL.str_bytes(C), BL.app(BL.str_bytes(O), BL.app(BL.str_bytes(D), W)))), 0n, Ustar.ssum(A, Ustar.ssum(F, 0))), Ustar.ssum(C, Ustar.ssum(B, Ustar.ssum(A, Ustar.ssum(F, 0)))), SUMs(A, BL.app(BL.str_bytes(B), BL.app(BL.str_bytes(C), BL.app(BL.str_bytes(O), BL.app(BL.str_bytes(D), W)))), 24n, 48n, hA, Ustar.ssum(F, 0), cA),
      Equal.trans(U32, sumI(24n, BL.app(BL.str_bytes(B), BL.app(BL.str_bytes(C), BL.app(BL.str_bytes(O), BL.app(BL.str_bytes(D), W)))), 0n, Ustar.ssum(A, Ustar.ssum(F, 0))), sumI(12n, BL.app(BL.str_bytes(C), BL.app(BL.str_bytes(O), BL.app(BL.str_bytes(D), W))), 0n, Ustar.ssum(B, Ustar.ssum(A, Ustar.ssum(F, 0)))), Ustar.ssum(C, Ustar.ssum(B, Ustar.ssum(A, Ustar.ssum(F, 0)))), SUMs(B, BL.app(BL.str_bytes(C), BL.app(BL.str_bytes(O), BL.app(BL.str_bytes(D), W))), 12n, 24n, hB, Ustar.ssum(A, Ustar.ssum(F, 0)), cB),
        SUMs(C, BL.app(BL.str_bytes(O), BL.app(BL.str_bytes(D), W)), 0n, 12n, hC, Ustar.ssum(B, Ustar.ssum(A, Ustar.ssum(F, 0))), cC))))

# the header's bytes after the name, HTt unfolded once, then split
def HTt.u(+c: U32, +F: String, +sz: U32) -> {T1.HTt(c, F, sz) == String.append(T1.C1(), String.append(Ustar.octal(11n, sz, "\0"), String.append(Ustar.stake(12n, T1.C2t(c)), String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c)))))) : String}:
  {==}

def HTt.split(+c: U32, +F: String, +sz: U32, +W: List<&2, U32>) -> {BL.app(BL.str_bytes(T1.HTt(c, F, sz)), W) == BL.app(BL.str_bytes(T1.C1()), BL.app(BL.str_bytes(Ustar.octal(11n, sz, "\0")), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W))))) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, BL.app(BL.str_bytes(T1.HTt(c, F, sz)), W), BL.app(BL.str_bytes(String.append(T1.C1(), String.append(Ustar.octal(11n, sz, "\0"), String.append(Ustar.stake(12n, T1.C2t(c)), String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c))))))), W), BL.app(BL.str_bytes(T1.C1()), BL.app(BL.str_bytes(Ustar.octal(11n, sz, "\0")), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W))))),
    Equal.cong(String, List<&2, U32>, x => BL.app(BL.str_bytes(x), W), T1.HTt(c, F, sz), String.append(T1.C1(), String.append(Ustar.octal(11n, sz, "\0"), String.append(Ustar.stake(12n, T1.C2t(c)), String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c)))))), HTt.u(c, F, sz)),
    SPL5(T1.C1(), Ustar.octal(11n, sz, "\0"), Ustar.stake(12n, T1.C2t(c)), Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c)), W))

def ck.ZS(+c: U32, +F: String, +sz: U32, +W: List<&2, U32>) -> {BL.app(BL.str_bytes(F), BL.app(BL.str_bytes(T1.HTt(c, F, sz)), W)) == BL.app(BL.str_bytes(F), BL.app(BL.str_bytes(T1.C1()), BL.app(BL.str_bytes(Ustar.octal(11n, sz, "\0")), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)))))) : List<&2, U32>}:
  Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(BL.str_bytes(F), l), BL.app(BL.str_bytes(T1.HTt(c, F, sz)), W), BL.app(BL.str_bytes(T1.C1()), BL.app(BL.str_bytes(Ustar.octal(11n, sz, "\0")), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W))))), HTt.split(c, F, sz, W))

def ck.S148(+c: U32, +F: String, +sz: U32, +W: List<&2, U32>, +hF: {String.length(F) == 100n : Nat}, +cF: {BL.chars_ok(F) == True{} : Bool}) -> {sumI(148n, BL.app(BL.str_bytes(F), BL.app(BL.str_bytes(T1.C1()), BL.app(BL.str_bytes(Ustar.octal(11n, sz, "\0")), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)))))), 0n, 0) == Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(F, 0)))) : U32}:
  S148.v(F, T1.C1(), Ustar.octal(11n, sz, "\0"), Ustar.stake(12n, T1.C2t(c)), Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c)), W, Equal.trans(Nat, Nat.add(String.length(F), 48n), Nat.add(100n, 48n), 148n, Equal.cong(Nat, Nat, z => Nat.add(z, 48n), String.length(F), 100n, hF), {==}), cF, {==}, {==}, {==}, T2.cok.oct(11n, sz, "\0", {==}), {==}, {==})

def ck.S356(+c: U32, +F: String, +sz: U32, +W: List<&2, U32>, +hF: {Pk.lenn(BL.str_bytes(F)) == 100n : Nat}, +hc: {U32.is_lt(c, 256) == True{} : Bool}, +s2: U32) -> {sumI(356n, BL.app(BL.str_bytes(F), BL.app(BL.str_bytes(T1.C1()), BL.app(BL.str_bytes(Ustar.octal(11n, sz, "\0")), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)))))), 156n, s2) == Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), s2) : U32}:
  Equal.trans(U32, sumI(356n, BL.app(BL.str_bytes(F), BL.app(BL.str_bytes(T1.C1()), BL.app(BL.str_bytes(Ustar.octal(11n, sz, "\0")), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)))))), 156n, s2), sumI(356n, BL.app(BL.str_bytes(T1.C1()), BL.app(BL.str_bytes(Ustar.octal(11n, sz, "\0")), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W))))), 56n, s2), Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), s2),
  SIA2(356n, BL.str_bytes(F), BL.app(BL.str_bytes(T1.C1()), BL.app(BL.str_bytes(Ustar.octal(11n, sz, "\0")), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W))))), 56n, 156n, Equal.cong(Nat, Nat, q => Nat.add(q, 56n), Pk.lenn(BL.str_bytes(F)), 100n, hF), s2),
  Equal.trans(U32, sumI(356n, BL.app(BL.str_bytes(T1.C1()), BL.app(BL.str_bytes(Ustar.octal(11n, sz, "\0")), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W))))), 56n, s2), sumI(356n, BL.app(BL.str_bytes(Ustar.octal(11n, sz, "\0")), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)))), 32n, s2), Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), s2),
    SIA2(356n, BL.str_bytes(T1.C1()), BL.app(BL.str_bytes(Ustar.octal(11n, sz, "\0")), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)))), 32n, 56n, {==}, s2),
    Equal.trans(U32, sumI(356n, BL.app(BL.str_bytes(Ustar.octal(11n, sz, "\0")), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)))), 32n, s2), sumI(356n, BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W))), 20n, s2), Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), s2),
      SIA2(356n, BL.str_bytes(Ustar.octal(11n, sz, "\0")), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W))), 20n, 32n, {==}, s2),
      Equal.trans(U32, sumI(356n, BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W))), 20n, s2), sumI(356n, BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)), 8n, s2), Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), s2),
        SIA2(356n, BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)), 8n, 20n, {==}, s2),
        Equal.trans(U32, sumI(356n, BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)), 8n, s2), sumI(356n, BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W), 0n, s2), Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), s2),
          SIA2(356n, BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W), 0n, 8n, {==}, s2),
          SUMc(Ustar.sdrop(20n, T1.C2t(c)), W, 0n, s2, Equal.cong(Bool, Bool, z => Bool.and(z, True{}), U32.is_lt(c, 256), True{}, hc)))))))

def ck.SUM(+c: U32, +F: String, +sz: U32) -> {Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(F, 0)))))) == Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0) : U32}:
  Equal.sym(U32, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(F, 0)))))), Equal.trans(U32, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), Ustar.ssum(T1.Ktt(c, sz), Ustar.ssum(F, 0)), Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(F, 0)))))),
    SSA(F, T1.Ktt(c, sz), 0),
    Equal.trans(U32, Ustar.ssum(T1.Ktt(c, sz), Ustar.ssum(F, 0)), Ustar.ssum(String.append(Ustar.octal(11n, sz, "\0"), T1.C2t(c)), Ustar.ssum(T1.C1(), Ustar.ssum(F, 0))), Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(F, 0)))))),
      SSA(T1.C1(), String.append(Ustar.octal(11n, sz, "\0"), T1.C2t(c)), Ustar.ssum(F, 0)),
      Equal.trans(U32, Ustar.ssum(String.append(Ustar.octal(11n, sz, "\0"), T1.C2t(c)), Ustar.ssum(T1.C1(), Ustar.ssum(F, 0))), Ustar.ssum(T1.C2t(c), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(F, 0)))), Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(F, 0)))))),
        SSA(Ustar.octal(11n, sz, "\0"), T1.C2t(c), Ustar.ssum(T1.C1(), Ustar.ssum(F, 0))),
        SC2(c, Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(F, 0))))))))

def ck.RS(+c: U32, +F: String, +sz: U32, +W: List<&2, U32>) -> {T3.RSi(BL.app(BL.str_bytes(T1.HTt(c, F, sz)), W), 8n, 48n, SNil{}) == Ustar.srev(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), SNil{}) : String}:
  Equal.trans(String, T3.RSi(BL.app(BL.str_bytes(T1.HTt(c, F, sz)), W), 8n, 48n, SNil{}), T3.RSi(BL.app(BL.str_bytes(T1.C1()), BL.app(BL.str_bytes(Ustar.octal(11n, sz, "\0")), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W))))), 8n, 48n, SNil{}), Ustar.srev(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), SNil{}),
    Equal.cong(List<&2, U32>, String, l => T3.RSi(l, 8n, 48n, SNil{}), BL.app(BL.str_bytes(T1.HTt(c, F, sz)), W), BL.app(BL.str_bytes(T1.C1()), BL.app(BL.str_bytes(Ustar.octal(11n, sz, "\0")), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W))))), HTt.split(c, F, sz, W)),
    RS.v(T1.C1(), Ustar.octal(11n, sz, "\0"), Ustar.stake(12n, T1.C2t(c)), Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c)), W, {==}, {==}, {==}, {==}, T2.cok.oct(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ", {==})))

# the checksum field, 148 bytes in
def E.ck.t(+c: U32, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +name: String, +sz: U32, +W: List<&2, U32>, +hx: {xs == BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +hs: {T.str_ok(name, 0) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(Nat.add(Pk.lenn(pre), 148n), 8n), Lk.Bd(d)) == True{} : Bool}, +hb2: {Nat.is_lt(Nat.add(Pk.lenn(pre), 148n), Lk.Bd(d)) == True{} : Bool}) -> {Ustar.bytes_str(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), (off + 148 : U32), 8) == (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Ustar.octal(6n, Ustar.ssum(String.append(Ustar.field(100, name), T1.Ktt(c, sz)), 0), "\0 ")) : Array<U32> & String}:
  +L = Pk.lenn(pre)
  +hln = T1.name.len(name, hs)
  +O = Ustar.octal(6n, Ustar.ssum(String.append(Ustar.field(100, name), T1.Ktt(c, sz)), 0), "\0 ")
  +Y = BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)
  +P = Nat.add(L, 148n)
  +hj = Lk.uadd(d, h2, off, 148, L, 148n, hoff, {==}, hb2)
  +e1 = T4.HSL(d, hd, h2, Lk.rev_onto(xs, []), hl, 8n, P, SNil{}, (off + 148 : U32), hj, hb)
  +e2 = Equal.trans(String, T3.RSp(Lk.rev_onto(xs, []), 8n, P, SNil{}), T3.RSp(Lk.rev_onto(BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))), []), 8n, P, SNil{}), Ustar.srev(O, SNil{}),
    Equal.cong(List<&2, U32>, String, l => T3.RSp(Lk.rev_onto(l, []), 8n, P, SNil{}), xs, BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))), hx),
    Equal.trans(String, T3.RSp(Lk.rev_onto(BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))), []), 8n, P, SNil{}), T3.RSi(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), 8n, 148n, SNil{}), Ustar.srev(O, SNil{}), T3.RSE(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), 8n, 148n, SNil{}),
      Equal.trans(String, T3.RSi(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), 8n, 148n, SNil{}), T3.RSi(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), 8n, Nat.add(Pk.lenn(BL.str_bytes(Ustar.field(100, name))), 48n), SNil{}), Ustar.srev(O, SNil{}),
        Equal.cong(Nat, String, i => T3.RSi(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), 8n, i, SNil{}), 148n, Nat.add(Pk.lenn(BL.str_bytes(Ustar.field(100, name))), 48n), Equal.sym(Nat, Nat.add(Pk.lenn(BL.str_bytes(Ustar.field(100, name))), 48n), 148n, Equal.cong(Nat, Nat, z => Nat.add(z, 48n), Pk.lenn(BL.str_bytes(Ustar.field(100, name))), 100n, lsbF(name, hln)))),
        Equal.trans(String, T3.RSi(BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), 8n, Nat.add(Pk.lenn(BL.str_bytes(Ustar.field(100, name))), 48n), SNil{}), T3.RSi(Y, 8n, 48n, SNil{}), Ustar.srev(O, SNil{}), T3.RSi.app(BL.str_bytes(Ustar.field(100, name)), Y, 8n, 48n, SNil{}),
          ck.RS(c, Ustar.field(100, name), sz, W)))))
  Equal.trans(Array<U32> & String, Ustar.hs_of(Ustar.hs_loop(8n, Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}}, (off + 148 : U32))), Ustar.hs_of(Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Ustar.srev(O, SNil{})}), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), O),
    Equal.cong(Ustar.Hs2, Array<U32> & String, h => Ustar.hs_of(h), Ustar.hs_loop(8n, Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}}, (off + 148 : U32)), Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Ustar.srev(O, SNil{})},
      Equal.trans(Ustar.Hs2, Ustar.hs_loop(8n, Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}}, (off + 148 : U32)), Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), T3.RSp(Lk.rev_onto(xs, []), 8n, P, SNil{})}, Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Ustar.srev(O, SNil{})}, e1,
        Equal.cong(String, Ustar.Hs2, s => Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), s}, T3.RSp(Lk.rev_onto(xs, []), 8n, P, SNil{}), Ustar.srev(O, SNil{}), e2))),
    Equal.cong(String, Array<U32> & String, s => (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), s), Ustar.srev(Ustar.srev(O, SNil{}), SNil{}), O, T3.srev2(O)))

# the prefix field (bytes 345..499): 155 NULs, 245 bytes into the tail
# (the checksum's 8 at 48, then 189 into the rest of C2t)
def RSP.v(+A: String, +B: String, +C: String, +O: String, +D: String, +W: List<&2, U32>, +R: String, +hA: {Nat.add(Pk.lenn(BL.str_bytes(A)), 221n) == 245n : Nat}, +hB: {Nat.add(Pk.lenn(BL.str_bytes(B)), 209n) == 221n : Nat}, +hC: {Nat.add(Pk.lenn(BL.str_bytes(C)), 197n) == 209n : Nat}, +hO: {Nat.add(Pk.lenn(BL.str_bytes(O)), 189n) == 197n : Nat}, +hD: {T3.RSi(BL.app(BL.str_bytes(D), W), 155n, 189n, SNil{}) == R : String}) -> {T3.RSi(BL.app(BL.str_bytes(A), BL.app(BL.str_bytes(B), BL.app(BL.str_bytes(C), BL.app(BL.str_bytes(O), BL.app(BL.str_bytes(D), W))))), 155n, 245n, SNil{}) == R : String}:
  Equal.trans(String, T3.RSi(BL.app(BL.str_bytes(A), BL.app(BL.str_bytes(B), BL.app(BL.str_bytes(C), BL.app(BL.str_bytes(O), BL.app(BL.str_bytes(D), W))))), 155n, 245n, SNil{}), T3.RSi(BL.app(BL.str_bytes(B), BL.app(BL.str_bytes(C), BL.app(BL.str_bytes(O), BL.app(BL.str_bytes(D), W)))), 155n, 221n, SNil{}), R, RSI.st(BL.str_bytes(A), BL.app(BL.str_bytes(B), BL.app(BL.str_bytes(C), BL.app(BL.str_bytes(O), BL.app(BL.str_bytes(D), W)))), 155n, 221n, 245n, hA, SNil{}),
    Equal.trans(String, T3.RSi(BL.app(BL.str_bytes(B), BL.app(BL.str_bytes(C), BL.app(BL.str_bytes(O), BL.app(BL.str_bytes(D), W)))), 155n, 221n, SNil{}), T3.RSi(BL.app(BL.str_bytes(C), BL.app(BL.str_bytes(O), BL.app(BL.str_bytes(D), W))), 155n, 209n, SNil{}), R, RSI.st(BL.str_bytes(B), BL.app(BL.str_bytes(C), BL.app(BL.str_bytes(O), BL.app(BL.str_bytes(D), W))), 155n, 209n, 221n, hB, SNil{}),
      Equal.trans(String, T3.RSi(BL.app(BL.str_bytes(C), BL.app(BL.str_bytes(O), BL.app(BL.str_bytes(D), W))), 155n, 209n, SNil{}), T3.RSi(BL.app(BL.str_bytes(O), BL.app(BL.str_bytes(D), W)), 155n, 197n, SNil{}), R, RSI.st(BL.str_bytes(C), BL.app(BL.str_bytes(O), BL.app(BL.str_bytes(D), W)), 155n, 197n, 209n, hC, SNil{}),
        Equal.trans(String, T3.RSi(BL.app(BL.str_bytes(O), BL.app(BL.str_bytes(D), W)), 155n, 197n, SNil{}), T3.RSi(BL.app(BL.str_bytes(D), W), 155n, 189n, SNil{}), R, RSI.st(BL.str_bytes(O), BL.app(BL.str_bytes(D), W), 155n, 189n, 197n, hO, SNil{}), hD))))

def RSD.t(+c: U32, +W: List<&2, U32>) -> {T3.RSi(BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W), 155n, 189n, SNil{}) == Ustar.srev(Ustar.field(155, SNil{}), SNil{}) : String}:
  {==}

def RSPT.t(+c: U32, +F: String, +sz: U32, +W: List<&2, U32>) -> {T3.RSi(BL.app(BL.str_bytes(T1.HTt(c, F, sz)), W), 155n, 245n, SNil{}) == Ustar.srev(Ustar.field(155, SNil{}), SNil{}) : String}:
  Equal.trans(String, T3.RSi(BL.app(BL.str_bytes(T1.HTt(c, F, sz)), W), 155n, 245n, SNil{}), T3.RSi(BL.app(BL.str_bytes(T1.C1()), BL.app(BL.str_bytes(Ustar.octal(11n, sz, "\0")), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W))))), 155n, 245n, SNil{}), Ustar.srev(Ustar.field(155, SNil{}), SNil{}),
    Equal.cong(List<&2, U32>, String, l => T3.RSi(l, 155n, 245n, SNil{}), BL.app(BL.str_bytes(T1.HTt(c, F, sz)), W), BL.app(BL.str_bytes(T1.C1()), BL.app(BL.str_bytes(Ustar.octal(11n, sz, "\0")), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W))))), HTt.split(c, F, sz, W)),
    RSP.v(T1.C1(), Ustar.octal(11n, sz, "\0"), Ustar.stake(12n, T1.C2t(c)), Ustar.octal(6n, Ustar.ssum(String.append(F, T1.Ktt(c, sz)), 0), "\0 "), Ustar.sdrop(20n, T1.C2t(c)), W, Ustar.srev(Ustar.field(155, SNil{}), SNil{}), {==}, {==}, {==}, {==}, RSD.t(c, W)))

def E.pre.t(+c: U32, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +name: String, +sz: U32, +W: List<&2, U32>, +hx: {xs == BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +hs: {T.str_ok(name, 0) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(Nat.add(Pk.lenn(pre), 345n), 155n), Lk.Bd(d)) == True{} : Bool}, +hb2: {Nat.is_lt(Nat.add(Pk.lenn(pre), 345n), Lk.Bd(d)) == True{} : Bool}) -> {Ustar.bytes_str(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), (off + 345 : U32), 155) == (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Ustar.field(155, SNil{})) : Array<U32> & String}:
  +L = Pk.lenn(pre)
  +hln = T1.name.len(name, hs)
  +O = Ustar.field(155, SNil{})
  +Y = BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)
  +P = Nat.add(L, 345n)
  +hj = Lk.uadd(d, h2, off, 345, L, 345n, hoff, {==}, hb2)
  +e1 = T4.HSL(d, hd, h2, Lk.rev_onto(xs, []), hl, 155n, P, SNil{}, (off + 345 : U32), hj, hb)
  +e2 = Equal.trans(String, T3.RSp(Lk.rev_onto(xs, []), 155n, P, SNil{}), T3.RSp(Lk.rev_onto(BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), Y)), []), 155n, P, SNil{}), Ustar.srev(O, SNil{}),
    Equal.cong(List<&2, U32>, String, l => T3.RSp(Lk.rev_onto(l, []), 155n, P, SNil{}), xs, BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), Y)), hx),
    Equal.trans(String, T3.RSp(Lk.rev_onto(BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), Y)), []), 155n, P, SNil{}), T3.RSi(BL.app(BL.str_bytes(Ustar.field(100, name)), Y), 155n, 345n, SNil{}), Ustar.srev(O, SNil{}), T3.RSE(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), Y), 155n, 345n, SNil{}),
      Equal.trans(String, T3.RSi(BL.app(BL.str_bytes(Ustar.field(100, name)), Y), 155n, 345n, SNil{}), T3.RSi(Y, 155n, 245n, SNil{}), Ustar.srev(O, SNil{}),
        RSI.st(BL.str_bytes(Ustar.field(100, name)), Y, 155n, 245n, 345n, Equal.cong(Nat, Nat, z => Nat.add(z, 245n), Pk.lenn(BL.str_bytes(Ustar.field(100, name))), 100n, lsbF(name, hln)), SNil{}),
        RSPT.t(c, Ustar.field(100, name), sz, W))))
  Equal.trans(Array<U32> & String, Ustar.hs_of(Ustar.hs_loop(155n, Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}}, (off + 345 : U32))), Ustar.hs_of(Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Ustar.srev(O, SNil{})}), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), O),
    Equal.cong(Ustar.Hs2, Array<U32> & String, h => Ustar.hs_of(h), Ustar.hs_loop(155n, Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}}, (off + 345 : U32)), Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Ustar.srev(O, SNil{})},
      Equal.trans(Ustar.Hs2, Ustar.hs_loop(155n, Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}}, (off + 345 : U32)), Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), T3.RSp(Lk.rev_onto(xs, []), 155n, P, SNil{})}, Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Ustar.srev(O, SNil{})}, e1,
        Equal.cong(String, Ustar.Hs2, s => Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), s}, T3.RSp(Lk.rev_onto(xs, []), 155n, P, SNil{}), Ustar.srev(O, SNil{}), e2))),
    Equal.cong(String, Array<U32> & String, s => (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), s), Ustar.srev(Ustar.srev(O, SNil{}), SNil{}), O, T3.srev2(O)))

# header_at on a member's header
# HDRM.t's walk through header_at over variables: the array, the sums,
# the fields are names, each step's fact a hypothesis; HDRM.t instantiates
def SOK(+S: U32) -> {Ustar.sum_ok(Ustar.octal(6n, S, "\0 "), S) == True{} : Bool}:
  Equal.cong(Bool, Bool, z => Bool.or(z, U32.is_eq(Ustar.unoctal(Ustar.skip_sp(Ustar.octal(6n, S, "\0 ")), 0, Ustar.head_digit(Ustar.skip_sp(Ustar.octal(6n, S, "\0 ")))), S)), String.eq(Ustar.octal(6n, S, "\0 "), Ustar.octal(6n, S, "\0 ")), True{}, seq(Ustar.octal(6n, S, "\0 ")))

def HDRM.g(-arr: Array<U32>, +off: U32, +n: U32, +name: String, +sz: U32, +c: U32, +Hm: Bool, +X148: U32, +X356: U32, +S: U32, +Z: String, +hge: {U32.is_ge((off + 512 : U32), (n + 1 : U32)) == False{} : Bool}, +hz1: {Ustar.hz_loop(128n, Ustar.Hz{arr, True{}}, (off >> 2n : U32)) == Ustar.Hz{arr, Hm} : Ustar.Hz}, +hz2: {Hm == False{} : Bool}, +e148: {Ustar.hk_loop(148n, Ustar.Hk{arr, 0}, off) == Ustar.Hk{arr, X148} : Ustar.Hk}, +e356: {Ustar.hk_loop(356n, Ustar.Hk{arr, Ustar.ssum("        ", X148)}, (off + 156 : U32)) == Ustar.Hk{arr, X356} : Ustar.Hk}, +eS: {X356 == S : U32}, +eCK: {Ustar.bytes_str(arr, (off + 148 : U32), 8) == (arr, Ustar.octal(6n, S, "\0 ")) : Array<U32> & String}, +eOK: {Ustar.sum_ok(Ustar.octal(6n, S, "\0 "), S) == True{} : Bool}, +eN: {Ustar.bytes_str(arr, off, 100) == (arr, Ustar.field(100, name)) : Array<U32> & String}, +Pf: String, +ePF: {Ustar.bytes_str(arr, (off + 345 : U32), 155) == (arr, Pf) : Array<U32> & String}, +ePC: {Ustar.cstr(Pf, SNil{}, Ustar.head_is(Pf, 0)) == SNil{} : String}, +eNF: {Ustar.cstr(Ustar.field(100, name), SNil{}, Ustar.head_is(Ustar.field(100, name), 0)) == name : String}, +eSZ: {Ustar.bytes_str(arr, (off + 124 : U32), 12) == (arr, Z) : Array<U32> & String}, +eU: {Ustar.unoctal(Z, 0, Ustar.head_digit(Z)) == sz : U32}, +eK: {UW.byte_at(arr, (off + 156 : U32)) == (arr, U32.and(c, 255)) : Array<U32> & U32}) -> {Ustar.header_at(arr, off, n) == Ustar.Hdr{arr, name, sz, U32.and(c, 255), off, False{}} : Ustar.Hdr}:
  %Equal.sym(Bool, U32.is_ge((off + 512 : U32), (n + 1 : U32)), False{}, hge) : {Ustar.hdr_go(arr, off, _) == Ustar.Hdr{arr, name, sz, U32.and(c, 255), off, False{}} : Ustar.Hdr}
  %Equal.sym(Ustar.Hz, Ustar.hz_loop(128n, Ustar.Hz{arr, True{}}, (off >> 2n : U32)), Ustar.Hz{arr, Hm}, hz1) : {Ustar.hdr_live(Ustar.hz_of(_), off) == Ustar.Hdr{arr, name, sz, U32.and(c, 255), off, False{}} : Ustar.Hdr}
  %Equal.sym(Bool, Hm, False{}, hz2) : {Ustar.hdr_live(Ustar.hz_of(Ustar.Hz{arr, _}), off) == Ustar.Hdr{arr, name, sz, U32.and(c, 255), off, False{}} : Ustar.Hdr}
  %Equal.sym(Ustar.Hk, Ustar.hk_loop(148n, Ustar.Hk{arr, 0}, off), Ustar.Hk{arr, X148}, e148) : {Ustar.hdr_sum(Ustar.hk_of(Ustar.hk_loop(356n, Ustar.hk_field(_), (off + 156 : U32))), off) == Ustar.Hdr{arr, name, sz, U32.and(c, 255), off, False{}} : Ustar.Hdr}
  %Equal.sym(Ustar.Hk, Ustar.hk_loop(356n, Ustar.Hk{arr, Ustar.ssum("        ", X148)}, (off + 156 : U32)), Ustar.Hk{arr, X356}, e356) : {Ustar.hdr_sum(Ustar.hk_of(_), off) == Ustar.Hdr{arr, name, sz, U32.and(c, 255), off, False{}} : Ustar.Hdr}
  %Equal.sym(U32, X356, S, eS) : {Ustar.hdr_cmp(Ustar.bytes_str(arr, (off + 148 : U32), 8), _, off) == Ustar.Hdr{arr, name, sz, U32.and(c, 255), off, False{}} : Ustar.Hdr}
  %Equal.sym(Array<U32> & String, Ustar.bytes_str(arr, (off + 148 : U32), 8), (arr, Ustar.octal(6n, S, "\0 ")), eCK) : {Ustar.hdr_cmp(_, S, off) == Ustar.Hdr{arr, name, sz, U32.and(c, 255), off, False{}} : Ustar.Hdr}
  %Equal.sym(Bool, Ustar.sum_ok(Ustar.octal(6n, S, "\0 "), S), True{}, eOK) : {Ustar.hdr_ok(_, arr, off) == Ustar.Hdr{arr, name, sz, U32.and(c, 255), off, False{}} : Ustar.Hdr}
  %Equal.sym(Array<U32> & String, Ustar.bytes_str(arr, off, 100), (arr, Ustar.field(100, name)), eN) : {Ustar.hdr_name(_, off) == Ustar.Hdr{arr, name, sz, U32.and(c, 255), off, False{}} : Ustar.Hdr}
  %Equal.sym(String, Ustar.cstr(Ustar.field(100, name), SNil{}, Ustar.head_is(Ustar.field(100, name), 0)), name, eNF) : {Ustar.hdr_pre(Ustar.bytes_str(arr, (off + 345 : U32), 155), _, off) == Ustar.Hdr{arr, name, sz, U32.and(c, 255), off, False{}} : Ustar.Hdr}
  %Equal.sym(Array<U32> & String, Ustar.bytes_str(arr, (off + 345 : U32), 155), (arr, Pf), ePF) : {Ustar.hdr_pre(_, name, off) == Ustar.Hdr{arr, name, sz, U32.and(c, 255), off, False{}} : Ustar.Hdr}
  %Equal.sym(String, Ustar.cstr(Pf, SNil{}, Ustar.head_is(Pf, 0)), SNil{}, ePC) : {Ustar.hdr_size(Ustar.bytes_str(arr, (off + 124 : U32), 12), Ustar.hdr_path(name, _), off) == Ustar.Hdr{arr, name, sz, U32.and(c, 255), off, False{}} : Ustar.Hdr}
  %Equal.sym(Array<U32> & String, Ustar.bytes_str(arr, (off + 124 : U32), 12), (arr, Z), eSZ) : {Ustar.hdr_size(_, name, off) == Ustar.Hdr{arr, name, sz, U32.and(c, 255), off, False{}} : Ustar.Hdr}
  %Equal.sym(U32, Ustar.unoctal(Z, 0, Ustar.head_digit(Z)), sz, eU) : {Ustar.hdr_kind(UW.byte_at(arr, (off + 156 : U32)), name, _, off) == Ustar.Hdr{arr, name, sz, U32.and(c, 255), off, False{}} : Ustar.Hdr}
  %Equal.sym(Array<U32> & U32, UW.byte_at(arr, (off + 156 : U32)), (arr, U32.and(c, 255)), eK) : {Ustar.hdr_kind(_, name, sz, off) == Ustar.Hdr{arr, name, sz, U32.and(c, 255), off, False{}} : Ustar.Hdr}
  {==}

def HDRM.t(+c: U32, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +name: String, +sz: U32, +W: List<&2, U32>, +hx: {xs == BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +Q: Nat, +hQ: {Nat.double(Nat.double(Q)) == Pk.lenn(pre) : Nat}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +hs: {T.str_ok(name, 0) == True{} : Bool}, +hM: {Nat.is_lt(Nat.add(Pk.lenn(pre), 512n), 1n+Pk.lenn(xs)) == True{} : Bool}, +hc: {U32.is_lt(c, 256) == True{} : Bool}) -> {Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, sz, U32.and(c, 255), off, False{}} : Ustar.Hdr}:
  +L = Pk.lenn(pre)
  +B = Lk.Bd(d)
  +hB = Nt.ltB(Nat.add(L, 512n), Pk.lenn(xs), B, hM, Pk.lt.pred(Pk.lenn(xs), B, hN))
  +b100 = Arr.BP.lt.trans(Nat.add(L, 100n), Nat.add(L, 512n), B, Nt.lt.addl(L, 100n, 512n, {==}), hB)
  +b124 = Arr.BP.lt.trans(Nat.add(L, 124n), Nat.add(L, 512n), B, Nt.lt.addl(L, 124n, 512n, {==}), hB)
  +b136 = Nt.lt.sub(Nat.add(Nat.add(L, 124n), 12n), Nat.add(L, 136n), B, Arr.C4.Nat.add_assoc(L, 124n, 12n), Arr.BP.lt.trans(Nat.add(L, 136n), Nat.add(L, 512n), B, Nt.lt.addl(L, 136n, 512n, {==}), hB))
  +b156 = Arr.BP.lt.trans(Nat.add(L, 156n), Nat.add(L, 512n), B, Nt.lt.addl(L, 156n, 512n, {==}), hB)
  +b148 = Arr.BP.lt.trans(Nat.add(L, 148n), Nat.add(L, 512n), B, Nt.lt.addl(L, 148n, 512n, {==}), hB)
  +b156s = Nt.lt.sub(Nat.add(Nat.add(L, 156n), 356n), Nat.add(L, 512n), B, Arr.C4.Nat.add_assoc(L, 156n, 356n), hB)
  +b345 = Arr.BP.lt.trans(Nat.add(L, 345n), Nat.add(L, 512n), B, Nt.lt.addl(L, 345n, 512n, {==}), hB)
  +b500 = Nt.lt.sub(Nat.add(Nat.add(L, 345n), 155n), Nat.add(L, 500n), B, Arr.C4.Nat.add_assoc(L, 345n, 155n), Arr.BP.lt.trans(Nat.add(L, 500n), Nat.add(L, 512n), B, Nt.lt.addl(L, 500n, 512n, {==}), hB))
  +b156c = Nt.lt.sub(Nat.add(Nat.add(L, 148n), 8n), Nat.add(L, 156n), B, Arr.C4.Nat.add_assoc(L, 148n, 8n), b156)
  +hFl = T1.F.len(name, T1.name.len(name, hs))
  +cF = Equal.trans(Bool, BL.chars_ok(Ustar.field(100, name)), BL.chars_ok(String.append(name, Ustar.sfill(T1.fsn(name), 0, SNil{}))), True{}, Equal.cong(String, Bool, s => BL.chars_ok(s), Ustar.field(100, name), String.append(name, Ustar.sfill(T1.fsn(name), 0, SNil{})), T1.FLD(name, T1.name.len(name, hs))), T2.cok.F(name, hs))
  +e148 = Equal.trans(Ustar.Hk, Ustar.hk_loop(148n, Ustar.Hk{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), 0}, off), Ustar.Hk{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), sumP(148n, Lk.rev_onto(xs, []), L, 0)}, Ustar.Hk{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0))))}, HKL(d, hd, h2, Lk.rev_onto(xs, []), hl, 148n, L, 0, off, hoff, b148), Equal.cong(U32, Ustar.Hk, v => Ustar.Hk{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), v}, sumP(148n, Lk.rev_onto(xs, []), L, 0), Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))), Equal.trans(U32, sumP(148n, Lk.rev_onto(xs, []), L, 0), sumP(148n, Lk.rev_onto(BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))), []), L, 0), Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))),
      Equal.cong(List<&2, U32>, U32, l => sumP(148n, Lk.rev_onto(l, []), L, 0), xs, BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))), hx),
      Equal.trans(U32, sumP(148n, Lk.rev_onto(BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))), []), L, 0), sumP(148n, Lk.rev_onto(BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))), []), Nat.add(L, 0n), 0), Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))),
        Equal.cong(Nat, U32, k => sumP(148n, Lk.rev_onto(BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))), []), k, 0), L, Nat.add(L, 0n), Equal.sym(Nat, Nat.add(L, 0n), L, Arr.C4.Nat.add_zero(L))),
        Equal.trans(U32, sumP(148n, Lk.rev_onto(BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))), []), Nat.add(L, 0n), 0), sumI(148n, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), 0n, 0), Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))),
          SPE(148n, pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), 0n, 0),
          Equal.trans(U32, sumI(148n, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), 0n, 0), sumI(148n, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.C1()), BL.app(BL.str_bytes(Ustar.octal(11n, sz, "\0")), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(Ustar.field(100, name), T1.Ktt(c, sz)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)))))), 0n, 0), Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))),
            Equal.cong(List<&2, U32>, U32, l => sumI(148n, l, 0n, 0), BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.C1()), BL.app(BL.str_bytes(Ustar.octal(11n, sz, "\0")), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(Ustar.field(100, name), T1.Ktt(c, sz)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)))))), ck.ZS(c, Ustar.field(100, name), sz, W)),
            ck.S148(c, Ustar.field(100, name), sz, W, hFl, cF)))))))
  +e356 = Equal.trans(Ustar.Hk, Ustar.hk_loop(356n, Ustar.Hk{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))}, (off + 156 : U32)), Ustar.Hk{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), sumP(356n, Lk.rev_onto(xs, []), Nat.add(L, 156n), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0))))))}, Ustar.Hk{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0))))))}, HKL(d, hd, h2, Lk.rev_onto(xs, []), hl, 356n, Nat.add(L, 156n), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0))))), (off + 156 : U32), Lk.uadd(d, h2, off, 156, L, 156n, hoff, {==}, b156), b156s), Equal.cong(U32, Ustar.Hk, v => Ustar.Hk{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), v}, sumP(356n, Lk.rev_onto(xs, []), Nat.add(L, 156n), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))), Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))), Equal.trans(U32, sumP(356n, Lk.rev_onto(xs, []), Nat.add(L, 156n), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))), sumP(356n, Lk.rev_onto(BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))), []), Nat.add(L, 156n), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))), Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))),
      Equal.cong(List<&2, U32>, U32, l => sumP(356n, Lk.rev_onto(l, []), Nat.add(L, 156n), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))), xs, BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))), hx),
      Equal.trans(U32, sumP(356n, Lk.rev_onto(BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W))), []), Nat.add(L, 156n), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))), sumI(356n, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), 156n, Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))), Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))),
        SPE(356n, pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), 156n, Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))),
        Equal.trans(U32, sumI(356n, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), 156n, Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))), sumI(356n, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.C1()), BL.app(BL.str_bytes(Ustar.octal(11n, sz, "\0")), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(Ustar.field(100, name), T1.Ktt(c, sz)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)))))), 156n, Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))), Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))),
          Equal.cong(List<&2, U32>, U32, l => sumI(356n, l, 156n, Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))), BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HTt(c, Ustar.field(100, name), sz)), W)), BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.C1()), BL.app(BL.str_bytes(Ustar.octal(11n, sz, "\0")), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, Ustar.ssum(String.append(Ustar.field(100, name), T1.Ktt(c, sz)), 0), "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), W)))))), ck.ZS(c, Ustar.field(100, name), sz, W)),
          ck.S356(c, Ustar.field(100, name), sz, W, lsbF(name, T1.name.len(name, hs)), hc, Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))))))))
  +eS = ck.SUM(c, Ustar.field(100, name), sz)
  +eCK = E.ck.t(c, d, hd, h2, xs, hl, pre, name, sz, W, hx, off, hoff, hs, b156c, b148)
  HDRM.g(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n, name, sz, c, T4.HZm(d, Pk.packr(d, Lk.rev_onto(xs, [])), 128n, True{}, Q), Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))), Ustar.ssum(Ustar.sdrop(20n, T1.C2t(c)), Ustar.ssum("        ", Ustar.ssum(Ustar.stake(12n, T1.C2t(c)), Ustar.ssum(Ustar.octal(11n, sz, "\0"), Ustar.ssum(T1.C1(), Ustar.ssum(Ustar.field(100, name), 0)))))), Ustar.ssum(String.append(Ustar.field(100, name), T1.Ktt(c, sz)), 0), Ustar.octal(11n, sz, "\0"), geb(d, h2, off, n, L, Pk.lenn(xs), hoff, hn, hN, hM), T4.HZL(d, hd, h2, Lk.rev_onto(xs, []), 128n, True{}, (off >> 2n : U32), Q, qoff(off, L, Q, hoff, hQ), hzb(d, L, Q, hQ, hB)), T4.HZ.f(d, Pk.packr(d, Lk.rev_onto(xs, [])), 128n, True{}, Q, 25n, {==}, HW.t(c, d, hd, h2, xs, hl, pre, name, sz, W, hx, hs, Q, hQ, b100)), e148, e356, eS, eCK, SOK(Ustar.ssum(String.append(Ustar.field(100, name), T1.Ktt(c, sz)), 0)), E.name.t(c, d, hd, h2, xs, hl, pre, name, sz, W, hx, off, hoff, hs, b100), Ustar.field(155, SNil{}), E.pre.t(c, d, hd, h2, xs, hl, pre, name, sz, W, hx, off, hoff, hs, b500, b345), {==}, NAMEF(name, hs), E.size.t(c, d, hd, h2, xs, hl, pre, name, sz, W, hx, off, hoff, hs, b136, b124), T2.UNO(sz), E.kind.t(c, d, hd, h2, xs, hl, pre, name, sz, W, hx, off, hoff, hs, b156))

# header_at on a member's header ('0')
def HDRM(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +name: String, +sz: U32, +W: List<&2, U32>, +hx: {xs == BL.app(pre, BL.app(BL.str_bytes(Ustar.field(100, name)), BL.app(BL.str_bytes(T1.HT(Ustar.field(100, name), sz)), W))) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +Q: Nat, +hQ: {Nat.double(Nat.double(Q)) == Pk.lenn(pre) : Nat}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +hs: {T.str_ok(name, 0) == True{} : Bool}, +hM: {Nat.is_lt(Nat.add(Pk.lenn(pre), 512n), 1n+Pk.lenn(xs)) == True{} : Bool}) -> {Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, sz, 48, off, False{}} : Ustar.Hdr}:
  HDRM.t(48, d, hd, h2, xs, hl, pre, name, sz, W, hx, off, hoff, Q, hQ, n, hn, hN, hs, hM, {==})

# A member's data
# ---------------

def rng.k(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre2: List<&2, U32>, +data: List<&2, U32>, +post: List<&2, U32>, +hx2: {xs == BL.app(pre2, BL.app(data, post)) : List<&2, U32>}, +start: U32, +hst: {U32.to_nat(start) == Pk.lenn(pre2) : Nat}, +sz: U32, +hsz: {U32.to_nat(sz) == Pk.lenn(data) : Nat}, +hbd: {BL.bytes_ok(data) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(Pk.lenn(pre2), Pk.lenn(data)), Lk.Bd(d)) == True{} : Bool}, K: Nat, +hK: {Pk.lenn(data) == K : Nat}) -> {T.range(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), start, sz) == (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), data) : Array<U32> & List<&2, U32>}:
  match K:
    case 0n:
      +ed = Equal.trans(List<&2, U32>, [], Lk.URz(BL.app(data, post), Pk.lenn(data), []), data, Equal.sym(List<&2, U32>, Lk.URz(BL.app(data, post), Pk.lenn(data), []), Lk.URz(BL.app(data, post), 0n, []), Equal.cong(Nat, List<&2, U32>, k => Lk.URz(BL.app(data, post), k, []), Pk.lenn(data), 0n, hK)), Lk.URD(data, post, hbd))
      Equal.trans(Array<U32> & List<&2, U32>, BL.unpack_go(U32.to_nat(sz), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), []), (start + sz - 1 : U32)), BL.unpack_go(0n, (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), []), (start + sz - 1 : U32)), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), data),
        Equal.cong(Nat, Array<U32> & List<&2, U32>, k => BL.unpack_go(k, (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), []), (start + sz - 1 : U32)), U32.to_nat(sz), 0n, Equal.trans(Nat, U32.to_nat(sz), Pk.lenn(data), 0n, hsz, hK)),
        Equal.cong(List<&2, U32>, Array<U32> & List<&2, U32>, l => (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), l), [], data, ed))
    case 1n+(+p):
      +P = Pk.lenn(pre2)
      +e1 = Equal.trans(Nat, U32.to_nat(sz), Pk.lenn(data), 1n+p, hsz, hK)
      +hb1 = Nt.lt.sub(Nat.add(P, 1n+p), Nat.add(P, Pk.lenn(data)), Lk.Bd(d), Equal.cong(Nat, Nat, z => Nat.add(P, z), 1n+p, Pk.lenn(data), Equal.sym(Nat, Pk.lenn(data), 1n+p, hK)), hb)
      +hs1 = Lk.uadd(d, h2, start, sz, P, 1n+p, hst, e1, hb1)
      +hj = Lk.dec.ok((start + sz : U32), Nat.add(P, p), Equal.trans(Nat, U32.to_nat((start + sz : U32)), Nat.add(P, 1n+p), 1n+Nat.add(P, p), hs1, Arr.C4.Nat.add_succ(P, p)))
      +R0 = Lk.rev_onto(BL.app(pre2, BL.app(data, post)), [])
      Equal.trans(Array<U32> & List<&2, U32>, BL.unpack_go(U32.to_nat(sz), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), []), (start + sz - 1 : U32)), BL.unpack_go(1n+p, (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), []), (start + sz - 1 : U32)), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), data),
        Equal.cong(Nat, Array<U32> & List<&2, U32>, k => BL.unpack_go(k, (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), []), (start + sz - 1 : U32)), U32.to_nat(sz), 1n+p, e1),
        Equal.trans(Array<U32> & List<&2, U32>, BL.unpack_go(1n+p, (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), []), (start + sz - 1 : U32)), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Lk.URp(Lk.rev_onto(xs, []), 1n+p, P, [])), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), data),
          T4.UGR(d, hd, Lk.rev_onto(xs, []), hl, P, p, [], (start + sz - 1 : U32), hj, Pk.lt.pred(Nat.add(P, p), Lk.Bd(d), Nt.ab.lt(P, p, Lk.Bd(d), hb1))),
          Equal.cong(List<&2, U32>, Array<U32> & List<&2, U32>, l => (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), l), Lk.URp(Lk.rev_onto(xs, []), 1n+p, P, []), data,
            Equal.trans(List<&2, U32>, Lk.URp(Lk.rev_onto(xs, []), 1n+p, P, []), Lk.URp(R0, 1n+p, P, []), data, Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.URp(Lk.rev_onto(l, []), 1n+p, P, []), xs, BL.app(pre2, BL.app(data, post)), hx2),
              Equal.trans(List<&2, U32>, Lk.URp(R0, 1n+p, P, []), Lk.URz(BL.app(data, post), 1n+p, []), data, Lk.URE(pre2, BL.app(data, post), 1n+p, []),
                Equal.trans(List<&2, U32>, Lk.URz(BL.app(data, post), 1n+p, []), Lk.URz(BL.app(data, post), Pk.lenn(data), []), data, Equal.cong(Nat, List<&2, U32>, k => Lk.URz(BL.app(data, post), k, []), 1n+p, Pk.lenn(data), Equal.sym(Nat, Pk.lenn(data), 1n+p, hK)), Lk.URD(data, post, hbd)))))))

def RNG(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre2: List<&2, U32>, +data: List<&2, U32>, +post: List<&2, U32>, +hx2: {xs == BL.app(pre2, BL.app(data, post)) : List<&2, U32>}, +start: U32, +hst: {U32.to_nat(start) == Pk.lenn(pre2) : Nat}, +sz: U32, +hsz: {U32.to_nat(sz) == Pk.lenn(data) : Nat}, +hbd: {BL.bytes_ok(data) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(Pk.lenn(pre2), Pk.lenn(data)), Lk.Bd(d)) == True{} : Bool}) -> {T.range(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), start, sz) == (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), data) : Array<U32> & List<&2, U32>}:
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
def STEPM(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre: List<&2, U32>, +name: String, +data: List<&2, U32>, +Rt: List<&2, U32>, +hx: {xs == BL.app(pre, BL.app(T.member_bytes(name, data), Rt)) : List<&2, U32>}, +off: U32, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +Q: Nat, +hQ: {Nat.double(Nat.double(Q)) == Pk.lenn(pre) : Nat}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +hs: {T.str_ok(name, 0) == True{} : Bool}, +hbd: {BL.bytes_ok(data) == True{} : Bool}, +hM: {Nat.is_lt(Nat.add(Pk.lenn(pre), 512n), 1n+Pk.lenn(xs)) == True{} : Bool}, +hsz: {U32.to_nat(BL.len(data)) == Pk.lenn(data) : Nat}, +hB: {Nat.is_lt(Nat.add(Pk.lenn(pre), 512n), Lk.Bd(d)) == True{} : Bool}) -> {T.hdr_step(Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n)) == T.WStep{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), [T.Member{name, data}], (off + 512 + BL.len(data) + Ustar.padding(BL.len(data)) : U32)} : T.Ws}:
  +sz = BL.len(data)
  +hln = T1.name.len(name, hs)
  +Hb = BL.str_bytes(Ustar.header(name, sz))
  +PD = BL.zeros(U32.to_nat(Ustar.padding(sz)))
  +DP = BL.app(data, PD)
  +F = Ustar.field(100, name)
  +sF = BL.str_bytes(F)
  +sH = BL.str_bytes(T1.HT(F, sz))
  +eH = Equal.trans(List<&2, U32>, Hb, BL.str_bytes(String.append(F, T1.HT(F, sz))), BL.app(sF, sH), Equal.cong(String, List<&2, U32>, s => BL.str_bytes(s), Ustar.header(name, sz), String.append(F, T1.HT(F, sz)), T1.HEQ(name, sz, hln)), Lk.sb.app(F, T1.HT(F, sz)))
  +eZ = Equal.trans(List<&2, U32>, BL.app(BL.app(Hb, DP), Rt), BL.app(Hb, BL.app(DP, Rt)), BL.app(sF, BL.app(sH, BL.app(DP, Rt))), Lk.app.assoc(Hb, DP, Rt),
    Equal.trans(List<&2, U32>, BL.app(Hb, BL.app(DP, Rt)), BL.app(BL.app(sF, sH), BL.app(DP, Rt)), BL.app(sF, BL.app(sH, BL.app(DP, Rt))), Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(l, BL.app(DP, Rt)), Hb, BL.app(sF, sH), eH), Lk.app.assoc(sF, sH, BL.app(DP, Rt))))
  +hxH = Equal.trans(List<&2, U32>, xs, BL.app(pre, BL.app(BL.app(Hb, DP), Rt)), BL.app(pre, BL.app(sF, BL.app(sH, BL.app(DP, Rt)))), hx, Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(pre, l), BL.app(BL.app(Hb, DP), Rt), BL.app(sF, BL.app(sH, BL.app(DP, Rt))), eZ))
  +pre2 = BL.app(pre, Hb)
  +eX2 = Equal.trans(List<&2, U32>, BL.app(pre, BL.app(BL.app(Hb, DP), Rt)), BL.app(pre, BL.app(Hb, BL.app(data, BL.app(PD, Rt)))), BL.app(pre2, BL.app(data, BL.app(PD, Rt))),
    Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(pre, l), BL.app(BL.app(Hb, DP), Rt), BL.app(Hb, BL.app(data, BL.app(PD, Rt))), Equal.trans(List<&2, U32>, BL.app(BL.app(Hb, DP), Rt), BL.app(Hb, BL.app(DP, Rt)), BL.app(Hb, BL.app(data, BL.app(PD, Rt))), Lk.app.assoc(Hb, DP, Rt), Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(Hb, l), BL.app(DP, Rt), BL.app(data, BL.app(PD, Rt)), Lk.app.assoc(data, PD, Rt)))),
    Equal.sym(List<&2, U32>, BL.app(pre2, BL.app(data, BL.app(PD, Rt))), BL.app(pre, BL.app(Hb, BL.app(data, BL.app(PD, Rt)))), Lk.app.assoc(pre, Hb, BL.app(data, BL.app(PD, Rt)))))
  +hx2 = Equal.trans(List<&2, U32>, xs, BL.app(pre, BL.app(BL.app(Hb, DP), Rt)), BL.app(pre2, BL.app(data, BL.app(PD, Rt))), hx, eX2)
  +lp2 = Equal.trans(Nat, Pk.lenn(pre2), Nat.add(Pk.lenn(pre), Pk.lenn(Hb)), Nat.add(Pk.lenn(pre), 512n), Lk.lenn.app(pre, Hb), Equal.cong(Nat, Nat, z => Nat.add(Pk.lenn(pre), z), Pk.lenn(Hb), 512n, LHB(name, sz, hln)))
  +hst = Equal.trans(Nat, U32.to_nat((off + 512 : U32)), Nat.add(Pk.lenn(pre), 512n), Pk.lenn(pre2), Lk.uadd(d, h2, off, 512, Pk.lenn(pre), 512n, hoff, {==}, hB), Equal.sym(Nat, Pk.lenn(pre2), Nat.add(Pk.lenn(pre), 512n), lp2))
  +S = Nat.add(Pk.lenn(pre2), Pk.lenn(data))
  +eS = Equal.trans(Nat, Pk.lenn(xs), Nat.add(Pk.lenn(pre2), Nat.add(Pk.lenn(data), Pk.lenn(BL.app(PD, Rt)))), Nat.add(S, Pk.lenn(BL.app(PD, Rt))),
    Equal.trans(Nat, Pk.lenn(xs), Nat.add(Pk.lenn(pre2), Pk.lenn(BL.app(data, BL.app(PD, Rt)))), Nat.add(Pk.lenn(pre2), Nat.add(Pk.lenn(data), Pk.lenn(BL.app(PD, Rt)))), Lk.lenx(xs, pre2, BL.app(data, BL.app(PD, Rt)), hx2),
      Equal.cong(Nat, Nat, z => Nat.add(Pk.lenn(pre2), z), Pk.lenn(BL.app(data, BL.app(PD, Rt))), Nat.add(Pk.lenn(data), Pk.lenn(BL.app(PD, Rt))), Lk.lenn.app(data, BL.app(PD, Rt)))),
    Equal.sym(Nat, Nat.add(S, Pk.lenn(BL.app(PD, Rt))), Nat.add(Pk.lenn(pre2), Nat.add(Pk.lenn(data), Pk.lenn(BL.app(PD, Rt)))), Arr.C4.Nat.add_assoc(Pk.lenn(pre2), Pk.lenn(data), Pk.lenn(BL.app(PD, Rt)))))
  +hbr = Nt.pref.lt(Pk.lenn(xs), S, Pk.lenn(BL.app(PD, Rt)), Lk.Bd(d), eS, hN)
  %Equal.sym(Ustar.Hdr, Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n), Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, sz, 48, off, False{}}, HDRM(d, hd, h2, xs, hl, pre, name, sz, BL.app(DP, Rt), hxH, off, hoff, Q, hQ, n, hn, hN, hs, hM)) : {T.hdr_step(_) == T.WStep{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), [T.Member{name, data}], (off + 512 + BL.len(data) + Ustar.padding(BL.len(data)) : U32)} : T.Ws}
  %Equal.sym(Array<U32> & List<&2, U32>, T.range(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), (off + 512 : U32), sz), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), data), RNG(d, hd, h2, xs, hl, pre2, data, BL.app(PD, Rt), hx2, (off + 512 : U32), hst, sz, hsz, hbd, hbr)) : {T.step_put(_, name, (off + 512 + BL.len(data) + Ustar.padding(BL.len(data)) : U32)) == T.WStep{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), [T.Member{name, data}], (off + 512 + BL.len(data) + Ustar.padding(BL.len(data)) : U32)} : T.Ws}
  {==}

# the member's bytes: 512, the data, the padding
def LMB(+name: String, +data: List<&2, U32>, +hl: {Nat.is_lt(String.length(name), 101n) == True{} : Bool}) -> {Pk.lenn(T.member_bytes(name, data)) == Nat.add(512n, Nat.add(Pk.lenn(data), Pk.lenn(BL.zeros(U32.to_nat(Ustar.padding(BL.len(data))))))) : Nat}:
  +sz = BL.len(data)
  +Hb = BL.str_bytes(Ustar.header(name, sz))
  +PD = BL.zeros(U32.to_nat(Ustar.padding(sz)))
  Equal.trans(Nat, Pk.lenn(BL.app(Hb, BL.app(data, PD))), Nat.add(Pk.lenn(Hb), Pk.lenn(BL.app(data, PD))), Nat.add(512n, Nat.add(Pk.lenn(data), Pk.lenn(PD))), Lk.lenn.app(Hb, BL.app(data, PD)),
    Equal.trans(Nat, Nat.add(Pk.lenn(Hb), Pk.lenn(BL.app(data, PD))), Nat.add(512n, Pk.lenn(BL.app(data, PD))), Nat.add(512n, Nat.add(Pk.lenn(data), Pk.lenn(PD))), Equal.cong(Nat, Nat, z => Nat.add(z, Pk.lenn(BL.app(data, PD))), Pk.lenn(Hb), 512n, LHB(name, sz, hl)),
      Equal.cong(Nat, Nat, z => Nat.add(512n, z), Pk.lenn(BL.app(data, PD)), Nat.add(Pk.lenn(data), Pk.lenn(PD)), Lk.lenn.app(data, PD))))

# The walk
# --------

def WALK(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, c: List<&2, Md>, f: Nat, +pre: List<&2, U32>, +off: U32, +Q: Nat, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +hx: {xs == BL.app(pre, T.archive(mup(c))) : List<&2, U32>}, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +hQ: {Nat.double(Nat.double(Q)) == Pk.lenn(pre) : Nat}, +ok: {T.members_ok(mup(c)) == True{} : Bool}, +hf: {Nat.is_lt(Pk.lenn(T.archive(mup(c))), Nat.mul(f, 512n)) == True{} : Bool}) -> {T.walk_go(f, T.hdr_step(Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n)), n) == mup(c) : List<&1, T.Member>}:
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
          +sz = BL.len(data)
          +L = Pk.lenn(pre)
          +B = Lk.Bd(d)
          +MB = T.member_bytes(name, data)
          +Rt = T.archive(mup(t))
          +PD = BL.zeros(U32.to_nat(Ustar.padding(sz)))
          +ld = Pk.lenn(data)
          +lp = Pk.lenn(PD)
          +hs = Arr.BP.and.l(T.str_ok(name, 0), BL.bytes_ok(data), Arr.BP.and.l(Bool.and(T.str_ok(name, 0), BL.bytes_ok(data)), T.members_ok(mup(t)), ok))
          +hbd = Arr.BP.and.r(T.str_ok(name, 0), BL.bytes_ok(data), Arr.BP.and.l(Bool.and(T.str_ok(name, 0), BL.bytes_ok(data)), T.members_ok(mup(t)), ok))
          +okt = Arr.BP.and.r(Bool.and(T.str_ok(name, 0), BL.bytes_ok(data)), T.members_ok(mup(t)), ok)
          +hln = T1.name.len(name, hs)
          +Y = Nat.add(ld, lp)
          +eM = Equal.trans(Nat, Pk.lenn(BL.app(MB, Rt)), Nat.add(Pk.lenn(MB), Pk.lenn(Rt)), Nat.add(512n, Nat.add(Y, Pk.lenn(Rt))), Lk.lenn.app(MB, Rt),
            Equal.trans(Nat, Nat.add(Pk.lenn(MB), Pk.lenn(Rt)), Nat.add(Nat.add(512n, Y), Pk.lenn(Rt)), Nat.add(512n, Nat.add(Y, Pk.lenn(Rt))), Equal.cong(Nat, Nat, z => Nat.add(z, Pk.lenn(Rt)), Pk.lenn(MB), Nat.add(512n, Y), LMB(name, data, hln)), Arr.C4.Nat.add_assoc(512n, Y, Pk.lenn(Rt))))
          +Z5 = Nat.add(Y, Pk.lenn(Rt))
          +eN = Equal.trans(Nat, 1n+Pk.lenn(xs), 1n+Nat.add(L, Nat.add(512n, Z5)), Nat.add(L, 1n+Nat.add(512n, Z5)),
            Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(xs), Nat.add(L, Nat.add(512n, Z5)), Equal.trans(Nat, Pk.lenn(xs), Nat.add(L, Pk.lenn(BL.app(MB, Rt))), Nat.add(L, Nat.add(512n, Z5)), Lk.lenx(xs, pre, BL.app(MB, Rt), hx), Equal.cong(Nat, Nat, z => Nat.add(L, z), Pk.lenn(BL.app(MB, Rt)), Nat.add(512n, Z5), eM))),
            Equal.sym(Nat, Nat.add(L, 1n+Nat.add(512n, Z5)), 1n+Nat.add(L, Nat.add(512n, Z5)), Arr.C4.Nat.add_succ(L, Nat.add(512n, Z5))))
          +hM = Nt.lt.sub2(Nat.add(L, 512n), 1n+Pk.lenn(xs), Nat.add(L, 1n+Nat.add(512n, Z5)), eN, Nt.lt.addl(L, 512n, 1n+Nat.add(512n, Z5), Nt.le.addr(512n, Z5)))
          +hB = Nt.ltB(Nat.add(L, 512n), Pk.lenn(xs), B, hM, Pk.lt.pred(Pk.lenn(xs), B, hN))
          +pre1 = BL.app(pre, MB)
          +hx1 = Equal.trans(List<&2, U32>, xs, BL.app(pre, BL.app(MB, Rt)), BL.app(pre1, Rt), hx, Equal.sym(List<&2, U32>, BL.app(pre1, Rt), BL.app(pre, BL.app(MB, Rt)), Lk.app.assoc(pre, MB, Rt)))
          +lpre1 = Equal.trans(Nat, Pk.lenn(pre1), Nat.add(L, Pk.lenn(MB)), Nat.add(L, Nat.add(512n, Y)), Lk.lenn.app(pre, MB), Equal.cong(Nat, Nat, z => Nat.add(L, z), Pk.lenn(MB), Nat.add(512n, Y), LMB(name, data, hln)))
          +hp1 = Nt.pref.lt(Pk.lenn(xs), Pk.lenn(pre1), Pk.lenn(Rt), B, Lk.lenx(xs, pre1, Rt, hx1), hN)
          +S1 = Nat.add(L, 512n)
          +S2 = Nat.add(S1, ld)
          +S3 = Nat.add(S2, lp)
          +e3 = Equal.trans(Nat, S3, Nat.add(S1, Y), Nat.add(L, Nat.add(512n, Y)), Arr.C4.Nat.add_assoc(S1, ld, lp), Arr.C4.Nat.add_assoc(L, 512n, Y))
          +e3p = Equal.trans(Nat, S3, Nat.add(L, Nat.add(512n, Y)), Pk.lenn(pre1), e3, Equal.sym(Nat, Pk.lenn(pre1), Nat.add(L, Nat.add(512n, Y)), lpre1))
          +hS3 = Nt.lt.sub(S3, Pk.lenn(pre1), B, e3p, hp1)
          +hS2 = Nt.ltB(S2, S3, B, Nt.le.addr(S2, lp), hS3)
          +hld = Nt.ltB(ld, S2, B, Lk.le.addl(S1, ld), hS2)
          +hsz = Lk.len.vd(data, d, h2, hld)
          +u1 = Lk.uadd(d, h2, off, 512, L, 512n, hoff, {==}, hB)
          +u2 = Lk.uadd(d, h2, (off + 512 : U32), sz, S1, ld, u1, hsz, hS2)
          +u3 = Lk.uadd(d, h2, (off + 512 + sz : U32), Ustar.padding(sz), S2, lp, u2, Equal.sym(Nat, lp, U32.to_nat(Ustar.padding(sz)), Lk.lenn.zeros(U32.to_nat(Ustar.padding(sz)))), hS3)
          +hoff1 = Equal.trans(Nat, U32.to_nat((off + 512 + BL.len(data) + Ustar.padding(BL.len(data)) : U32)), S3, Pk.lenn(pre1), u3, e3p)
          +Xp = Nat.add(U32.to_nat(sz), U32.to_nat(Ustar.padding(sz)))
          +Q1 = Nat.add(Q, Nat.add(128n, Pk.q4(Xp)))
          +eXp = Nt.uaeq(sz, Ustar.padding(sz), ld, lp, hsz, Equal.sym(Nat, lp, U32.to_nat(Ustar.padding(sz)), Lk.lenn.zeros(U32.to_nat(Ustar.padding(sz)))))
          +hQ1 = Equal.trans(Nat, Nat.double(Nat.double(Q1)), Nat.add(Nat.double(Nat.double(Q)), Nat.double(Nat.double(Nat.add(128n, Pk.q4(Xp))))), Pk.lenn(pre1), Nt.DDA(Q, Nat.add(128n, Pk.q4(Xp))),
            Equal.trans(Nat, Nat.add(Nat.double(Nat.double(Q)), Nat.double(Nat.double(Nat.add(128n, Pk.q4(Xp))))), Nat.add(L, Nat.double(Nat.double(Nat.add(128n, Pk.q4(Xp))))), Pk.lenn(pre1), Equal.cong(Nat, Nat, z => Nat.add(z, Nat.double(Nat.double(Nat.add(128n, Pk.q4(Xp))))), Nat.double(Nat.double(Q)), L, hQ),
              Equal.trans(Nat, Nat.add(L, Nat.double(Nat.double(Nat.add(128n, Pk.q4(Xp))))), Nat.add(L, Nat.add(512n, Nat.double(Nat.double(Pk.q4(Xp))))), Pk.lenn(pre1), Equal.cong(Nat, Nat, z => Nat.add(L, z), Nat.double(Nat.double(Nat.add(128n, Pk.q4(Xp)))), Nat.add(512n, Nat.double(Nat.double(Pk.q4(Xp)))), Nt.DDA(128n, Pk.q4(Xp))),
                Equal.trans(Nat, Nat.add(L, Nat.add(512n, Nat.double(Nat.double(Pk.q4(Xp))))), Nat.add(L, Nat.add(512n, Y)), Pk.lenn(pre1), Equal.cong(Nat, Nat, z => Nat.add(L, Nat.add(512n, z)), Nat.double(Nat.double(Pk.q4(Xp))), Y, Equal.trans(Nat, Nat.double(Nat.double(Pk.q4(Xp))), Xp, Y, PADq(sz), eXp)),
                  Equal.sym(Nat, Pk.lenn(pre1), Nat.add(L, Nat.add(512n, Y)), lpre1)))))
          +hf1a = Nt.lt.sub(Nat.add(512n, Z5), Pk.lenn(BL.app(MB, Rt)), Nat.add(512n, Nat.mul(p, 512n)), Equal.sym(Nat, Pk.lenn(BL.app(MB, Rt)), Nat.add(512n, Z5), eM), hf)
          +hf1 = Nt.ltB(Pk.lenn(Rt), Z5, Nat.mul(p, 512n), Lk.le.addl(Y, Pk.lenn(Rt)), Nt.lt.addl.inv(512n, Z5, Nat.mul(p, 512n), hf1a))
          %Equal.sym(T.Ws, T.hdr_step(Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n)), T.WStep{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), [T.Member{name, data}], (off + 512 + BL.len(data) + Ustar.padding(BL.len(data)) : U32)}, STEPM(d, hd, h2, xs, hl, pre, name, data, Rt, hx, off, hoff, Q, hQ, n, hn, hN, hs, hbd, hM, hsz, hB)) : {T.walk_go(1n+p, _, n) == mup(Con{Md{name, data}, t}) : List<&1, T.Member>}
          Equal.cong(List<&1, T.Member>, List<&1, T.Member>, l => Con{T.Member{name, data}, l}, T.walk_go(p, T.hdr_step(Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), (off + 512 + BL.len(data) + Ustar.padding(BL.len(data)) : U32), n)), n), mup(t),
            WALK(d, hd, h2, xs, hl, t, p, pre1, (off + 512 + BL.len(data) + Ustar.padding(BL.len(data)) : U32), Q1, n, hn, hN, hx1, hoff1, hQ1, okt, hf1))

# The laws
# --------

# unarchive(archive(ms)) at the depth pack_sized picks, for a K with
# 2^(1 + K) the large bound
def TARd(+c: List<&2, Md>, +K: Nat, +hK1: {Nat.is_lt(1n+K, 32n) == True{} : Bool}, +hq: {BL.pow2(30n) == BL.pow2(1n+K) : U32}, +hK2: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +h1023: {Nat.is_lt(1023n, Arr.AR.P2(1n+K)) == True{} : Bool}, +ok: {T.members_ok(mup(c)) == True{} : Bool}, +big: {BL.large(T.archive(mup(c))) == True{} : Bool}) -> {T.unarchive(T.archive(mup(c))) == mup(c) : List<&1, T.Member>}:
  +xs = T.archive(mup(c))
  +hM0 = Lk.M1024(K, Pk.lenn(xs), Lk.large.bd(K, hK1, hq, hK2, xs, big), h1023)
  +hB = Nt.WKN(Pk.lenn(xs), 20n, 1024n, Lk.Bd(K), {==}, hM0)
  +D = Lk.DZ(xs)
  +hd = Lk.DZ.e(xs, K, hK2, hB)
  +h2 = Lk.DZ.e2(xs, K, hK2, hB)
  +room = Lk.DZ.room(xs, K, hK2, hB)
  +hl = Arr.V.Lt.mono(Pk.lenn(Lk.rev_onto(xs, [])), 16n, Lk.Bd(D), room)
  +hN = Nt.lt.sub(1n+Pk.lenn(xs), 1n+Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(D), Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(xs), Pk.lenn(Lk.rev_onto(xs, [])), Equal.sym(Nat, Pk.lenn(Lk.rev_onto(xs, [])), Pk.lenn(xs), Lk.ro.len0(xs))), Nt.ab.s(Pk.lenn(Lk.rev_onto(xs, [])), 15n, Lk.Bd(D), room))
  +hn = Lk.len.vd(xs, D, h2, Pk.lt.pred(Pk.lenn(xs), Lk.Bd(D), hN))
  %Equal.sym(Words.Sink, BL.pack_sized(xs), Words.Sink{Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(xs, []))), U32.shln(1, D), Lk.posn(xs, 0)}, Lk.PS.eq(xs, K, hK2, hB)) : {T.walk_of(_, BL.len(xs)) == mup(c) : List<&1, T.Member>}
  WALK(D, hd, h2, xs, hl, c, U32.to_nat((BL.len(xs) / 512 + 1 : U32)), [], 0, 0n, BL.len(xs), hn, hN, {==}, {==}, {==}, ok, Lk.FUEL0(D, h2, BL.len(xs), Pk.lenn(xs), hn, hN))

def TARu(+c: List<&2, Md>, +ok: {T.members_ok(mup(c)) == True{} : Bool}, +big: {BL.large(T.archive(mup(c))) == True{} : Bool}) -> {T.unarchive(T.archive(mup(c))) == mup(c) : List<&1, T.Member>}:
  TARd(c, 29n, {==}, {==}, {==}, Nt.H1023(13n, 29n, 10n, {==}, {==}), ok, big)

# the tar law, on a copy of the members
def TARc(-ms: List<&1, T.Member>, r: Sigma<&2, &2, List<&2, Md>, c => {mup(c) == ms : List<&1, T.Member>}>, +ok: {T.members_ok(ms) == True{} : Bool}, +big: {BL.large(T.archive(ms)) == True{} : Bool}) -> {T.unarchive(T.archive(ms)) == ms : List<&1, T.Member>}:
  match r:
    case (+c, +ec):
      +ok2 = Equal.trans(Bool, T.members_ok(mup(c)), T.members_ok(ms), True{}, Equal.cong(List<&1, T.Member>, Bool, l => T.members_ok(l), mup(c), ms, ec), ok)
      +big2 = Equal.trans(Bool, BL.large(T.archive(mup(c))), BL.large(T.archive(ms)), True{}, Equal.cong(List<&1, T.Member>, Bool, l => BL.large(T.archive(l)), mup(c), ms, ec), big)
      Equal.trans(List<&1, T.Member>, T.unarchive(T.archive(ms)), T.unarchive(T.archive(mup(c))), ms,
        Equal.sym(List<&1, T.Member>, T.unarchive(T.archive(mup(c))), T.unarchive(T.archive(ms)), Equal.cong(List<&1, T.Member>, List<&1, T.Member>, l => T.unarchive(T.archive(l)), mup(c), ms, ec)),
        Equal.trans(List<&1, T.Member>, T.unarchive(T.archive(mup(c))), mup(c), ms, TARu(c, ok2, big2), ec))

# the archive is bytes
def ARB(c: List<&2, Md>, +ok: {T.members_ok(mup(c)) == True{} : Bool}) -> {BL.bytes(T.archive(mup(c))) == T.archive(mup(c)) : List<&2, U32>}:
  match c:
    case Nil{}:
      T2.bytes.zeros(1024n)
    case Con{Md{+name, +data}, +t}:
      +sz = BL.len(data)
      +hs = Arr.BP.and.l(T.str_ok(name, 0), BL.bytes_ok(data), Arr.BP.and.l(Bool.and(T.str_ok(name, 0), BL.bytes_ok(data)), T.members_ok(mup(t)), ok))
      +hbd = Arr.BP.and.r(T.str_ok(name, 0), BL.bytes_ok(data), Arr.BP.and.l(Bool.and(T.str_ok(name, 0), BL.bytes_ok(data)), T.members_ok(mup(t)), ok))
      +okt = Arr.BP.and.r(Bool.and(T.str_ok(name, 0), BL.bytes_ok(data)), T.members_ok(mup(t)), ok)
      +hln = T1.name.len(name, hs)
      +F = Ustar.field(100, name)
      +Hs = Ustar.header(name, sz)
      +Hb = BL.str_bytes(Hs)
      +PD = BL.zeros(U32.to_nat(Ustar.padding(sz)))
      +DP = BL.app(data, PD)
      +MB = BL.app(Hb, DP)
      +Rt = T.archive(mup(t))
      +cokF = Equal.trans(Bool, BL.chars_ok(F), BL.chars_ok(String.append(name, Ustar.sfill(T1.fsn(name), 0, SNil{}))), True{}, Equal.cong(String, Bool, s => BL.chars_ok(s), F, String.append(name, Ustar.sfill(T1.fsn(name), 0, SNil{})), T1.FLD(name, hln)), T2.cok.F(name, hs))
      +cokH = Equal.trans(Bool, BL.chars_ok(Hs), BL.chars_ok(String.append(F, T1.HT(F, sz))), True{}, Equal.cong(String, Bool, s => BL.chars_ok(s), Hs, String.append(F, T1.HT(F, sz)), T1.HEQ(name, sz, hln)), Lk.chars_ok.app(F, T1.HT(F, sz), cokF, T2.cok.HT(F, sz)))
      +eHb = Lk.bytes.sb(Hs, cokH)
      +eDP = Equal.trans(List<&2, U32>, BL.bytes(DP), BL.app(BL.bytes(data), BL.bytes(PD)), DP, T2.bytes.app(data, PD),
        Equal.trans(List<&2, U32>, BL.app(BL.bytes(data), BL.bytes(PD)), BL.app(data, BL.bytes(PD)), DP, Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(l, BL.bytes(PD)), BL.bytes(data), data, T2.bytes.ok(data, hbd)), Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(data, l), BL.bytes(PD), PD, T2.bytes.zeros(U32.to_nat(Ustar.padding(sz))))))
      +eMB = Equal.trans(List<&2, U32>, BL.bytes(MB), BL.app(BL.bytes(Hb), BL.bytes(DP)), MB, T2.bytes.app(Hb, DP),
        Equal.trans(List<&2, U32>, BL.app(BL.bytes(Hb), BL.bytes(DP)), BL.app(Hb, BL.bytes(DP)), MB, Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(l, BL.bytes(DP)), BL.bytes(Hb), Hb, eHb), Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(Hb, l), BL.bytes(DP), DP, eDP)))
      Equal.trans(List<&2, U32>, BL.bytes(BL.app(MB, Rt)), BL.app(BL.bytes(MB), BL.bytes(Rt)), BL.app(MB, Rt), T2.bytes.app(MB, Rt),
        Equal.trans(List<&2, U32>, BL.app(BL.bytes(MB), BL.bytes(Rt)), BL.app(MB, BL.bytes(Rt)), BL.app(MB, Rt), Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(l, BL.bytes(Rt)), BL.bytes(MB), MB, eMB), Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(MB, l), BL.bytes(Rt), Rt, ARB(t, okt))))
