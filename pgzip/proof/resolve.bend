# Lemma D (LAWS.bend resolve_lanes): resolve.bend's rmap_go, on the lanes
# of a mirror tree ty that hold ys and a window tree tw whose bytes are
# wl's, gives the arrays back and writes put_all of rmap(wl, ys): the
# array code is the list-level substitution the spec-level laws use.
import Base
import ../../deflate/SPEC.bend as S
import ../specx.bend as X
import ../specm.bend as M
import ../resolve.bend as R
import ../../byte-words/words.bend as Words
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/gget.bend as G
import ../../proof-kit/nat.bend as Nt
import ./plan.bend as Pp
import ./lst.bend as Ls

# Reads
# -----

def lane.ok(+t: Arr.D.BT, +j: U32) -> {R.lane_at(Arr.AR.toArr(t), j) == (Arr.AR.toArr(t), M.L16(t, j)) : Array<U32> & U32}:
  Equal.cong(Array<U32> & U32, Array<U32> & U32, q => R.lane_of(q, ((j .&. 1) << 4n : U32)), Array.get(U32, Arr.AR.toArr(t), (j >> 1n : U32)), (Arr.AR.toArr(t), Arr.D.bt.get(t, (j >> 1n : U32))), G.gget(t, (j >> 1n : U32)))

def byte.ok(+t: Arr.D.BT, +k: U32) -> {Words.byte_at(Arr.AR.toArr(t), k) == (Arr.AR.toArr(t), M.B8(t, k)) : Array<U32> & U32}:
  Equal.cong(Array<U32> & U32, Array<U32> & U32, q => Words.wb_of(q, ((k .&. 3) << 3n : U32)), Array.get(U32, Arr.AR.toArr(t), (k >> 2n : U32)), (Arr.AR.toArr(t), Arr.D.bt.get(t, (k >> 2n : U32))), G.gget(t, (k >> 2n : U32)))

# SPEC's at past the end is 0
def at.past(+xs: List<&2, U32>, +i: Nat, h: {Nat.is_le(List.length(&2, U32, xs), i) == True{} : Bool}) -> {S.at(xs, i) == 0 : U32}:
  match xs i:
    case Nil{} i:
      {==}
    case Con{+x, +t} 0n:
      Arr.C1.Bool.clash.ft({S.at(Con{x, t}, 0n) == 0 : U32}, h)
    case Con{+x, +t} 1n+(+p):
      at.past(t, p, h)

# The window check gives every byte
# ---------------------------------

def neq.le(+x: Nat, +y: Nat, h: {Nat.is_eq(x, y) == False{} : Bool}, h1: {Nat.is_le(x, y) == True{} : Bool}) -> {Nat.is_le(1n+x, y) == True{} : Bool}:
  match x y:
    case 0n 0n:
      Arr.C1.Bool.clash.tf({Nat.is_le(1n, 0n) == True{} : Bool}, h)
    case 0n 1n+(+q):
      Ls.le0(q)
    case 1n+(+p) 0n:
      Arr.C1.Bool.clash.ft({Nat.is_le(2n+p, 0n) == True{} : Bool}, h1)
    case 1n+(+p) 1n+(+q):
      neq.le(p, q, h, h1)

def ne.le(+a: U32, +b: U32, h: {U32.is_eq(a, b) == False{} : Bool}, h1: {Nat.is_le(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}) -> {Nat.is_le(1n+U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}:
  +h2 = Equal.trans(Bool, Cmp.is_eq(Nat.cmp(U32.to_nat(a), U32.to_nat(b))), Cmp.is_eq(U32.cmp(a, b)), False{}, Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), U32.cmp(a, b), Arr.BP.U.cmp(a, b)), h)
  neq.le(U32.to_nat(a), U32.to_nat(b), h2, h1)

# a <= b: not b < a
def le.nlt(+a: Nat, +b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_lt(b, a) == False{} : Bool}:
  match a b:
    case 0n b:
      Arr.V.Lt.no0(b)
    case 1n+(+p) 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, 1n+p) == False{} : Bool}, h)
    case 1n+(+p) 1n+(+q):
      le.nlt(p, q, h)

def add0l(+x: Nat) -> {Nat.add(0n, x) == x : Nat}:
  {==}

# pw: the check from k0 (n0 as a Nat) on, n bytes, gives byte k for
# k0 <= k < k0 + n = bd
def pw(n: Nat, +tw: Arr.D.BT, +wl: List<&2, U32>, +k0: U32, +n0: Nat, +e0: {U32.to_nat(k0) == n0 : Nat}, +bd: Nat, +ebd: {Nat.add(n0, n) == bd : Nat}, +k: U32, c: Bool, ec: {U32.is_eq(k0, k) == c : Bool}, h: {M.wok(n, tw, wl, k0) == True{} : Bool}, +h1: {Nat.is_le(n0, U32.to_nat(k)) == True{} : Bool}, h2: {Nat.is_lt(U32.to_nat(k), bd) == True{} : Bool}) -> {M.B8(tw, k) == S.at(wl, U32.to_nat(k)) : U32}:
  match n c:
    case 0n c:
      +h3 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(k), n0), Nat.is_lt(U32.to_nat(k), bd), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(k), z), n0, bd, Equal.trans(Nat, n0, Nat.add(n0, 0n), bd, Equal.sym(Nat, Nat.add(n0, 0n), n0, Arr.C4.Nat.add_zero(n0)), ebd)), h2)
      Arr.C1.Bool.clash.tf({M.B8(tw, k) == S.at(wl, U32.to_nat(k)) : U32}, Equal.trans(Bool, True{}, Nat.is_lt(U32.to_nat(k), n0), False{}, Equal.sym(Bool, Nat.is_lt(U32.to_nat(k), n0), True{}, h3), le.nlt(n0, U32.to_nat(k), h1)))
    case 1n+(+m) True{}:
      +ek = Nt.ueq(k0, k, ec)
      %ek : {M.B8(tw, _) == S.at(wl, U32.to_nat(_)) : U32}
      Nt.ueq(M.B8(tw, k0), S.at(wl, U32.to_nat(k0)), Arr.BP.and.l(U32.is_eq(M.B8(tw, k0), S.at(wl, U32.to_nat(k0))), M.wok(m, tw, wl, (k0 + 1 : U32)), h))
    case 1n+(+m) False{}:
      +k1 = (k0 + 1 : U32)
      +h1a = Equal.trans(Bool, Nat.is_le(U32.to_nat(k0), U32.to_nat(k)), Nat.is_le(n0, U32.to_nat(k)), True{}, Equal.cong(Nat, Bool, z => Nat.is_le(z, U32.to_nat(k)), U32.to_nat(k0), n0, e0), h1)
      +lt0 = ne.le(k0, k, ec, h1a)
      +lt1 = Equal.trans(Bool, Nat.is_le(1n+n0, U32.to_nat(k)), Nat.is_le(1n+U32.to_nat(k0), U32.to_nat(k)), True{}, Equal.cong(Nat, Bool, z => Nat.is_le(1n+z, U32.to_nat(k)), n0, U32.to_nat(k0), Equal.sym(Nat, U32.to_nat(k0), n0, e0)), lt0)
      +hs = Nt.succ.gen(k0, n0, e0, Nt.lelt(1n+n0, U32.to_nat(k), Arr.C4.Nat.up(32n, 1n), Ls.le.lt1(1n+n0, U32.to_nat(k), lt1), Nt.u.val(k)))
      +ebd2 = Equal.trans(Nat, Nat.add(1n+n0, m), Nat.add(n0, 1n+m), bd, Equal.sym(Nat, Nat.add(n0, 1n+m), 1n+Nat.add(n0, m), Ls.add.succ(n0, m)), ebd)
      pw(m, tw, wl, k1, 1n+n0, hs, bd, ebd2, k, U32.is_eq(k1, k), {==}, Arr.BP.and.r(U32.is_eq(M.B8(tw, k0), S.at(wl, U32.to_nat(k0))), M.wok(m, tw, wl, k1), h), lt1, h2)

# Resolving one element
# ---------------------

# N is the window size, 32768, kept abstract
def res.d.go(+N: Nat, +tw: Arr.D.BT, +wl: List<&2, U32>, +hl: {Nat.is_le(List.length(&2, U32, wl), N) == True{} : Bool}, +hwk: {M.wok(N, tw, wl, 0) == True{} : Bool}, +x: U32, d: Bool, hk: {Nat.is_lt(U32.to_nat((x - 256 : U32)), N) == d : Bool}, +eK: {U32.to_nat((x - 256 : U32)) == Nat.sub(U32.to_nat(x), U32.to_nat(256)) : Nat}) -> {R.res.k(Arr.AR.toArr(tw), (x - 256 : U32), d) == (Arr.AR.toArr(tw), S.at(wl, Nat.sub(U32.to_nat(x), U32.to_nat(256)))) : Array<U32> & U32}:
  match d:
    case True{}:
      +k = (x - 256 : U32)
      +i = Nat.sub(U32.to_nat(x), U32.to_nat(256))
      +eb = pw(N, tw, wl, 0, 0n, {==}, N, add0l(N), k, U32.is_eq(0, k), {==}, hwk, Ls.le0(U32.to_nat(k)), hk)
      Equal.trans(Array<U32> & U32, Words.byte_at(Arr.AR.toArr(tw), k), (Arr.AR.toArr(tw), M.B8(tw, k)), (Arr.AR.toArr(tw), S.at(wl, i)), byte.ok(tw, k),
        Equal.cong(U32, Array<U32> & U32, v => (Arr.AR.toArr(tw), v), M.B8(tw, k), S.at(wl, i),
          Equal.trans(U32, M.B8(tw, k), S.at(wl, U32.to_nat(k)), S.at(wl, i), eb, Equal.cong(Nat, U32, z => S.at(wl, z), U32.to_nat(k), i, eK))))
    case False{}:
      +k = (x - 256 : U32)
      +i = Nat.sub(U32.to_nat(x), U32.to_nat(256))
      +h1 = Pp.nlt.le(U32.to_nat(k), N, hk)
      +h2 = Ls.le.trans(List.length(&2, U32, wl), N, U32.to_nat(k), hl, h1)
      +h3 = Equal.trans(Bool, Nat.is_le(List.length(&2, U32, wl), i), Nat.is_le(List.length(&2, U32, wl), U32.to_nat(k)), True{}, Equal.cong(Nat, Bool, z => Nat.is_le(List.length(&2, U32, wl), z), i, U32.to_nat(k), Equal.sym(Nat, U32.to_nat(k), i, eK)), h2)
      Equal.cong(U32, Array<U32> & U32, v => (Arr.AR.toArr(tw), v), 0, S.at(wl, i), Equal.sym(U32, S.at(wl, i), 0, at.past(wl, i, h3)))

def res.d(+tw: Arr.D.BT, +wl: List<&2, U32>, +hl: {Nat.is_le(List.length(&2, U32, wl), U32.to_nat(32768)) == True{} : Bool}, +hwk: {M.wok(U32.to_nat(32768), tw, wl, 0) == True{} : Bool}, +x: U32, d: Bool, ed: {U32.is_lt((x - 256 : U32), 32768) == d : Bool}, +hx: {U32.is_lt(x, 256) == False{} : Bool}) -> {R.res.k(Arr.AR.toArr(tw), (x - 256 : U32), d) == (Arr.AR.toArr(tw), S.at(wl, Nat.sub(U32.to_nat(x), U32.to_nat(256)))) : Array<U32> & U32}:
  +hn = Equal.trans(Bool, Nat.is_lt(U32.to_nat(x), U32.to_nat(256)), U32.is_lt(x, 256), False{}, Equal.sym(Bool, U32.is_lt(x, 256), Nat.is_lt(U32.to_nat(x), U32.to_nat(256)), Arr.AR.u32.lt(x, 256)), hx)
  +eK = Arr.BP.U.sub(x, 256, hn)
  +hk = Equal.trans(Bool, Nat.is_lt(U32.to_nat((x - 256 : U32)), U32.to_nat(32768)), U32.is_lt((x - 256 : U32), 32768), d, Equal.sym(Bool, U32.is_lt((x - 256 : U32), 32768), Nat.is_lt(U32.to_nat((x - 256 : U32)), U32.to_nat(32768)), Arr.AR.u32.lt((x - 256 : U32), 32768)), ed)
  res.d.go(U32.to_nat(32768), tw, wl, hl, hwk, x, d, hk, eK)

def res.c(+tw: Arr.D.BT, +wl: List<&2, U32>, +hl: {Nat.is_le(List.length(&2, U32, wl), U32.to_nat(32768)) == True{} : Bool}, +hwk: {M.wok(U32.to_nat(32768), tw, wl, 0) == True{} : Bool}, +x: U32, c: Bool, ec: {U32.is_lt(x, 256) == c : Bool}) -> {R.res.if(Arr.AR.toArr(tw), x, c) == (Arr.AR.toArr(tw), X.res.if(wl, x, c)) : Array<U32> & U32}:
  match c:
    case True{}:
      {==}
    case False{}:
      res.d(tw, wl, hl, hwk, x, U32.is_lt((x - 256 : U32), 32768), {==}, ec)

# what x stands for, read from the window tree, is rmap's
def res.ok(+tw: Arr.D.BT, +wl: List<&2, U32>, +hl: {Nat.is_le(List.length(&2, U32, wl), U32.to_nat(32768)) == True{} : Bool}, +hwk: {M.wok(U32.to_nat(32768), tw, wl, 0) == True{} : Bool}, +x: U32) -> {R.res_at(Arr.AR.toArr(tw), x) == (Arr.AR.toArr(tw), X.res(wl, x)) : Array<U32> & U32}:
  res.c(tw, wl, hl, hwk, x, U32.is_lt(x, 256), {==})

# Resolving the lanes
# -------------------

# one lane, holding x, resolved into the sink
def rstep.ok(+tw: Arr.D.BT, +ty: Arr.D.BT, +wl: List<&2, U32>, +hl: {Nat.is_le(List.length(&2, U32, wl), U32.to_nat(32768)) == True{} : Bool}, +hwk: {M.wok(U32.to_nat(32768), tw, wl, 0) == True{} : Bool}, -out: Words.Sink, +j: U32, +x: U32, +ex: {M.L16(ty, j) == x : U32}) -> {R.rstep(R.Rs{Arr.AR.toArr(tw), Arr.AR.toArr(ty), out}, j) == R.Rs{Arr.AR.toArr(tw), Arr.AR.toArr(ty), Words.put_byte(out, X.res(wl, x))} : R.Rs}:
  +e1 = Equal.trans(Array<U32> & U32, R.lane_at(Arr.AR.toArr(ty), j), (Arr.AR.toArr(ty), M.L16(ty, j)), (Arr.AR.toArr(ty), x), lane.ok(ty, j), Equal.cong(U32, Array<U32> & U32, v => (Arr.AR.toArr(ty), v), M.L16(ty, j), x, ex))
  Equal.trans(R.Rs, R.rstep.x(R.lane_at(Arr.AR.toArr(ty), j), Arr.AR.toArr(tw), out), R.rstep.x((Arr.AR.toArr(ty), x), Arr.AR.toArr(tw), out), R.Rs{Arr.AR.toArr(tw), Arr.AR.toArr(ty), Words.put_byte(out, X.res(wl, x))},
    Equal.cong(Array<U32> & U32, R.Rs, r => R.rstep.x(r, Arr.AR.toArr(tw), out), R.lane_at(Arr.AR.toArr(ty), j), (Arr.AR.toArr(ty), x), e1),
    Equal.cong(Array<U32> & U32, R.Rs, r => R.rstep.b(r, Arr.AR.toArr(ty), out), R.res_at(Arr.AR.toArr(tw), x), (Arr.AR.toArr(tw), X.res(wl, x)), res.ok(tw, wl, hl, hwk, x)))

# the n = length(ys) lanes from j, holding ys, resolved into the sink:
# what put_all writes for rmap(wl, ys)
def rmap.ok(+ys: List<&2, U32>, +tw: Arr.D.BT, +ty: Arr.D.BT, +wl: List<&2, U32>, +hl: {Nat.is_le(List.length(&2, U32, wl), U32.to_nat(32768)) == True{} : Bool}, +hwk: {M.wok(U32.to_nat(32768), tw, wl, 0) == True{} : Bool}, -out: Words.Sink, +j: U32, +h: {M.holds16(ys, ty, j) == True{} : Bool}) -> {R.rmap_go(List.length(&2, U32, ys), R.Rs{Arr.AR.toArr(tw), Arr.AR.toArr(ty), out}, j) == R.Rs{Arr.AR.toArr(tw), Arr.AR.toArr(ty), R.put_all(X.rmap(wl, ys), out)} : R.Rs}:
  match ys:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      +ex = Nt.ueq(M.L16(ty, j), x, Arr.BP.and.l(U32.is_eq(M.L16(ty, j), x), M.holds16(r, ty, (j + 1 : U32)), h))
      +ih = rmap.ok(r, tw, ty, wl, hl, hwk, Words.put_byte(out, X.res(wl, x)), (j + 1 : U32), Arr.BP.and.r(U32.is_eq(M.L16(ty, j), x), M.holds16(r, ty, (j + 1 : U32)), h))
      Equal.trans(R.Rs, R.rmap_go(List.length(&2, U32, r), R.rstep(R.Rs{Arr.AR.toArr(tw), Arr.AR.toArr(ty), out}, j), (j + 1 : U32)), R.rmap_go(List.length(&2, U32, r), R.Rs{Arr.AR.toArr(tw), Arr.AR.toArr(ty), Words.put_byte(out, X.res(wl, x))}, (j + 1 : U32)), R.Rs{Arr.AR.toArr(tw), Arr.AR.toArr(ty), R.put_all(X.rmap(wl, r), Words.put_byte(out, X.res(wl, x)))},
        Equal.cong(R.Rs, R.Rs, s => R.rmap_go(List.length(&2, U32, r), s, (j + 1 : U32)), R.rstep(R.Rs{Arr.AR.toArr(tw), Arr.AR.toArr(ty), out}, j), R.Rs{Arr.AR.toArr(tw), Arr.AR.toArr(ty), Words.put_byte(out, X.res(wl, x))}, rstep.ok(tw, ty, wl, hl, hwk, out, j, x, ex)),
        ih)
