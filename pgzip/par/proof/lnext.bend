# The table after a region (resw.bend's next): its window entries are the
# last 32 KiB of what the region's lanes stand for, looked up in the table
# before it (NEXT). And the lanes a region starts from (chain.bend's mk_arr):
# the markers 256 + k stand for the window through any table for it (MARKS).
# Written by gen_lnext.py.
import Base
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/bytes.bend as By
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../../../deflate/proof/fout.bend as Fo
import ../../../deflate/proof/fsym.bend as Fs
import ../../../deflate/proof/hb3.bend as Hb3
import ../../../deflate/proof/lzt.bend as Lzt
import ../../../deflate/proof/spec.bend as S
import ../lane.bend as Ln
import ../resw.bend as Rw
import ../mark.bend as Mk
import ./lrep.bend as R
import ./lcopy.bend as Lc
import ./lloop.bend as Ll
import ./lres.bend as Rs
import ./ltab.bend as Tb

def Sp.pick(q: Bool, +x: U32, +y: U32, +z: U32, +j: Nat, +k: Nat, +hq: {Nat.is_eq(j, k) == q : Bool}, +hj: {Nat.is_lt(j, 1n+k) == True{} : Bool}, ih: {Nat.is_lt(j, k) == True{} : Bool} -> {y == z : U32}) -> {Bool.pick(U32, q, x, y) == Bool.pick(U32, q, x, z) : U32}:
  match q:
    case True{}:
      {==}
    case False{}:
      ih(Tb.lt.of(j, k, hj, hq))

# the first bytes of a longer list are the shorter's, from its end on
def Sp.app(A: List<&2, U32>, +B: List<&2, U32>, +j: Nat, +hj: {Nat.is_lt(j, Pk.lenn(A)) == True{} : Bool}) -> {Pk.Sp(Lk.lapp(A, B), Nat.add(Pk.lenn(B), j)) == Pk.Sp(A, j) : U32}:
  match A:
    case Nil{}:
      Nt.nolt0({Pk.Sp(B, Nat.add(Pk.lenn(B), j)) == 0 : U32}, j, hj)
    case Con{+b, +t}:
      +n = Nat.add(Pk.lenn(B), j)
      +e1 = Equal.trans(Bool, Nat.is_eq(n, Pk.lenn(Lk.lapp(t, B))), Nat.is_eq(n, Nat.add(Pk.lenn(B), Pk.lenn(t))), Nat.is_eq(j, Pk.lenn(t)),
        Equal.cong(Nat, Bool, z => Nat.is_eq(n, z), Pk.lenn(Lk.lapp(t, B)), Nat.add(Pk.lenn(B), Pk.lenn(t)), Equal.trans(Nat, Pk.lenn(Lk.lapp(t, B)), Nat.add(Pk.lenn(t), Pk.lenn(B)), Nat.add(Pk.lenn(B), Pk.lenn(t)), Hb3.lenn.lapp(t, B), Nt.add.comm(Pk.lenn(t), Pk.lenn(B)))),
        Arr.AR.eq.sh(Pk.lenn(B), j, Pk.lenn(t)))
      %Equal.sym(Bool, Nat.is_eq(n, Pk.lenn(Lk.lapp(t, B))), Nat.is_eq(j, Pk.lenn(t)), e1) : {Bool.pick(U32, _, U32.and(b, 255), Pk.Sp(Lk.lapp(t, B), n)) == Pk.Sp(Con{b, t}, j) : U32}
      Sp.pick(Nat.is_eq(j, Pk.lenn(t)), U32.and(b, 255), Pk.Sp(Lk.lapp(t, B), n), Pk.Sp(t, j), j, Pk.lenn(t), {==}, hj, hh => Sp.app(t, B, j, hh))

# The next table
# --------------

def nput(+n: Arr.D.BT, +j: Nat, +a: U32, +b: U32) -> Arr.D.BT:
  Arr.AR.A.put(16n, Arr.AR.A.put(16n, n, 256n+j, a), 257n+j, b)

# what the loop leaves
def NR(+W: List<&2, U32>, -o: Array<U32>, -t: Array<U32>, +j: Nat, -r: Rw.Nt) -> Data:
  Sigma<&2, &2, Arr.D.BT, n => +Sigma<{r == Rw.Nt{o, t, Arr.AR.toArr(n)} : Rw.Nt}, _ => {Tb.GT(n, 256n, W, j) == True{} : Bool}>>

def NR.tr(+W: List<&2, U32>, -o: Array<U32>, -t: Array<U32>, +j: Nat, -r: Rw.Nt, -r2: Rw.Nt, +er: {r == r2 : Rw.Nt}, s: NR(W, o, t, j, r2)) -> NR(W, o, t, j, r):
  match s:
    case (+n, +p):
      match p:
        case (+q, +h):
          (n, (Equal.trans(Rw.Nt, r, r2, Rw.Nt{o, t, Arr.AR.toArr(n)}, er, q), h))

def NR.at(+W: List<&2, U32>, +n: Arr.D.BT, +i: Nat, +m: Nat, +hn: {i == m : Nat}, +h: {Tb.GT(n, 256n, W, Nat.double(i)) == True{} : Bool}) -> {Tb.GT(n, 256n, W, Nat.double(m)) == True{} : Bool}:
  %hn : {Tb.GT(n, 256n, W, Nat.double(_)) == True{} : Bool}
  h

def add.lt(a: Nat, +j: Nat, +b: Nat, +h: {Nat.is_lt(j, b) == True{} : Bool}) -> {Nat.is_lt(Nat.add(a, j), Nat.add(a, b)) == True{} : Bool}:
  match a:
    case 0n:
      h
    case 1n+(+p):
      add.lt(p, j, b, h)

def in.app(+W: List<&2, U32>, +old: List<&2, U32>, +j: Nat, +hj: {Nat.is_lt(j, Pk.lenn(W)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Pk.lenn(old), j), Pk.lenn(Lk.lapp(W, old))) == True{} : Bool}:
  %Equal.sym(Nat, Pk.lenn(Lk.lapp(W, old)), Nat.add(Pk.lenn(old), Pk.lenn(W)), Equal.trans(Nat, Pk.lenn(Lk.lapp(W, old)), Nat.add(Pk.lenn(W), Pk.lenn(old)), Nat.add(Pk.lenn(old), Pk.lenn(W)), Hb3.lenn.lapp(W, old), Nt.add.comm(Pk.lenn(W), Pk.lenn(old)))) : {Nat.is_lt(Nat.add(Pk.lenn(old), j), _) == True{} : Bool}
  add.lt(Pk.lenn(old), j, Pk.lenn(W), hj)

def add2(a: Nat, +b: Nat) -> {Nat.add(a, 2n+b) == 2n+Nat.add(a, b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, 2n+b), 2n+Nat.add(p, b), add2(p, b))

def dm(+k: Nat, +i: Nat, +m: Nat, +hn: {Nat.add(1n+k, i) == m : Nat}) -> {Nat.is_lt(1n+Nat.double(i), Nat.double(m)) == True{} : Bool}:
  Rs.HJ(k, i, m, hn)

# lane j + 1 of the last 32 KiB is inside, so 3 + k is
def k2b(+W: List<&2, U32>, +old: List<&2, U32>, +j: Nat, +hj: {Nat.is_lt(1n+j, Pk.lenn(W)) == True{} : Bool}, +B: Nat, +hb: {Nat.is_lt(3n+Pk.lenn(Lk.lapp(W, old)), B) == True{} : Bool}) -> {Nat.is_lt(4n+Nat.add(Pk.lenn(old), j), B) == True{} : Bool}:
  Nt.ltB(4n+Nat.add(Pk.lenn(old), j), 3n+Pk.lenn(Lk.lapp(W, old)), B, Nt.lt.le1(1n+Nat.add(Pk.lenn(old), j), Pk.lenn(Lk.lapp(W, old)), Nt.lt.rw(1n+Nat.add(Pk.lenn(old), j), Nat.add(Pk.lenn(old), 1n+j), Pk.lenn(Lk.lapp(W, old)), Equal.sym(Nat, Nat.add(Pk.lenn(old), 1n+j), 1n+Nat.add(Pk.lenn(old), j), Fo.addc1(Pk.lenn(old), j)), in.app(W, old, 1n+j, hj))), hb)

def kb2(+k: Nat, +B: Nat, +h: {Nat.is_lt(4n+k, B) == True{} : Bool}) -> {Nat.is_lt(2n+k, B) == True{} : Bool}:
  Pk.lt.pred(2n+k, B, Pk.lt.pred(3n+k, B, h))

def ui2(+e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +x: U32, +j: Nat, +hx: {U32.to_nat(x) == 256n+j : Nat}, +h: {Nat.is_lt(258n+j, 1n+Arr.AR.P2(e)) == True{} : Bool}) -> {U32.to_nat((x + 2 : U32)) == 258n+j : Nat}:
  Fo.UA2(e, h2, x, 256n+j, hx, Tb.le.bd(e, 258n+j, h))

def NSTEP(+P: Nat, +hP: {Arr.AR.P2(16n) == P : Nat}, +T: Arr.D.BT, +hT: {Arr.AR.perf(16n, T) == True{} : Bool}, +e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +o: Arr.D.BT, +ho: {Arr.AR.perf(e, o) == True{} : Bool}, +n: Arr.D.BT, +hn: {Arr.AR.perf(16n, n) == True{} : Bool}, +s: U32, +k: Nat, +hs: {U32.to_nat(s) == k : Nat}, +hk: {Nat.is_lt(1n+R.hf(k), Arr.AR.P2(e)) == True{} : Bool}, +i: U32, +j: Nat, +hi: {U32.to_nat(i) == 256n+j : Nat}, +hj: {Nat.is_lt(257n+j, P) == True{} : Bool}) -> {Rw.nt_0(Ln.two(Arr.AR.toArr(o), s), Arr.AR.toArr(T), Arr.AR.toArr(n), i) == Rw.Nt{Arr.AR.toArr(o), Arr.AR.toArr(T), Arr.AR.toArr(nput(n, j, R.look(T, U32.and(R.pr(e, o, k), 65535)), R.look(T, U32.shrn(R.pr(e, o, k), 16n))))} : Rw.Nt}:
  +he = Rs.lttr(e, 2n+e, 32n, Nt.lt.le1(e, 1n+e, Nt.le.refl(e)), h2)
  +hj0 = Tb.prd0(j, P, hj)
  Equal.trans(Rw.Nt, Rw.nt_0(Ln.two(Arr.AR.toArr(o), s), Arr.AR.toArr(T), Arr.AR.toArr(n), i), Rw.nt_0((Arr.AR.toArr(o), R.pr(e, o, k)), Arr.AR.toArr(T), Arr.AR.toArr(n), i), Rw.Nt{Arr.AR.toArr(o), Arr.AR.toArr(T), Arr.AR.toArr(nput(n, j, R.look(T, U32.and(R.pr(e, o, k), 65535)), R.look(T, U32.shrn(R.pr(e, o, k), 16n))))}, Equal.cong(Array<U32> & U32, Rw.Nt, z => Rw.nt_0(z, Arr.AR.toArr(T), Arr.AR.toArr(n), i), Ln.two(Arr.AR.toArr(o), s), (Arr.AR.toArr(o), R.pr(e, o, k)), Lc.TWO(e, he, h2, o, ho, s, k, hs, hk)),
    Equal.trans(Rw.Nt, Rw.nt_0((Arr.AR.toArr(o), R.pr(e, o, k)), Arr.AR.toArr(T), Arr.AR.toArr(n), i), Rw.nt_1((Arr.AR.toArr(T), R.look(T, U32.and(R.pr(e, o, k), 65535))), Arr.AR.toArr(o), Arr.AR.toArr(n), i, R.pr(e, o, k)), Rw.Nt{Arr.AR.toArr(o), Arr.AR.toArr(T), Arr.AR.toArr(nput(n, j, R.look(T, U32.and(R.pr(e, o, k), 65535)), R.look(T, U32.shrn(R.pr(e, o, k), 16n))))}, Equal.cong(Array<U32> & U32, Rw.Nt, z => Rw.nt_1(z, Arr.AR.toArr(o), Arr.AR.toArr(n), i, R.pr(e, o, k)), Array.get(U32, Arr.AR.toArr(T), U32.and(R.pr(e, o, k), 65535)), (Arr.AR.toArr(T), R.look(T, U32.and(R.pr(e, o, k), 65535))), Rs.TG(T, hT, U32.and(R.pr(e, o, k), 65535), Rs.and16(R.pr(e, o, k)))),
    Equal.trans(Rw.Nt, Rw.nt_1((Arr.AR.toArr(T), R.look(T, U32.and(R.pr(e, o, k), 65535))), Arr.AR.toArr(o), Arr.AR.toArr(n), i, R.pr(e, o, k)), Rw.nt_2((Arr.AR.toArr(T), R.look(T, U32.shrn(R.pr(e, o, k), 16n))), Arr.AR.toArr(o), Array.set(U32, Arr.AR.toArr(n), i, R.look(T, U32.and(R.pr(e, o, k), 65535))), i), Rw.Nt{Arr.AR.toArr(o), Arr.AR.toArr(T), Arr.AR.toArr(nput(n, j, R.look(T, U32.and(R.pr(e, o, k), 65535)), R.look(T, U32.shrn(R.pr(e, o, k), 16n))))}, Equal.cong(Array<U32> & U32, Rw.Nt, z => Rw.nt_2(z, Arr.AR.toArr(o), Array.set(U32, Arr.AR.toArr(n), i, R.look(T, U32.and(R.pr(e, o, k), 65535))), i), Array.get(U32, Arr.AR.toArr(T), U32.shrn(R.pr(e, o, k), 16n)), (Arr.AR.toArr(T), R.look(T, U32.shrn(R.pr(e, o, k), 16n))), Rs.TG(T, hT, U32.shrn(R.pr(e, o, k), 16n), Lzt.shr16(R.pr(e, o, k)))),
    Equal.trans(Rw.Nt, Rw.nt_2((Arr.AR.toArr(T), R.look(T, U32.shrn(R.pr(e, o, k), 16n))), Arr.AR.toArr(o), Array.set(U32, Arr.AR.toArr(n), i, R.look(T, U32.and(R.pr(e, o, k), 65535))), i), Rw.Nt{Arr.AR.toArr(o), Arr.AR.toArr(T), Array.set(U32, Arr.AR.toArr(Arr.AR.A.put(16n, n, 256n+j, R.look(T, U32.and(R.pr(e, o, k), 65535)))), (i + 1 : U32), R.look(T, U32.shrn(R.pr(e, o, k), 16n)))}, Rw.Nt{Arr.AR.toArr(o), Arr.AR.toArr(T), Arr.AR.toArr(nput(n, j, R.look(T, U32.and(R.pr(e, o, k), 65535)), R.look(T, U32.shrn(R.pr(e, o, k), 16n))))}, Equal.cong(Array<U32>, Rw.Nt, z => Rw.Nt{Arr.AR.toArr(o), Arr.AR.toArr(T), Array.set(U32, z, (i + 1 : U32), R.look(T, U32.shrn(R.pr(e, o, k), 16n)))}, Array.set(U32, Arr.AR.toArr(n), i, R.look(T, U32.and(R.pr(e, o, k), 65535))), Arr.AR.toArr(Arr.AR.A.put(16n, n, 256n+j, R.look(T, U32.and(R.pr(e, o, k), 65535)))), Tb.SETE(P, hP, n, hn, i, 256n+j, hi, hj0, R.look(T, U32.and(R.pr(e, o, k), 65535)))),
    Equal.cong(Array<U32>, Rw.Nt, z => Rw.Nt{Arr.AR.toArr(o), Arr.AR.toArr(T), z}, Array.set(U32, Arr.AR.toArr(Arr.AR.A.put(16n, n, 256n+j, R.look(T, U32.and(R.pr(e, o, k), 65535)))), (i + 1 : U32), R.look(T, U32.shrn(R.pr(e, o, k), 16n))), Arr.AR.toArr(nput(n, j, R.look(T, U32.and(R.pr(e, o, k), 65535)), R.look(T, U32.shrn(R.pr(e, o, k), 16n)))), Tb.SETE(P, hP, Arr.AR.A.put(16n, n, 256n+j, R.look(T, U32.and(R.pr(e, o, k), 65535))), Arr.AR.perf.put(16n, n, 256n+j, R.look(T, U32.and(R.pr(e, o, k), 65535)), hn), (i + 1 : U32), 257n+j, Tb.ua1(16n, {==}, i, j, hi, Tb.ltw(257n+j, Arr.AR.P2(16n), P, hP, hj)), hj, R.look(T, U32.shrn(R.pr(e, o, k), 16n))))))))

# lane k of the region is byte j of its last 32 KiB
def nval(+T: Arr.D.BT, +e: Nat, +o: Arr.D.BT, +W: List<&2, U32>, +old: List<&2, U32>, +hr: {R.rep(T, e, o, Lk.lapp(W, old)) == True{} : Bool}, +j: Nat, +hj: {Nat.is_lt(j, Pk.lenn(W)) == True{} : Bool}, +k: Nat, +hk: {k == Nat.add(Pk.lenn(old), j) : Nat}, +x: U32, +hx: {x == R.lane(e, o, k) : U32}) -> {R.look(T, x) == Pk.Sp(W, j) : U32}:
  %Equal.sym(U32, x, R.lane(e, o, k), hx) : {R.look(T, _) == Pk.Sp(W, j) : U32}
  %Equal.sym(Nat, k, Nat.add(Pk.lenn(old), j), hk) : {R.look(T, R.lane(e, o, _)) == Pk.Sp(W, j) : U32}
  Equal.trans(U32, R.look(T, R.lane(e, o, Nat.add(Pk.lenn(old), j))), Pk.Sp(Lk.lapp(W, old), Nat.add(Pk.lenn(old), j)), Pk.Sp(W, j), R.rep.at(T, e, o, Lk.lapp(W, old), hr, Nat.add(Pk.lenn(old), j), in.app(W, old, j, hj)), Sp.app(W, old, j, hj))

# both entries of a step
def NGT(+P: Nat, +hP: {Arr.AR.P2(16n) == P : Nat}, +T: Arr.D.BT, +e: Nat, +o: Arr.D.BT, +W: List<&2, U32>, +old: List<&2, U32>, +hr: {R.rep(T, e, o, Lk.lapp(W, old)) == True{} : Bool}, +n: Arr.D.BT, +j: Nat, +hjW: {Nat.is_lt(1n+j, Pk.lenn(W)) == True{} : Bool}, +hj: {Nat.is_lt(257n+j, P) == True{} : Bool}, +k: Nat, +hk: {k == Nat.add(Pk.lenn(old), j) : Nat}, +h: {Tb.GT(n, 256n, W, j) == True{} : Bool}) -> {Tb.GT(nput(n, j, R.look(T, U32.and(R.pr(e, o, k), 65535)), R.look(T, U32.shrn(R.pr(e, o, k), 16n))), 256n, W, 2n+j) == True{} : Bool}:
  +g1 = Tb.GSETP(P, hP, 256n, W, n, j, R.look(T, U32.and(R.pr(e, o, k), 65535)), Tb.prd0(j, P, hj), {==}, Pk.lt.pred(j, Pk.lenn(W), hjW), nval(T, e, o, W, old, hr, j, Pk.lt.pred(j, Pk.lenn(W), hjW), k, hk, U32.and(R.pr(e, o, k), 65535), R.pr.lo(e, o, k)), h)
  Tb.GSETP(P, hP, 256n, W, Arr.AR.A.put(16n, n, 256n+j, R.look(T, U32.and(R.pr(e, o, k), 65535))), 1n+j, R.look(T, U32.shrn(R.pr(e, o, k), 16n)), hj, {==}, hjW, nval(T, e, o, W, old, hr, 1n+j, hjW, 1n+k, Equal.trans(Nat, 1n+k, 1n+Nat.add(Pk.lenn(old), j), Nat.add(Pk.lenn(old), 1n+j), Equal.cong(Nat, Nat, z => 1n+z, k, Nat.add(Pk.lenn(old), j), hk), Equal.sym(Nat, Nat.add(Pk.lenn(old), 1n+j), 1n+Nat.add(Pk.lenn(old), j), Fo.addc1(Pk.lenn(old), j))), U32.shrn(R.pr(e, o, k), 16n), R.pr.hi(e, o, k)), g1)

def NLOOP(N: Nat, +P: Nat, +hP: {Arr.AR.P2(16n) == P : Nat}, +T: Arr.D.BT, +hT: {Arr.AR.perf(16n, T) == True{} : Bool}, +e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +o: Arr.D.BT, +ho: {Arr.AR.perf(e, o) == True{} : Bool}, +W: List<&2, U32>, +old: List<&2, U32>, +hr: {R.rep(T, e, o, Lk.lapp(W, old)) == True{} : Bool}, +hb: {Nat.is_lt(3n+Pk.lenn(Lk.lapp(W, old)), Nat.double(Arr.AR.P2(e))) == True{} : Bool}, +m: Nat, +hm: {Nat.double(m) == Pk.lenn(W) : Nat}, +hq: {Nat.is_lt(256n+Nat.double(m), 1n+P) == True{} : Bool}, +n: Arr.D.BT, +s: U32, +i: U32, +q: Nat, +hs: {U32.to_nat(s) == Nat.add(Pk.lenn(old), Nat.double(q)) : Nat}, +hi: {U32.to_nat(i) == 256n+Nat.double(q) : Nat}, +hn: {Nat.add(N, q) == m : Nat}, +h: {Tb.GT(n, 256n, W, Nat.double(q)) == True{} : Bool}) -> NR(W, Arr.AR.toArr(o), Arr.AR.toArr(T), Nat.double(m), Rw.nt_loop(N, Rw.Nt{Arr.AR.toArr(o), Arr.AR.toArr(T), Arr.AR.toArr(n)}, s, i)):
  match N:
    case 0n:
      (n, ({==}, NR.at(W, n, q, m, hn, h)))
    case 1n+(+N1):
      +j = Nat.double(q)
      +k = Nat.add(Pk.lenn(old), j)
      +dq = dm(N1, q, m, hn)
      +hjW = Nt.lt.le2(1n+j, Nat.double(m), Pk.lenn(W), dq, Tb.le.eq(Nat.double(m), Pk.lenn(W), hm))
      +hj = Nt.lt.le2(257n+j, 256n+Nat.double(m), P, dq, hq)
      +hkb = k2b(W, old, j, hjW, Nat.double(Arr.AR.P2(e)), hb)
      +hkh = Rs.hf.lt(2n+k, Arr.AR.P2(e), kb2(k, Nat.double(Arr.AR.P2(e)), hkb))
      +n2 = nput(n, j, R.look(T, U32.and(R.pr(e, o, k), 65535)), R.look(T, U32.shrn(R.pr(e, o, k), 16n)))
      NR.tr(W, Arr.AR.toArr(o), Arr.AR.toArr(T), Nat.double(m), Rw.nt_loop(N1, Rw.nt_0(Ln.two(Arr.AR.toArr(o), s), Arr.AR.toArr(T), Arr.AR.toArr(n), i), (s + 2 : U32), (i + 2 : U32)), Rw.nt_loop(N1, Rw.Nt{Arr.AR.toArr(o), Arr.AR.toArr(T), Arr.AR.toArr(n2)}, (s + 2 : U32), (i + 2 : U32)),
        Equal.cong(Rw.Nt, Rw.Nt, z => Rw.nt_loop(N1, z, (s + 2 : U32), (i + 2 : U32)), Rw.nt_0(Ln.two(Arr.AR.toArr(o), s), Arr.AR.toArr(T), Arr.AR.toArr(n), i), Rw.Nt{Arr.AR.toArr(o), Arr.AR.toArr(T), Arr.AR.toArr(n2)}, NSTEP(P, hP, T, hT, e, h2, o, ho, n, Tb.gt.p(n, 256n, W, j, h), s, k, hs, hkh, i, j, hi, hj)),
        NLOOP(N1, P, hP, T, hT, e, h2, o, ho, W, old, hr, hb, m, hm, hq, n2, (s + 2 : U32), (i + 2 : U32), 1n+q,
          Equal.trans(Nat, U32.to_nat((s + 2 : U32)), 2n+k, Nat.add(Pk.lenn(old), 2n+j), Fo.UA2(e, h2, s, k, hs, Ll.BW(e, 2n+k, kb2(k, Nat.double(Arr.AR.P2(e)), hkb))), Equal.sym(Nat, Nat.add(Pk.lenn(old), 2n+j), 2n+k, add2(Pk.lenn(old), j))),
          ui2(16n, {==}, i, j, hi, Tb.lew(258n+j, Arr.AR.P2(16n), P, hP, Nt.le.trans(258n+j, 256n+Nat.double(m), P, dq, hq))),
          Equal.trans(Nat, Nat.add(N1, 1n+q), 1n+Nat.add(N1, q), m, Fo.addc1(N1, q), hn), NGT(P, hP, T, e, o, W, old, hr, n, j, hjW, hj, k, {==}, h)))

# the arrays next gives back
def NX(+W: List<&2, U32>, -o: Array<U32>, -t: Array<U32>, -r: Rw.Nt) -> Data:
  Sigma<&2, &2, Arr.D.BT, n => +Sigma<{r == Rw.Nt{o, t, Arr.AR.toArr(n)} : Rw.Nt}, _ => {Tb.TW(n, W) == True{} : Bool}>>

def NX.of(+W: List<&2, U32>, -o: Array<U32>, -t: Array<U32>, +j: Nat, +hj: {j == Pk.lenn(W) : Nat}, -r: Rw.Nt, s: NR(W, o, t, j, r)) -> NX(W, o, t, r):
  match s:
    case (+n, +p):
      match p:
        case (+q, +h):
          (n, (q, Tb.AT.w(n, W, j, hj, h)))

def NEXTc(+c: Nat, +P: Nat, +hP: {Arr.AR.P2(16n) == P : Nat}, +T: Arr.D.BT, +W: List<&2, U32>, +W0: List<&2, U32>, +hT: {Tb.TW(T, W0) == True{} : Bool}, +e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +o: Arr.D.BT, +old: List<&2, U32>, +ho: {Bool.and(Arr.AR.perf(e, o), R.rep(T, e, o, Lk.lapp(W, old))) == True{} : Bool}, +hb: {Nat.is_lt(3n+Pk.lenn(Lk.lapp(W, old)), Nat.double(Arr.AR.P2(e))) == True{} : Bool}, +m: Nat, +em: {c == m : Nat}, +hm: {Nat.double(m) == Pk.lenn(W) : Nat}, +hq: {Nat.is_lt(256n+Nat.double(m), 1n+P) == True{} : Bool}, +n: Arr.D.BT, +hn: {Tb.GT(n, 256n, [], 0n) == True{} : Bool}, +pos: U32, +hs: {U32.to_nat((pos - 32768 : U32)) == Pk.lenn(old) : Nat}) -> NX(W, Arr.AR.toArr(o), Arr.AR.toArr(T), Rw.nt_loop(c, Rw.Nt{Arr.AR.toArr(o), Arr.AR.toArr(T), Arr.AR.toArr(n)}, (pos - 32768 : U32), 256)):
  +hop = Arr.BP.and.l(Arr.AR.perf(e, o), R.rep(T, e, o, Lk.lapp(W, old)), ho)
  +hor = Arr.BP.and.r(Arr.AR.perf(e, o), R.rep(T, e, o, Lk.lapp(W, old)), ho)
  NX.of(W, Arr.AR.toArr(o), Arr.AR.toArr(T), Nat.double(m), hm, Rw.nt_loop(c, Rw.Nt{Arr.AR.toArr(o), Arr.AR.toArr(T), Arr.AR.toArr(n)}, (pos - 32768 : U32), 256),
    NR.tr(W, Arr.AR.toArr(o), Arr.AR.toArr(T), Nat.double(m), Rw.nt_loop(c, Rw.Nt{Arr.AR.toArr(o), Arr.AR.toArr(T), Arr.AR.toArr(n)}, (pos - 32768 : U32), 256), Rw.nt_loop(m, Rw.Nt{Arr.AR.toArr(o), Arr.AR.toArr(T), Arr.AR.toArr(n)}, (pos - 32768 : U32), 256), Equal.cong(Nat, Rw.Nt, z => Rw.nt_loop(z, Rw.Nt{Arr.AR.toArr(o), Arr.AR.toArr(T), Arr.AR.toArr(n)}, (pos - 32768 : U32), 256), c, m, em),
      NLOOP(m, P, hP, T, Tb.gt.p(T, 256n, W0, Pk.lenn(W0), hT), e, h2, o, hop, W, old, hor, hb, m, hm, hq, n, (pos - 32768 : U32), 256, 0n, Equal.trans(Nat, U32.to_nat((pos - 32768 : U32)), Pk.lenn(old), Nat.add(Pk.lenn(old), 0n), hs, Equal.sym(Nat, Nat.add(Pk.lenn(old), 0n), Pk.lenn(old), Rs.ad0(Pk.lenn(old)))), {==}, Rs.ad0(m), Tb.GT0(n, 256n, W, hn))))

# Exported: the next table, made in any array that has the first 256 entries
# of one (blank's, or an old table)
def NEXT(+P: Nat, +hP: {Arr.AR.P2(16n) == P : Nat}, +T: Arr.D.BT, +W: List<&2, U32>, +W0: List<&2, U32>, +hT: {Tb.TW(T, W0) == True{} : Bool}, +e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +o: Arr.D.BT, +old: List<&2, U32>, +ho: {Bool.and(Arr.AR.perf(e, o), R.rep(T, e, o, Lk.lapp(W, old))) == True{} : Bool}, +hb: {Nat.is_lt(3n+Pk.lenn(Lk.lapp(W, old)), Nat.double(Arr.AR.P2(e))) == True{} : Bool}, +m: Nat, +em: {16384n == m : Nat}, +hm: {Nat.double(m) == Pk.lenn(W) : Nat}, +hq: {Nat.is_lt(256n+Nat.double(m), 1n+P) == True{} : Bool}, +n: Arr.D.BT, +hn: {Tb.GT(n, 256n, [], 0n) == True{} : Bool}, +pos: U32, +hs: {U32.to_nat((pos - 32768 : U32)) == Pk.lenn(old) : Nat}) -> NX(W, Arr.AR.toArr(o), Arr.AR.toArr(T), Rw.next(Arr.AR.toArr(o), pos, Arr.AR.toArr(T), Arr.AR.toArr(n))):
  NEXTc(16384n, P, hP, T, W, W0, hT, e, h2, o, old, ho, hb, m, em, hm, hq, n, hn, pos, hs)

# The markers
# -----------

# lane k of t is 256 + k for each k below n
def MK(+e: Nat, +t: Arr.D.BT, n: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+(+p):
      Bool.and(Nat.is_eq(U32.to_nat(R.lane(e, t, p)), 256n+p), MK(e, t, p))

def b2(+x: U32, +h: {Nat.is_lt(U32.to_nat(x), S.p2(16n)) == True{} : Bool}) -> {x == By.b4(By.byte0(x), By.byte1(x), Word.zero(8n), Word.zero(8n)) : U32}:
  Equal.trans(U32, x, U32.and(x, 65535), By.b4(By.byte0(x), By.byte1(x), Word.zero(8n), Word.zero(8n)), Equal.sym(U32, U32.and(x, 65535), x, Fs.ANDS(16n, x, {==}, h)),
    Equal.trans(U32, U32.and(x, 65535), U32.and(By.b4(By.byte0(x), By.byte1(x), By.byte2(x), By.byte3(x)), 65535), By.b4(By.byte0(x), By.byte1(x), Word.zero(8n), Word.zero(8n)), Equal.cong(U32, U32, z => U32.and(z, 65535), x, By.b4(By.byte0(x), By.byte1(x), By.byte2(x), By.byte3(x)), R.b4.of(x)), R.lo.b4(By.byte0(x), By.byte1(x), By.byte2(x), By.byte3(x))))

def orc(+x: U32, +y: U32, +a: U32, +b: U32, +ea: {x == a : U32}, +eb: {y == b : U32}) -> {U32.or(x, U32.shln(y, 16n)) == U32.or(a, U32.shln(b, 16n)) : U32}:
  %ea : {U32.or(x, U32.shln(y, 16n)) == U32.or(_, U32.shln(b, 16n)) : U32}
  %eb : {U32.or(x, U32.shln(y, 16n)) == U32.or(x, U32.shln(_, 16n)) : U32}
  {==}

def p16(+Q: Nat, +hQ: {S.p2(16n) == Q : Nat}, +x: U32, +n: Nat, +hx: {U32.to_nat(x) == n : Nat}, +h: {Nat.is_lt(n, Q) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(x), S.p2(16n)) == True{} : Bool}:
  Tb.ltw(U32.to_nat(x), S.p2(16n), Q, hQ, Nt.lt.rw(U32.to_nat(x), n, Q, hx, h))

# two lanes in a word
def two.b(+x: U32, +y: U32, +hx: {Nat.is_lt(U32.to_nat(x), S.p2(16n)) == True{} : Bool}, +hy: {Nat.is_lt(U32.to_nat(y), S.p2(16n)) == True{} : Bool}) -> {U32.or(x, U32.shln(y, 16n)) == By.b4(By.byte0(x), By.byte1(x), By.byte0(y), By.byte1(y)) : U32}:
  Equal.trans(U32, U32.or(x, U32.shln(y, 16n)), U32.or(By.b4(By.byte0(x), By.byte1(x), Word.zero(8n), Word.zero(8n)), U32.shln(By.b4(By.byte0(y), By.byte1(y), Word.zero(8n), Word.zero(8n)), 16n)), By.b4(By.byte0(x), By.byte1(x), By.byte0(y), By.byte1(y)), orc(x, y, By.b4(By.byte0(x), By.byte1(x), Word.zero(8n), Word.zero(8n)), By.b4(By.byte0(y), By.byte1(y), Word.zero(8n), Word.zero(8n)), b2(x, hx), b2(y, hy)),
    Equal.trans(U32, U32.or(By.b4(By.byte0(x), By.byte1(x), Word.zero(8n), Word.zero(8n)), U32.shln(By.b4(By.byte0(y), By.byte1(y), Word.zero(8n), Word.zero(8n)), 16n)), U32.or(By.b4(By.byte0(x), By.byte1(x), Word.zero(8n), Word.zero(8n)), By.b4(Word.zero(8n), Word.zero(8n), By.byte0(y), By.byte1(y))), By.b4(By.byte0(x), By.byte1(x), By.byte0(y), By.byte1(y)), Equal.cong(U32, U32, z => U32.or(By.b4(By.byte0(x), By.byte1(x), Word.zero(8n), Word.zero(8n)), z), U32.shln(By.b4(By.byte0(y), By.byte1(y), Word.zero(8n), Word.zero(8n)), 16n), By.b4(Word.zero(8n), Word.zero(8n), By.byte0(y), By.byte1(y)), By.shl16(By.byte0(y), By.byte1(y), Word.zero(8n), Word.zero(8n))), Lc.or.lohi(By.byte0(x), By.byte1(x), Word.zero(8n), Word.zero(8n), Word.zero(8n), Word.zero(8n), By.byte0(y), By.byte1(y))))

def two.lo(+x: U32, +y: U32, +hx: {Nat.is_lt(U32.to_nat(x), S.p2(16n)) == True{} : Bool}, +hy: {Nat.is_lt(U32.to_nat(y), S.p2(16n)) == True{} : Bool}) -> {U32.and(U32.or(x, U32.shln(y, 16n)), 65535) == x : U32}:
  %Equal.sym(U32, U32.or(x, U32.shln(y, 16n)), By.b4(By.byte0(x), By.byte1(x), By.byte0(y), By.byte1(y)), two.b(x, y, hx, hy)) : {U32.and(_, 65535) == x : U32}
  Equal.trans(U32, U32.and(By.b4(By.byte0(x), By.byte1(x), By.byte0(y), By.byte1(y)), 65535), By.b4(By.byte0(x), By.byte1(x), Word.zero(8n), Word.zero(8n)), x, R.lo.b4(By.byte0(x), By.byte1(x), By.byte0(y), By.byte1(y)), Equal.sym(U32, x, By.b4(By.byte0(x), By.byte1(x), Word.zero(8n), Word.zero(8n)), b2(x, hx)))

def two.hi(+x: U32, +y: U32, +hx: {Nat.is_lt(U32.to_nat(x), S.p2(16n)) == True{} : Bool}, +hy: {Nat.is_lt(U32.to_nat(y), S.p2(16n)) == True{} : Bool}) -> {U32.shrn(U32.or(x, U32.shln(y, 16n)), 16n) == y : U32}:
  %Equal.sym(U32, U32.or(x, U32.shln(y, 16n)), By.b4(By.byte0(x), By.byte1(x), By.byte0(y), By.byte1(y)), two.b(x, y, hx, hy)) : {U32.shrn(_, 16n) == y : U32}
  Equal.trans(U32, U32.shrn(By.b4(By.byte0(x), By.byte1(x), By.byte0(y), By.byte1(y)), 16n), By.b4(By.byte0(y), By.byte1(y), Word.zero(8n), Word.zero(8n)), y, R.hi.b4(By.byte0(x), By.byte1(x), By.byte0(y), By.byte1(y)), Equal.sym(U32, y, By.b4(By.byte0(y), By.byte1(y), Word.zero(8n), Word.zero(8n)), b2(y, hy)))

# a word past the first n lanes' words keeps them
def MK.keep(+e: Nat, +t: Arr.D.BT, n: Nat, +i: Nat, +v: U32, +hp: {Arr.AR.perf(e, t) == True{} : Bool}, +hi: {Nat.is_lt(i, Arr.AR.P2(e)) == True{} : Bool}, +hn: {Nat.is_lt(n, 1n+Nat.double(i)) == True{} : Bool}, +h: {MK(e, t, n) == True{} : Bool}) -> {MK(e, Arr.AR.A.put(e, t, i, v), n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +hh = Rs.hf.lt(p, i, hn)
      %Equal.sym(U32, Arr.AR.A.at(e, Arr.AR.A.put(e, t, i, v), R.hf(p)), Arr.AR.A.at(e, t, R.hf(p)), Arr.AR.at.put.other(e, t, i, R.hf(p), v, hp, hi, Rs.lttr(R.hf(p), i, Arr.AR.P2(e), hh, hi), Lk.lt.ne(R.hf(p), i, hh))) : {Bool.and(Nat.is_eq(U32.to_nat(R.sel(R.od(p), _)), 256n+p), MK(e, Arr.AR.A.put(e, t, i, v), p)) == True{} : Bool}
      Arr.BP.and.mk(Nat.is_eq(U32.to_nat(R.lane(e, t, p)), 256n+p), MK(e, Arr.AR.A.put(e, t, i, v), p), Arr.BP.and.l(Nat.is_eq(U32.to_nat(R.lane(e, t, p)), 256n+p), MK(e, t, p), h), MK.keep(e, t, p, i, v, hp, hi, Nt.lt.le1(p, Nat.double(i), hn), Arr.BP.and.r(Nat.is_eq(U32.to_nat(R.lane(e, t, p)), 256n+p), MK(e, t, p), h)))

def MK.set(+Q: Nat, +hQ: {S.p2(16n) == Q : Nat}, +e: Nat, +t: Arr.D.BT, +i: Nat, +v: U32, +hp: {Arr.AR.perf(e, t) == True{} : Bool}, +hi: {Nat.is_lt(i, Arr.AR.P2(e)) == True{} : Bool}, +hv: {U32.to_nat(v) == 256n+Nat.double(i) : Nat}, +hv1: {U32.to_nat((v + 1 : U32)) == 257n+Nat.double(i) : Nat}, +hq: {Nat.is_lt(257n+Nat.double(i), Q) == True{} : Bool}, +h: {MK(e, t, Nat.double(i)) == True{} : Bool}) -> {MK(e, Arr.AR.A.put(e, t, i, U32.or(v, U32.shln(U32.add(v, 1), 16n))), Nat.double(1n+i)) == True{} : Bool}:
  +t2 = Arr.AR.A.put(e, t, i, U32.or(v, U32.shln(U32.add(v, 1), 16n)))
  +hx = p16(Q, hQ, v, 256n+Nat.double(i), hv, Pk.lt.pred(256n+Nat.double(i), Q, hq))
  +hy = p16(Q, hQ, (v + 1 : U32), 257n+Nat.double(i), hv1, hq)
  +same = Arr.AR.at.put.same(e, t, i, U32.or(v, U32.shln(U32.add(v, 1), 16n)), hp)
  +e0 = Equal.trans(Nat, U32.to_nat(R.lane(e, t2, Nat.double(i))), U32.to_nat(U32.and(Arr.AR.A.at(e, t2, i), 65535)), 256n+Nat.double(i), Equal.cong(U32, Nat, z => U32.to_nat(z), R.lane(e, t2, Nat.double(i)), U32.and(Arr.AR.A.at(e, t2, i), 65535), R.lane.d0(e, t2, i)),
    Equal.trans(Nat, U32.to_nat(U32.and(Arr.AR.A.at(e, t2, i), 65535)), U32.to_nat(U32.and(U32.or(v, U32.shln(U32.add(v, 1), 16n)), 65535)), 256n+Nat.double(i), Equal.cong(U32, Nat, z => U32.to_nat(U32.and(z, 65535)), Arr.AR.A.at(e, t2, i), U32.or(v, U32.shln(U32.add(v, 1), 16n)), same),
    Equal.trans(Nat, U32.to_nat(U32.and(U32.or(v, U32.shln(U32.add(v, 1), 16n)), 65535)), U32.to_nat(v), 256n+Nat.double(i), Equal.cong(U32, Nat, z => U32.to_nat(z), U32.and(U32.or(v, U32.shln(U32.add(v, 1), 16n)), 65535), v, two.lo(v, (v + 1 : U32), hx, hy)),
    hv)))
  +e1 = Equal.trans(Nat, U32.to_nat(R.lane(e, t2, 1n+Nat.double(i))), U32.to_nat(U32.shrn(Arr.AR.A.at(e, t2, i), 16n)), 257n+Nat.double(i), Equal.cong(U32, Nat, z => U32.to_nat(z), R.lane(e, t2, 1n+Nat.double(i)), U32.shrn(Arr.AR.A.at(e, t2, i), 16n), R.lane.d1(e, t2, i)),
    Equal.trans(Nat, U32.to_nat(U32.shrn(Arr.AR.A.at(e, t2, i), 16n)), U32.to_nat(U32.shrn(U32.or(v, U32.shln(U32.add(v, 1), 16n)), 16n)), 257n+Nat.double(i), Equal.cong(U32, Nat, z => U32.to_nat(U32.shrn(z, 16n)), Arr.AR.A.at(e, t2, i), U32.or(v, U32.shln(U32.add(v, 1), 16n)), same),
    Equal.trans(Nat, U32.to_nat(U32.shrn(U32.or(v, U32.shln(U32.add(v, 1), 16n)), 16n)), U32.to_nat((v + 1 : U32)), 257n+Nat.double(i), Equal.cong(U32, Nat, z => U32.to_nat(z), U32.shrn(U32.or(v, U32.shln(U32.add(v, 1), 16n)), 16n), (v + 1 : U32), two.hi(v, (v + 1 : U32), hx, hy)),
    hv1)))
  Arr.BP.and.mk(Nat.is_eq(U32.to_nat(R.lane(e, t2, 1n+Nat.double(i))), 257n+Nat.double(i)), MK(e, t2, 1n+Nat.double(i)), Tb.eq.to(U32.to_nat(R.lane(e, t2, 1n+Nat.double(i))), 257n+Nat.double(i), e1),
    Arr.BP.and.mk(Nat.is_eq(U32.to_nat(R.lane(e, t2, Nat.double(i))), 256n+Nat.double(i)), MK(e, t2, Nat.double(i)), Tb.eq.to(U32.to_nat(R.lane(e, t2, Nat.double(i))), 256n+Nat.double(i), e0), MK.keep(e, t, Nat.double(i), i, U32.or(v, U32.shln(U32.add(v, 1), 16n)), hp, hi, Nt.le.refl(Nat.double(i)), h)))

def MA(+e: Nat, +m: Nat, -r: Array<U32>) -> Data:
  Sigma<&2, &2, Arr.D.BT, t => +Sigma<{r == Arr.AR.toArr(t) : Array<U32>}, _ => {Bool.and(Arr.AR.perf(e, t), MK(e, t, m)) == True{} : Bool}>>

def MA.tr(+e: Nat, +m: Nat, -r: Array<U32>, -r2: Array<U32>, +er: {r == r2 : Array<U32>}, s: MA(e, m, r2)) -> MA(e, m, r):
  match s:
    case (+t, +p):
      match p:
        case (+q, +h):
          (t, (Equal.trans(Array<U32>, r, r2, Arr.AR.toArr(t), er, q), h))

def MA.at(+e: Nat, +t: Arr.D.BT, +i: Nat, +m: Nat, +hn: {i == m : Nat}, +hp: {Arr.AR.perf(e, t) == True{} : Bool}, +h: {MK(e, t, Nat.double(i)) == True{} : Bool}) -> {Bool.and(Arr.AR.perf(e, t), MK(e, t, Nat.double(m))) == True{} : Bool}:
  %hn : {Bool.and(Arr.AR.perf(e, t), MK(e, t, Nat.double(_))) == True{} : Bool}
  Arr.BP.and.mk(Arr.AR.perf(e, t), MK(e, t, Nat.double(i)), hp, h)

def MLOOP(N: Nat, +Q: Nat, +hQ: {S.p2(16n) == Q : Nat}, +P: Nat, +hP: {Arr.AR.P2(16n) == P : Nat}, +e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +m: Nat, +hme: {Nat.is_lt(m, 1n+Arr.AR.P2(e)) == True{} : Bool}, +hq: {Nat.is_lt(256n+Nat.double(m), 1n+Q) == True{} : Bool}, +hqp: {Nat.is_lt(256n+Nat.double(m), 1n+P) == True{} : Bool}, +t: Arr.D.BT, +hp: {Arr.AR.perf(e, t) == True{} : Bool}, +x: U32, +i: Nat, +hx: {U32.to_nat(x) == i : Nat}, +v: U32, +hv: {U32.to_nat(v) == 256n+Nat.double(i) : Nat}, +hn: {Nat.add(N, i) == m : Nat}, +h: {MK(e, t, Nat.double(i)) == True{} : Bool}) -> MA(e, Nat.double(m), Mk.mk_loop(N, Arr.AR.toArr(t), x, v)):
  match N:
    case 0n:
      (t, ({==}, MA.at(e, t, i, m, hn, hp, h)))
    case 1n+(+k):
      +him = Tb.ltm(k, i, m, hn)
      +hi = Nt.lt.le2(i, m, Arr.AR.P2(e), him, hme)
      +dq = dm(k, i, m, hn)
      +hv1 = Tb.ua1(16n, {==}, v, Nat.double(i), hv, Tb.ltw(257n+Nat.double(i), Arr.AR.P2(16n), P, hP, Nt.lt.le2(257n+Nat.double(i), 256n+Nat.double(m), P, dq, hqp)))
      +he = Rs.lttr(e, 2n+e, 32n, Nt.lt.le1(e, 1n+e, Nt.le.refl(e)), h2)
      +t2 = Arr.AR.A.put(e, t, i, U32.or(v, U32.shln(U32.add(v, 1), 16n)))
      MA.tr(e, Nat.double(m), Mk.mk_loop(k, Array.set(U32, Arr.AR.toArr(t), x, U32.or(v, U32.shln(U32.add(v, 1), 16n))), (x + 1 : U32), (v + 2 : U32)), Mk.mk_loop(k, Arr.AR.toArr(t2), (x + 1 : U32), (v + 2 : U32)), Equal.cong(Array<U32>, Array<U32>, z => Mk.mk_loop(k, z, (x + 1 : U32), (v + 2 : U32)), Array.set(U32, Arr.AR.toArr(t), x, U32.or(v, U32.shln(U32.add(v, 1), 16n))), Arr.AR.toArr(t2), Fo.SET(e, he, t, hp, x, i, U32.or(v, U32.shln(U32.add(v, 1), 16n)), hx, hi)),
        MLOOP(k, Q, hQ, P, hP, e, h2, m, hme, hq, hqp, t2, Arr.AR.perf.put(e, t, i, U32.or(v, U32.shln(U32.add(v, 1), 16n)), hp), (x + 1 : U32), 1n+i, Lk.succ.ok(e, h2, x, i, hx, Tb.le.bd(e, 1n+i, Nt.le.trans(1n+i, m, Arr.AR.P2(e), him, hme))), (v + 2 : U32), ui2(16n, {==}, v, Nat.double(i), hv, Tb.lew(258n+Nat.double(i), Arr.AR.P2(16n), P, hP, Nt.le.trans(258n+Nat.double(i), 256n+Nat.double(m), P, dq, hqp))), Equal.trans(Nat, Nat.add(k, 1n+i), 1n+Nat.add(k, i), m, Fo.addc1(k, i), hn), MK.set(Q, hQ, e, t, i, v, hp, hi, hv, hv1, Nt.lt.le2(257n+Nat.double(i), 256n+Nat.double(m), Q, dq, hq), h)))

# Exported: a region's first array
def MARR(+c: Nat, +Q: Nat, +hQ: {S.p2(16n) == Q : Nat}, +P: Nat, +hP: {Arr.AR.P2(16n) == P : Nat}, +e: Nat, +h2: {Nat.is_lt(3n+e, 32n) == True{} : Bool}, +m: Nat, +em: {c == m : Nat}, +hme: {Nat.is_lt(m, 1n+Arr.AR.P2(1n+e)) == True{} : Bool}, +hq: {Nat.is_lt(256n+Nat.double(m), 1n+Q) == True{} : Bool}, +hqp: {Nat.is_lt(256n+Nat.double(m), 1n+P) == True{} : Bool}) -> MA(1n+e, Nat.double(m), Mk.mk_loop(c, Array.new(U32, 1n+e, 0), 0, 256)):
  MA.tr(1n+e, Nat.double(m), Mk.mk_loop(c, Array.new(U32, 1n+e, 0), 0, 256), Mk.mk_loop(m, Arr.AR.toArr(Pk.Zt(1n+e)), 0, 256), Equal.trans(Array<U32>, Mk.mk_loop(c, Array.new(U32, 1n+e, 0), 0, 256), Mk.mk_loop(m, Array.new(U32, 1n+e, 0), 0, 256), Mk.mk_loop(m, Arr.AR.toArr(Pk.Zt(1n+e)), 0, 256), Equal.cong(Nat, Array<U32>, z => Mk.mk_loop(z, Array.new(U32, 1n+e, 0), 0, 256), c, m, em), Equal.cong(Array<U32>, Array<U32>, z => Mk.mk_loop(m, z, 0, 256), Array.new(U32, 1n+e, 0), Arr.AR.toArr(Pk.Zt(1n+e)), Pk.Zt.new(1n+e))),
    MLOOP(m, Q, hQ, P, hP, 1n+e, h2, m, hme, hq, hqp, Pk.Zt(1n+e), Pk.Zt.perf(1n+e), 0, 0n, {==}, 256, {==}, Rs.ad0(m), {==}))

# the markers stand for the window, through any table for it
def MARKS(+T: Arr.D.BT, W: List<&2, U32>, +e: Nat, +t: Arr.D.BT, +j: Nat, +hj: {Nat.is_lt(Pk.lenn(W), 1n+j) == True{} : Bool}, +hw: {Tb.TP(T, W, j) == True{} : Bool}, +hm: {MK(e, t, Pk.lenn(W)) == True{} : Bool}) -> {R.rep(T, e, t, W) == True{} : Bool}:
  match W:
    case Nil{}:
      {==}
    case Con{+b, +r}:
      +k = Pk.lenn(r)
      +h2 = Equal.trans(Bool, Bool.and(Tb.ent(True{}, Arr.AR.A.at(16n, T, 256n+k), b), Tb.TP(T, r, j)), Tb.TP(T, Con{b, r}, j), True{}, Equal.cong(Bool, Bool, z => Bool.and(Tb.ent(z, Arr.AR.A.at(16n, T, 256n+k), b), Tb.TP(T, r, j)), True{}, Nat.is_lt(k, j), Equal.sym(Bool, Nat.is_lt(k, j), True{}, hj)), hw)
      +el = Pk.eq.true(U32.to_nat(R.lane(e, t, k)), 256n+k, Arr.BP.and.l(Nat.is_eq(U32.to_nat(R.lane(e, t, k)), 256n+k), MK(e, t, k), hm))
      R.rep.con(T, e, t, b, r, Equal.trans(U32, R.look(T, R.lane(e, t, k)), Arr.AR.A.at(16n, T, 256n+k), U32.and(b, 255), Equal.cong(Nat, U32, z => Arr.AR.A.at(16n, T, z), U32.to_nat(R.lane(e, t, k)), 256n+k, el), Nt.ueq(Arr.AR.A.at(16n, T, 256n+k), U32.and(b, 255), Arr.BP.and.l(U32.is_eq(Arr.AR.A.at(16n, T, 256n+k), U32.and(b, 255)), Tb.TP(T, r, j), h2))),
        MARKS(T, r, e, t, j, Nt.lt.le1(k, j, hj), Arr.BP.and.r(U32.is_eq(Arr.AR.A.at(16n, T, 256n+k), U32.and(b, 255)), Tb.TP(T, r, j), h2), Arr.BP.and.r(Nat.is_eq(U32.to_nat(R.lane(e, t, k)), 256n+k), MK(e, t, k), hm)))
