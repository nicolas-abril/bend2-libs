# A stored block's bytes onto lanes: seg.bend's st_words and st_copy append
# the input's bytes to what the lanes stand for (lrep.bend). Follows
# deflate/proof/stored.bend (the same lists, the same positions), with a
# lane array where it has the window. Written by gen_lstored.py.
import Base
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/bytes.bend as By
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../../../deflate/proof/outbuf.bend as Ob
import ../../../deflate/proof/outword.bend as Ow
import ../../../deflate/proof/outcopy.bend as Oc
import ../../../deflate/proof/reader.bend as Rd
import ../../../deflate/proof/stored.bend as So
import ../../../deflate/proof/fsym.bend as Fs
import ../../../deflate/proof/floop.bend as Fl
import ../../../deflate/proof/fout.bend as Fo
import ../../../byte-words/words.bend as Words
import ../../../deflate/fast.bend as F
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../lane.bend as Ln
import ../seg.bend as P
import ./lrep.bend as R
import ./lcopy.bend as Lc
import ./lloop.bend as Ll

# Two lanes put
# -------------

def set.c(c: F.Cf, +q: U32, +v: U32) -> F.Cf:
  match c:
    case F.Cf{o}:
      F.Cf{Array.set(U32, o, q, v)}

def hi.id(+v: U32) -> {U32.and(U32.shrn(v, 16n), 65535) == U32.shrn(v, 16n) : U32}:
  +Z = Word.zero(8n)
  +h = Equal.trans(U32, U32.shrn(v, 16n), U32.shrn(By.b4(By.byte0(v), By.byte1(v), By.byte2(v), By.byte3(v)), 16n), By.b4(By.byte2(v), By.byte3(v), Z, Z), Equal.cong(U32, U32, z => U32.shrn(z, 16n), v, By.b4(By.byte0(v), By.byte1(v), By.byte2(v), By.byte3(v)), By.split(v)), R.hi.b4(By.byte0(v), By.byte1(v), By.byte2(v), By.byte3(v)))
  %Equal.sym(U32, U32.shrn(v, 16n), By.b4(By.byte2(v), By.byte3(v), Z, Z), h) : {U32.and(_, 65535) == _ : U32}
  R.lo.b4(By.byte2(v), By.byte3(v), Z, Z)

def ob.is(o: Bool) -> {U32.is_eq(R.ob(o), 1) == o : Bool}:
  match o:
    case True{}:
      {==}
    case False{}:
      {==}

# the second lane, in the next word, after the first
def PUT2.t(+T: Arr.D.BT, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +t: Arr.D.BT, +os: List<&2, U32>, +pos: U32, +v: U32, +b0: U32, +b1: U32, +hP: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hp: {Arr.AR.perf(e, t) == True{} : Bool}, +h: {R.rep(T, e, t, os) == True{} : Bool}, +h0: {R.look(T, U32.and(v, 65535)) == U32.and(b0, 255) : U32}, +h1: {R.look(T, U32.shrn(v, 16n)) == U32.and(b1, 255) : U32}, +hb: {Nat.is_lt(1n+Pk.lenn(os), Nat.double(Arr.AR.P2(e))) == True{} : Bool}, +hn: {Pk.lenn(os) == 1n+Nat.double(R.hf(Pk.lenn(os))) : Nat}, +hw: {Nat.is_lt(1n+R.hf(Pk.lenn(os)), Arr.AR.P2(e)) == True{} : Bool}, +eq: {U32.to_nat(U32.shrn(pos, 1n)) == R.hf(Pk.lenn(os)) : Nat}, r: Lc.RS(T, e, F.Cf{F.put_got(Array.get(U32, Arr.AR.toArr(t), U32.shrn(pos, 1n)), U32.shrn(pos, 1n), 16, v)}, Con{b0, os})) -> Lc.RS(T, e, F.Cf{P.two_put(Array.get(U32, Arr.AR.toArr(t), U32.shrn(pos, 1n)), U32.shrn(pos, 1n), v, True{})}, Con{b1, Con{b0, os}}):
  match r:
    case (+t1, +r1):
      match r1:
        case (+q1, +h1p):
          +p1 = Arr.BP.and.l(Arr.AR.perf(e, t1), R.rep(T, e, t1, Con{b0, os}), h1p)
          +k1 = Arr.BP.and.r(Arr.AR.perf(e, t1), R.rep(T, e, t1, Con{b0, os}), h1p)
          +g0 = Lc.get0(e, he, h2, t, hp, U32.shrn(pos, 1n), R.hf(Pk.lenn(os)), eq, Nt.lt.k(1n, R.hf(Pk.lenn(os)), Arr.AR.P2(e), hw))
          +t2 = Arr.AR.A.put(e, t1, 1n+R.hf(Pk.lenn(os)), U32.shrn(v, 16n))
          +e1 = Equal.cong(Array<U32> & U32, F.Cf, g => F.Cf{P.two_put(g, U32.shrn(pos, 1n), v, True{})}, Array.get(U32, Arr.AR.toArr(t), U32.shrn(pos, 1n)), (Arr.AR.toArr(t), Arr.AR.A.at(e, t, R.hf(Pk.lenn(os)))), g0)
          +e2 = Equal.sym(F.Cf, F.Cf{Array.set(U32, F.put_got(Array.get(U32, Arr.AR.toArr(t), U32.shrn(pos, 1n)), U32.shrn(pos, 1n), 16, v), (U32.shrn(pos, 1n) + 1 : U32), U32.shrn(v, 16n))}, F.Cf{Array.set(U32, F.put_got((Arr.AR.toArr(t), Arr.AR.A.at(e, t, R.hf(Pk.lenn(os)))), U32.shrn(pos, 1n), 16, v), (U32.shrn(pos, 1n) + 1 : U32), U32.shrn(v, 16n))}, Equal.cong(Array<U32> & U32, F.Cf, g => F.Cf{Array.set(U32, F.put_got(g, U32.shrn(pos, 1n), 16, v), (U32.shrn(pos, 1n) + 1 : U32), U32.shrn(v, 16n))}, Array.get(U32, Arr.AR.toArr(t), U32.shrn(pos, 1n)), (Arr.AR.toArr(t), Arr.AR.A.at(e, t, R.hf(Pk.lenn(os)))), g0))
          +e3 = Equal.cong(F.Cf, F.Cf, c => set.c(c, (U32.shrn(pos, 1n) + 1 : U32), U32.shrn(v, 16n)), F.Cf{F.put_got(Array.get(U32, Arr.AR.toArr(t), U32.shrn(pos, 1n)), U32.shrn(pos, 1n), 16, v)}, F.Cf{Arr.AR.toArr(t1)}, q1)
          +e4 = Equal.cong(Array<U32>, F.Cf, z => F.Cf{z}, Array.set(U32, Arr.AR.toArr(t1), (U32.shrn(pos, 1n) + 1 : U32), U32.shrn(v, 16n)), Arr.AR.toArr(t2), Lc.set1(e, he, h2, t1, p1, U32.shrn(pos, 1n), R.hf(Pk.lenn(os)), eq, U32.shrn(v, 16n), hw))
          Lc.RS.eq(T, e, F.Cf{P.two_put(Array.get(U32, Arr.AR.toArr(t), U32.shrn(pos, 1n)), U32.shrn(pos, 1n), v, True{})}, F.Cf{Arr.AR.toArr(t2)}, Con{b1, Con{b0, os}},
            Equal.trans(F.Cf, F.Cf{P.two_put(Array.get(U32, Arr.AR.toArr(t), U32.shrn(pos, 1n)), U32.shrn(pos, 1n), v, True{})}, F.Cf{P.two_put((Arr.AR.toArr(t), Arr.AR.A.at(e, t, R.hf(Pk.lenn(os)))), U32.shrn(pos, 1n), v, True{})}, F.Cf{Arr.AR.toArr(t2)}, e1,
              Equal.trans(F.Cf, F.Cf{Array.set(U32, F.put_got((Arr.AR.toArr(t), Arr.AR.A.at(e, t, R.hf(Pk.lenn(os)))), U32.shrn(pos, 1n), 16, v), (U32.shrn(pos, 1n) + 1 : U32), U32.shrn(v, 16n))}, F.Cf{Array.set(U32, F.put_got(Array.get(U32, Arr.AR.toArr(t), U32.shrn(pos, 1n)), U32.shrn(pos, 1n), 16, v), (U32.shrn(pos, 1n) + 1 : U32), U32.shrn(v, 16n))}, F.Cf{Arr.AR.toArr(t2)}, e2, Equal.trans(F.Cf, F.Cf{Array.set(U32, F.put_got(Array.get(U32, Arr.AR.toArr(t), U32.shrn(pos, 1n)), U32.shrn(pos, 1n), 16, v), (U32.shrn(pos, 1n) + 1 : U32), U32.shrn(v, 16n))}, F.Cf{Array.set(U32, Arr.AR.toArr(t1), (U32.shrn(pos, 1n) + 1 : U32), U32.shrn(v, 16n))}, F.Cf{Arr.AR.toArr(t2)}, e3, e4))),
            Lc.RS.mk(T, e, t2, Con{b1, Con{b0, os}}, Arr.AR.perf.put(e, t1, 1n+R.hf(Pk.lenn(os)), U32.shrn(v, 16n), p1),
              Lc.wordl(T, e, t1, Con{b0, os}, 1n+R.hf(Pk.lenn(os)), U32.shrn(v, 16n), b1, p1, hw, Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(os), 1n+Nat.double(R.hf(Pk.lenn(os))), hn), k1,
                Equal.trans(U32, R.look(T, U32.and(U32.shrn(v, 16n), 65535)), R.look(T, U32.shrn(v, 16n)), U32.and(b1, 255), Equal.cong(U32, U32, z => R.look(T, z), U32.and(U32.shrn(v, 16n), 65535), U32.shrn(v, 16n), hi.id(v)), h1))))

# 1 + (2 w + 1) < 2 B: the next word is there
def nxt(+k: Nat, +w: Nat, +B: Nat, +hn: {k == 1n+Nat.double(w) : Nat}, +hb: {Nat.is_lt(1n+k, Nat.double(B)) == True{} : Bool}) -> {Nat.is_lt(1n+w, B) == True{} : Bool}:
  %R.hf.d0(1n+w) : {Nat.is_lt(_, B) == True{} : Bool}
  Lc.half.lt(Nat.double(1n+w), B, Equal.trans(Bool, Nat.is_lt(2n+Nat.double(w), Nat.double(B)), Nat.is_lt(1n+k, Nat.double(B)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(1n+z, Nat.double(B)), 1n+Nat.double(w), k, Equal.sym(Nat, k, 1n+Nat.double(w), hn)), hb))

def PUT2.o(o: Bool, +T: Arr.D.BT, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +t: Arr.D.BT, +os: List<&2, U32>, +pos: U32, +v: U32, +b0: U32, +b1: U32, +hP: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hp: {Arr.AR.perf(e, t) == True{} : Bool}, +h: {R.rep(T, e, t, os) == True{} : Bool}, +h0: {R.look(T, U32.and(v, 65535)) == U32.and(b0, 255) : U32}, +h1: {R.look(T, U32.shrn(v, 16n)) == U32.and(b1, 255) : U32}, +hb: {Nat.is_lt(1n+Pk.lenn(os), Nat.double(Arr.AR.P2(e))) == True{} : Bool}, +hod: {R.od(Pk.lenn(os)) == o : Bool}, +hn: {Pk.lenn(os) == R.up(o, Nat.double(R.hf(Pk.lenn(os)))) : Nat}, +eq: {U32.to_nat(U32.shrn(pos, 1n)) == R.hf(Pk.lenn(os)) : Nat}) -> Lc.RS(T, e, F.Cf{P.two_put(Array.get(U32, Arr.AR.toArr(t), U32.shrn(pos, 1n)), U32.shrn(pos, 1n), v, o)}, Con{b1, Con{b0, os}}):
  match o:
    case True{}:
      +hb0 = Nt.lt.k(1n, Pk.lenn(os), Nat.double(Arr.AR.P2(e)), hb)
      +hw = nxt(Pk.lenn(os), R.hf(Pk.lenn(os)), Arr.AR.P2(e), hn, hb)
      PUT2.t(T, e, he, h2, t, os, pos, v, b0, b1, hP, hp, h, h0, h1, hb, hn, hw, eq, Lc.PUT.o(True{}, T, e, he, h2, t, os, pos, v, b0, hP, hp, h, h0, hb0, hn, Nt.lt.k(1n, R.hf(Pk.lenn(os)), Arr.AR.P2(e), hw), eq))
    case False{}:
      +hb0 = Nt.lt.k(1n, Pk.lenn(os), Nat.double(Arr.AR.P2(e)), hb)
      +hw = Lc.half.lt(Pk.lenn(os), Arr.AR.P2(e), hb0)
      +g0 = Lc.get0(e, he, h2, t, hp, U32.shrn(pos, 1n), R.hf(Pk.lenn(os)), eq, hw)
      +t2 = Arr.AR.A.put(e, t, R.hf(Pk.lenn(os)), v)
      Lc.RS.eq(T, e, F.Cf{P.two_put(Array.get(U32, Arr.AR.toArr(t), U32.shrn(pos, 1n)), U32.shrn(pos, 1n), v, False{})}, F.Cf{Arr.AR.toArr(t2)}, Con{b1, Con{b0, os}},
        Equal.trans(F.Cf, F.Cf{P.two_put(Array.get(U32, Arr.AR.toArr(t), U32.shrn(pos, 1n)), U32.shrn(pos, 1n), v, False{})}, F.Cf{P.two_put((Arr.AR.toArr(t), Arr.AR.A.at(e, t, R.hf(Pk.lenn(os)))), U32.shrn(pos, 1n), v, False{})}, F.Cf{Arr.AR.toArr(t2)}, Equal.cong(Array<U32> & U32, F.Cf, g => F.Cf{P.two_put(g, U32.shrn(pos, 1n), v, False{})}, Array.get(U32, Arr.AR.toArr(t), U32.shrn(pos, 1n)), (Arr.AR.toArr(t), Arr.AR.A.at(e, t, R.hf(Pk.lenn(os)))), g0),
          Equal.cong(Array<U32>, F.Cf, z => F.Cf{z}, Array.set(U32, Arr.AR.toArr(t), U32.shrn(pos, 1n), v), Arr.AR.toArr(t2), Lc.set0(e, he, h2, t, hp, U32.shrn(pos, 1n), R.hf(Pk.lenn(os)), eq, v, hw))),
        Lc.RS.mk(T, e, t2, Con{b1, Con{b0, os}}, Arr.AR.perf.put(e, t, R.hf(Pk.lenn(os)), v, hp), R.word2(T, e, t, os, R.hf(Pk.lenn(os)), v, b0, b1, hp, hw, hn, h, h0, h1)))

# Exported: put2 is two bytes
def PUT2(+T: Arr.D.BT, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +t: Arr.D.BT, +os: List<&2, U32>, +pos: U32, +v: U32, +b0: U32, +b1: U32, +hP: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hp: {Arr.AR.perf(e, t) == True{} : Bool}, +h: {R.rep(T, e, t, os) == True{} : Bool}, +h0: {R.look(T, U32.and(v, 65535)) == U32.and(b0, 255) : U32}, +h1: {R.look(T, U32.shrn(v, 16n)) == U32.and(b1, 255) : U32}, +hb: {Nat.is_lt(1n+Pk.lenn(os), Nat.double(Arr.AR.P2(e))) == True{} : Bool}) -> Lc.RS(T, e, F.Cf{P.put2(Arr.AR.toArr(t), pos, v)}, Con{b1, Con{b0, os}}):
  +o = R.od(Pk.lenn(os))
  +eo = Equal.trans(Bool, U32.is_eq(U32.and(pos, 1), 1), U32.is_eq(R.ob(o), 1), o, Equal.cong(U32, Bool, z => U32.is_eq(z, 1), U32.and(pos, 1), R.ob(o), Equal.trans(U32, U32.and(pos, 1), R.ob(R.od(U32.to_nat(pos))), R.ob(o), R.odd.ok(pos), Equal.cong(Nat, U32, z => R.ob(R.od(z)), U32.to_nat(pos), Pk.lenn(os), hP))), ob.is(o))
  Lc.RS.eq(T, e, F.Cf{P.put2(Arr.AR.toArr(t), pos, v)}, F.Cf{P.two_put(Array.get(U32, Arr.AR.toArr(t), U32.shrn(pos, 1n)), U32.shrn(pos, 1n), v, o)}, Con{b1, Con{b0, os}}, Equal.cong(Bool, F.Cf, c => F.Cf{P.two_put(Array.get(U32, Arr.AR.toArr(t), U32.shrn(pos, 1n)), U32.shrn(pos, 1n), v, c)}, U32.is_eq(U32.and(pos, 1), 1), o, eo),
    PUT2.o(o, T, e, he, h2, t, os, pos, v, b0, b1, hP, hp, h, h0, h1, hb, {==}, Lc.dec2(Pk.lenn(os)), R.half.ok2(pos, Pk.lenn(os), hP)))

# Stored bytes
# ------------

# Exported: x is a stored copy's state: the reader at byte ip, lanes that
# stand for os, the output position at
def SR(+T: Arr.D.BT, +e: Nat, -x: D.Inf, +d: Nat, +rs: List<&2, U32>, +ip: U32, +n: U32, +cap: U32, +at: U32, +last: Bool, +os: List<&2, U32>) -> Data:
  Sigma<&2, &2, Arr.D.BT, t => Sigma<&2, &2, {x == D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), ip, n, 0, 0}, Arr.AR.toArr(t), cap, at, last} : D.Inf}, _ => {Bool.and(Arr.AR.perf(e, t), R.rep(T, e, t, os)) == True{} : Bool}>>

def SR.tr(+T: Arr.D.BT, +e: Nat, -x: D.Inf, -y: D.Inf, +d: Nat, +rs: List<&2, U32>, +ip: U32, +n: U32, +cap: U32, +at: U32, +last: Bool, +os: List<&2, U32>, +q: {x == y : D.Inf}, r: SR(T, e, y, d, rs, ip, n, cap, at, last, os)) -> SR(T, e, x, d, rs, ip, n, cap, at, last, os):
  %Equal.sym(D.Inf, x, y, q) : SR(T, e, _, d, rs, ip, n, cap, at, last, os)
  r

def p2.c(c: F.Cf, +at: U32, +v: U32) -> F.Cf:
  match c:
    case F.Cf{o}:
      F.Cf{P.put2(o, at, v)}

def add2.ok(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +p: U32, +n: Nat, +hP: {U32.to_nat(p) == n : Nat}, +h: {Nat.is_lt(2n+n, Lk.Bd(d)) == True{} : Bool}) -> {U32.to_nat((p + 2 : U32)) == 2n+n : Nat}:
  +h1 = Arr.BP.lt.trans(2n+n, Lk.Bd(d), Arr.C4.Nat.up(32n, 1n), h, Lk.Bd.lt(d, h2))
  +e1 = Equal.trans(Nat, Nat.add(U32.to_nat(p), U32.to_nat(2)), Nat.add(n, U32.to_nat(2)), 2n+n, Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(2)), U32.to_nat(p), n, hP), Arr.C4.Nat.add_comm(n, 2n))
  +hs = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(p), U32.to_nat(2)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(2n+n, Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(U32.to_nat(p), U32.to_nat(2)), 2n+n, e1), h1)
  Equal.trans(Nat, U32.to_nat((p + 2 : U32)), Nat.add(U32.to_nat(p), U32.to_nat(2)), 2n+n, Arr.BP.U.add(p, 2, hs), e1)

# an output put back in a state
def cinf(c: F.Cf, a: Array<U32>, ip: U32, n: U32, cap: U32, at: U32, last: Bool) -> D.Inf:
  match c:
    case F.Cf{o}:
      D.Inf{D.Br{a, ip, n, 0, 0}, o, cap, at, last}

def SR.of(+T: Arr.D.BT, +e: Nat, -c: F.Cf, +d: Nat, +rs: List<&2, U32>, +ip: U32, +n: U32, +cap: U32, +at: U32, +last: Bool, +os: List<&2, U32>, r: Lc.RS(T, e, c, os)) -> SR(T, e, cinf(c, Arr.AR.toArr(Pk.packr(d, rs)), ip, n, cap, at, last), d, rs, ip, n, cap, at, last, os):
  match r:
    case (+t, +r1):
      match r1:
        case (+q, +h):
          (t, (Equal.cong(F.Cf, D.Inf, z => cinf(z, Arr.AR.toArr(Pk.packr(d, rs)), ip, n, cap, at, last), c, F.Cf{Arr.AR.toArr(t)}, q), h))

# a byte of the input, as the lane x, stands for itself
def LKB(+T: Arr.D.BT, +hT: {Ll.ids(T, 256n) == True{} : Bool}, +rs: List<&2, U32>, +j: Nat, +x: U32, +hx: {x == Pk.Sp(rs, j) : U32}) -> {R.look(T, x) == U32.and(Pk.Sp(rs, j), 255) : U32}:
  +hb = Fs.HZ(Pk.Sp(rs, j), 8n, Rd.Sp.hi(rs, j))
  +s = Pk.Sp(rs, j)
  Equal.trans(U32, R.look(T, x), R.look(T, s), U32.and(s, 255), Equal.cong(U32, U32, z => R.look(T, z), x, s, hx),
    Equal.trans(U32, R.look(T, s), s, U32.and(s, 255), Nt.uinj(R.look(T, s), s, Ll.ids.at(T, 256n, U32.to_nat(s), hT, hb)), Equal.sym(U32, U32.and(s, 255), s, R.sp8(rs, j))))

# one byte
def S1(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +T: Arr.D.BT, +hT: {Ll.ids(T, 256n) == True{} : Bool}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +n: U32, +cap: U32, +last: Bool, +t: Arr.D.BT, +os: List<&2, U32>, +ip: U32, +at: U32, +I: Nat, +hI: {U32.to_nat(ip) == I : Nat}, +hat: {U32.to_nat(at) == Pk.lenn(os) : Nat}, +hbi: {Nat.is_lt(1n+I, Lk.Bd(d)) == True{} : Bool}, +hbo: {Nat.is_lt(1n+Pk.lenn(os), Nat.double(Arr.AR.P2(e))) == True{} : Bool}, +h: {Bool.and(Arr.AR.perf(e, t), R.rep(T, e, t, os)) == True{} : Bool}) -> SR(T, e, P.st_byte(D.Br{Arr.AR.toArr(Pk.packr(d, rs)), ip, n, 0, 0}, Arr.AR.toArr(t), cap, at, last), d, rs, (ip + 1 : U32), n, cap, (at + 1 : U32), last, Con{Pk.Sp(rs, I), os}):
  +b = Pk.Sp(rs, I)
  +T0 = Pk.packr(d, rs)
  +eb = Equal.trans(Array<U32> & U32, Words.byte_at(Arr.AR.toArr(T0), ip), (Arr.AR.toArr(T0), Pk.M.byte(d, T0, I)), (Arr.AR.toArr(T0), b), Lk.bt(d, hd, T0, Pk.packr.perf(d, rs), ip, I, hI, Pk.lt.pred(I, Lk.Bd(d), hbi)),
    Equal.cong(U32, Array<U32> & U32, z => (Arr.AR.toArr(T0), z), Pk.M.byte(d, T0, I), b, Pk.Read(d, rs, I, Pk.q4.lt(I, Arr.AR.P2(d), Pk.lt.pred(I, Lk.Bd(d), hbi)), hl)))
  +hv = Equal.trans(U32, R.look(T, U32.and(b, 65535)), R.look(T, b), U32.and(b, 255), Equal.cong(U32, U32, z => R.look(T, z), U32.and(b, 65535), b, Fs.ANDS(16n, b, {==}, Fl.B26(U32.to_nat(b), 16n, {==}, Fs.HZ(b, 8n, Rd.Sp.hi(rs, I))))), LKB(T, hT, rs, I, b, {==}))
  SR.tr(T, e, P.st_byte(D.Br{Arr.AR.toArr(Pk.packr(d, rs)), ip, n, 0, 0}, Arr.AR.toArr(t), cap, at, last), cinf(F.Cf{Ln.put(Arr.AR.toArr(t), at, b)}, Arr.AR.toArr(Pk.packr(d, rs)), (ip + 1 : U32), n, cap, (at + 1 : U32), last), d, rs, (ip + 1 : U32), n, cap, (at + 1 : U32), last, Con{b, os},
    Equal.cong(Array<U32> & U32, D.Inf, r => P.st_put(r, ip, n, Arr.AR.toArr(t), cap, at, last), Words.byte_at(Arr.AR.toArr(T0), ip), (Arr.AR.toArr(T0), b), eb),
    SR.of(T, e, F.Cf{Ln.put(Arr.AR.toArr(t), at, b)}, d, rs, (ip + 1 : U32), n, cap, (at + 1 : U32), last, Con{b, os},
      Lc.PUT(T, e, he, h2e, t, os, at, b, b, hat, Arr.BP.and.l(Arr.AR.perf(e, t), R.rep(T, e, t, os), h), Arr.BP.and.r(Arr.AR.perf(e, t), R.rep(T, e, t, os), h), hv, Nt.lt.k(1n, Pk.lenn(os), Nat.double(Arr.AR.P2(e)), hbo))))

# Exported: st_copy is k bytes of the input
def SC(k: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +T: Arr.D.BT, +hT: {Ll.ids(T, 256n) == True{} : Bool}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +n: U32, +cap: U32, +last: Bool, +os: List<&2, U32>, +ip: U32, +at: U32, +I: Nat, +hI: {U32.to_nat(ip) == I : Nat}, +hat: {U32.to_nat(at) == Pk.lenn(os) : Nat}, +hbi: {Nat.is_lt(Nat.add(k, I), Lk.Bd(d)) == True{} : Bool}, +hbo: {Nat.is_lt(Nat.add(k, Pk.lenn(os)), Nat.double(Arr.AR.P2(e))) == True{} : Bool}, -x: D.Inf, r: SR(T, e, x, d, rs, ip, n, cap, at, last, os)) -> SR(T, e, P.st_copy(k, x), d, rs, So.posc(k, ip), n, cap, So.posc(k, at), last, So.scp(k, os, rs, I)):
  match k:
    case 0n:
      r
    case 1n+(+p):
      match r:
        case (+t, +r1):
          match r1:
            case (+q, +h):
              +hbi2 = Equal.trans(Bool, Nat.is_lt(Nat.add(p, 1n+I), Lk.Bd(d)), Nat.is_lt(1n+Nat.add(p, I), Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(d)), Nat.add(p, 1n+I), 1n+Nat.add(p, I), Arr.C4.Nat.add_succ(p, I)), hbi)
              +hbo2 = Equal.trans(Bool, Nat.is_lt(Nat.add(p, 1n+Pk.lenn(os)), Nat.double(Arr.AR.P2(e))), Nat.is_lt(1n+Nat.add(p, Pk.lenn(os)), Nat.double(Arr.AR.P2(e))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.double(Arr.AR.P2(e))), Nat.add(p, 1n+Pk.lenn(os)), 1n+Nat.add(p, Pk.lenn(os)), Arr.C4.Nat.add_succ(p, Pk.lenn(os))), hbo)
              +hI1 = Nt.lt.addr(p, 1n+I, Lk.Bd(d), hbi2)
              +ho1 = Nt.lt.addr(p, 1n+Pk.lenn(os), Nat.double(Arr.AR.P2(e)), hbo2)
              SR.tr(T, e, P.st_copy(1n+p, x), P.st_copy(p, P.st_byte(D.Br{Arr.AR.toArr(Pk.packr(d, rs)), ip, n, 0, 0}, Arr.AR.toArr(t), cap, at, last)), d, rs, So.posc(1n+p, ip), n, cap, So.posc(1n+p, at), last, So.scp(1n+p, os, rs, I),
                Equal.cong(D.Inf, D.Inf, s => P.st_copy(1n+p, s), x, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), ip, n, 0, 0}, Arr.AR.toArr(t), cap, at, last}, q),
                SC(p, d, hd, h2, rs, hl, T, hT, e, he, h2e, n, cap, last, Con{Pk.Sp(rs, I), os}, (ip + 1 : U32), (at + 1 : U32), 1n+I, Lk.succ.ok(d, h2, ip, I, hI, hI1), Lk.succ.ok(e, h2e, at, Pk.lenn(os), hat, Ll.BW(e, 1n+Pk.lenn(os), ho1)), hbi2, hbo2, P.st_byte(D.Br{Arr.AR.toArr(Pk.packr(d, rs)), ip, n, 0, 0}, Arr.AR.toArr(t), cap, at, last), S1(d, hd, h2, rs, hl, T, hT, e, he, h2e, n, cap, last, t, os, ip, at, I, hI, hat, hI1, ho1, h)))

def or2(+a: U32, +b: U32, +x: Word(8n), +y: Word(8n), +ha: {a == By.b4(x, Word.zero(8n), Word.zero(8n), Word.zero(8n)) : U32}, +hb: {b == By.b4(Word.zero(8n), Word.zero(8n), y, Word.zero(8n)) : U32}) -> {U32.or(a, b) == By.b4(x, Word.zero(8n), y, Word.zero(8n)) : U32}:
  Equal.trans(U32, U32.or(a, b), U32.or(By.b4(x, Word.zero(8n), Word.zero(8n), Word.zero(8n)), b), By.b4(x, Word.zero(8n), y, Word.zero(8n)), Equal.cong(U32, U32, z => U32.or(z, b), a, By.b4(x, Word.zero(8n), Word.zero(8n), Word.zero(8n)), ha),
    Equal.trans(U32, U32.or(By.b4(x, Word.zero(8n), Word.zero(8n), Word.zero(8n)), b), U32.or(By.b4(x, Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.b4(Word.zero(8n), Word.zero(8n), y, Word.zero(8n))), By.b4(x, Word.zero(8n), y, Word.zero(8n)), Equal.cong(U32, U32, z => U32.or(By.b4(x, Word.zero(8n), Word.zero(8n), Word.zero(8n)), z), b, By.b4(Word.zero(8n), Word.zero(8n), y, Word.zero(8n)), hb), Lc.or.lohi(x, Word.zero(8n), Word.zero(8n), Word.zero(8n), Word.zero(8n), Word.zero(8n), y, Word.zero(8n))))

# four bytes of a word as two pairs of lanes
law m1.c:
  for x0: Word(8n)
  for x1: Word(8n)
  for x2: Word(8n)
  for x3: Word(8n)
  {U32.and(65280, By.b4(x0, x1, x2, x3)) == By.b4(Word.zero(8n), x1, Word.zero(8n), Word.zero(8n)) : U32}

def m1.c(x0, x1, x2, x3):
  match x0 x1 x2 x3:
    case WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}} WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}} WCon{c0, WCon{c1, WCon{c2, WCon{c3, WCon{c4, WCon{c5, WCon{c6, WCon{c7, WNil{}}}}}}}}} WCon{d0, WCon{d1, WCon{d2, WCon{d3, WCon{d4, WCon{d5, WCon{d6, WCon{d7, WNil{}}}}}}}}}:
      {==}

law m2.c:
  for x0: Word(8n)
  for x1: Word(8n)
  for x2: Word(8n)
  for x3: Word(8n)
  {U32.and(16711680, By.b4(x0, x1, x2, x3)) == By.b4(Word.zero(8n), Word.zero(8n), x2, Word.zero(8n)) : U32}

def m2.c(x0, x1, x2, x3):
  match x0 x1 x2 x3:
    case WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}} WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}} WCon{c0, WCon{c1, WCon{c2, WCon{c3, WCon{c4, WCon{c5, WCon{c6, WCon{c7, WNil{}}}}}}}}} WCon{d0, WCon{d1, WCon{d2, WCon{d3, WCon{d4, WCon{d5, WCon{d6, WCon{d7, WNil{}}}}}}}}}:
      {==}

def sp02.c(+x0: Word(8n), +x1: Word(8n), +x2: Word(8n), +x3: Word(8n)) -> {U32.or(U32.and(By.b4(x0, x1, x2, x3), 255), U32.shln(U32.and(By.b4(x0, x1, x2, x3), 65280), 8n)) == By.b4(x0, Word.zero(8n), x1, Word.zero(8n)) : U32}:
  +e1 = Equal.trans(U32, U32.and(By.b4(x0, x1, x2, x3), 65280), U32.and(65280, By.b4(x0, x1, x2, x3)), By.b4(Word.zero(8n), x1, Word.zero(8n), Word.zero(8n)), By.and_comm(By.b4(x0, x1, x2, x3), 65280), m1.c(x0, x1, x2, x3))
  +e2 = Equal.trans(U32, U32.shln(U32.and(By.b4(x0, x1, x2, x3), 65280), 8n), U32.shln(By.b4(Word.zero(8n), x1, Word.zero(8n), Word.zero(8n)), 8n), By.b4(Word.zero(8n), Word.zero(8n), x1, Word.zero(8n)), Equal.cong(U32, U32, z => U32.shln(z, 8n), U32.and(By.b4(x0, x1, x2, x3), 65280), By.b4(Word.zero(8n), x1, Word.zero(8n), Word.zero(8n)), e1), By.shl8(Word.zero(8n), x1, Word.zero(8n), Word.zero(8n)))
  or2(U32.and(By.b4(x0, x1, x2, x3), 255), U32.shln(U32.and(By.b4(x0, x1, x2, x3), 65280), 8n), x0, x1, By.get0(x0, x1, x2, x3), e2)

def sp13.c(+x0: Word(8n), +x1: Word(8n), +x2: Word(8n), +x3: Word(8n)) -> {U32.or(U32.and(U32.shrn(By.b4(x0, x1, x2, x3), 16n), 255), U32.and(U32.shrn(By.b4(x0, x1, x2, x3), 8n), 16711680)) == By.b4(x2, Word.zero(8n), x3, Word.zero(8n)) : U32}:
  +S8 = By.b4(x1, x2, x3, Word.zero(8n))
  +e1 = Equal.trans(U32, U32.and(U32.shrn(By.b4(x0, x1, x2, x3), 8n), 16711680), U32.and(S8, 16711680), By.b4(Word.zero(8n), Word.zero(8n), x3, Word.zero(8n)), Equal.cong(U32, U32, z => U32.and(z, 16711680), U32.shrn(By.b4(x0, x1, x2, x3), 8n), S8, By.shr8(x0, x1, x2, x3)), Equal.trans(U32, U32.and(S8, 16711680), U32.and(16711680, S8), By.b4(Word.zero(8n), Word.zero(8n), x3, Word.zero(8n)), By.and_comm(S8, 16711680), m2.c(x1, x2, x3, Word.zero(8n))))
  or2(U32.and(U32.shrn(By.b4(x0, x1, x2, x3), 16n), 255), U32.and(U32.shrn(By.b4(x0, x1, x2, x3), 8n), 16711680), x2, x3, By.get2(x0, x1, x2, x3), e1)

# the word's second pair, after the first
def PUT4.b(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +T: Arr.D.BT, +hT: {Ll.ids(T, 256n) == True{} : Bool}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +n: U32, +cap: U32, +last: Bool, +t: Arr.D.BT, +os: List<&2, U32>, +ip: U32, +at: U32, +I: Nat, +hI: {U32.to_nat(ip) == I : Nat}, +hat: {U32.to_nat(at) == Pk.lenn(os) : Nat}, +hbi: {Nat.is_lt(4n+I, Lk.Bd(d)) == True{} : Bool}, +hbo: {Nat.is_lt(4n+Pk.lenn(os), Nat.double(Arr.AR.P2(e))) == True{} : Bool}, r: Lc.RS(T, e, F.Cf{P.put2(Arr.AR.toArr(t), at, U32.or(U32.and(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 255), U32.shln(U32.and(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 65280), 8n)))}, Con{Pk.Sp(rs, 1n+I), Con{Pk.Sp(rs, I), os}})) -> Lc.RS(T, e, F.Cf{P.put2(P.put2(Arr.AR.toArr(t), at, U32.or(U32.and(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 255), U32.shln(U32.and(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 65280), 8n))), (at + 2 : U32), U32.or(U32.and(U32.shrn(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 16n), 255), U32.and(U32.shrn(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 8n), 16711680)))}, Con{Pk.Sp(rs, 3n+I), Con{Pk.Sp(rs, 2n+I), Con{Pk.Sp(rs, 1n+I), Con{Pk.Sp(rs, I), os}}}}):
  match r:
    case (+t1, +r1):
      match r1:
        case (+q, +h1):
          Lc.RS.eq(T, e, F.Cf{P.put2(P.put2(Arr.AR.toArr(t), at, U32.or(U32.and(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 255), U32.shln(U32.and(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 65280), 8n))), (at + 2 : U32), U32.or(U32.and(U32.shrn(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 16n), 255), U32.and(U32.shrn(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 8n), 16711680)))}, F.Cf{P.put2(Arr.AR.toArr(t1), (at + 2 : U32), U32.or(U32.and(U32.shrn(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 16n), 255), U32.and(U32.shrn(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 8n), 16711680)))}, Con{Pk.Sp(rs, 3n+I), Con{Pk.Sp(rs, 2n+I), Con{Pk.Sp(rs, 1n+I), Con{Pk.Sp(rs, I), os}}}}, Equal.cong(F.Cf, F.Cf, c => p2.c(c, (at + 2 : U32), U32.or(U32.and(U32.shrn(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 16n), 255), U32.and(U32.shrn(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 8n), 16711680))), F.Cf{P.put2(Arr.AR.toArr(t), at, U32.or(U32.and(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 255), U32.shln(U32.and(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 65280), 8n)))}, F.Cf{Arr.AR.toArr(t1)}, q),
            PUT2(T, e, he, h2e, t1, Con{Pk.Sp(rs, 1n+I), Con{Pk.Sp(rs, I), os}}, (at + 2 : U32), U32.or(U32.and(U32.shrn(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 16n), 255), U32.and(U32.shrn(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 8n), 16711680)), Pk.Sp(rs, 2n+I), Pk.Sp(rs, 3n+I), add2.ok(e, h2e, at, Pk.lenn(os), hat, Ll.BW(e, 2n+Pk.lenn(os), Nt.lt.addr(2n, 2n+Pk.lenn(os), Nat.double(Arr.AR.P2(e)), hbo))), Arr.BP.and.l(Arr.AR.perf(e, t1), R.rep(T, e, t1, Con{Pk.Sp(rs, 1n+I), Con{Pk.Sp(rs, I), os}}), h1), Arr.BP.and.r(Arr.AR.perf(e, t1), R.rep(T, e, t1, Con{Pk.Sp(rs, 1n+I), Con{Pk.Sp(rs, I), os}}), h1),
              LKB(T, hT, rs, 2n+I, U32.and(U32.or(U32.and(U32.shrn(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 16n), 255), U32.and(U32.shrn(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 8n), 16711680)), 65535), Equal.trans(U32, U32.and(U32.or(U32.and(U32.shrn(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 16n), 255), U32.and(U32.shrn(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 8n), 16711680)), 65535), By.b4(By.byte0(Pk.Sp(rs, 2n+I)), Word.zero(8n), Word.zero(8n), Word.zero(8n)), Pk.Sp(rs, 2n+I), Equal.trans(U32, U32.and(U32.or(U32.and(U32.shrn(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 16n), 255), U32.and(U32.shrn(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 8n), 16711680)), 65535), U32.and(By.b4(By.byte0(Pk.Sp(rs, 2n+I)), Word.zero(8n), By.byte0(Pk.Sp(rs, 3n+I)), Word.zero(8n)), 65535), By.b4(By.byte0(Pk.Sp(rs, 2n+I)), Word.zero(8n), Word.zero(8n), Word.zero(8n)), Equal.cong(U32, U32, z => U32.and(z, 65535), U32.or(U32.and(U32.shrn(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 16n), 255), U32.and(U32.shrn(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 8n), 16711680)), By.b4(By.byte0(Pk.Sp(rs, 2n+I)), Word.zero(8n), By.byte0(Pk.Sp(rs, 3n+I)), Word.zero(8n)), sp13.c(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I)))), R.lo.b4(By.byte0(Pk.Sp(rs, 2n+I)), Word.zero(8n), By.byte0(Pk.Sp(rs, 3n+I)), Word.zero(8n))), Equal.sym(U32, Pk.Sp(rs, 2n+I), By.b4(By.byte0(Pk.Sp(rs, 2n+I)), Word.zero(8n), Word.zero(8n), Word.zero(8n)), Oc.sp.b4(rs, 2n+I)))), LKB(T, hT, rs, 3n+I, U32.shrn(U32.or(U32.and(U32.shrn(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 16n), 255), U32.and(U32.shrn(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 8n), 16711680)), 16n), Equal.trans(U32, U32.shrn(U32.or(U32.and(U32.shrn(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 16n), 255), U32.and(U32.shrn(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 8n), 16711680)), 16n), By.b4(By.byte0(Pk.Sp(rs, 3n+I)), Word.zero(8n), Word.zero(8n), Word.zero(8n)), Pk.Sp(rs, 3n+I), Equal.trans(U32, U32.shrn(U32.or(U32.and(U32.shrn(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 16n), 255), U32.and(U32.shrn(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 8n), 16711680)), 16n), U32.shrn(By.b4(By.byte0(Pk.Sp(rs, 2n+I)), Word.zero(8n), By.byte0(Pk.Sp(rs, 3n+I)), Word.zero(8n)), 16n), By.b4(By.byte0(Pk.Sp(rs, 3n+I)), Word.zero(8n), Word.zero(8n), Word.zero(8n)), Equal.cong(U32, U32, z => U32.shrn(z, 16n), U32.or(U32.and(U32.shrn(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 16n), 255), U32.and(U32.shrn(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 8n), 16711680)), By.b4(By.byte0(Pk.Sp(rs, 2n+I)), Word.zero(8n), By.byte0(Pk.Sp(rs, 3n+I)), Word.zero(8n)), sp13.c(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I)))), R.hi.b4(By.byte0(Pk.Sp(rs, 2n+I)), Word.zero(8n), By.byte0(Pk.Sp(rs, 3n+I)), Word.zero(8n))), Equal.sym(U32, Pk.Sp(rs, 3n+I), By.b4(By.byte0(Pk.Sp(rs, 3n+I)), Word.zero(8n), Word.zero(8n), Word.zero(8n)), Oc.sp.b4(rs, 3n+I)))), Nt.lt.k(1n, 3n+Pk.lenn(os), Nat.double(Arr.AR.P2(e)), hbo)))

# four bytes
def S4(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +T: Arr.D.BT, +hT: {Ll.ids(T, 256n) == True{} : Bool}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +n: U32, +cap: U32, +last: Bool, +t: Arr.D.BT, +os: List<&2, U32>, +ip: U32, +at: U32, +I: Nat, +hI: {U32.to_nat(ip) == I : Nat}, +hat: {U32.to_nat(at) == Pk.lenn(os) : Nat}, +hbi: {Nat.is_lt(4n+I, Lk.Bd(d)) == True{} : Bool}, +hbo: {Nat.is_lt(4n+Pk.lenn(os), Nat.double(Arr.AR.P2(e))) == True{} : Bool}, +h: {Bool.and(Arr.AR.perf(e, t), R.rep(T, e, t, os)) == True{} : Bool}) -> SR(T, e, P.st_word_at(D.Br{Arr.AR.toArr(Pk.packr(d, rs)), ip, n, 0, 0}, Arr.AR.toArr(t), cap, at, last), d, rs, (ip + 4 : U32), n, cap, (at + 4 : U32), last, So.scp(4n, os, rs, I)):
  SR.tr(T, e, P.st_word_at(D.Br{Arr.AR.toArr(Pk.packr(d, rs)), ip, n, 0, 0}, Arr.AR.toArr(t), cap, at, last), cinf(F.Cf{P.put2(P.put2(Arr.AR.toArr(t), at, U32.or(U32.and(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 255), U32.shln(U32.and(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 65280), 8n))), (at + 2 : U32), U32.or(U32.and(U32.shrn(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 16n), 255), U32.and(U32.shrn(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 8n), 16711680)))}, Arr.AR.toArr(Pk.packr(d, rs)), (ip + 4 : U32), n, cap, (at + 4 : U32), last), d, rs, (ip + 4 : U32), n, cap, (at + 4 : U32), last, Con{Pk.Sp(rs, 3n+I), Con{Pk.Sp(rs, 2n+I), Con{Pk.Sp(rs, 1n+I), Con{Pk.Sp(rs, I), os}}}},
    Equal.cong(Array<U32> & U32, D.Inf, r => P.st_word(r, ip, n, Arr.AR.toArr(t), cap, at, last), Words.le32_at(Arr.AR.toArr(Pk.packr(d, rs)), ip), (Arr.AR.toArr(Pk.packr(d, rs)), By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I)))), Ow.le.ok(d, hd, h2, rs, ip, I, hI, hl, hbi)),
    SR.of(T, e, F.Cf{P.put2(P.put2(Arr.AR.toArr(t), at, U32.or(U32.and(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 255), U32.shln(U32.and(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 65280), 8n))), (at + 2 : U32), U32.or(U32.and(U32.shrn(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 16n), 255), U32.and(U32.shrn(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 8n), 16711680)))}, d, rs, (ip + 4 : U32), n, cap, (at + 4 : U32), last, Con{Pk.Sp(rs, 3n+I), Con{Pk.Sp(rs, 2n+I), Con{Pk.Sp(rs, 1n+I), Con{Pk.Sp(rs, I), os}}}},
      PUT4.b(d, hd, h2, rs, hl, T, hT, e, he, h2e, n, cap, last, t, os, ip, at, I, hI, hat, hbi, hbo,
        PUT2(T, e, he, h2e, t, os, at, U32.or(U32.and(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 255), U32.shln(U32.and(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 65280), 8n)), Pk.Sp(rs, I), Pk.Sp(rs, 1n+I), hat, Arr.BP.and.l(Arr.AR.perf(e, t), R.rep(T, e, t, os), h), Arr.BP.and.r(Arr.AR.perf(e, t), R.rep(T, e, t, os), h),
          LKB(T, hT, rs, I, U32.and(U32.or(U32.and(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 255), U32.shln(U32.and(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 65280), 8n)), 65535), Equal.trans(U32, U32.and(U32.or(U32.and(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 255), U32.shln(U32.and(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 65280), 8n)), 65535), By.b4(By.byte0(Pk.Sp(rs, I)), Word.zero(8n), Word.zero(8n), Word.zero(8n)), Pk.Sp(rs, I), Equal.trans(U32, U32.and(U32.or(U32.and(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 255), U32.shln(U32.and(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 65280), 8n)), 65535), U32.and(By.b4(By.byte0(Pk.Sp(rs, I)), Word.zero(8n), By.byte0(Pk.Sp(rs, 1n+I)), Word.zero(8n)), 65535), By.b4(By.byte0(Pk.Sp(rs, I)), Word.zero(8n), Word.zero(8n), Word.zero(8n)), Equal.cong(U32, U32, z => U32.and(z, 65535), U32.or(U32.and(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 255), U32.shln(U32.and(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 65280), 8n)), By.b4(By.byte0(Pk.Sp(rs, I)), Word.zero(8n), By.byte0(Pk.Sp(rs, 1n+I)), Word.zero(8n)), sp02.c(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I)))), R.lo.b4(By.byte0(Pk.Sp(rs, I)), Word.zero(8n), By.byte0(Pk.Sp(rs, 1n+I)), Word.zero(8n))), Equal.sym(U32, Pk.Sp(rs, I), By.b4(By.byte0(Pk.Sp(rs, I)), Word.zero(8n), Word.zero(8n), Word.zero(8n)), Oc.sp.b4(rs, I)))), LKB(T, hT, rs, 1n+I, U32.shrn(U32.or(U32.and(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 255), U32.shln(U32.and(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 65280), 8n)), 16n), Equal.trans(U32, U32.shrn(U32.or(U32.and(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 255), U32.shln(U32.and(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 65280), 8n)), 16n), By.b4(By.byte0(Pk.Sp(rs, 1n+I)), Word.zero(8n), Word.zero(8n), Word.zero(8n)), Pk.Sp(rs, 1n+I), Equal.trans(U32, U32.shrn(U32.or(U32.and(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 255), U32.shln(U32.and(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 65280), 8n)), 16n), U32.shrn(By.b4(By.byte0(Pk.Sp(rs, I)), Word.zero(8n), By.byte0(Pk.Sp(rs, 1n+I)), Word.zero(8n)), 16n), By.b4(By.byte0(Pk.Sp(rs, 1n+I)), Word.zero(8n), Word.zero(8n), Word.zero(8n)), Equal.cong(U32, U32, z => U32.shrn(z, 16n), U32.or(U32.and(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 255), U32.shln(U32.and(By.b4(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I))), 65280), 8n)), By.b4(By.byte0(Pk.Sp(rs, I)), Word.zero(8n), By.byte0(Pk.Sp(rs, 1n+I)), Word.zero(8n)), sp02.c(By.byte0(Pk.Sp(rs, I)), By.byte0(Pk.Sp(rs, 1n+I)), By.byte0(Pk.Sp(rs, 2n+I)), By.byte0(Pk.Sp(rs, 3n+I)))), R.hi.b4(By.byte0(Pk.Sp(rs, I)), Word.zero(8n), By.byte0(Pk.Sp(rs, 1n+I)), Word.zero(8n))), Equal.sym(U32, Pk.Sp(rs, 1n+I), By.b4(By.byte0(Pk.Sp(rs, 1n+I)), Word.zero(8n), Word.zero(8n), Word.zero(8n)), Oc.sp.b4(rs, 1n+I)))), Nt.lt.k(2n, 1n+Pk.lenn(os), Nat.double(Arr.AR.P2(e)), Nt.lt.k(1n, 3n+Pk.lenn(os), Nat.double(Arr.AR.P2(e)), hbo))))))

# Exported: st_words is 4 m bytes of the input
def SWS(m: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +T: Arr.D.BT, +hT: {Ll.ids(T, 256n) == True{} : Bool}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +n: U32, +cap: U32, +last: Bool, +os: List<&2, U32>, +ip: U32, +at: U32, +I: Nat, +hI: {U32.to_nat(ip) == I : Nat}, +hat: {U32.to_nat(at) == Pk.lenn(os) : Nat}, +hbi: {Nat.is_lt(Nat.add(Ob.dd(m), I), Lk.Bd(d)) == True{} : Bool}, +hbo: {Nat.is_lt(Nat.add(Ob.dd(m), Pk.lenn(os)), Nat.double(Arr.AR.P2(e))) == True{} : Bool}, -x: D.Inf, r: SR(T, e, x, d, rs, ip, n, cap, at, last, os)) -> SR(T, e, P.st_words(m, x), d, rs, So.posw(m, ip), n, cap, So.posw(m, at), last, So.scp(Ob.dd(m), os, rs, I)):
  match m:
    case 0n:
      r
    case 1n+(+p):
      match r:
        case (+t, +r1):
          match r1:
            case (+q, +h):
              +os2 = So.scp(4n, os, rs, I)
              +hbi2 = Equal.trans(Bool, Nat.is_lt(Nat.add(Ob.dd(p), 4n+I), Lk.Bd(d)), Nat.is_lt(4n+Nat.add(Ob.dd(p), I), Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(d)), Nat.add(Ob.dd(p), 4n+I), 4n+Nat.add(Ob.dd(p), I), Oc.add4s(Ob.dd(p), I)), hbi)
              +hbo2 = Equal.trans(Bool, Nat.is_lt(Nat.add(Ob.dd(p), 4n+Pk.lenn(os)), Nat.double(Arr.AR.P2(e))), Nat.is_lt(4n+Nat.add(Ob.dd(p), Pk.lenn(os)), Nat.double(Arr.AR.P2(e))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.double(Arr.AR.P2(e))), Nat.add(Ob.dd(p), 4n+Pk.lenn(os)), 4n+Nat.add(Ob.dd(p), Pk.lenn(os)), Oc.add4s(Ob.dd(p), Pk.lenn(os))), hbo)
              +hI4 = Nt.lt.addr(Ob.dd(p), 4n+I, Lk.Bd(d), hbi2)
              +ho4 = Nt.lt.addr(Ob.dd(p), 4n+Pk.lenn(os), Nat.double(Arr.AR.P2(e)), hbo2)
              SR.tr(T, e, P.st_words(1n+p, x), P.st_words(p, P.st_word_at(D.Br{Arr.AR.toArr(Pk.packr(d, rs)), ip, n, 0, 0}, Arr.AR.toArr(t), cap, at, last)), d, rs, So.posw(1n+p, ip), n, cap, So.posw(1n+p, at), last, So.scp(Ob.dd(1n+p), os, rs, I),
                Equal.cong(D.Inf, D.Inf, s => P.st_words(1n+p, s), x, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), ip, n, 0, 0}, Arr.AR.toArr(t), cap, at, last}, q),
                SWS(p, d, hd, h2, rs, hl, T, hT, e, he, h2e, n, cap, last, os2, (ip + 4 : U32), (at + 4 : U32), 4n+I, Oc.add4.ok(d, h2, ip, I, hI, hI4), Oc.add4.ok(e, h2e, at, Pk.lenn(os), hat, Ll.BW(e, 4n+Pk.lenn(os), ho4)), hbi2, hbo2, P.st_word_at(D.Br{Arr.AR.toArr(Pk.packr(d, rs)), ip, n, 0, 0}, Arr.AR.toArr(t), cap, at, last), S4(d, hd, h2, rs, hl, T, hT, e, he, h2e, n, cap, last, t, os, ip, at, I, hI, hat, hI4, ho4, h)))

# Exported: ws_run's copy of m bytes
def TAIL(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +T: Arr.D.BT, +hT: {Ll.ids(T, 256n) == True{} : Bool}, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +n: U32, +cap: U32, +last: Bool, +G: Arr.D.BT, +m: U32, +L: Nat, +hL: {U32.to_nat(m) == L : Nat}, +os: List<&2, U32>, +ip: U32, +at: U32, +I: Nat, +hI: {U32.to_nat(ip) == I : Nat}, +hat: {U32.to_nat(at) == Pk.lenn(os) : Nat}, +hbi: {Nat.is_lt(Nat.add(L, I), Lk.Bd(d)) == True{} : Bool}, +hbo: {Nat.is_lt(Nat.add(L, Pk.lenn(os)), Nat.double(Arr.AR.P2(e))) == True{} : Bool}, +hG: {Bool.and(Arr.AR.perf(e, G), R.rep(T, e, G, os)) == True{} : Bool}) -> SR(T, e, P.st_copy(U32.to_nat(U32.and(m, 3)), P.st_words(U32.to_nat(U32.shrn(m, 2n)), D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), ip, n, 0, 0}, Arr.AR.toArr(G), cap, at, last})), d, rs, So.posc(U32.to_nat(U32.and(m, 3)), So.posw(U32.to_nat(U32.shrn(m, 2n)), ip)), n, cap, So.posc(U32.to_nat(U32.and(m, 3)), So.posw(U32.to_nat(U32.shrn(m, 2n)), at)), last, So.scp(L, os, rs, I)):
  +nw = U32.to_nat(U32.shrn(m, 2n))
  +k = U32.to_nat(U32.and(m, 3))
  +DD = Ob.dd(U32.to_nat(U32.shrn(m, 2n)))
  +Eq = So.lenE(m, L, hL)
  +bi = So.bnd.split(DD, k, L, I, Lk.Bd(d), Eq, hbi)
  +bo = So.bnd.split(DD, k, L, Pk.lenn(os), Nat.double(Arr.AR.P2(e)), Eq, hbo)
  +hbw = Nt.lt.addr(k, Nat.add(DD, I), Lk.Bd(d), bi)
  +hbwo = Nt.lt.addr(k, Nat.add(DD, Pk.lenn(os)), Nat.double(Arr.AR.P2(e)), bo)
  +os1 = So.scp(DD, os, rs, I)
  +ln1 = So.lenn.scp(DD, os, rs, I)
  +hat1 = Equal.trans(Nat, U32.to_nat(So.posw(nw, at)), Nat.add(DD, Pk.lenn(os)), Pk.lenn(os1), So.posw.nat(nw, e, h2e, at, Pk.lenn(os), hat, Ll.BW(e, Nat.add(DD, Pk.lenn(os)), hbwo)), Equal.sym(Nat, Pk.lenn(os1), Nat.add(DD, Pk.lenn(os)), ln1))
  +bo1 = Equal.trans(Bool, Nat.is_lt(Nat.add(k, Pk.lenn(os1)), Nat.double(Arr.AR.P2(e))), Nat.is_lt(Nat.add(k, Nat.add(DD, Pk.lenn(os))), Nat.double(Arr.AR.P2(e))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(k, z), Nat.double(Arr.AR.P2(e))), Pk.lenn(os1), Nat.add(DD, Pk.lenn(os)), ln1), bo)
  +el = Equal.trans(List<&2, U32>, So.scp(k, os1, rs, Nat.add(DD, I)), So.scp(Nat.add(DD, k), os, rs, I), So.scp(L, os, rs, I), Equal.sym(List<&2, U32>, So.scp(Nat.add(DD, k), os, rs, I), So.scp(k, os1, rs, Nat.add(DD, I)), So.scp.add(DD, k, os, rs, I)), Equal.cong(Nat, List<&2, U32>, z => So.scp(z, os, rs, I), Nat.add(DD, k), L, Eq))
  %el : SR(T, e, P.st_copy(U32.to_nat(U32.and(m, 3)), P.st_words(U32.to_nat(U32.shrn(m, 2n)), D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), ip, n, 0, 0}, Arr.AR.toArr(G), cap, at, last})), d, rs, So.posc(U32.to_nat(U32.and(m, 3)), So.posw(U32.to_nat(U32.shrn(m, 2n)), ip)), n, cap, So.posc(U32.to_nat(U32.and(m, 3)), So.posw(U32.to_nat(U32.shrn(m, 2n)), at)), last, _)
  SC(U32.to_nat(U32.and(m, 3)), d, hd, h2, rs, hl, T, hT, e, he, h2e, n, cap, last, So.scp(Ob.dd(U32.to_nat(U32.shrn(m, 2n))), os, rs, I), So.posw(U32.to_nat(U32.shrn(m, 2n)), ip), So.posw(U32.to_nat(U32.shrn(m, 2n)), at), Nat.add(Ob.dd(U32.to_nat(U32.shrn(m, 2n))), I), So.posw.nat(nw, d, h2, ip, I, hI, hbw), hat1, bi, bo1, P.st_words(U32.to_nat(U32.shrn(m, 2n)), D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), ip, n, 0, 0}, Arr.AR.toArr(G), cap, at, last}),
    SWS(U32.to_nat(U32.shrn(m, 2n)), d, hd, h2, rs, hl, T, hT, e, he, h2e, n, cap, last, os, ip, at, I, hI, hat, hbw, hbwo, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), ip, n, 0, 0}, Arr.AR.toArr(G), cap, at, last}, (G, ({==}, hG))))

# Exported: a stored slice of m bytes
def WS.of(-x: D.Inf, +T: Arr.D.BT, +e: Nat, +left: U32, +d: Nat, +rs: List<&2, U32>, +ip: U32, +n: U32, +cap: U32, +at: U32, +last: Bool, +os: List<&2, U32>, r: SR(T, e, x, d, rs, ip, n, cap, at, last, os)) -> Sigma<&2, &2, Arr.D.BT, t => Sigma<&2, &2, {W.ws_of(x, left) == W.wh_go(U32.is_eq(left, 0), D.Br{Arr.AR.toArr(Pk.packr(d, rs)), ip, n, 0, 0}, Arr.AR.toArr(t), at, left, last) : W.Wz}, _ => {Bool.and(Arr.AR.perf(e, t), R.rep(T, e, t, os)) == True{} : Bool}>>:
  match r:
    case (+t, +r1):
      match r1:
        case (+q, +h):
          (t, (Equal.cong(D.Inf, W.Wz, y => W.ws_of(y, left), x, D.Inf{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), ip, n, 0, 0}, Arr.AR.toArr(t), cap, at, last}, q), h))
