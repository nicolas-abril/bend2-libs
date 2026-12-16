# Lanes and the bytes they stand for. A lane array t (the mirror tree of two
# lanes to a word) stands for the bytes os (newest first) through a table T
# when T at each lane is that byte; lanes past os's end may hold anything.
# T is what resw.bend's tab makes: a byte below 256, the window above.
import Base
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/bytes.bend as By
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/bits.bend as Bits
import ../../../deflate/proof/outbuf.bend as Ob
import ../../../deflate/proof/outcopy.bend as Oc
import ../../../deflate/proof/fout.bend as Fo
import ../../../deflate/fast.bend as F
import ../lane.bend as Ln

# k / 2 and whether k is odd
def hf(k: Nat) -> Nat:
  match k:
    case 0n:
      0n
    case 1n:
      0n
    case 2n+p:
      1n+hf(p)

def od(k: Nat) -> Bool:
  match k:
    case 0n:
      False{}
    case 1n:
      True{}
    case 2n+p:
      od(p)

def hf.d0(w: Nat) -> {hf(Nat.double(w)) == w : Nat}:
  match w:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, hf(Nat.double(p)), p, hf.d0(p))

def hf.d1(w: Nat) -> {hf(1n+Nat.double(w)) == w : Nat}:
  match w:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, hf(1n+Nat.double(p)), p, hf.d1(p))

def od.d0(w: Nat) -> {od(Nat.double(w)) == False{} : Bool}:
  match w:
    case 0n:
      {==}
    case 1n+p:
      od.d0(p)

def od.d1(w: Nat) -> {od(1n+Nat.double(w)) == True{} : Bool}:
  match w:
    case 0n:
      {==}
    case 1n+p:
      od.d1(p)

# one of a word's lanes
def sel(o: Bool, +v: U32) -> U32:
  match o:
    case True{}:
      U32.shrn(v, 16n)
    case False{}:
      U32.and(v, 65535)

# lane k of t
def lane(+e: Nat, +t: Arr.D.BT, +k: Nat) -> U32:
  sel(od(k), Arr.AR.A.at(e, t, hf(k)))

def lane.d0(+e: Nat, +t: Arr.D.BT, +w: Nat) -> {lane(e, t, Nat.double(w)) == U32.and(Arr.AR.A.at(e, t, w), 65535) : U32}:
  Equal.trans(U32, lane(e, t, Nat.double(w)), sel(False{}, Arr.AR.A.at(e, t, hf(Nat.double(w)))), U32.and(Arr.AR.A.at(e, t, w), 65535), Equal.cong(Bool, U32, o => sel(o, Arr.AR.A.at(e, t, hf(Nat.double(w)))), od(Nat.double(w)), False{}, od.d0(w)), Equal.cong(Nat, U32, z => U32.and(Arr.AR.A.at(e, t, z), 65535), hf(Nat.double(w)), w, hf.d0(w)))

def lane.d1(+e: Nat, +t: Arr.D.BT, +w: Nat) -> {lane(e, t, 1n+Nat.double(w)) == U32.shrn(Arr.AR.A.at(e, t, w), 16n) : U32}:
  Equal.trans(U32, lane(e, t, 1n+Nat.double(w)), sel(True{}, Arr.AR.A.at(e, t, hf(1n+Nat.double(w)))), U32.shrn(Arr.AR.A.at(e, t, w), 16n), Equal.cong(Bool, U32, o => sel(o, Arr.AR.A.at(e, t, hf(1n+Nat.double(w)))), od(1n+Nat.double(w)), True{}, od.d1(w)), Equal.cong(Nat, U32, z => U32.shrn(Arr.AR.A.at(e, t, z), 16n), hf(1n+Nat.double(w)), w, hf.d1(w)))

# what T holds at v
def look(+T: Arr.D.BT, +v: U32) -> U32:
  Arr.AR.A.at(16n, T, U32.to_nat(v))

def rep(+T: Arr.D.BT, +e: Nat, +t: Arr.D.BT, os: List<&2, U32>) -> Bool:
  match os:
    case Nil{}:
      True{}
    case Con{+b, +r}:
      Bool.and(U32.is_eq(look(T, lane(e, t, Pk.lenn(r))), U32.and(b, 255)), rep(T, e, t, r))

def rep.hd(+T: Arr.D.BT, +e: Nat, +t: Arr.D.BT, +b: U32, +r: List<&2, U32>, +h: {rep(T, e, t, Con{b, r}) == True{} : Bool}) -> {look(T, lane(e, t, Pk.lenn(r))) == U32.and(b, 255) : U32}:
  Nt.ueq(look(T, lane(e, t, Pk.lenn(r))), U32.and(b, 255), Arr.BP.and.l(U32.is_eq(look(T, lane(e, t, Pk.lenn(r))), U32.and(b, 255)), rep(T, e, t, r), h))

def rep.tl(+T: Arr.D.BT, +e: Nat, +t: Arr.D.BT, +b: U32, +r: List<&2, U32>, +h: {rep(T, e, t, Con{b, r}) == True{} : Bool}) -> {rep(T, e, t, r) == True{} : Bool}:
  Arr.BP.and.r(U32.is_eq(look(T, lane(e, t, Pk.lenn(r))), U32.and(b, 255)), rep(T, e, t, r), h)

def rep.con(+T: Arr.D.BT, +e: Nat, +t: Arr.D.BT, +b: U32, +r: List<&2, U32>, +h: {look(T, lane(e, t, Pk.lenn(r))) == U32.and(b, 255) : U32}, +hr: {rep(T, e, t, r) == True{} : Bool}) -> {rep(T, e, t, Con{b, r}) == True{} : Bool}:
  %Equal.sym(U32, look(T, lane(e, t, Pk.lenn(r))), U32.and(b, 255), h) : {Bool.and(U32.is_eq(_, U32.and(b, 255)), rep(T, e, t, r)) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(U32.and(b, 255), U32.and(b, 255)), True{}, Nt.ueqr(U32.and(b, 255))) : {Bool.and(_, rep(T, e, t, r)) == True{} : Bool}
  hr

# a lane before the end stands for its byte
def rep.at.d(c: Bool, +T: Arr.D.BT, +e: Nat, +t: Arr.D.BT, +b: U32, +r: List<&2, U32>, +k: Nat, +hc: {Nat.is_lt(k, Pk.lenn(r)) == c : Bool}, +hk: {Nat.is_lt(k, 1n+Pk.lenn(r)) == True{} : Bool}, +hd: {look(T, lane(e, t, Pk.lenn(r))) == U32.and(b, 255) : U32}, ih: {Nat.is_lt(k, Pk.lenn(r)) == True{} : Bool} -> {look(T, lane(e, t, k)) == Pk.Sp(r, k) : U32}) -> {look(T, lane(e, t, k)) == Pk.Sp(Con{b, r}, k) : U32}:
  match c:
    case True{}:
      %Equal.sym(U32, Pk.Sp(Con{b, r}, k), Pk.Sp(r, k), Oc.SpS(b, r, k, hc)) : {look(T, lane(e, t, k)) == _ : U32}
      ih(hc)
    case False{}:
      %Nt.antisym(Pk.lenn(r), k, Nt.le.nlt(k, Pk.lenn(r), hk), hc) : {look(T, lane(e, t, _)) == Pk.Sp(Con{b, r}, _) : U32}
      %Equal.sym(Bool, Nat.is_eq(Pk.lenn(r), Pk.lenn(r)), True{}, Pk.eq.refl(Pk.lenn(r))) : {look(T, lane(e, t, Pk.lenn(r))) == Bool.pick(U32, _, U32.and(b, 255), Pk.Sp(r, Pk.lenn(r))) : U32}
      hd

def rep.at(+T: Arr.D.BT, +e: Nat, +t: Arr.D.BT, os: List<&2, U32>, +h: {rep(T, e, t, os) == True{} : Bool}, +k: Nat, +hk: {Nat.is_lt(k, Pk.lenn(os)) == True{} : Bool}) -> {look(T, lane(e, t, k)) == Pk.Sp(os, k) : U32}:
  match os:
    case Nil{}:
      Nt.nolt0({look(T, lane(e, t, k)) == Pk.Sp(Nil{}, k) : U32}, k, hk)
    case Con{+b, +r}:
      rep.at.d(Nat.is_lt(k, Pk.lenn(r)), T, e, t, b, r, k, {==}, hk, rep.hd(T, e, t, b, r, h), ih => rep.at(T, e, t, r, rep.tl(T, e, t, b, r, h), k, ih))

# Writing a word
# --------------

# the words the first n lanes touch
def wd(+n: Nat) -> Nat:
  hf(1n+n)

def hf.lt.s(k: Nat) -> {Nat.is_lt(hf(k), 1n+hf(1n+k)) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+p:
      hf.lt.s(p)

# lane k's word comes before a word past the first 1+k lanes'
def hf.in(+k: Nat, +w: Nat, +h: {Nat.is_lt(w, wd(1n+k)) == False{} : Bool}) -> {Nat.is_lt(hf(k), w) == True{} : Bool}:
  Nt.ge.lt(w, 1n+hf(k), h)

# a word set past the output keeps it
def keep(+T: Arr.D.BT, +e: Nat, +t: Arr.D.BT, os: List<&2, U32>, +w: Nat, +v: U32, +hp: {Arr.AR.perf(e, t) == True{} : Bool}, +hw: {Nat.is_lt(w, Arr.AR.P2(e)) == True{} : Bool}, +hn: {Nat.is_lt(w, wd(Pk.lenn(os))) == False{} : Bool}, +h: {rep(T, e, t, os) == True{} : Bool}) -> {rep(T, e, Arr.AR.A.put(e, t, w, v), os) == True{} : Bool}:
  match os:
    case Nil{}:
      {==}
    case Con{+b, +r}:
      +hk = hf.in(Pk.lenn(r), w, hn)
      +hkw = Arr.AR.at.put.other(e, t, w, hf(Pk.lenn(r)), v, hp, hw, Nt.lt.le2(hf(Pk.lenn(r)), w, Arr.AR.P2(e), hk, Nt.lt.le1(w, Arr.AR.P2(e), hw)), Lk.lt.ne(hf(Pk.lenn(r)), w, hk))
      rep.con(T, e, Arr.AR.A.put(e, t, w, v), b, r, Equal.trans(U32, look(T, lane(e, Arr.AR.A.put(e, t, w, v), Pk.lenn(r))), look(T, lane(e, t, Pk.lenn(r))), U32.and(b, 255), Equal.cong(U32, U32, z => look(T, sel(od(Pk.lenn(r)), z)), Arr.AR.A.at(e, Arr.AR.A.put(e, t, w, v), hf(Pk.lenn(r))), Arr.AR.A.at(e, t, hf(Pk.lenn(r))), hkw), rep.hd(T, e, t, b, r, h)), keep(T, e, t, r, w, v, hp, hw, Lk.ge.trans(w, wd(1n+Pk.lenn(r)), wd(Pk.lenn(r)), hn, Nt.le.nlt(wd(Pk.lenn(r)), wd(1n+Pk.lenn(r)), hf.lt.s(1n+Pk.lenn(r)))), rep.tl(T, e, t, b, r, h)))

# The lanes of a word
# -------------------

def b4.of(+x: U32) -> {x == By.b4(By.byte0(x), By.byte1(x), By.byte2(x), By.byte3(x)) : U32}:
  By.split(x)

def lo.b4(+x0: Word(8n), +x1: Word(8n), +x2: Word(8n), +x3: Word(8n)) -> {U32.and(By.b4(x0, x1, x2, x3), 65535) == By.b4(x0, x1, Word.zero(8n), Word.zero(8n)) : U32}:
  Fo.mlo2(x0, x1, x2, x3)

def hi.b4(+x0: Word(8n), +x1: Word(8n), +x2: Word(8n), +x3: Word(8n)) -> {U32.shrn(By.b4(x0, x1, x2, x3), 16n) == By.b4(x2, x3, Word.zero(8n), Word.zero(8n)) : U32}:
  Fo.funl2(x0, x1, x2, x3)

# a word made of two words' lanes: the high one of x, the low one of y
def fun.lo(+x: U32, +y: U32) -> {U32.and(F.fun(x, y, 16), 65535) == U32.shrn(x, 16n) : U32}:
  %Equal.sym(U32, x, By.b4(By.byte0(x), By.byte1(x), By.byte2(x), By.byte3(x)), b4.of(x)) : {U32.and(F.fun(_, y, 16), 65535) == U32.shrn(_, 16n) : U32}
  %Equal.sym(U32, y, By.b4(By.byte0(y), By.byte1(y), By.byte2(y), By.byte3(y)), b4.of(y)) : {U32.and(F.fun(By.b4(By.byte0(x), By.byte1(x), By.byte2(x), By.byte3(x)), _, 16), 65535) == U32.shrn(By.b4(By.byte0(x), By.byte1(x), By.byte2(x), By.byte3(x)), 16n) : U32}
  %Equal.sym(U32, F.fun(By.b4(By.byte0(x), By.byte1(x), By.byte2(x), By.byte3(x)), By.b4(By.byte0(y), By.byte1(y), By.byte2(y), By.byte3(y)), 16), By.b4(By.byte2(x), By.byte3(x), By.byte0(y), By.byte1(y)), Fo.fun2(By.byte0(x), By.byte1(x), By.byte2(x), By.byte3(x), By.byte0(y), By.byte1(y), By.byte2(y), By.byte3(y))) : {U32.and(_, 65535) == U32.shrn(By.b4(By.byte0(x), By.byte1(x), By.byte2(x), By.byte3(x)), 16n) : U32}
  Equal.trans(U32, U32.and(By.b4(By.byte2(x), By.byte3(x), By.byte0(y), By.byte1(y)), 65535), By.b4(By.byte2(x), By.byte3(x), Word.zero(8n), Word.zero(8n)), U32.shrn(By.b4(By.byte0(x), By.byte1(x), By.byte2(x), By.byte3(x)), 16n), lo.b4(By.byte2(x), By.byte3(x), By.byte0(y), By.byte1(y)), Equal.sym(U32, U32.shrn(By.b4(By.byte0(x), By.byte1(x), By.byte2(x), By.byte3(x)), 16n), By.b4(By.byte2(x), By.byte3(x), Word.zero(8n), Word.zero(8n)), hi.b4(By.byte0(x), By.byte1(x), By.byte2(x), By.byte3(x))))

def fun.hi(+x: U32, +y: U32) -> {U32.shrn(F.fun(x, y, 16), 16n) == U32.and(y, 65535) : U32}:
  %Equal.sym(U32, x, By.b4(By.byte0(x), By.byte1(x), By.byte2(x), By.byte3(x)), b4.of(x)) : {U32.shrn(F.fun(_, y, 16), 16n) == U32.and(y, 65535) : U32}
  %Equal.sym(U32, y, By.b4(By.byte0(y), By.byte1(y), By.byte2(y), By.byte3(y)), b4.of(y)) : {U32.shrn(F.fun(By.b4(By.byte0(x), By.byte1(x), By.byte2(x), By.byte3(x)), _, 16), 16n) == U32.and(_, 65535) : U32}
  %Equal.sym(U32, F.fun(By.b4(By.byte0(x), By.byte1(x), By.byte2(x), By.byte3(x)), By.b4(By.byte0(y), By.byte1(y), By.byte2(y), By.byte3(y)), 16), By.b4(By.byte2(x), By.byte3(x), By.byte0(y), By.byte1(y)), Fo.fun2(By.byte0(x), By.byte1(x), By.byte2(x), By.byte3(x), By.byte0(y), By.byte1(y), By.byte2(y), By.byte3(y))) : {U32.shrn(_, 16n) == U32.and(By.b4(By.byte0(y), By.byte1(y), By.byte2(y), By.byte3(y)), 65535) : U32}
  Equal.trans(U32, U32.shrn(By.b4(By.byte2(x), By.byte3(x), By.byte0(y), By.byte1(y)), 16n), By.b4(By.byte0(y), By.byte1(y), Word.zero(8n), Word.zero(8n)), U32.and(By.b4(By.byte0(y), By.byte1(y), By.byte2(y), By.byte3(y)), 65535), hi.b4(By.byte2(x), By.byte3(x), By.byte0(y), By.byte1(y)), Equal.sym(U32, U32.and(By.b4(By.byte0(y), By.byte1(y), By.byte2(y), By.byte3(y)), 65535), By.b4(By.byte0(y), By.byte1(y), Word.zero(8n), Word.zero(8n)), lo.b4(By.byte0(y), By.byte1(y), By.byte2(y), By.byte3(y))))

def fun.z(+x: U32, +y: U32) -> {F.fun(x, y, 0) == x : U32}:
  %Equal.sym(U32, x, By.b4(By.byte0(x), By.byte1(x), By.byte2(x), By.byte3(x)), b4.of(x)) : {F.fun(_, y, 0) == _ : U32}
  %Equal.sym(U32, y, By.b4(By.byte0(y), By.byte1(y), By.byte2(y), By.byte3(y)), b4.of(y)) : {F.fun(By.b4(By.byte0(x), By.byte1(x), By.byte2(x), By.byte3(x)), _, 0) == By.b4(By.byte0(x), By.byte1(x), By.byte2(x), By.byte3(x)) : U32}
  Fo.fun0(By.byte0(x), By.byte1(x), By.byte2(x), By.byte3(x), By.byte0(y), By.byte1(y), By.byte2(y), By.byte3(y))

# A word that completes the output
# --------------------------------

# at an even length, both lanes are new
def word2(+T: Arr.D.BT, +e: Nat, +t: Arr.D.BT, +os: List<&2, U32>, +w: Nat, +v: U32, +b0: U32, +b1: U32, +hp: {Arr.AR.perf(e, t) == True{} : Bool}, +hw: {Nat.is_lt(w, Arr.AR.P2(e)) == True{} : Bool}, +hn: {Pk.lenn(os) == Nat.double(w) : Nat}, +h: {rep(T, e, t, os) == True{} : Bool}, +h0: {look(T, U32.and(v, 65535)) == U32.and(b0, 255) : U32}, +h1: {look(T, U32.shrn(v, 16n)) == U32.and(b1, 255) : U32}) -> {rep(T, e, Arr.AR.A.put(e, t, w, v), Con{b1, Con{b0, os}}) == True{} : Bool}:
  +hwd = Equal.trans(Nat, wd(Pk.lenn(os)), wd(Nat.double(w)), w, Equal.cong(Nat, Nat, z => wd(z), Pk.lenn(os), Nat.double(w), hn), hf.d1(w))
  +at = Arr.AR.at.put.same(e, t, w, v, hp)
  +l0 = Equal.trans(U32, lane(e, Arr.AR.A.put(e, t, w, v), Pk.lenn(os)), sel(False{}, Arr.AR.A.at(e, Arr.AR.A.put(e, t, w, v), w)), U32.and(v, 65535), Equal.trans(U32, lane(e, Arr.AR.A.put(e, t, w, v), Pk.lenn(os)), lane(e, Arr.AR.A.put(e, t, w, v), Nat.double(w)), sel(False{}, Arr.AR.A.at(e, Arr.AR.A.put(e, t, w, v), w)), Equal.cong(Nat, U32, z => lane(e, Arr.AR.A.put(e, t, w, v), z), Pk.lenn(os), Nat.double(w), hn), lane.d0(e, Arr.AR.A.put(e, t, w, v), w)), Equal.cong(U32, U32, z => U32.and(z, 65535), Arr.AR.A.at(e, Arr.AR.A.put(e, t, w, v), w), v, at))
  +l1 = Equal.trans(U32, lane(e, Arr.AR.A.put(e, t, w, v), 1n+Pk.lenn(os)), sel(True{}, Arr.AR.A.at(e, Arr.AR.A.put(e, t, w, v), w)), U32.shrn(v, 16n), Equal.trans(U32, lane(e, Arr.AR.A.put(e, t, w, v), 1n+Pk.lenn(os)), lane(e, Arr.AR.A.put(e, t, w, v), 1n+Nat.double(w)), sel(True{}, Arr.AR.A.at(e, Arr.AR.A.put(e, t, w, v), w)), Equal.cong(Nat, U32, z => lane(e, Arr.AR.A.put(e, t, w, v), 1n+z), Pk.lenn(os), Nat.double(w), hn), lane.d1(e, Arr.AR.A.put(e, t, w, v), w)), Equal.cong(U32, U32, z => U32.shrn(z, 16n), Arr.AR.A.at(e, Arr.AR.A.put(e, t, w, v), w), v, at))
  +k = keep(T, e, t, os, w, v, hp, hw, Equal.trans(Bool, Nat.is_lt(w, wd(Pk.lenn(os))), Nat.is_lt(w, w), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(w, z), wd(Pk.lenn(os)), w, hwd), Pk.lt.irrefl(w)), h)
  +r0 = rep.con(T, e, Arr.AR.A.put(e, t, w, v), b0, os, Equal.trans(U32, look(T, lane(e, Arr.AR.A.put(e, t, w, v), Pk.lenn(os))), look(T, U32.and(v, 65535)), U32.and(b0, 255), Equal.cong(U32, U32, z => look(T, z), lane(e, Arr.AR.A.put(e, t, w, v), Pk.lenn(os)), U32.and(v, 65535), l0), h0), k)
  rep.con(T, e, Arr.AR.A.put(e, t, w, v), b1, Con{b0, os}, Equal.trans(U32, look(T, lane(e, Arr.AR.A.put(e, t, w, v), 1n+Pk.lenn(os))), look(T, U32.shrn(v, 16n)), U32.and(b1, 255), Equal.cong(U32, U32, z => look(T, z), lane(e, Arr.AR.A.put(e, t, w, v), 1n+Pk.lenn(os)), U32.shrn(v, 16n), l1), h1), r0)

# at an odd length, the low lane stays and the high one is new
def word1(+T: Arr.D.BT, +e: Nat, +t: Arr.D.BT, +a: U32, +r: List<&2, U32>, +w: Nat, +v: U32, +b: U32, +hp: {Arr.AR.perf(e, t) == True{} : Bool}, +hw: {Nat.is_lt(w, Arr.AR.P2(e)) == True{} : Bool}, +hn: {Pk.lenn(r) == Nat.double(w) : Nat}, +h: {rep(T, e, t, Con{a, r}) == True{} : Bool}, +h0: {U32.and(v, 65535) == U32.and(Arr.AR.A.at(e, t, w), 65535) : U32}, +h1: {look(T, U32.shrn(v, 16n)) == U32.and(b, 255) : U32}) -> {rep(T, e, Arr.AR.A.put(e, t, w, v), Con{b, Con{a, r}}) == True{} : Bool}:
  +o0 = Equal.trans(U32, lane(e, t, Pk.lenn(r)), lane(e, t, Nat.double(w)), U32.and(Arr.AR.A.at(e, t, w), 65535), Equal.cong(Nat, U32, z => lane(e, t, z), Pk.lenn(r), Nat.double(w), hn), lane.d0(e, t, w))
  word2(T, e, t, r, w, v, a, b, hp, hw, hn, rep.tl(T, e, t, a, r, h), Equal.trans(U32, look(T, U32.and(v, 65535)), look(T, lane(e, t, Pk.lenn(r))), U32.and(a, 255), Equal.cong(U32, U32, z => look(T, z), U32.and(v, 65535), lane(e, t, Pk.lenn(r)), Equal.trans(U32, U32.and(v, 65535), U32.and(Arr.AR.A.at(e, t, w), 65535), lane(e, t, Pk.lenn(r)), h0, Equal.sym(U32, lane(e, t, Pk.lenn(r)), U32.and(Arr.AR.A.at(e, t, w), 65535), o0))), rep.hd(T, e, t, a, r, h)), h1)

# Lanes by position
# -----------------

# the shift of lane k in its word
def sh(o: Bool) -> U32:
  match o:
    case True{}:
      16
    case False{}:
      0

def half.ok(p: U32) -> {U32.to_nat(U32.shrn(p, 1n)) == hf(U32.to_nat(p)) : Nat}:
  match p:
    case U32{WCon{False{}, +rest}}:
      +R = Word.to_nat(31n, rest)
      Equal.trans(Nat, Word.to_nat(32n, Word.shr.pad(31n, rest)), R, hf(Nat.double(R)), Arr.AR.shr.pad.val(31n, rest), Equal.sym(Nat, hf(Nat.double(R)), R, hf.d0(R)))
    case U32{WCon{True{}, +rest}}:
      +R = Word.to_nat(31n, rest)
      Equal.trans(Nat, Word.to_nat(32n, Word.shr.pad(31n, rest)), R, hf(1n+Nat.double(R)), Arr.AR.shr.pad.val(31n, rest), Equal.sym(Nat, hf(1n+Nat.double(R)), R, hf.d1(R)))

# whether a position is odd
def ob(o: Bool) -> U32:
  match o:
    case True{}:
      1
    case False{}:
      0

def odd.ok(p: U32) -> {U32.and(p, 1) == ob(od(U32.to_nat(p))) : U32}:
  match p:
    case U32{WCon{False{}, +rest}}:
      +R = Word.to_nat(31n, rest)
      %Equal.sym(Word(31n), Word.and(31n, rest, Word.zero(31n)), Word.zero(31n), Bits.and_zero(31n, rest)) : {U32{WCon{False{}, _}} == ob(od(Nat.double(R))) : U32}
      %Equal.sym(Bool, od(Nat.double(R)), False{}, od.d0(R)) : {U32{WCon{False{}, Word.zero(31n)}} == ob(_) : U32}
      {==}
    case U32{WCon{True{}, +rest}}:
      +R = Word.to_nat(31n, rest)
      %Equal.sym(Word(31n), Word.and(31n, rest, Word.zero(31n)), Word.zero(31n), Bits.and_zero(31n, rest)) : {U32{WCon{True{}, _}} == ob(od(1n+Nat.double(R))) : U32}
      %Equal.sym(Bool, od(1n+Nat.double(R)), True{}, od.d1(R)) : {U32{WCon{True{}, Word.zero(31n)}} == ob(_) : U32}
      {==}

def ob.sh(o: Bool) -> {U32.shln(ob(o), 4n) == sh(o) : U32}:
  match o:
    case True{}:
      {==}
    case False{}:
      {==}

def shift.ok(+p: U32, +k: Nat, +hp: {U32.to_nat(p) == k : Nat}) -> {U32.shln(U32.and(p, 1), 4n) == sh(od(k)) : U32}:
  %hp : {U32.shln(U32.and(p, 1), 4n) == sh(od(_)) : U32}
  Equal.trans(U32, U32.shln(U32.and(p, 1), 4n), U32.shln(ob(od(U32.to_nat(p))), 4n), sh(od(U32.to_nat(p))), Equal.cong(U32, U32, z => U32.shln(z, 4n), U32.and(p, 1), ob(od(U32.to_nat(p))), odd.ok(p)), ob.sh(od(U32.to_nat(p))))

def half.ok2(+p: U32, +k: Nat, +hp: {U32.to_nat(p) == k : Nat}) -> {U32.to_nat(U32.shrn(p, 1n)) == hf(k) : Nat}:
  %hp : {U32.to_nat(U32.shrn(p, 1n)) == hf(_) : Nat}
  half.ok(p)

def od.s(k: Nat) -> {od(1n+k) == Bool.not(od(k)) : Bool}:
  match k:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+p:
      od.s(p)

# k/2 + 1 when k is odd
def up(o: Bool, +h: Nat) -> Nat:
  match o:
    case True{}:
      1n+h
    case False{}:
      h

def up.s(o: Bool, +h: Nat) -> {up(o, 1n+h) == 1n+up(o, h) : Nat}:
  match o:
    case True{}:
      {==}
    case False{}:
      {==}

def hf.s(k: Nat) -> {hf(1n+k) == up(od(k), hf(k)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+(+p):
      Equal.trans(Nat, 1n+hf(1n+p), 1n+up(od(p), hf(p)), up(od(p), 1n+hf(p)), Equal.cong(Nat, Nat, z => 1n+z, hf(1n+p), up(od(p), hf(p)), hf.s(p)), Equal.sym(Nat, up(od(p), 1n+hf(p)), 1n+up(od(p), hf(p)), up.s(od(p), hf(p))))

# the word at lane k, from the words x and y around it
def pair.lo(o: Bool, +x: U32, +y: U32) -> {U32.and(F.fun(x, y, sh(o)), 65535) == sel(o, x) : U32}:
  match o:
    case True{}:
      fun.lo(x, y)
    case False{}:
      Equal.cong(U32, U32, z => U32.and(z, 65535), F.fun(x, y, 0), x, fun.z(x, y))

def pair.hi(o: Bool, +e: Nat, +t: Arr.D.BT, +h: Nat) -> {U32.shrn(F.fun(Arr.AR.A.at(e, t, h), Arr.AR.A.at(e, t, 1n+h), sh(o)), 16n) == sel(Bool.not(o), Arr.AR.A.at(e, t, up(o, h))) : U32}:
  match o:
    case True{}:
      fun.hi(Arr.AR.A.at(e, t, h), Arr.AR.A.at(e, t, 1n+h))
    case False{}:
      Equal.cong(U32, U32, z => U32.shrn(z, 16n), F.fun(Arr.AR.A.at(e, t, h), Arr.AR.A.at(e, t, 1n+h), 0), Arr.AR.A.at(e, t, h), fun.z(Arr.AR.A.at(e, t, h), Arr.AR.A.at(e, t, 1n+h)))

# the two lanes from lane k on
def pr(+e: Nat, +t: Arr.D.BT, +k: Nat) -> U32:
  F.fun(Arr.AR.A.at(e, t, hf(k)), Arr.AR.A.at(e, t, 1n+hf(k)), sh(od(k)))

def pr.lo(+e: Nat, +t: Arr.D.BT, +k: Nat) -> {U32.and(pr(e, t, k), 65535) == lane(e, t, k) : U32}:
  pair.lo(od(k), Arr.AR.A.at(e, t, hf(k)), Arr.AR.A.at(e, t, 1n+hf(k)))

def pr.hi(+e: Nat, +t: Arr.D.BT, +k: Nat) -> {U32.shrn(pr(e, t, k), 16n) == lane(e, t, 1n+k) : U32}:
  %Equal.sym(Bool, od(1n+k), Bool.not(od(k)), od.s(k)) : {U32.shrn(pr(e, t, k), 16n) == sel(_, Arr.AR.A.at(e, t, hf(1n+k))) : U32}
  %Equal.sym(Nat, hf(1n+k), up(od(k), hf(k)), hf.s(k)) : {U32.shrn(pr(e, t, k), 16n) == sel(Bool.not(od(k)), Arr.AR.A.at(e, t, _)) : U32}
  pair.hi(od(k), e, t, hf(k))

# A word of a copy
# ----------------

def sp8(+os: List<&2, U32>, +k: Nat) -> {U32.and(Pk.Sp(os, k), 255) == Pk.Sp(os, k) : U32}:
  %Equal.sym(U32, Pk.Sp(os, k), By.b4(By.byte0(Pk.Sp(os, k)), Word.zero(8n), Word.zero(8n), Word.zero(8n)), Oc.sp.b4(os, k)) : {U32.and(_, 255) == _ : U32}
  By.get0(By.byte0(Pk.Sp(os, k)), Word.zero(8n), Word.zero(8n), Word.zero(8n))

def ge.one(+n: Nat, +h: {Nat.is_lt(n, 2n) == False{} : Bool}) -> {Nat.is_lt(1n, n) == True{} : Bool}:
  Nt.ge.lt(n, 2n, h)

# two bytes of a copy from 2 or more back are the two from there on
def cpy2(+os: List<&2, U32>, +D: Nat, +j: Nat, +h2: {Nat.is_lt(D, 2n) == False{} : Bool}, +hD: {Nat.is_lt(Pk.lenn(os), D) == False{} : Bool}, +hj: {Nat.sub(Pk.lenn(os), D) == j : Nat}) -> {Ob.cpy(2n, os, D) == Con{Pk.Sp(os, 1n+j), Con{Pk.Sp(os, j), os}} : List<&2, U32>}:
  %hj : {Ob.cpy(2n, os, D) == Con{Pk.Sp(os, 1n+_), Con{Pk.Sp(os, _), os}} : List<&2, U32>}
  %Equal.sym(Nat, Nat.sub(1n+Pk.lenn(os), D), 1n+Nat.sub(Pk.lenn(os), D), Oc.sub.s1(D, Pk.lenn(os), hD)) : {Con{Pk.Sp(Con{Pk.Sp(os, Nat.sub(Pk.lenn(os), D)), os}, _), Con{Pk.Sp(os, Nat.sub(Pk.lenn(os), D)), os}} == Con{Pk.Sp(os, 1n+Nat.sub(Pk.lenn(os), D)), Con{Pk.Sp(os, Nat.sub(Pk.lenn(os), D)), os}} : List<&2, U32>}
  Equal.cong(U32, List<&2, U32>, z => Con{z, Con{Pk.Sp(os, Nat.sub(Pk.lenn(os), D)), os}}, Pk.Sp(Con{Pk.Sp(os, Nat.sub(Pk.lenn(os), D)), os}, 1n+Nat.sub(Pk.lenn(os), D)), Pk.Sp(os, 1n+Nat.sub(Pk.lenn(os), D)), Oc.SpS(Pk.Sp(os, Nat.sub(Pk.lenn(os), D)), os, 1n+Nat.sub(Pk.lenn(os), D), Oc.sub.lt2(D, Pk.lenn(os), 1n, ge.one(D, h2), hD)))

# a word with the two lanes D back, written at an even end
def cword(+T: Arr.D.BT, +e: Nat, +t: Arr.D.BT, +os: List<&2, U32>, +w: Nat, +D: Nat, +j: Nat, +v: U32, +hp: {Arr.AR.perf(e, t) == True{} : Bool}, +hw: {Nat.is_lt(w, Arr.AR.P2(e)) == True{} : Bool}, +hn: {Pk.lenn(os) == Nat.double(w) : Nat}, +h: {rep(T, e, t, os) == True{} : Bool}, +h2: {Nat.is_lt(D, 2n) == False{} : Bool}, +hD: {Nat.is_lt(Pk.lenn(os), D) == False{} : Bool}, +hj: {Nat.sub(Pk.lenn(os), D) == j : Nat}, +h0: {look(T, U32.and(v, 65535)) == Pk.Sp(os, j) : U32}, +h1: {look(T, U32.shrn(v, 16n)) == Pk.Sp(os, 1n+j) : U32}) -> {rep(T, e, Arr.AR.A.put(e, t, w, v), Ob.cpy(2n, os, D)) == True{} : Bool}:
  %Equal.sym(List<&2, U32>, Ob.cpy(2n, os, D), Con{Pk.Sp(os, 1n+j), Con{Pk.Sp(os, j), os}}, cpy2(os, D, j, h2, hD, hj)) : {rep(T, e, Arr.AR.A.put(e, t, w, v), _) == True{} : Bool}
  word2(T, e, t, os, w, v, Pk.Sp(os, j), Pk.Sp(os, 1n+j), hp, hw, hn, h, Equal.trans(U32, look(T, U32.and(v, 65535)), Pk.Sp(os, j), U32.and(Pk.Sp(os, j), 255), h0, Equal.sym(U32, U32.and(Pk.Sp(os, j), 255), Pk.Sp(os, j), sp8(os, j))), Equal.trans(U32, look(T, U32.shrn(v, 16n)), Pk.Sp(os, 1n+j), U32.and(Pk.Sp(os, 1n+j), 255), h1, Equal.sym(U32, U32.and(Pk.Sp(os, 1n+j), 255), Pk.Sp(os, 1n+j), sp8(os, 1n+j))))

# a copy leaves what is before it
def sp.cpy(n: Nat, +os: List<&2, U32>, +D: Nat, +k: Nat, +h: {Nat.is_lt(k, Pk.lenn(os)) == True{} : Bool}) -> {Pk.Sp(Ob.cpy(n, os, D), k) == Pk.Sp(os, k) : U32}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(U32, Pk.Sp(Ob.cpy(p, Con{Pk.Sp(os, Nat.sub(Pk.lenn(os), D)), os}, D), k), Pk.Sp(Con{Pk.Sp(os, Nat.sub(Pk.lenn(os), D)), os}, k), Pk.Sp(os, k), sp.cpy(p, Con{Pk.Sp(os, Nat.sub(Pk.lenn(os), D)), os}, D, k, Nt.lt.le1(k, Pk.lenn(os), h)), Oc.SpS(Pk.Sp(os, Nat.sub(Pk.lenn(os), D)), os, k, h))

# the last bytes written may be dropped
def rep.drop(g: Nat, +T: Arr.D.BT, +e: Nat, +t: Arr.D.BT, +os: List<&2, U32>, +D: Nat, +h: {rep(T, e, t, Ob.cpy(g, os, D)) == True{} : Bool}) -> {rep(T, e, t, os) == True{} : Bool}:
  match g:
    case 0n:
      h
    case 1n+(+p):
      rep.tl(T, e, t, Pk.Sp(os, Nat.sub(Pk.lenn(os), D)), os, rep.drop(p, T, e, t, Con{Pk.Sp(os, Nat.sub(Pk.lenn(os), D)), os}, D, h))
