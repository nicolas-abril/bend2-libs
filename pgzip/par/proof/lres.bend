# resw.bend's rp_loop turns the lanes of a region into its bytes, in place:
# if the lanes stand for os through the table T (lrep.bend's rep), then in
# the array after it byte k is os's byte k for every k below |os| (BA). Word
# i is made from words 2i and 2i+1, so when it is written every lane still
# to be read is past it. Written by gen_lres.py.
import Base
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/bytes.bend as By
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../../../deflate/proof/outbuf.bend as Ob
import ../../../deflate/proof/fout.bend as Fo
import ../../../deflate/proof/fsym.bend as Fs
import ../../../deflate/proof/lzt.bend as Lzt
import ../../../deflate/proof/hrich.bend as Hr
import ../../../deflate/proof/lz77.bend as Lz
import ../resw.bend as Rw
import ./lcopy.bend as Lc
import ./lloop.bend as Ll
import ./lrep.bend as R

# Tables of bytes
# ---------------

# every word of T is a byte
def tb(T: Arr.D.BT) -> Bool:
  match T:
    case Arr.BTL{x}:
      Nat.is_lt(U32.to_nat(x), 256n)
    case Arr.BTN{l, r}:
      Bool.and(tb(l), tb(r))

def tb.pick(c: Bool, +x: U32, +y: U32, +hx: {Nat.is_lt(U32.to_nat(x), 256n) == True{} : Bool}, +hy: {Nat.is_lt(U32.to_nat(y), 256n) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(Bool.pick(U32, c, x, y)), 256n) == True{} : Bool}:
  match c:
    case True{}:
      hx
    case False{}:
      hy

def tb.at(d: Nat, T: Arr.D.BT, +k: Nat, +h: {tb(T) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(Arr.AR.A.at(d, T, k)), 256n) == True{} : Bool}:
  match d T:
    case 0n Arr.BTL{+x}:
      h
    case 1n+(+e) Arr.BTN{+l, +r}:
      tb.pick(Nat.is_lt(k, Arr.AR.P2(e)), Arr.AR.A.at(e, l, k), Arr.AR.A.at(e, r, Nat.sub(k, Arr.AR.P2(e))), tb.at(e, l, k, Arr.BP.and.l(tb(l), tb(r), h)), tb.at(e, r, Nat.sub(k, Arr.AR.P2(e)), Arr.BP.and.r(tb(l), tb(r), h)))
    case 0n Arr.BTN{l, r}:
      {==}
    case 1n+e Arr.BTL{x}:
      {==}

def tb.look(+T: Arr.D.BT, +v: U32, +h: {tb(T) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(R.look(T, v)), 256n) == True{} : Bool}:
  tb.at(16n, T, U32.to_nat(v), h)

# Four bytes in a word
# --------------------

def of4(x0: U32, x1: U32, x2: U32, x3: U32) -> U32:
  U32.or(U32.or(U32.or(x0, U32.shln(x1, 8n)), U32.shln(x2, 16n)), U32.shln(x3, 24n))

# a byte is its own low byte
def b1(+x: U32, +h: {Nat.is_lt(U32.to_nat(x), 256n) == True{} : Bool}) -> {x == By.b4(By.byte0(x), Word.zero(8n), Word.zero(8n), Word.zero(8n)) : U32}:
  Equal.trans(U32, x, U32.and(x, 255), By.b4(By.byte0(x), Word.zero(8n), Word.zero(8n), Word.zero(8n)), Equal.sym(U32, U32.and(x, 255), x, Fs.ANDS(8n, x, {==}, h)), Pk.mask.b4(x))

def mrg(+a0: Word(8n), +a1: Word(8n), +a2: Word(8n), +a3: Word(8n), +c0: Word(8n), +c1: Word(8n), +c2: Word(8n), +c3: Word(8n), +r0: Word(8n), +r1: Word(8n), +r2: Word(8n), +r3: Word(8n), +e0: {Word.or(8n, a0, c0) == r0 : Word(8n)}, +e1: {Word.or(8n, a1, c1) == r1 : Word(8n)}, +e2: {Word.or(8n, a2, c2) == r2 : Word(8n)}, +e3: {Word.or(8n, a3, c3) == r3 : Word(8n)}) -> {U32.or(By.b4(a0, a1, a2, a3), By.b4(c0, c1, c2, c3)) == By.b4(r0, r1, r2, r3) : U32}:
  Equal.trans(U32, U32.or(By.b4(a0, a1, a2, a3), By.b4(c0, c1, c2, c3)), By.b4(Word.or(8n, a0, c0), Word.or(8n, a1, c1), Word.or(8n, a2, c2), Word.or(8n, a3, c3)), By.b4(r0, r1, r2, r3), Ob.or.b4(a0, a1, a2, a3, c0, c1, c2, c3), Ob.b4c(Word.or(8n, a0, c0), Word.or(8n, a1, c1), Word.or(8n, a2, c2), Word.or(8n, a3, c3), r0, r1, r2, r3, e0, e1, e2, e3))

def of4w(+a: Word(8n), +b: Word(8n), +c: Word(8n), +d: Word(8n)) -> {of4(By.b4(a, Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.b4(b, Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.b4(c, Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.b4(d, Word.zero(8n), Word.zero(8n), Word.zero(8n))) == By.b4(a, b, c, d) : U32}:
  %Equal.sym(U32, U32.shln(By.b4(b, Word.zero(8n), Word.zero(8n), Word.zero(8n)), 8n), By.b4(Word.zero(8n), b, Word.zero(8n), Word.zero(8n)), By.shl8(b, Word.zero(8n), Word.zero(8n), Word.zero(8n))) : {U32.or(U32.or(U32.or(By.b4(a, Word.zero(8n), Word.zero(8n), Word.zero(8n)), _), U32.shln(By.b4(c, Word.zero(8n), Word.zero(8n), Word.zero(8n)), 16n)), U32.shln(By.b4(d, Word.zero(8n), Word.zero(8n), Word.zero(8n)), 24n)) == By.b4(a, b, c, d) : U32}
  %Equal.sym(U32, U32.or(By.b4(a, Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.b4(Word.zero(8n), b, Word.zero(8n), Word.zero(8n))), By.b4(a, b, Word.zero(8n), Word.zero(8n)), mrg(a, Word.zero(8n), Word.zero(8n), Word.zero(8n), Word.zero(8n), b, Word.zero(8n), Word.zero(8n), a, b, Word.zero(8n), Word.zero(8n), Ob.orz.r(a), Ob.orz.l(b), {==}, {==})) : {U32.or(U32.or(_, U32.shln(By.b4(c, Word.zero(8n), Word.zero(8n), Word.zero(8n)), 16n)), U32.shln(By.b4(d, Word.zero(8n), Word.zero(8n), Word.zero(8n)), 24n)) == By.b4(a, b, c, d) : U32}
  %Equal.sym(U32, U32.shln(By.b4(c, Word.zero(8n), Word.zero(8n), Word.zero(8n)), 16n), By.b4(Word.zero(8n), Word.zero(8n), c, Word.zero(8n)), By.shl16(c, Word.zero(8n), Word.zero(8n), Word.zero(8n))) : {U32.or(U32.or(By.b4(a, b, Word.zero(8n), Word.zero(8n)), _), U32.shln(By.b4(d, Word.zero(8n), Word.zero(8n), Word.zero(8n)), 24n)) == By.b4(a, b, c, d) : U32}
  %Equal.sym(U32, U32.or(By.b4(a, b, Word.zero(8n), Word.zero(8n)), By.b4(Word.zero(8n), Word.zero(8n), c, Word.zero(8n))), By.b4(a, b, c, Word.zero(8n)), mrg(a, b, Word.zero(8n), Word.zero(8n), Word.zero(8n), Word.zero(8n), c, Word.zero(8n), a, b, c, Word.zero(8n), Ob.orz.r(a), Ob.orz.r(b), Ob.orz.l(c), {==})) : {U32.or(_, U32.shln(By.b4(d, Word.zero(8n), Word.zero(8n), Word.zero(8n)), 24n)) == By.b4(a, b, c, d) : U32}
  %Equal.sym(U32, U32.shln(By.b4(d, Word.zero(8n), Word.zero(8n), Word.zero(8n)), 24n), By.b4(Word.zero(8n), Word.zero(8n), Word.zero(8n), d), By.shl24(d, Word.zero(8n), Word.zero(8n), Word.zero(8n))) : {U32.or(By.b4(a, b, c, Word.zero(8n)), _) == By.b4(a, b, c, d) : U32}
  mrg(a, b, c, Word.zero(8n), Word.zero(8n), Word.zero(8n), Word.zero(8n), d, a, b, c, d, Ob.orz.r(a), Ob.orz.r(b), Ob.orz.r(c), Ob.orz.l(d))

def o4c(+x0: U32, +x1: U32, +x2: U32, +x3: U32, +y0: U32, +y1: U32, +y2: U32, +y3: U32, +e0: {x0 == y0 : U32}, +e1: {x1 == y1 : U32}, +e2: {x2 == y2 : U32}, +e3: {x3 == y3 : U32}) -> {of4(x0, x1, x2, x3) == of4(y0, y1, y2, y3) : U32}:
  %e0 : {of4(x0, x1, x2, x3) == of4(_, y1, y2, y3) : U32}
  %e1 : {of4(x0, x1, x2, x3) == of4(x0, _, y2, y3) : U32}
  %e2 : {of4(x0, x1, x2, x3) == of4(x0, x1, _, y3) : U32}
  %e3 : {of4(x0, x1, x2, x3) == of4(x0, x1, x2, _) : U32}
  {==}

# byte 0 of it
def of4.a(+x0: U32, +x1: U32, +x2: U32, +x3: U32, +h0: {Nat.is_lt(U32.to_nat(x0), 256n) == True{} : Bool}, +h1: {Nat.is_lt(U32.to_nat(x1), 256n) == True{} : Bool}, +h2: {Nat.is_lt(U32.to_nat(x2), 256n) == True{} : Bool}, +h3: {Nat.is_lt(U32.to_nat(x3), 256n) == True{} : Bool}) -> {U32.and(of4(x0, x1, x2, x3), 255) == x0 : U32}:
  Equal.trans(U32, U32.and(of4(x0, x1, x2, x3), 255), U32.and(By.b4(By.byte0(x0), By.byte0(x1), By.byte0(x2), By.byte0(x3)), 255), x0, Equal.cong(U32, U32, z => U32.and(z, 255), of4(x0, x1, x2, x3), By.b4(By.byte0(x0), By.byte0(x1), By.byte0(x2), By.byte0(x3)), Equal.trans(U32, of4(x0, x1, x2, x3), of4(By.b4(By.byte0(x0), Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.b4(By.byte0(x1), Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.b4(By.byte0(x2), Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.b4(By.byte0(x3), Word.zero(8n), Word.zero(8n), Word.zero(8n))), By.b4(By.byte0(x0), By.byte0(x1), By.byte0(x2), By.byte0(x3)), o4c(x0, x1, x2, x3, By.b4(By.byte0(x0), Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.b4(By.byte0(x1), Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.b4(By.byte0(x2), Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.b4(By.byte0(x3), Word.zero(8n), Word.zero(8n), Word.zero(8n)), b1(x0, h0), b1(x1, h1), b1(x2, h2), b1(x3, h3)), of4w(By.byte0(x0), By.byte0(x1), By.byte0(x2), By.byte0(x3)))),
    Equal.trans(U32, U32.and(By.b4(By.byte0(x0), By.byte0(x1), By.byte0(x2), By.byte0(x3)), 255), By.b4(By.byte0(x0), Word.zero(8n), Word.zero(8n), Word.zero(8n)), x0, By.get0(By.byte0(x0), By.byte0(x1), By.byte0(x2), By.byte0(x3)), Equal.sym(U32, x0, By.b4(By.byte0(x0), Word.zero(8n), Word.zero(8n), Word.zero(8n)), b1(x0, h0))))

# byte 1 of it
def of4.b(+x0: U32, +x1: U32, +x2: U32, +x3: U32, +h0: {Nat.is_lt(U32.to_nat(x0), 256n) == True{} : Bool}, +h1: {Nat.is_lt(U32.to_nat(x1), 256n) == True{} : Bool}, +h2: {Nat.is_lt(U32.to_nat(x2), 256n) == True{} : Bool}, +h3: {Nat.is_lt(U32.to_nat(x3), 256n) == True{} : Bool}) -> {U32.and(U32.shrn(of4(x0, x1, x2, x3), 8n), 255) == x1 : U32}:
  Equal.trans(U32, U32.and(U32.shrn(of4(x0, x1, x2, x3), 8n), 255), U32.and(U32.shrn(By.b4(By.byte0(x0), By.byte0(x1), By.byte0(x2), By.byte0(x3)), 8n), 255), x1, Equal.cong(U32, U32, z => U32.and(U32.shrn(z, 8n), 255), of4(x0, x1, x2, x3), By.b4(By.byte0(x0), By.byte0(x1), By.byte0(x2), By.byte0(x3)), Equal.trans(U32, of4(x0, x1, x2, x3), of4(By.b4(By.byte0(x0), Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.b4(By.byte0(x1), Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.b4(By.byte0(x2), Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.b4(By.byte0(x3), Word.zero(8n), Word.zero(8n), Word.zero(8n))), By.b4(By.byte0(x0), By.byte0(x1), By.byte0(x2), By.byte0(x3)), o4c(x0, x1, x2, x3, By.b4(By.byte0(x0), Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.b4(By.byte0(x1), Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.b4(By.byte0(x2), Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.b4(By.byte0(x3), Word.zero(8n), Word.zero(8n), Word.zero(8n)), b1(x0, h0), b1(x1, h1), b1(x2, h2), b1(x3, h3)), of4w(By.byte0(x0), By.byte0(x1), By.byte0(x2), By.byte0(x3)))),
    Equal.trans(U32, U32.and(U32.shrn(By.b4(By.byte0(x0), By.byte0(x1), By.byte0(x2), By.byte0(x3)), 8n), 255), By.b4(By.byte0(x1), Word.zero(8n), Word.zero(8n), Word.zero(8n)), x1, By.get1(By.byte0(x0), By.byte0(x1), By.byte0(x2), By.byte0(x3)), Equal.sym(U32, x1, By.b4(By.byte0(x1), Word.zero(8n), Word.zero(8n), Word.zero(8n)), b1(x1, h1))))

# byte 2 of it
def of4.c(+x0: U32, +x1: U32, +x2: U32, +x3: U32, +h0: {Nat.is_lt(U32.to_nat(x0), 256n) == True{} : Bool}, +h1: {Nat.is_lt(U32.to_nat(x1), 256n) == True{} : Bool}, +h2: {Nat.is_lt(U32.to_nat(x2), 256n) == True{} : Bool}, +h3: {Nat.is_lt(U32.to_nat(x3), 256n) == True{} : Bool}) -> {U32.and(U32.shrn(of4(x0, x1, x2, x3), 16n), 255) == x2 : U32}:
  Equal.trans(U32, U32.and(U32.shrn(of4(x0, x1, x2, x3), 16n), 255), U32.and(U32.shrn(By.b4(By.byte0(x0), By.byte0(x1), By.byte0(x2), By.byte0(x3)), 16n), 255), x2, Equal.cong(U32, U32, z => U32.and(U32.shrn(z, 16n), 255), of4(x0, x1, x2, x3), By.b4(By.byte0(x0), By.byte0(x1), By.byte0(x2), By.byte0(x3)), Equal.trans(U32, of4(x0, x1, x2, x3), of4(By.b4(By.byte0(x0), Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.b4(By.byte0(x1), Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.b4(By.byte0(x2), Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.b4(By.byte0(x3), Word.zero(8n), Word.zero(8n), Word.zero(8n))), By.b4(By.byte0(x0), By.byte0(x1), By.byte0(x2), By.byte0(x3)), o4c(x0, x1, x2, x3, By.b4(By.byte0(x0), Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.b4(By.byte0(x1), Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.b4(By.byte0(x2), Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.b4(By.byte0(x3), Word.zero(8n), Word.zero(8n), Word.zero(8n)), b1(x0, h0), b1(x1, h1), b1(x2, h2), b1(x3, h3)), of4w(By.byte0(x0), By.byte0(x1), By.byte0(x2), By.byte0(x3)))),
    Equal.trans(U32, U32.and(U32.shrn(By.b4(By.byte0(x0), By.byte0(x1), By.byte0(x2), By.byte0(x3)), 16n), 255), By.b4(By.byte0(x2), Word.zero(8n), Word.zero(8n), Word.zero(8n)), x2, By.get2(By.byte0(x0), By.byte0(x1), By.byte0(x2), By.byte0(x3)), Equal.sym(U32, x2, By.b4(By.byte0(x2), Word.zero(8n), Word.zero(8n), Word.zero(8n)), b1(x2, h2))))

# byte 3 of it
def of4.d(+x0: U32, +x1: U32, +x2: U32, +x3: U32, +h0: {Nat.is_lt(U32.to_nat(x0), 256n) == True{} : Bool}, +h1: {Nat.is_lt(U32.to_nat(x1), 256n) == True{} : Bool}, +h2: {Nat.is_lt(U32.to_nat(x2), 256n) == True{} : Bool}, +h3: {Nat.is_lt(U32.to_nat(x3), 256n) == True{} : Bool}) -> {U32.and(U32.shrn(of4(x0, x1, x2, x3), 24n), 255) == x3 : U32}:
  Equal.trans(U32, U32.and(U32.shrn(of4(x0, x1, x2, x3), 24n), 255), U32.and(U32.shrn(By.b4(By.byte0(x0), By.byte0(x1), By.byte0(x2), By.byte0(x3)), 24n), 255), x3, Equal.cong(U32, U32, z => U32.and(U32.shrn(z, 24n), 255), of4(x0, x1, x2, x3), By.b4(By.byte0(x0), By.byte0(x1), By.byte0(x2), By.byte0(x3)), Equal.trans(U32, of4(x0, x1, x2, x3), of4(By.b4(By.byte0(x0), Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.b4(By.byte0(x1), Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.b4(By.byte0(x2), Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.b4(By.byte0(x3), Word.zero(8n), Word.zero(8n), Word.zero(8n))), By.b4(By.byte0(x0), By.byte0(x1), By.byte0(x2), By.byte0(x3)), o4c(x0, x1, x2, x3, By.b4(By.byte0(x0), Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.b4(By.byte0(x1), Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.b4(By.byte0(x2), Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.b4(By.byte0(x3), Word.zero(8n), Word.zero(8n), Word.zero(8n)), b1(x0, h0), b1(x1, h1), b1(x2, h2), b1(x3, h3)), of4w(By.byte0(x0), By.byte0(x1), By.byte0(x2), By.byte0(x3)))),
    Equal.trans(U32, U32.and(U32.shrn(By.b4(By.byte0(x0), By.byte0(x1), By.byte0(x2), By.byte0(x3)), 24n), 255), By.b4(By.byte0(x3), Word.zero(8n), Word.zero(8n), Word.zero(8n)), x3, By.get3(By.byte0(x0), By.byte0(x1), By.byte0(x2), By.byte0(x3)), Equal.sym(U32, x3, By.b4(By.byte0(x3), Word.zero(8n), Word.zero(8n), Word.zero(8n)), b1(x3, h3))))

# the word made from the lanes of a and b
def VL(+T: Arr.D.BT, +a: U32, +b: U32) -> U32:
  of4(R.look(T, U32.and(a, 65535)), R.look(T, U32.shrn(a, 16n)), R.look(T, U32.and(b, 65535)), R.look(T, U32.shrn(b, 16n)))

def and16(+x: U32) -> {Nat.is_lt(U32.to_nat(U32.and(x, 65535)), Arr.AR.P2(16n)) == True{} : Bool}:
  Hr.and.lt(x, 65535, 16n, {==}, {==})

def and8(+x: U32) -> {Nat.is_lt(U32.to_nat(U32.and(x, 255)), 256n) == True{} : Bool}:
  Hr.and.lt(x, 255, 8n, {==}, {==})

# the table read
def TG(+T: Arr.D.BT, +hT: {Arr.AR.perf(16n, T) == True{} : Bool}, +x: U32, +hx: {Nat.is_lt(U32.to_nat(x), Arr.AR.P2(16n)) == True{} : Bool}) -> {Array.get(U32, Arr.AR.toArr(T), x) == (Arr.AR.toArr(T), R.look(T, x)) : Array<U32> & U32}:
  Fo.GET(16n, {==}, T, hT, x, U32.to_nat(x), {==}, hx)

def TLV(+T: Arr.D.BT, +hT: {Arr.AR.perf(16n, T) == True{} : Bool}, +a: U32, +b: U32) -> {Rw.tl_val(Arr.AR.toArr(T), a, b) == (Arr.AR.toArr(T), VL(T, a, b)) : Array<U32> & U32}:
  Equal.trans(Array<U32> & U32, Rw.tl1(Array.get(U32, Arr.AR.toArr(T), U32.and(a, 65535)), a, b), Rw.tl2(Array.get(U32, Arr.AR.toArr(T), U32.shrn(a, 16n)), R.look(T, U32.and(a, 65535)), b), (Arr.AR.toArr(T), VL(T, a, b)), Equal.cong(Array<U32> & U32, Array<U32> & U32, z => Rw.tl1(z, a, b), Array.get(U32, Arr.AR.toArr(T), U32.and(a, 65535)), (Arr.AR.toArr(T), R.look(T, U32.and(a, 65535))), TG(T, hT, U32.and(a, 65535), and16(a))),
    Equal.trans(Array<U32> & U32, Rw.tl2(Array.get(U32, Arr.AR.toArr(T), U32.shrn(a, 16n)), R.look(T, U32.and(a, 65535)), b), Rw.tl3(Array.get(U32, Arr.AR.toArr(T), U32.and(b, 65535)), U32.or(R.look(T, U32.and(a, 65535)), U32.shln(R.look(T, U32.shrn(a, 16n)), 8n)), b), (Arr.AR.toArr(T), VL(T, a, b)), Equal.cong(Array<U32> & U32, Array<U32> & U32, z => Rw.tl2(z, R.look(T, U32.and(a, 65535)), b), Array.get(U32, Arr.AR.toArr(T), U32.shrn(a, 16n)), (Arr.AR.toArr(T), R.look(T, U32.shrn(a, 16n))), TG(T, hT, U32.shrn(a, 16n), Lzt.shr16(a))),
    Equal.trans(Array<U32> & U32, Rw.tl3(Array.get(U32, Arr.AR.toArr(T), U32.and(b, 65535)), U32.or(R.look(T, U32.and(a, 65535)), U32.shln(R.look(T, U32.shrn(a, 16n)), 8n)), b), Rw.tl4(Array.get(U32, Arr.AR.toArr(T), U32.shrn(b, 16n)), U32.or(U32.or(R.look(T, U32.and(a, 65535)), U32.shln(R.look(T, U32.shrn(a, 16n)), 8n)), U32.shln(R.look(T, U32.and(b, 65535)), 16n))), (Arr.AR.toArr(T), VL(T, a, b)), Equal.cong(Array<U32> & U32, Array<U32> & U32, z => Rw.tl3(z, U32.or(R.look(T, U32.and(a, 65535)), U32.shln(R.look(T, U32.shrn(a, 16n)), 8n)), b), Array.get(U32, Arr.AR.toArr(T), U32.and(b, 65535)), (Arr.AR.toArr(T), R.look(T, U32.and(b, 65535))), TG(T, hT, U32.and(b, 65535), and16(b))),
    Equal.cong(Array<U32> & U32, Array<U32> & U32, z => Rw.tl4(z, U32.or(U32.or(R.look(T, U32.and(a, 65535)), U32.shln(R.look(T, U32.shrn(a, 16n)), 8n)), U32.shln(R.look(T, U32.and(b, 65535)), 16n))), Array.get(U32, Arr.AR.toArr(T), U32.shrn(b, 16n)), (Arr.AR.toArr(T), R.look(T, U32.shrn(b, 16n))), TG(T, hT, U32.shrn(b, 16n), Lzt.shr16(b))))))

# Positions
# ---------

# k is r + 4 R
type VW<k: Nat> is Data:
  V0{R: Nat, e: {k == Nat.double(Nat.double(R)) : Nat}}
  V1{R: Nat, e: {k == 1n+Nat.double(Nat.double(R)) : Nat}}
  V2{R: Nat, e: {k == 2n+Nat.double(Nat.double(R)) : Nat}}
  V3{R: Nat, e: {k == 3n+Nat.double(Nat.double(R)) : Nat}}

def view.s(k: Nat, v: VW<k>) -> VW<4n+k>:
  match v:
    case V0{+R, e}:
      V0{1n+R, Equal.cong(Nat, Nat, z => 4n+z, k, Nat.double(Nat.double(R)), e)}
    case V1{+R, e}:
      V1{1n+R, Equal.cong(Nat, Nat, z => 4n+z, k, 1n+Nat.double(Nat.double(R)), e)}
    case V2{+R, e}:
      V2{1n+R, Equal.cong(Nat, Nat, z => 4n+z, k, 2n+Nat.double(Nat.double(R)), e)}
    case V3{+R, e}:
      V3{1n+R, Equal.cong(Nat, Nat, z => 4n+z, k, 3n+Nat.double(Nat.double(R)), e)}

def view(k: Nat) -> VW<k>:
  match k:
    case 0n:
      V0{0n, {==}}
    case 1n:
      V1{0n, {==}}
    case 2n:
      V2{0n, {==}}
    case 3n:
      V3{0n, {==}}
    case 4n+(+p):
      view.s(p, view(p))

# a byte's word is at or before its lane's
def q4.hf(k: Nat) -> {Nat.is_lt(Pk.q4(k), 1n+R.hf(k)) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n+(+p):
      Nt.lt.le1(Pk.q4(p), 1n+R.hf(p), q4.hf(p))

def q4.mono(a: Nat, b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(Pk.q4(a), Pk.q4(3n+b)) == True{} : Bool}:
  match a b:
    case a 0n:
      Nt.nolt0({Nat.is_lt(Pk.q4(a), 0n) == True{} : Bool}, a, h)
    case 0n 1n+b:
      {==}
    case 1n 1n+b:
      {==}
    case 2n 1n+b:
      {==}
    case 3n 1n+b:
      {==}
    case 4n+a 1n:
      Nt.nolt0({Nat.is_lt(1n+Pk.q4(a), 1n) == True{} : Bool}, 3n+a, h)
    case 4n+a 2n:
      Nt.nolt0({Nat.is_lt(1n+Pk.q4(a), 1n) == True{} : Bool}, 2n+a, h)
    case 4n+a 3n:
      Nt.nolt0({Nat.is_lt(1n+Pk.q4(a), 1n) == True{} : Bool}, 1n+a, h)
    case 4n+(+a) 4n+(+b):
      q4.mono(a, b, h)

def lttr(+a: Nat, +b: Nat, +c: Nat, +h1: {Nat.is_lt(a, b) == True{} : Bool}, +h2: {Nat.is_lt(b, c) == True{} : Bool}) -> {Nat.is_lt(a, c) == True{} : Bool}:
  Lz.lt.trans(a, b, c, h1, h2)

def dbl.ok(+x: U32, +i: Nat, +hx: {U32.to_nat(x) == i : Nat}, +e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hi: {Nat.is_lt(i, Arr.AR.P2(e)) == True{} : Bool}) -> {U32.to_nat(U32.shln(x, 1n)) == Nat.double(i) : Nat}:
  %hx : {U32.to_nat(U32.shln(x, 1n)) == Nat.double(_) : Nat}
  Arr.AR.u32.shl(x, Nt.lt.rw(U32.to_nat(x), i, Arr.AR.H(32n), hx, Lc.N31(e, h2, i, Nt.lt.le2(i, Arr.AR.P2(e), Nat.double(Arr.AR.P2(e)), hi, Nt.LE2(Arr.AR.P2(e))))))

def gtof(q: Nat, i: Nat, +h: {Nat.is_lt(q, i) == False{} : Bool}, +hn: {Nat.is_eq(q, i) == False{} : Bool}) -> {Nat.is_lt(i, q) == True{} : Bool}:
  match q i:
    case 0n 0n:
      Arr.C1.Bool.clash.tf({False{} == True{} : Bool}, hn)
    case 0n 1n+i:
      Arr.C1.Bool.clash.tf({False{} == True{} : Bool}, h)
    case 1n+q 0n:
      {==}
    case 1n+(+q) 1n+(+i):
      gtof(q, i, h, hn)

def gtne(+i: Nat, +k: Nat, +h: {Nat.is_lt(i, k) == True{} : Bool}) -> {Nat.is_eq(k, i) == False{} : Bool}:
  Fo.ne.sym(i, k, Lk.lt.ne(i, k, h))

def hf.lt(k: Nat, P: Nat, +h: {Nat.is_lt(k, Nat.double(P)) == True{} : Bool}) -> {Nat.is_lt(R.hf(k), P) == True{} : Bool}:
  match k P:
    case k 0n:
      Nt.nolt0({Nat.is_lt(R.hf(k), 0n) == True{} : Bool}, k, h)
    case 0n 1n+p:
      {==}
    case 1n 1n+p:
      {==}
    case 2n+(+k) 1n+(+p):
      hf.lt(k, p, h)

def leadd(+i: Nat, k: Nat) -> {Nat.is_lt(i, 1n+Nat.add(k, i)) == True{} : Bool}:
  match k:
    case 0n:
      Nt.le.refl(i)
    case 1n+(+p):
      Nt.lt.le1(i, 1n+Nat.add(p, i), leadd(i, p))

# Bytes below i, lanes from i on
# -----------------------------

# byte k of y, resolved or not yet, is b's
def cell(c: Bool, +T: Arr.D.BT, +e: Nat, +y: Arr.D.BT, +k: Nat, +b: U32) -> Bool:
  match c:
    case True{}:
      U32.is_eq(Pk.M.byte(e, y, k), U32.and(b, 255))
    case False{}:
      U32.is_eq(R.look(T, R.lane(e, y, k)), U32.and(b, 255))

# words below i hold os's bytes, the rest its lanes
def MIX(+T: Arr.D.BT, +e: Nat, +y: Arr.D.BT, +i: Nat, os: List<&2, U32>) -> Bool:
  match os:
    case Nil{}:
      True{}
    case Con{+b, +r}:
      Bool.and(cell(Nat.is_lt(Pk.q4(Pk.lenn(r)), i), T, e, y, Pk.lenn(r), b), MIX(T, e, y, i, r))

# y holds os's bytes (newest first), whatever is past them
def BA(+e: Nat, +y: Arr.D.BT, os: List<&2, U32>) -> Bool:
  match os:
    case Nil{}:
      True{}
    case Con{+b, +r}:
      Bool.and(U32.is_eq(Pk.M.byte(e, y, Pk.lenn(r)), U32.and(b, 255)), BA(e, y, r))

# y holds os's bytes, y perfect at depth e < 30 and os no longer than y
# (what get_bytes over toArr(y) needs to read them back)
def OB(+e: Nat, +y: Arr.D.BT, +os: List<&2, U32>) -> Bool:
  Bool.and(Arr.AR.perf(e, y), Bool.and(Nat.is_lt(2n+e, 32n), Bool.and(Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(e)), BA(e, y, os))))

def OB.mk(+e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +y: Arr.D.BT, +hy: {Arr.AR.perf(e, y) == True{} : Bool}, +os: List<&2, U32>, +hO: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(e)) == True{} : Bool}, +hb: {BA(e, y, os) == True{} : Bool}) -> {OB(e, y, os) == True{} : Bool}:
  Arr.BP.and.mk(Arr.AR.perf(e, y), Bool.and(Nat.is_lt(2n+e, 32n), Bool.and(Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(e)), BA(e, y, os))), hy,
    Arr.BP.and.mk(Nat.is_lt(2n+e, 32n), Bool.and(Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(e)), BA(e, y, os)), h2,
      Arr.BP.and.mk(Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(e)), BA(e, y, os), hO, hb)))

def MIX0(+T: Arr.D.BT, +e: Nat, +y: Arr.D.BT, os: List<&2, U32>) -> {MIX(T, e, y, 0n, os) == R.rep(T, e, y, os) : Bool}:
  match os:
    case Nil{}:
      {==}
    case Con{+b, +r}:
      %Equal.sym(Bool, Nat.is_lt(Pk.q4(Pk.lenn(r)), 0n), False{}, Pk.lt0(Pk.q4(Pk.lenn(r)))) : {Bool.and(cell(_, T, e, y, Pk.lenn(r), b), MIX(T, e, y, 0n, r)) == R.rep(T, e, y, Con{b, r}) : Bool}
      %Equal.sym(Bool, MIX(T, e, y, 0n, r), R.rep(T, e, y, r), MIX0(T, e, y, r)) : {Bool.and(U32.is_eq(R.look(T, R.lane(e, y, Pk.lenn(r))), U32.and(b, 255)), _) == R.rep(T, e, y, Con{b, r}) : Bool}
      {==}

def MIX.n(+T: Arr.D.BT, +e: Nat, +y: Arr.D.BT, +i: Nat, os: List<&2, U32>, +N: Nat, +hN: {Pk.q4(3n+N) == i : Nat}, +hn: {Nat.is_lt(Pk.lenn(os), 1n+N) == True{} : Bool}, +h: {MIX(T, e, y, i, os) == True{} : Bool}) -> {BA(e, y, os) == True{} : Bool}:
  match os:
    case Nil{}:
      {==}
    case Con{+b, +r}:
      +q = Equal.trans(Bool, Nat.is_lt(Pk.q4(Pk.lenn(r)), i), Nat.is_lt(Pk.q4(Pk.lenn(r)), Pk.q4(3n+N)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Pk.q4(Pk.lenn(r)), z), i, Pk.q4(3n+N), Equal.sym(Nat, Pk.q4(3n+N), i, hN)), q4.mono(Pk.lenn(r), N, hn))
      +h2 = Equal.trans(Bool, Bool.and(cell(True{}, T, e, y, Pk.lenn(r), b), MIX(T, e, y, i, r)), MIX(T, e, y, i, Con{b, r}), True{}, Equal.cong(Bool, Bool, z => Bool.and(cell(z, T, e, y, Pk.lenn(r), b), MIX(T, e, y, i, r)), True{}, Nat.is_lt(Pk.q4(Pk.lenn(r)), i), Equal.sym(Bool, Nat.is_lt(Pk.q4(Pk.lenn(r)), i), True{}, q)), h)
      Arr.BP.and.mk(U32.is_eq(Pk.M.byte(e, y, Pk.lenn(r)), U32.and(b, 255)), BA(e, y, r), Arr.BP.and.l(U32.is_eq(Pk.M.byte(e, y, Pk.lenn(r)), U32.and(b, 255)), MIX(T, e, y, i, r), h2), MIX.n(T, e, y, i, r, N, hN, Nt.lt.le1(Pk.lenn(r), N, hn), Arr.BP.and.r(U32.is_eq(Pk.M.byte(e, y, Pk.lenn(r)), U32.and(b, 255)), MIX(T, e, y, i, r), h2)))

# Word i written
# --------------

def qr(+e: Nat, +y: Arr.D.BT, +k: Nat, +q: Nat, +r: Nat, +hq: {Pk.q4(k) == q : Nat}, +hr: {Pk.r4(k) == r : Nat}) -> {Pk.M.byte(e, y, k) == Pk.M.byte_at(e, y, q, r) : U32}:
  %hq : {Pk.M.byte(e, y, k) == Pk.M.byte_at(e, y, _, r) : U32}
  %hr : {Pk.M.byte(e, y, k) == Pk.M.byte_at(e, y, Pk.q4(k), _) : U32}
  {==}

def new0(+T: Arr.D.BT, +hT: {tb(T) == True{} : Bool}, +e: Nat, +y: Arr.D.BT, +hy: {Arr.AR.perf(e, y) == True{} : Bool}, +i: Nat, +hi: {Nat.is_lt(i, Arr.AR.P2(e)) == True{} : Bool}) -> {Pk.M.byte(e, Arr.AR.A.put(e, y, i, VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i)))), Nat.double(Nat.double(i))) == R.look(T, R.lane(e, y, Nat.double(Nat.double(i)))) : U32}:
  Equal.trans(U32, Pk.M.byte(e, Arr.AR.A.put(e, y, i, VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i)))), Nat.double(Nat.double(i))), Pk.M.byte_at(e, Arr.AR.A.put(e, y, i, VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i)))), i, 0n), R.look(T, R.lane(e, y, Nat.double(Nat.double(i)))), qr(e, Arr.AR.A.put(e, y, i, VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i)))), Nat.double(Nat.double(i)), i, 0n, Pk.q4.c0(i), Pk.r4.c0(i)),
    Equal.trans(U32, Pk.M.byte_at(e, Arr.AR.A.put(e, y, i, VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i)))), i, 0n), U32.and(VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i))), 255), R.look(T, R.lane(e, y, Nat.double(Nat.double(i)))), Equal.cong(U32, U32, z => U32.and(z, 255), Arr.AR.A.at(e, Arr.AR.A.put(e, y, i, VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i)))), i), VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i))), Arr.AR.at.put.same(e, y, i, VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i))), hy)),
    Equal.trans(U32, U32.and(VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i))), 255), R.look(T, U32.and(Arr.AR.A.at(e, y, Nat.double(i)), 65535)), R.look(T, R.lane(e, y, Nat.double(Nat.double(i)))), of4.a(R.look(T, U32.and(Arr.AR.A.at(e, y, Nat.double(i)), 65535)), R.look(T, U32.shrn(Arr.AR.A.at(e, y, Nat.double(i)), 16n)), R.look(T, U32.and(Arr.AR.A.at(e, y, 1n+Nat.double(i)), 65535)), R.look(T, U32.shrn(Arr.AR.A.at(e, y, 1n+Nat.double(i)), 16n)), tb.look(T, U32.and(Arr.AR.A.at(e, y, Nat.double(i)), 65535), hT), tb.look(T, U32.shrn(Arr.AR.A.at(e, y, Nat.double(i)), 16n), hT), tb.look(T, U32.and(Arr.AR.A.at(e, y, 1n+Nat.double(i)), 65535), hT), tb.look(T, U32.shrn(Arr.AR.A.at(e, y, 1n+Nat.double(i)), 16n), hT)),
    Equal.cong(U32, U32, z => R.look(T, z), U32.and(Arr.AR.A.at(e, y, Nat.double(i)), 65535), R.lane(e, y, Nat.double(Nat.double(i))), Equal.sym(U32, R.lane(e, y, Nat.double(Nat.double(i))), U32.and(Arr.AR.A.at(e, y, Nat.double(i)), 65535), R.lane.d0(e, y, Nat.double(i)))))))

def new1(+T: Arr.D.BT, +hT: {tb(T) == True{} : Bool}, +e: Nat, +y: Arr.D.BT, +hy: {Arr.AR.perf(e, y) == True{} : Bool}, +i: Nat, +hi: {Nat.is_lt(i, Arr.AR.P2(e)) == True{} : Bool}) -> {Pk.M.byte(e, Arr.AR.A.put(e, y, i, VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i)))), 1n+Nat.double(Nat.double(i))) == R.look(T, R.lane(e, y, 1n+Nat.double(Nat.double(i)))) : U32}:
  Equal.trans(U32, Pk.M.byte(e, Arr.AR.A.put(e, y, i, VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i)))), 1n+Nat.double(Nat.double(i))), Pk.M.byte_at(e, Arr.AR.A.put(e, y, i, VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i)))), i, 1n), R.look(T, R.lane(e, y, 1n+Nat.double(Nat.double(i)))), qr(e, Arr.AR.A.put(e, y, i, VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i)))), 1n+Nat.double(Nat.double(i)), i, 1n, Pk.q4.c1(i), Pk.r4.c1(i)),
    Equal.trans(U32, Pk.M.byte_at(e, Arr.AR.A.put(e, y, i, VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i)))), i, 1n), U32.and(U32.shrn(VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i))), 8n), 255), R.look(T, R.lane(e, y, 1n+Nat.double(Nat.double(i)))), Equal.cong(U32, U32, z => U32.and(U32.shrn(z, 8n), 255), Arr.AR.A.at(e, Arr.AR.A.put(e, y, i, VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i)))), i), VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i))), Arr.AR.at.put.same(e, y, i, VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i))), hy)),
    Equal.trans(U32, U32.and(U32.shrn(VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i))), 8n), 255), R.look(T, U32.shrn(Arr.AR.A.at(e, y, Nat.double(i)), 16n)), R.look(T, R.lane(e, y, 1n+Nat.double(Nat.double(i)))), of4.b(R.look(T, U32.and(Arr.AR.A.at(e, y, Nat.double(i)), 65535)), R.look(T, U32.shrn(Arr.AR.A.at(e, y, Nat.double(i)), 16n)), R.look(T, U32.and(Arr.AR.A.at(e, y, 1n+Nat.double(i)), 65535)), R.look(T, U32.shrn(Arr.AR.A.at(e, y, 1n+Nat.double(i)), 16n)), tb.look(T, U32.and(Arr.AR.A.at(e, y, Nat.double(i)), 65535), hT), tb.look(T, U32.shrn(Arr.AR.A.at(e, y, Nat.double(i)), 16n), hT), tb.look(T, U32.and(Arr.AR.A.at(e, y, 1n+Nat.double(i)), 65535), hT), tb.look(T, U32.shrn(Arr.AR.A.at(e, y, 1n+Nat.double(i)), 16n), hT)),
    Equal.cong(U32, U32, z => R.look(T, z), U32.shrn(Arr.AR.A.at(e, y, Nat.double(i)), 16n), R.lane(e, y, 1n+Nat.double(Nat.double(i))), Equal.sym(U32, R.lane(e, y, 1n+Nat.double(Nat.double(i))), U32.shrn(Arr.AR.A.at(e, y, Nat.double(i)), 16n), R.lane.d1(e, y, Nat.double(i)))))))

def new2(+T: Arr.D.BT, +hT: {tb(T) == True{} : Bool}, +e: Nat, +y: Arr.D.BT, +hy: {Arr.AR.perf(e, y) == True{} : Bool}, +i: Nat, +hi: {Nat.is_lt(i, Arr.AR.P2(e)) == True{} : Bool}) -> {Pk.M.byte(e, Arr.AR.A.put(e, y, i, VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i)))), 2n+Nat.double(Nat.double(i))) == R.look(T, R.lane(e, y, 2n+Nat.double(Nat.double(i)))) : U32}:
  Equal.trans(U32, Pk.M.byte(e, Arr.AR.A.put(e, y, i, VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i)))), 2n+Nat.double(Nat.double(i))), Pk.M.byte_at(e, Arr.AR.A.put(e, y, i, VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i)))), i, 2n), R.look(T, R.lane(e, y, 2n+Nat.double(Nat.double(i)))), qr(e, Arr.AR.A.put(e, y, i, VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i)))), 2n+Nat.double(Nat.double(i)), i, 2n, Pk.q4.c2(i), Pk.r4.c2(i)),
    Equal.trans(U32, Pk.M.byte_at(e, Arr.AR.A.put(e, y, i, VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i)))), i, 2n), U32.and(U32.shrn(VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i))), 16n), 255), R.look(T, R.lane(e, y, 2n+Nat.double(Nat.double(i)))), Equal.cong(U32, U32, z => U32.and(U32.shrn(z, 16n), 255), Arr.AR.A.at(e, Arr.AR.A.put(e, y, i, VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i)))), i), VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i))), Arr.AR.at.put.same(e, y, i, VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i))), hy)),
    Equal.trans(U32, U32.and(U32.shrn(VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i))), 16n), 255), R.look(T, U32.and(Arr.AR.A.at(e, y, 1n+Nat.double(i)), 65535)), R.look(T, R.lane(e, y, 2n+Nat.double(Nat.double(i)))), of4.c(R.look(T, U32.and(Arr.AR.A.at(e, y, Nat.double(i)), 65535)), R.look(T, U32.shrn(Arr.AR.A.at(e, y, Nat.double(i)), 16n)), R.look(T, U32.and(Arr.AR.A.at(e, y, 1n+Nat.double(i)), 65535)), R.look(T, U32.shrn(Arr.AR.A.at(e, y, 1n+Nat.double(i)), 16n)), tb.look(T, U32.and(Arr.AR.A.at(e, y, Nat.double(i)), 65535), hT), tb.look(T, U32.shrn(Arr.AR.A.at(e, y, Nat.double(i)), 16n), hT), tb.look(T, U32.and(Arr.AR.A.at(e, y, 1n+Nat.double(i)), 65535), hT), tb.look(T, U32.shrn(Arr.AR.A.at(e, y, 1n+Nat.double(i)), 16n), hT)),
    Equal.cong(U32, U32, z => R.look(T, z), U32.and(Arr.AR.A.at(e, y, 1n+Nat.double(i)), 65535), R.lane(e, y, 2n+Nat.double(Nat.double(i))), Equal.sym(U32, R.lane(e, y, 2n+Nat.double(Nat.double(i))), U32.and(Arr.AR.A.at(e, y, 1n+Nat.double(i)), 65535), R.lane.d0(e, y, 1n+Nat.double(i)))))))

def new3(+T: Arr.D.BT, +hT: {tb(T) == True{} : Bool}, +e: Nat, +y: Arr.D.BT, +hy: {Arr.AR.perf(e, y) == True{} : Bool}, +i: Nat, +hi: {Nat.is_lt(i, Arr.AR.P2(e)) == True{} : Bool}) -> {Pk.M.byte(e, Arr.AR.A.put(e, y, i, VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i)))), 3n+Nat.double(Nat.double(i))) == R.look(T, R.lane(e, y, 3n+Nat.double(Nat.double(i)))) : U32}:
  Equal.trans(U32, Pk.M.byte(e, Arr.AR.A.put(e, y, i, VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i)))), 3n+Nat.double(Nat.double(i))), Pk.M.byte_at(e, Arr.AR.A.put(e, y, i, VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i)))), i, 3n), R.look(T, R.lane(e, y, 3n+Nat.double(Nat.double(i)))), qr(e, Arr.AR.A.put(e, y, i, VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i)))), 3n+Nat.double(Nat.double(i)), i, 3n, Pk.q4.c3(i), Pk.r4.c3(i)),
    Equal.trans(U32, Pk.M.byte_at(e, Arr.AR.A.put(e, y, i, VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i)))), i, 3n), U32.and(U32.shrn(VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i))), 24n), 255), R.look(T, R.lane(e, y, 3n+Nat.double(Nat.double(i)))), Equal.cong(U32, U32, z => U32.and(U32.shrn(z, 24n), 255), Arr.AR.A.at(e, Arr.AR.A.put(e, y, i, VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i)))), i), VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i))), Arr.AR.at.put.same(e, y, i, VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i))), hy)),
    Equal.trans(U32, U32.and(U32.shrn(VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i))), 24n), 255), R.look(T, U32.shrn(Arr.AR.A.at(e, y, 1n+Nat.double(i)), 16n)), R.look(T, R.lane(e, y, 3n+Nat.double(Nat.double(i)))), of4.d(R.look(T, U32.and(Arr.AR.A.at(e, y, Nat.double(i)), 65535)), R.look(T, U32.shrn(Arr.AR.A.at(e, y, Nat.double(i)), 16n)), R.look(T, U32.and(Arr.AR.A.at(e, y, 1n+Nat.double(i)), 65535)), R.look(T, U32.shrn(Arr.AR.A.at(e, y, 1n+Nat.double(i)), 16n)), tb.look(T, U32.and(Arr.AR.A.at(e, y, Nat.double(i)), 65535), hT), tb.look(T, U32.shrn(Arr.AR.A.at(e, y, Nat.double(i)), 16n), hT), tb.look(T, U32.and(Arr.AR.A.at(e, y, 1n+Nat.double(i)), 65535), hT), tb.look(T, U32.shrn(Arr.AR.A.at(e, y, 1n+Nat.double(i)), 16n), hT)),
    Equal.cong(U32, U32, z => R.look(T, z), U32.shrn(Arr.AR.A.at(e, y, 1n+Nat.double(i)), 16n), R.lane(e, y, 3n+Nat.double(Nat.double(i))), Equal.sym(U32, R.lane(e, y, 3n+Nat.double(Nat.double(i))), U32.shrn(Arr.AR.A.at(e, y, 1n+Nat.double(i)), 16n), R.lane.d1(e, y, 1n+Nat.double(i)))))))

# k in word i
def new(+k: Nat, v: VW<k>, +T: Arr.D.BT, +hT: {tb(T) == True{} : Bool}, +e: Nat, +y: Arr.D.BT, +hy: {Arr.AR.perf(e, y) == True{} : Bool}, +i: Nat, +hi: {Nat.is_lt(i, Arr.AR.P2(e)) == True{} : Bool}, +hk: {Pk.q4(k) == i : Nat}) -> {Pk.M.byte(e, Arr.AR.A.put(e, y, i, VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i)))), k) == R.look(T, R.lane(e, y, k)) : U32}:
  match v:
    case V0{+R, +e1}:
      +eR = Equal.trans(Nat, R, Pk.q4(k), i, Equal.sym(Nat, Pk.q4(k), R, Equal.trans(Nat, Pk.q4(k), Pk.q4(Nat.double(Nat.double(R))), R, Equal.cong(Nat, Nat, z => Pk.q4(z), k, Nat.double(Nat.double(R)), e1), Pk.q4.c0(R))), hk)
      +ek = Equal.trans(Nat, k, Nat.double(Nat.double(R)), Nat.double(Nat.double(i)), e1, Equal.cong(Nat, Nat, z => Nat.double(Nat.double(z)), R, i, eR))
      %Equal.sym(Nat, k, Nat.double(Nat.double(i)), ek) : {Pk.M.byte(e, Arr.AR.A.put(e, y, i, VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i)))), _) == R.look(T, R.lane(e, y, _)) : U32}
      new0(T, hT, e, y, hy, i, hi)
    case V1{+R, +e1}:
      +eR = Equal.trans(Nat, R, Pk.q4(k), i, Equal.sym(Nat, Pk.q4(k), R, Equal.trans(Nat, Pk.q4(k), Pk.q4(1n+Nat.double(Nat.double(R))), R, Equal.cong(Nat, Nat, z => Pk.q4(z), k, 1n+Nat.double(Nat.double(R)), e1), Pk.q4.c1(R))), hk)
      +ek = Equal.trans(Nat, k, 1n+Nat.double(Nat.double(R)), 1n+Nat.double(Nat.double(i)), e1, Equal.cong(Nat, Nat, z => 1n+Nat.double(Nat.double(z)), R, i, eR))
      %Equal.sym(Nat, k, 1n+Nat.double(Nat.double(i)), ek) : {Pk.M.byte(e, Arr.AR.A.put(e, y, i, VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i)))), _) == R.look(T, R.lane(e, y, _)) : U32}
      new1(T, hT, e, y, hy, i, hi)
    case V2{+R, +e1}:
      +eR = Equal.trans(Nat, R, Pk.q4(k), i, Equal.sym(Nat, Pk.q4(k), R, Equal.trans(Nat, Pk.q4(k), Pk.q4(2n+Nat.double(Nat.double(R))), R, Equal.cong(Nat, Nat, z => Pk.q4(z), k, 2n+Nat.double(Nat.double(R)), e1), Pk.q4.c2(R))), hk)
      +ek = Equal.trans(Nat, k, 2n+Nat.double(Nat.double(R)), 2n+Nat.double(Nat.double(i)), e1, Equal.cong(Nat, Nat, z => 2n+Nat.double(Nat.double(z)), R, i, eR))
      %Equal.sym(Nat, k, 2n+Nat.double(Nat.double(i)), ek) : {Pk.M.byte(e, Arr.AR.A.put(e, y, i, VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i)))), _) == R.look(T, R.lane(e, y, _)) : U32}
      new2(T, hT, e, y, hy, i, hi)
    case V3{+R, +e1}:
      +eR = Equal.trans(Nat, R, Pk.q4(k), i, Equal.sym(Nat, Pk.q4(k), R, Equal.trans(Nat, Pk.q4(k), Pk.q4(3n+Nat.double(Nat.double(R))), R, Equal.cong(Nat, Nat, z => Pk.q4(z), k, 3n+Nat.double(Nat.double(R)), e1), Pk.q4.c3(R))), hk)
      +ek = Equal.trans(Nat, k, 3n+Nat.double(Nat.double(R)), 3n+Nat.double(Nat.double(i)), e1, Equal.cong(Nat, Nat, z => 3n+Nat.double(Nat.double(z)), R, i, eR))
      %Equal.sym(Nat, k, 3n+Nat.double(Nat.double(i)), ek) : {Pk.M.byte(e, Arr.AR.A.put(e, y, i, VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i)))), _) == R.look(T, R.lane(e, y, _)) : U32}
      new3(T, hT, e, y, hy, i, hi)

# lane k's word is inside
def hf.bd(+e: Nat, +k: Nat, +hk: {Nat.is_lt(k, Nat.double(Arr.AR.P2(e))) == True{} : Bool}) -> {Nat.is_lt(R.hf(k), Arr.AR.P2(e)) == True{} : Bool}:
  hf.lt(k, Arr.AR.P2(e), hk)

def CELL.ge(q: Bool, +T: Arr.D.BT, +hT: {tb(T) == True{} : Bool}, +e: Nat, +y: Arr.D.BT, +hy: {Arr.AR.perf(e, y) == True{} : Bool}, +i: Nat, +hi: {Nat.is_lt(i, Arr.AR.P2(e)) == True{} : Bool}, +k: Nat, +hk: {Nat.is_lt(k, Nat.double(Arr.AR.P2(e))) == True{} : Bool}, +b: U32, +hc: {Nat.is_lt(Pk.q4(k), i) == False{} : Bool}, +hq: {Nat.is_eq(Pk.q4(k), i) == q : Bool}, +h: {U32.is_eq(R.look(T, R.lane(e, y, k)), U32.and(b, 255)) == True{} : Bool}) -> {cell(Nat.is_lt(Pk.q4(k), 1n+i), T, e, Arr.AR.A.put(e, y, i, VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i)))), k, b) == True{} : Bool}:
  match q:
    case True{}:
      +ei = Pk.eq.true(Pk.q4(k), i, hq)
      +lt = Equal.trans(Bool, Nat.is_lt(Pk.q4(k), 1n+i), Nat.is_lt(i, 1n+i), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+i), Pk.q4(k), i, ei), Nt.le.refl(i))
      %Equal.sym(Bool, Nat.is_lt(Pk.q4(k), 1n+i), True{}, lt) : {cell(_, T, e, Arr.AR.A.put(e, y, i, VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i)))), k, b) == True{} : Bool}
      %Equal.sym(U32, Pk.M.byte(e, Arr.AR.A.put(e, y, i, VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i)))), k), R.look(T, R.lane(e, y, k)), new(k, view(k), T, hT, e, y, hy, i, hi, ei)) : {U32.is_eq(_, U32.and(b, 255)) == True{} : Bool}
      h
    case False{}:
      +gt = gtof(Pk.q4(k), i, hc, hq)
      %Equal.sym(Bool, Nat.is_lt(Pk.q4(k), 1n+i), False{}, Nt.le.nlt(1n+i, Pk.q4(k), gt)) : {cell(_, T, e, Arr.AR.A.put(e, y, i, VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i)))), k, b) == True{} : Bool}
      +ne = gtne(i, R.hf(k), Nt.le.trans(1n+i, Pk.q4(k), R.hf(k), gt, q4.hf(k)))
      %Equal.sym(U32, Arr.AR.A.at(e, Arr.AR.A.put(e, y, i, VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i)))), R.hf(k)), Arr.AR.A.at(e, y, R.hf(k)), Arr.AR.at.put.other(e, y, i, R.hf(k), VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i))), hy, hi, hf.bd(e, k, hk), ne)) : {U32.is_eq(R.look(T, R.sel(R.od(k), _)), U32.and(b, 255)) == True{} : Bool}
      h

def CELL(c: Bool, +T: Arr.D.BT, +hT: {tb(T) == True{} : Bool}, +e: Nat, +y: Arr.D.BT, +hy: {Arr.AR.perf(e, y) == True{} : Bool}, +i: Nat, +hi: {Nat.is_lt(i, Arr.AR.P2(e)) == True{} : Bool}, +k: Nat, +hk: {Nat.is_lt(k, Nat.double(Arr.AR.P2(e))) == True{} : Bool}, +b: U32, +hc: {Nat.is_lt(Pk.q4(k), i) == c : Bool}, +h: {cell(c, T, e, y, k, b) == True{} : Bool}) -> {cell(Nat.is_lt(Pk.q4(k), 1n+i), T, e, Arr.AR.A.put(e, y, i, VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i)))), k, b) == True{} : Bool}:
  match c:
    case True{}:
      %Equal.sym(Bool, Nat.is_lt(Pk.q4(k), 1n+i), True{}, Nt.lt.le1(Pk.q4(k), i, hc)) : {cell(_, T, e, Arr.AR.A.put(e, y, i, VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i)))), k, b) == True{} : Bool}
      %Equal.sym(U32, Arr.AR.A.at(e, Arr.AR.A.put(e, y, i, VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i)))), Pk.q4(k)), Arr.AR.A.at(e, y, Pk.q4(k)), Arr.AR.at.put.other(e, y, i, Pk.q4(k), VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i))), hy, hi, lttr(Pk.q4(k), i, Arr.AR.P2(e), hc, hi), Lk.lt.ne(Pk.q4(k), i, hc))) : {U32.is_eq(U32.and(U32.shrn(_, U32.to_nat(U32.shln(Pk.c4(Pk.r4(k)), 3n))), 255), U32.and(b, 255)) == True{} : Bool}
      h
    case False{}:
      CELL.ge(Nat.is_eq(Pk.q4(k), i), T, hT, e, y, hy, i, hi, k, hk, b, hc, {==}, h)

def STEP(+T: Arr.D.BT, +hT: {tb(T) == True{} : Bool}, +e: Nat, +y: Arr.D.BT, +hy: {Arr.AR.perf(e, y) == True{} : Bool}, +i: Nat, +hi: {Nat.is_lt(i, Arr.AR.P2(e)) == True{} : Bool}, os: List<&2, U32>, +hb: {Nat.is_lt(Pk.lenn(os), 1n+Nat.double(Arr.AR.P2(e))) == True{} : Bool}, +h: {MIX(T, e, y, i, os) == True{} : Bool}) -> {MIX(T, e, Arr.AR.A.put(e, y, i, VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i)))), 1n+i, os) == True{} : Bool}:
  match os:
    case Nil{}:
      {==}
    case Con{+b, +r}:
      +k = Pk.lenn(r)
      Arr.BP.and.mk(cell(Nat.is_lt(Pk.q4(k), 1n+i), T, e, Arr.AR.A.put(e, y, i, VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i)))), k, b), MIX(T, e, Arr.AR.A.put(e, y, i, VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i)))), 1n+i, r),
        CELL(Nat.is_lt(Pk.q4(k), i), T, hT, e, y, hy, i, hi, k, hb, b, {==}, Arr.BP.and.l(cell(Nat.is_lt(Pk.q4(k), i), T, e, y, k, b), MIX(T, e, y, i, r), h)),
        STEP(T, hT, e, y, hy, i, hi, r, Nt.lt.le1(k, Nat.double(Arr.AR.P2(e)), hb), Arr.BP.and.r(cell(Nat.is_lt(Pk.q4(k), i), T, e, y, k, b), MIX(T, e, y, i, r), h)))

# The loop
# --------

# a step on trees
def ASTEP(+T: Arr.D.BT, +hTp: {Arr.AR.perf(16n, T) == True{} : Bool}, +e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +y: Arr.D.BT, +hy: {Arr.AR.perf(e, y) == True{} : Bool}, +x: U32, +i: Nat, +hx: {U32.to_nat(x) == i : Nat}, +hi: {Nat.is_lt(i, Arr.AR.P2(e)) == True{} : Bool}, +hj: {Nat.is_lt(1n+Nat.double(i), Arr.AR.P2(e)) == True{} : Bool}) -> {Rw.rp_step(Rw.Rp{Arr.AR.toArr(y), Arr.AR.toArr(T)}, x) == Rw.Rp{Arr.AR.toArr(Arr.AR.A.put(e, y, i, VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i))))), Arr.AR.toArr(T)} : Rw.Rp}:
  +he = lttr(e, 2n+e, 32n, Nt.lt.le1(e, 1n+e, Nt.le.refl(e)), h2)
  +q = U32.shln(x, 1n)
  +a = Arr.AR.A.at(e, y, Nat.double(i))
  +b = Arr.AR.A.at(e, y, 1n+Nat.double(i))
  +hj0 = lttr(Nat.double(i), 1n+Nat.double(i), Arr.AR.P2(e), Nt.le.refl(Nat.double(i)), hj)
  +hq = dbl.ok(x, i, hx, e, h2, hi)
  Equal.trans(Rw.Rp, Rw.rp_a(Array.get(U32, Arr.AR.toArr(y), q), Arr.AR.toArr(T), x), Rw.rp_b(Array.get(U32, Arr.AR.toArr(y), (q + 1 : U32)), a, Arr.AR.toArr(T), x), Rw.Rp{Arr.AR.toArr(Arr.AR.A.put(e, y, i, VL(T, a, b))), Arr.AR.toArr(T)}, Equal.cong(Array<U32> & U32, Rw.Rp, z => Rw.rp_a(z, Arr.AR.toArr(T), x), Array.get(U32, Arr.AR.toArr(y), q), (Arr.AR.toArr(y), a), Fo.GET(e, he, y, hy, q, Nat.double(i), hq, hj0)),
    Equal.trans(Rw.Rp, Rw.rp_b(Array.get(U32, Arr.AR.toArr(y), (q + 1 : U32)), a, Arr.AR.toArr(T), x), Rw.rp_put(Rw.tl_val(Arr.AR.toArr(T), a, b), Arr.AR.toArr(y), x), Rw.Rp{Arr.AR.toArr(Arr.AR.A.put(e, y, i, VL(T, a, b))), Arr.AR.toArr(T)}, Equal.cong(Array<U32> & U32, Rw.Rp, z => Rw.rp_b(z, a, Arr.AR.toArr(T), x), Array.get(U32, Arr.AR.toArr(y), (q + 1 : U32)), (Arr.AR.toArr(y), b), Fo.GET(e, he, y, hy, (q + 1 : U32), 1n+Nat.double(i), Lk.succ.ok(e, h2, q, Nat.double(i), hq, Lc.pb(e, 1n+Nat.double(i), hj)), hj)),
    Equal.trans(Rw.Rp, Rw.rp_put(Rw.tl_val(Arr.AR.toArr(T), a, b), Arr.AR.toArr(y), x), Rw.Rp{Array.set(U32, Arr.AR.toArr(y), x, VL(T, a, b)), Arr.AR.toArr(T)}, Rw.Rp{Arr.AR.toArr(Arr.AR.A.put(e, y, i, VL(T, a, b))), Arr.AR.toArr(T)}, Equal.cong(Array<U32> & U32, Rw.Rp, z => Rw.rp_put(z, Arr.AR.toArr(y), x), Rw.tl_val(Arr.AR.toArr(T), a, b), (Arr.AR.toArr(T), VL(T, a, b)), TLV(T, hTp, a, b)),
    Equal.cong(Array<U32>, Rw.Rp, z => Rw.Rp{z, Arr.AR.toArr(T)}, Array.set(U32, Arr.AR.toArr(y), x, VL(T, a, b)), Arr.AR.toArr(Arr.AR.A.put(e, y, i, VL(T, a, b))), Fo.SET(e, he, y, hy, x, i, VL(T, a, b), hx, hi)))))

# what the loop leaves
def RES(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +m: Nat, -r: Rw.Rp) -> Type:
  Sigma<&2, &2, Arr.D.BT, y => +Sigma<{r == Rw.Rp{Arr.AR.toArr(y), Arr.AR.toArr(T)} : Rw.Rp}, _ => {Bool.and(Arr.AR.perf(e, y), MIX(T, e, y, m, os)) == True{} : Bool}>>

def RES.tr(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +m: Nat, -r: Rw.Rp, -r2: Rw.Rp, +er: {r == r2 : Rw.Rp}, s: RES(T, e, os, m, r2)) -> RES(T, e, os, m, r):
  match s:
    case (+y, +p):
      match p:
        case (+q, +hp):
          (y, (Equal.trans(Rw.Rp, r, r2, Rw.Rp{Arr.AR.toArr(y), Arr.AR.toArr(T)}, er, q), hp))

def HJ(+k: Nat, +i: Nat, +m: Nat, +hn: {Nat.add(1n+k, i) == m : Nat}) -> {Nat.is_lt(1n+Nat.double(i), Nat.double(m)) == True{} : Bool}:
  %hn : {Nat.is_lt(1n+Nat.double(i), Nat.double(_)) == True{} : Bool}
  Nt.DM(i, Nat.add(k, i), leadd(i, k))

def HM(+T: Arr.D.BT, +e: Nat, +y: Arr.D.BT, +os: List<&2, U32>, +i: Nat, +m: Nat, +hn: {i == m : Nat}, +h: {MIX(T, e, y, i, os) == True{} : Bool}) -> {MIX(T, e, y, m, os) == True{} : Bool}:
  %hn : {MIX(T, e, y, _, os) == True{} : Bool}
  h

def LOOP(n: Nat, +T: Arr.D.BT, +hTp: {Arr.AR.perf(16n, T) == True{} : Bool}, +hT: {tb(T) == True{} : Bool}, +e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +os: List<&2, U32>, +hb: {Nat.is_lt(Pk.lenn(os), 1n+Nat.double(Arr.AR.P2(e))) == True{} : Bool}, +m: Nat, +hm: {Nat.is_lt(Nat.double(m), 1n+Arr.AR.P2(e)) == True{} : Bool}, +y: Arr.D.BT, +hy: {Arr.AR.perf(e, y) == True{} : Bool}, +x: U32, +i: Nat, +hx: {U32.to_nat(x) == i : Nat}, +hn: {Nat.add(n, i) == m : Nat}, +h: {MIX(T, e, y, i, os) == True{} : Bool}) -> RES(T, e, os, m, Rw.rp_loop(n, Rw.Rp{Arr.AR.toArr(y), Arr.AR.toArr(T)}, x)):
  match n:
    case 0n:
      (y, ({==}, Arr.BP.and.mk(Arr.AR.perf(e, y), MIX(T, e, y, m, os), hy, HM(T, e, y, os, i, m, hn, h))))
    case 1n+(+k):
      +hj0 = HJ(k, i, m, hn)
      +hj = Nt.lt.le2(1n+Nat.double(i), Nat.double(m), Arr.AR.P2(e), hj0, hm)
      +hi = Nt.ltB(i, Nat.double(i), Arr.AR.P2(e), Nt.LE2(i), lttr(Nat.double(i), 1n+Nat.double(i), Arr.AR.P2(e), Nt.le.refl(Nat.double(i)), hj))
      +y2 = Arr.AR.A.put(e, y, i, VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i))))
      RES.tr(T, e, os, m, Rw.rp_loop(k, Rw.rp_step(Rw.Rp{Arr.AR.toArr(y), Arr.AR.toArr(T)}, x), (x + 1 : U32)), Rw.rp_loop(k, Rw.Rp{Arr.AR.toArr(y2), Arr.AR.toArr(T)}, (x + 1 : U32)),
        Equal.cong(Rw.Rp, Rw.Rp, z => Rw.rp_loop(k, z, (x + 1 : U32)), Rw.rp_step(Rw.Rp{Arr.AR.toArr(y), Arr.AR.toArr(T)}, x), Rw.Rp{Arr.AR.toArr(y2), Arr.AR.toArr(T)}, ASTEP(T, hTp, e, h2, y, hy, x, i, hx, hi, hj)),
        LOOP(k, T, hTp, hT, e, h2, os, hb, m, hm, y2, Arr.AR.perf.put(e, y, i, VL(T, Arr.AR.A.at(e, y, Nat.double(i)), Arr.AR.A.at(e, y, 1n+Nat.double(i))), hy), (x + 1 : U32), 1n+i, Lk.succ.ok(e, h2, x, i, hx, Lc.pb(e, 1n+i, Nt.ltB(1n+i, 1n+Nat.double(i), Arr.AR.P2(e), Nt.LE2(i), hj))), Equal.trans(Nat, Nat.add(k, 1n+i), 1n+Nat.add(k, i), m, Fo.addc1(k, i), hn), STEP(T, hT, e, y, hy, i, hi, os, hb, h)))

# Exported: a region's lanes resolved
# ----------------------------------

def q4d(k: Nat) -> {Nat.is_lt(Nat.double(Pk.q4(k)), 1n+R.hf(k)) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n+(+p):
      q4d(p)

def WORDS(+pos: U32, +n: Nat, +hp: {U32.to_nat(pos) == n : Nat}, +e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hb: {Nat.is_lt(3n+n, Nat.double(Arr.AR.P2(e))) == True{} : Bool}) -> {U32.to_nat(U32.shrn((pos + 3 : U32), 2n)) == Pk.q4(3n+n) : Nat}:
  Equal.trans(Nat, U32.to_nat(U32.shrn((pos + 3 : U32), 2n)), Pk.q4(U32.to_nat((pos + 3 : U32))), Pk.q4(3n+n), Pk.idx.q((pos + 3 : U32)),
    Equal.cong(Nat, Nat, z => Pk.q4(z), U32.to_nat((pos + 3 : U32)), 3n+n, Fo.UA3(e, h2, pos, n, hp, Ll.BW(e, 3n+n, hb))))

# the array after a region is resolved
def RW(+e: Nat, +os: List<&2, U32>, -r: Array<U32>) -> Data:
  Sigma<&2, &2, Arr.D.BT, y => +Sigma<{r == Arr.AR.toArr(y) : Array<U32>}, _ => {Bool.and(Arr.AR.perf(e, y), BA(e, y, os)) == True{} : Bool}>>

def ad0(m: Nat) -> {Nat.add(m, 0n) == m : Nat}:
  match m:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, 0n), p, ad0(p))

def RW.of(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +m: Nat, +hm: {Pk.q4(3n+Pk.lenn(os)) == m : Nat}, -r: Rw.Rp, s: RES(T, e, os, m, r)) -> RW(e, os, Rw.rp_out(r)):
  match s:
    case (+y, +p):
      match p:
        case (+q, +h):
          +hy = Arr.BP.and.l(Arr.AR.perf(e, y), MIX(T, e, y, m, os), h)
          (y, (Equal.cong(Rw.Rp, Array<U32>, z => Rw.rp_out(z), r, Rw.Rp{Arr.AR.toArr(y), Arr.AR.toArr(T)}, q), Arr.BP.and.mk(Arr.AR.perf(e, y), BA(e, y, os), hy, MIX.n(T, e, y, m, os, Pk.lenn(os), hm, Nt.le.refl(Pk.lenn(os)), Arr.BP.and.r(Arr.AR.perf(e, y), MIX(T, e, y, m, os), h)))))

# res_w on lanes that stand for os: an array that holds os's bytes
def RESOLVE(+T: Arr.D.BT, +hTp: {Arr.AR.perf(16n, T) == True{} : Bool}, +hT: {tb(T) == True{} : Bool}, +e: Nat, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +t: Arr.D.BT, +os: List<&2, U32>, +ht: {Bool.and(Arr.AR.perf(e, t), R.rep(T, e, t, os)) == True{} : Bool}, +pos: U32, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hb: {Nat.is_lt(3n+Pk.lenn(os), Nat.double(Arr.AR.P2(e))) == True{} : Bool}) -> RW(e, os, Rw.res_w(Arr.AR.toArr(t), pos, Arr.AR.toArr(T))):
  +n = Pk.lenn(os)
  +m = U32.to_nat(U32.shrn((pos + 3 : U32), 2n))
  +P = Arr.AR.P2(e)
  +hw = WORDS(pos, n, hp, e, h2, hb)
  +hm = Nt.le.rw(Nat.double(m), Nat.double(Pk.q4(3n+n)), P, Equal.cong(Nat, Nat, z => Nat.double(z), m, Pk.q4(3n+n), hw), Nt.lt.le1(Nat.double(Pk.q4(3n+n)), P, Nt.ltB(Nat.double(Pk.q4(3n+n)), R.hf(3n+n), P, q4d(3n+n), hf.lt(3n+n, P, hb))))
  +hy = Arr.BP.and.l(Arr.AR.perf(e, t), R.rep(T, e, t, os), ht)
  +hn = Nt.lt.le1(n, Nat.double(P), Nt.ltB(n, 3n+n, Nat.double(P), Nt.le.trans(n, 1n+n, 3n+n, Nt.lt.le1(n, 1n+n, Nt.le.refl(n)), Nt.lt.le1(1n+n, 3n+n, Nt.lt.le1(1n+n, 2n+n, Nt.le.refl(n)))), hb))
  RW.of(T, e, os, m, Equal.sym(Nat, m, Pk.q4(3n+n), hw), Rw.rp_loop(m, Rw.Rp{Arr.AR.toArr(t), Arr.AR.toArr(T)}, 0),
    LOOP(m, T, hTp, hT, e, h2, os, hn, m, hm, t, hy, 0, 0n, {==}, ad0(m), Equal.trans(Bool, MIX(T, e, t, 0n, os), R.rep(T, e, t, os), True{}, MIX0(T, e, t, os), Arr.BP.and.r(Arr.AR.perf(e, t), R.rep(T, e, t, os), ht))))
