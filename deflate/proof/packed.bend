# L2: packed bytes. A byte position k is byte r4(k) of word q4(k); the code
# computes them as p >> 2 and p & 3. See PROOF-PLAN.md.
import Base
import ./bits.bend as Bits
import ./array.bend as Arr
import ./bytes.bend as By
import ../../byte-words/words.bend as Words

# k / 4 and k % 4
def q4(k: Nat) -> Nat:
  match k:
    case 0n:
      0n
    case 1n:
      0n
    case 2n:
      0n
    case 3n:
      0n
    case 4n+x:
      1n+q4(x)

def r4(k: Nat) -> Nat:
  match k:
    case 0n:
      0n
    case 1n:
      1n
    case 2n:
      2n
    case 3n:
      3n
    case 4n+x:
      r4(x)

# c + 4 R splits into R and c, for each c below 4
def q4.c0(R: Nat) -> {q4(Nat.double(Nat.double(R))) == R : Nat}:
  match R:
    case 0n:
      {==}
    case 1n+S:
      %q4.c0(S) : {1n+q4(Nat.double(Nat.double(S))) == 1n+_ : Nat}
      {==}

def q4.c1(R: Nat) -> {q4(1n+Nat.double(Nat.double(R))) == R : Nat}:
  match R:
    case 0n:
      {==}
    case 1n+S:
      %q4.c1(S) : {1n+q4(1n+Nat.double(Nat.double(S))) == 1n+_ : Nat}
      {==}

def q4.c2(R: Nat) -> {q4(2n+Nat.double(Nat.double(R))) == R : Nat}:
  match R:
    case 0n:
      {==}
    case 1n+S:
      %q4.c2(S) : {1n+q4(2n+Nat.double(Nat.double(S))) == 1n+_ : Nat}
      {==}

def q4.c3(R: Nat) -> {q4(3n+Nat.double(Nat.double(R))) == R : Nat}:
  match R:
    case 0n:
      {==}
    case 1n+S:
      %q4.c3(S) : {1n+q4(3n+Nat.double(Nat.double(S))) == 1n+_ : Nat}
      {==}

def r4.c0(R: Nat) -> {r4(Nat.double(Nat.double(R))) == 0n : Nat}:
  match R:
    case 0n:
      {==}
    case 1n+S:
      r4.c0(S)

def r4.c1(R: Nat) -> {r4(1n+Nat.double(Nat.double(R))) == 1n : Nat}:
  match R:
    case 0n:
      {==}
    case 1n+S:
      r4.c1(S)

def r4.c2(R: Nat) -> {r4(2n+Nat.double(Nat.double(R))) == 2n : Nat}:
  match R:
    case 0n:
      {==}
    case 1n+S:
      r4.c2(S)

def r4.c3(R: Nat) -> {r4(3n+Nat.double(Nat.double(R))) == 3n : Nat}:
  match R:
    case 0n:
      {==}
    case 1n+S:
      r4.c3(S)

# the U32 constant 0..3 for r below 4
def c4(r: Nat) -> U32:
  match r:
    case 0n:
      0
    case 1n:
      1
    case 2n:
      2
    case 3n:
      3
    case 4n+x:
      0

# p >> 2 is word q4(p) of a byte position p
def idx.q(p: U32) -> {U32.to_nat(U32.shrn(p, 2n)) == q4(U32.to_nat(p)) : Nat}:
  match p:
    case U32{WCon{False{}, WCon{False{}, +rest}}}:
      +R = Word.to_nat(30n, rest)
      Equal.trans(Nat, Word.to_nat(32n, Word.shr.pad(31n, Word.shr.pad(30n, rest))), Word.to_nat(31n, Word.shr.pad(30n, rest)), q4(Nat.double(Nat.double(R))),
        Arr.AR.shr.pad.val(31n, Word.shr.pad(30n, rest)),
        Equal.trans(Nat, Word.to_nat(31n, Word.shr.pad(30n, rest)), R, q4(Nat.double(Nat.double(R))),
          Arr.AR.shr.pad.val(30n, rest),
          Equal.sym(Nat, q4(Nat.double(Nat.double(R))), R, q4.c0(R))))
    case U32{WCon{True{}, WCon{False{}, +rest}}}:
      +R = Word.to_nat(30n, rest)
      Equal.trans(Nat, Word.to_nat(32n, Word.shr.pad(31n, Word.shr.pad(30n, rest))), Word.to_nat(31n, Word.shr.pad(30n, rest)), q4(1n+Nat.double(Nat.double(R))),
        Arr.AR.shr.pad.val(31n, Word.shr.pad(30n, rest)),
        Equal.trans(Nat, Word.to_nat(31n, Word.shr.pad(30n, rest)), R, q4(1n+Nat.double(Nat.double(R))),
          Arr.AR.shr.pad.val(30n, rest),
          Equal.sym(Nat, q4(1n+Nat.double(Nat.double(R))), R, q4.c1(R))))
    case U32{WCon{False{}, WCon{True{}, +rest}}}:
      +R = Word.to_nat(30n, rest)
      Equal.trans(Nat, Word.to_nat(32n, Word.shr.pad(31n, Word.shr.pad(30n, rest))), Word.to_nat(31n, Word.shr.pad(30n, rest)), q4(2n+Nat.double(Nat.double(R))),
        Arr.AR.shr.pad.val(31n, Word.shr.pad(30n, rest)),
        Equal.trans(Nat, Word.to_nat(31n, Word.shr.pad(30n, rest)), R, q4(2n+Nat.double(Nat.double(R))),
          Arr.AR.shr.pad.val(30n, rest),
          Equal.sym(Nat, q4(2n+Nat.double(Nat.double(R))), R, q4.c2(R))))
    case U32{WCon{True{}, WCon{True{}, +rest}}}:
      +R = Word.to_nat(30n, rest)
      Equal.trans(Nat, Word.to_nat(32n, Word.shr.pad(31n, Word.shr.pad(30n, rest))), Word.to_nat(31n, Word.shr.pad(30n, rest)), q4(3n+Nat.double(Nat.double(R))),
        Arr.AR.shr.pad.val(31n, Word.shr.pad(30n, rest)),
        Equal.trans(Nat, Word.to_nat(31n, Word.shr.pad(30n, rest)), R, q4(3n+Nat.double(Nat.double(R))),
          Arr.AR.shr.pad.val(30n, rest),
          Equal.sym(Nat, q4(3n+Nat.double(Nat.double(R))), R, q4.c3(R))))

# p & 3 is byte r4(p) of its word
def idx.r(p: U32) -> {U32.and(p, 3) == c4(r4(U32.to_nat(p))) : U32}:
  match p:
    case U32{WCon{False{}, WCon{False{}, +rest}}}:
      +R = Word.to_nat(30n, rest)
      %Equal.sym(Word(30n), Word.and(30n, rest, Word.zero(30n)), Word.zero(30n), Bits.and_zero(30n, rest)) : {U32{WCon{False{}, WCon{False{}, _}}} == c4(r4(Nat.double(Nat.double(R)))) : U32}
      %Equal.sym(Nat, r4(Nat.double(Nat.double(R))), 0n, r4.c0(R)) : {U32{WCon{False{}, WCon{False{}, Word.zero(30n)}}} == c4(_) : U32}
      {==}
    case U32{WCon{True{}, WCon{False{}, +rest}}}:
      +R = Word.to_nat(30n, rest)
      %Equal.sym(Word(30n), Word.and(30n, rest, Word.zero(30n)), Word.zero(30n), Bits.and_zero(30n, rest)) : {U32{WCon{True{}, WCon{False{}, _}}} == c4(r4(1n+Nat.double(Nat.double(R)))) : U32}
      %Equal.sym(Nat, r4(1n+Nat.double(Nat.double(R))), 1n, r4.c1(R)) : {U32{WCon{True{}, WCon{False{}, Word.zero(30n)}}} == c4(_) : U32}
      {==}
    case U32{WCon{False{}, WCon{True{}, +rest}}}:
      +R = Word.to_nat(30n, rest)
      %Equal.sym(Word(30n), Word.and(30n, rest, Word.zero(30n)), Word.zero(30n), Bits.and_zero(30n, rest)) : {U32{WCon{False{}, WCon{True{}, _}}} == c4(r4(2n+Nat.double(Nat.double(R)))) : U32}
      %Equal.sym(Nat, r4(2n+Nat.double(Nat.double(R))), 2n, r4.c2(R)) : {U32{WCon{False{}, WCon{True{}, Word.zero(30n)}}} == c4(_) : U32}
      {==}
    case U32{WCon{True{}, WCon{True{}, +rest}}}:
      +R = Word.to_nat(30n, rest)
      %Equal.sym(Word(30n), Word.and(30n, rest, Word.zero(30n)), Word.zero(30n), Bits.and_zero(30n, rest)) : {U32{WCon{True{}, WCon{True{}, _}}} == c4(r4(3n+Nat.double(Nat.double(R)))) : U32}
      %Equal.sym(Nat, r4(3n+Nat.double(Nat.double(R))), 3n, r4.c3(R)) : {U32{WCon{True{}, WCon{True{}, Word.zero(30n)}}} == c4(_) : U32}
      {==}

# The model of a packed array: a mirror tree of words. Writing byte b at
# position k ORs it into word q4(k), shifted by 8 r4(k), as put_byte does.
def M.put_at(+d: Nat, +t: Arr.D.BT, +q: Nat, +r: Nat, +b: U32) -> Arr.D.BT:
  Arr.AR.A.put(d, t, q, U32.or(Arr.AR.A.at(d, t, q), U32.shln(b, U32.to_nat(U32.shln(c4(r), 3n)))))

def M.put(+d: Nat, +t: Arr.D.BT, +k: Nat, +b: U32) -> Arr.D.BT:
  M.put_at(d, t, q4(k), r4(k), b)

# put_byte on an array mirrored by t, with room already there, is M.put
def put_byte.ok(+d: Nat, -a: Array<U32>, +t: Arr.D.BT, +ea: {a == Arr.AR.toArr(t) : Array<U32>}, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +cap: U32, +p: U32, +b: U32, hr: {U32.is_ge(cap, (((p + 1 : U32) >> 2n : U32) + 4 : U32)) == True{} : Bool}, +hi: {Nat.is_lt(U32.to_nat(U32.shrn(p, 2n)), Arr.AR.P2(d)) == True{} : Bool}) -> {Words.put_byte(Words.Sink{a, cap, p}, b) == Words.Sink{Arr.AR.toArr(M.put(d, t, U32.to_nat(p), b)), cap, (p + 1 : U32)} : Words.Sink}:
  +N = (((p + 1 : U32) >> 2n : U32) + 4 : U32)
  +Q = U32.shrn(p, 2n)
  +W = Arr.AR.A.at(d, t, U32.to_nat(Q))
  +V = U32.or(W, U32.shln(b, U32.to_nat(U32.shln(U32.and(p, 3), 3n))))
  %idx.q(p) : {Words.put_byte(Words.Sink{a, cap, p}, b) == Words.Sink{Arr.AR.toArr(Arr.AR.A.put(d, t, _, U32.or(Arr.AR.A.at(d, t, _), U32.shln(b, U32.to_nat(U32.shln(c4(r4(U32.to_nat(p))), 3n)))))), cap, (p + 1 : U32)} : Words.Sink}
  %idx.r(p) : {Words.put_byte(Words.Sink{a, cap, p}, b) == Words.Sink{Arr.AR.toArr(Arr.AR.A.put(d, t, U32.to_nat(Q), U32.or(W, U32.shln(b, U32.to_nat(U32.shln(_, 3n)))))), cap, (p + 1 : U32)} : Words.Sink}
  e1 = Equal.cong(Bool, Words.Sink, ok => Words.ob_byte_at(Words.ob_fit(Words.ensure(32n, a, cap, N, ok), p), b), U32.is_ge(cap, N), True{}, hr)
  e2 = Equal.cong(Array<U32> & U32, Words.Sink, r => Words.ob_or(r, cap, p, b), Array.get(U32, a, Q), (a, W), Arr.AR.get.ok(d, a, t, ea, h, hd, Q, hi))
  e3 = Equal.cong(Array<U32>, Words.Sink, x => Words.Sink{x, cap, (p + 1 : U32)}, Array.set(U32, a, Q, V), Arr.AR.toArr(Arr.AR.A.put(d, t, U32.to_nat(Q), V)), Arr.AR.set.ok(d, a, t, ea, h, hd, Q, V, hi))
  Equal.trans(Words.Sink, Words.put_byte(Words.Sink{a, cap, p}, b), Words.ob_or(Array.get(U32, a, Q), cap, p, b), Words.Sink{Arr.AR.toArr(Arr.AR.A.put(d, t, U32.to_nat(Q), V)), cap, (p + 1 : U32)}, e1,
    Equal.trans(Words.Sink, Words.ob_or(Array.get(U32, a, Q), cap, p, b), Words.Sink{Array.set(U32, a, Q, V), cap, (p + 1 : U32)}, Words.Sink{Arr.AR.toArr(Arr.AR.A.put(d, t, U32.to_nat(Q), V)), cap, (p + 1 : U32)}, e2, e3))

# a true Nat.is_eq is an equality
def eq.true(a: Nat, b: Nat, h: {Nat.is_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+y:
      Arr.C1.Bool.clash.ft({0n == 1n+y : Nat}, h)
    case 1n+x 0n:
      Arr.C1.Bool.clash.ft({1n+x == 0n : Nat}, h)
    case 1n+x 1n+y:
      Equal.cong(Nat, Nat, z => 1n+z, x, y, eq.true(x, y, h))

# two positions are equal when their words and their bytes are
def eq.qr(j: Nat, k: Nat) -> {Nat.is_eq(j, k) == Bool.and(Nat.is_eq(q4(j), q4(k)), Nat.is_eq(r4(j), r4(k))) : Bool}:
  match j k:
    case 0n 0n:
      {==}
    case 0n 1n:
      {==}
    case 0n 2n:
      {==}
    case 0n 3n:
      {==}
    case 0n 4n+y:
      {==}
    case 1n 0n:
      {==}
    case 1n 1n:
      {==}
    case 1n 2n:
      {==}
    case 1n 3n:
      {==}
    case 1n 4n+y:
      {==}
    case 2n 0n:
      {==}
    case 2n 1n:
      {==}
    case 2n 2n:
      {==}
    case 2n 3n:
      {==}
    case 2n 4n+y:
      {==}
    case 3n 0n:
      {==}
    case 3n 1n:
      {==}
    case 3n 2n:
      {==}
    case 3n 3n:
      {==}
    case 3n 4n+y:
      {==}
    case 4n+x 0n:
      {==}
    case 4n+x 1n:
      {==}
    case 4n+x 2n:
      {==}
    case 4n+x 3n:
      {==}
    case 4n+x 4n+y:
      eq.qr(x, y)

# Writing then reading a byte inside one word: OR b into byte rk of a word
# whose byte rk is zero, read byte rj. W.c on words in byte form (16 cases,
# generated); W.u on any word old whose byte rk reads as zero.
def W.c00(+o1: Word(8n), +o2: Word(8n), +o3: Word(8n), +B: Word(8n)) -> {U32.and(U32.shrn(U32.or(By.b4(Word.zero(8n), o1, o2, o3), U32.shln(By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.to_nat(U32.shln(c4(0n), 3n)))), U32.to_nat(U32.shln(c4(0n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(0n, 0n), By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.and(U32.shrn(By.b4(Word.zero(8n), o1, o2, o3), U32.to_nat(U32.shln(c4(0n), 3n))), 255)) : U32}:
  By.get_put_0_0(o1, o2, o3, B)

def W.u00(+old: U32, +b: U32, +B: Word(8n), hb: {b == By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)) : U32}, hz: {U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(0n), 3n))), 255) == 0 : U32}) -> {U32.and(U32.shrn(U32.or(old, U32.shln(b, U32.to_nat(U32.shln(c4(0n), 3n)))), U32.to_nat(U32.shln(c4(0n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(0n, 0n), b, U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(0n), 3n))), 255)) : U32}:
  +e_split = By.split(old)
  +g = By.get0(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old))
  hz2 = Equal.trans(U32, U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(0n), 3n))), 255), U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(0n), 3n))), 255), 0,
    Equal.sym(U32, U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(0n), 3n))), 255), U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(0n), 3n))), 255), Equal.cong(U32, U32, x => U32.and(U32.shrn(x, U32.to_nat(U32.shln(c4(0n), 3n))), 255), old, By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), e_split)), hz)
  e0 = Equal.trans(U32, By.b4(By.byte0(old), Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(0n), 3n))), 255), 0, Equal.sym(U32, U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(0n), 3n))), 255), By.b4(By.byte0(old), Word.zero(8n), Word.zero(8n), Word.zero(8n)), g), hz2)
  ez = Equal.trans(Word(8n), By.byte0(old), By.byte0(By.b4(By.byte0(old), Word.zero(8n), Word.zero(8n), Word.zero(8n))), Word.zero(8n), Equal.sym(Word(8n), By.byte0(By.b4(By.byte0(old), Word.zero(8n), Word.zero(8n), Word.zero(8n))), By.byte0(old), By.byte0_b4(By.byte0(old), Word.zero(8n), Word.zero(8n), Word.zero(8n))), Equal.cong(U32, Word(8n), x => By.byte0(x), By.b4(By.byte0(old), Word.zero(8n), Word.zero(8n), Word.zero(8n)), 0, e0))
  e_old = Equal.trans(U32, old, By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), By.b4(Word.zero(8n), By.byte1(old), By.byte2(old), By.byte3(old)), e_split, Equal.cong(Word(8n), U32, x => By.b4(x, By.byte1(old), By.byte2(old), By.byte3(old)), By.byte0(old), Word.zero(8n), ez))
  %Equal.sym(U32, old, By.b4(Word.zero(8n), By.byte1(old), By.byte2(old), By.byte3(old)), e_old) : {U32.and(U32.shrn(U32.or(_, U32.shln(b, U32.to_nat(U32.shln(c4(0n), 3n)))), U32.to_nat(U32.shln(c4(0n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(0n, 0n), b, U32.and(U32.shrn(_, U32.to_nat(U32.shln(c4(0n), 3n))), 255)) : U32}
  %Equal.sym(U32, b, By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), hb) : {U32.and(U32.shrn(U32.or(By.b4(Word.zero(8n), By.byte1(old), By.byte2(old), By.byte3(old)), U32.shln(_, U32.to_nat(U32.shln(c4(0n), 3n)))), U32.to_nat(U32.shln(c4(0n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(0n, 0n), _, U32.and(U32.shrn(By.b4(Word.zero(8n), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(0n), 3n))), 255)) : U32}
  W.c00(By.byte1(old), By.byte2(old), By.byte3(old), B)

def W.c01(+o1: Word(8n), +o2: Word(8n), +o3: Word(8n), +B: Word(8n)) -> {U32.and(U32.shrn(U32.or(By.b4(Word.zero(8n), o1, o2, o3), U32.shln(By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.to_nat(U32.shln(c4(0n), 3n)))), U32.to_nat(U32.shln(c4(1n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(1n, 0n), By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.and(U32.shrn(By.b4(Word.zero(8n), o1, o2, o3), U32.to_nat(U32.shln(c4(1n), 3n))), 255)) : U32}:
  Equal.trans(U32, U32.and(U32.shrn(U32.or(By.b4(Word.zero(8n), o1, o2, o3), U32.shln(By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.to_nat(U32.shln(c4(0n), 3n)))), U32.to_nat(U32.shln(c4(1n), 3n))), 255), By.b4(o1, Word.zero(8n), Word.zero(8n), Word.zero(8n)), Bool.pick(U32, Nat.is_eq(1n, 0n), By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.and(U32.shrn(By.b4(Word.zero(8n), o1, o2, o3), U32.to_nat(U32.shln(c4(1n), 3n))), 255)), By.get_put_0_1(o1, o2, o3, B), Equal.sym(U32, U32.and(U32.shrn(By.b4(Word.zero(8n), o1, o2, o3), U32.to_nat(U32.shln(c4(1n), 3n))), 255), By.b4(o1, Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.get1(Word.zero(8n), o1, o2, o3)))

def W.u01(+old: U32, +b: U32, +B: Word(8n), hb: {b == By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)) : U32}, hz: {U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(0n), 3n))), 255) == 0 : U32}) -> {U32.and(U32.shrn(U32.or(old, U32.shln(b, U32.to_nat(U32.shln(c4(0n), 3n)))), U32.to_nat(U32.shln(c4(1n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(1n, 0n), b, U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(1n), 3n))), 255)) : U32}:
  +e_split = By.split(old)
  +g = By.get0(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old))
  hz2 = Equal.trans(U32, U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(0n), 3n))), 255), U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(0n), 3n))), 255), 0,
    Equal.sym(U32, U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(0n), 3n))), 255), U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(0n), 3n))), 255), Equal.cong(U32, U32, x => U32.and(U32.shrn(x, U32.to_nat(U32.shln(c4(0n), 3n))), 255), old, By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), e_split)), hz)
  e0 = Equal.trans(U32, By.b4(By.byte0(old), Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(0n), 3n))), 255), 0, Equal.sym(U32, U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(0n), 3n))), 255), By.b4(By.byte0(old), Word.zero(8n), Word.zero(8n), Word.zero(8n)), g), hz2)
  ez = Equal.trans(Word(8n), By.byte0(old), By.byte0(By.b4(By.byte0(old), Word.zero(8n), Word.zero(8n), Word.zero(8n))), Word.zero(8n), Equal.sym(Word(8n), By.byte0(By.b4(By.byte0(old), Word.zero(8n), Word.zero(8n), Word.zero(8n))), By.byte0(old), By.byte0_b4(By.byte0(old), Word.zero(8n), Word.zero(8n), Word.zero(8n))), Equal.cong(U32, Word(8n), x => By.byte0(x), By.b4(By.byte0(old), Word.zero(8n), Word.zero(8n), Word.zero(8n)), 0, e0))
  e_old = Equal.trans(U32, old, By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), By.b4(Word.zero(8n), By.byte1(old), By.byte2(old), By.byte3(old)), e_split, Equal.cong(Word(8n), U32, x => By.b4(x, By.byte1(old), By.byte2(old), By.byte3(old)), By.byte0(old), Word.zero(8n), ez))
  %Equal.sym(U32, old, By.b4(Word.zero(8n), By.byte1(old), By.byte2(old), By.byte3(old)), e_old) : {U32.and(U32.shrn(U32.or(_, U32.shln(b, U32.to_nat(U32.shln(c4(0n), 3n)))), U32.to_nat(U32.shln(c4(1n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(1n, 0n), b, U32.and(U32.shrn(_, U32.to_nat(U32.shln(c4(1n), 3n))), 255)) : U32}
  %Equal.sym(U32, b, By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), hb) : {U32.and(U32.shrn(U32.or(By.b4(Word.zero(8n), By.byte1(old), By.byte2(old), By.byte3(old)), U32.shln(_, U32.to_nat(U32.shln(c4(0n), 3n)))), U32.to_nat(U32.shln(c4(1n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(1n, 0n), _, U32.and(U32.shrn(By.b4(Word.zero(8n), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(1n), 3n))), 255)) : U32}
  W.c01(By.byte1(old), By.byte2(old), By.byte3(old), B)

def W.c02(+o1: Word(8n), +o2: Word(8n), +o3: Word(8n), +B: Word(8n)) -> {U32.and(U32.shrn(U32.or(By.b4(Word.zero(8n), o1, o2, o3), U32.shln(By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.to_nat(U32.shln(c4(0n), 3n)))), U32.to_nat(U32.shln(c4(2n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(2n, 0n), By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.and(U32.shrn(By.b4(Word.zero(8n), o1, o2, o3), U32.to_nat(U32.shln(c4(2n), 3n))), 255)) : U32}:
  Equal.trans(U32, U32.and(U32.shrn(U32.or(By.b4(Word.zero(8n), o1, o2, o3), U32.shln(By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.to_nat(U32.shln(c4(0n), 3n)))), U32.to_nat(U32.shln(c4(2n), 3n))), 255), By.b4(o2, Word.zero(8n), Word.zero(8n), Word.zero(8n)), Bool.pick(U32, Nat.is_eq(2n, 0n), By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.and(U32.shrn(By.b4(Word.zero(8n), o1, o2, o3), U32.to_nat(U32.shln(c4(2n), 3n))), 255)), By.get_put_0_2(o1, o2, o3, B), Equal.sym(U32, U32.and(U32.shrn(By.b4(Word.zero(8n), o1, o2, o3), U32.to_nat(U32.shln(c4(2n), 3n))), 255), By.b4(o2, Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.get2(Word.zero(8n), o1, o2, o3)))

def W.u02(+old: U32, +b: U32, +B: Word(8n), hb: {b == By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)) : U32}, hz: {U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(0n), 3n))), 255) == 0 : U32}) -> {U32.and(U32.shrn(U32.or(old, U32.shln(b, U32.to_nat(U32.shln(c4(0n), 3n)))), U32.to_nat(U32.shln(c4(2n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(2n, 0n), b, U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(2n), 3n))), 255)) : U32}:
  +e_split = By.split(old)
  +g = By.get0(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old))
  hz2 = Equal.trans(U32, U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(0n), 3n))), 255), U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(0n), 3n))), 255), 0,
    Equal.sym(U32, U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(0n), 3n))), 255), U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(0n), 3n))), 255), Equal.cong(U32, U32, x => U32.and(U32.shrn(x, U32.to_nat(U32.shln(c4(0n), 3n))), 255), old, By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), e_split)), hz)
  e0 = Equal.trans(U32, By.b4(By.byte0(old), Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(0n), 3n))), 255), 0, Equal.sym(U32, U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(0n), 3n))), 255), By.b4(By.byte0(old), Word.zero(8n), Word.zero(8n), Word.zero(8n)), g), hz2)
  ez = Equal.trans(Word(8n), By.byte0(old), By.byte0(By.b4(By.byte0(old), Word.zero(8n), Word.zero(8n), Word.zero(8n))), Word.zero(8n), Equal.sym(Word(8n), By.byte0(By.b4(By.byte0(old), Word.zero(8n), Word.zero(8n), Word.zero(8n))), By.byte0(old), By.byte0_b4(By.byte0(old), Word.zero(8n), Word.zero(8n), Word.zero(8n))), Equal.cong(U32, Word(8n), x => By.byte0(x), By.b4(By.byte0(old), Word.zero(8n), Word.zero(8n), Word.zero(8n)), 0, e0))
  e_old = Equal.trans(U32, old, By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), By.b4(Word.zero(8n), By.byte1(old), By.byte2(old), By.byte3(old)), e_split, Equal.cong(Word(8n), U32, x => By.b4(x, By.byte1(old), By.byte2(old), By.byte3(old)), By.byte0(old), Word.zero(8n), ez))
  %Equal.sym(U32, old, By.b4(Word.zero(8n), By.byte1(old), By.byte2(old), By.byte3(old)), e_old) : {U32.and(U32.shrn(U32.or(_, U32.shln(b, U32.to_nat(U32.shln(c4(0n), 3n)))), U32.to_nat(U32.shln(c4(2n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(2n, 0n), b, U32.and(U32.shrn(_, U32.to_nat(U32.shln(c4(2n), 3n))), 255)) : U32}
  %Equal.sym(U32, b, By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), hb) : {U32.and(U32.shrn(U32.or(By.b4(Word.zero(8n), By.byte1(old), By.byte2(old), By.byte3(old)), U32.shln(_, U32.to_nat(U32.shln(c4(0n), 3n)))), U32.to_nat(U32.shln(c4(2n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(2n, 0n), _, U32.and(U32.shrn(By.b4(Word.zero(8n), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(2n), 3n))), 255)) : U32}
  W.c02(By.byte1(old), By.byte2(old), By.byte3(old), B)

def W.c03(+o1: Word(8n), +o2: Word(8n), +o3: Word(8n), +B: Word(8n)) -> {U32.and(U32.shrn(U32.or(By.b4(Word.zero(8n), o1, o2, o3), U32.shln(By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.to_nat(U32.shln(c4(0n), 3n)))), U32.to_nat(U32.shln(c4(3n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(3n, 0n), By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.and(U32.shrn(By.b4(Word.zero(8n), o1, o2, o3), U32.to_nat(U32.shln(c4(3n), 3n))), 255)) : U32}:
  Equal.trans(U32, U32.and(U32.shrn(U32.or(By.b4(Word.zero(8n), o1, o2, o3), U32.shln(By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.to_nat(U32.shln(c4(0n), 3n)))), U32.to_nat(U32.shln(c4(3n), 3n))), 255), By.b4(o3, Word.zero(8n), Word.zero(8n), Word.zero(8n)), Bool.pick(U32, Nat.is_eq(3n, 0n), By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.and(U32.shrn(By.b4(Word.zero(8n), o1, o2, o3), U32.to_nat(U32.shln(c4(3n), 3n))), 255)), By.get_put_0_3(o1, o2, o3, B), Equal.sym(U32, U32.and(U32.shrn(By.b4(Word.zero(8n), o1, o2, o3), U32.to_nat(U32.shln(c4(3n), 3n))), 255), By.b4(o3, Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.get3(Word.zero(8n), o1, o2, o3)))

def W.u03(+old: U32, +b: U32, +B: Word(8n), hb: {b == By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)) : U32}, hz: {U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(0n), 3n))), 255) == 0 : U32}) -> {U32.and(U32.shrn(U32.or(old, U32.shln(b, U32.to_nat(U32.shln(c4(0n), 3n)))), U32.to_nat(U32.shln(c4(3n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(3n, 0n), b, U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(3n), 3n))), 255)) : U32}:
  +e_split = By.split(old)
  +g = By.get0(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old))
  hz2 = Equal.trans(U32, U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(0n), 3n))), 255), U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(0n), 3n))), 255), 0,
    Equal.sym(U32, U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(0n), 3n))), 255), U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(0n), 3n))), 255), Equal.cong(U32, U32, x => U32.and(U32.shrn(x, U32.to_nat(U32.shln(c4(0n), 3n))), 255), old, By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), e_split)), hz)
  e0 = Equal.trans(U32, By.b4(By.byte0(old), Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(0n), 3n))), 255), 0, Equal.sym(U32, U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(0n), 3n))), 255), By.b4(By.byte0(old), Word.zero(8n), Word.zero(8n), Word.zero(8n)), g), hz2)
  ez = Equal.trans(Word(8n), By.byte0(old), By.byte0(By.b4(By.byte0(old), Word.zero(8n), Word.zero(8n), Word.zero(8n))), Word.zero(8n), Equal.sym(Word(8n), By.byte0(By.b4(By.byte0(old), Word.zero(8n), Word.zero(8n), Word.zero(8n))), By.byte0(old), By.byte0_b4(By.byte0(old), Word.zero(8n), Word.zero(8n), Word.zero(8n))), Equal.cong(U32, Word(8n), x => By.byte0(x), By.b4(By.byte0(old), Word.zero(8n), Word.zero(8n), Word.zero(8n)), 0, e0))
  e_old = Equal.trans(U32, old, By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), By.b4(Word.zero(8n), By.byte1(old), By.byte2(old), By.byte3(old)), e_split, Equal.cong(Word(8n), U32, x => By.b4(x, By.byte1(old), By.byte2(old), By.byte3(old)), By.byte0(old), Word.zero(8n), ez))
  %Equal.sym(U32, old, By.b4(Word.zero(8n), By.byte1(old), By.byte2(old), By.byte3(old)), e_old) : {U32.and(U32.shrn(U32.or(_, U32.shln(b, U32.to_nat(U32.shln(c4(0n), 3n)))), U32.to_nat(U32.shln(c4(3n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(3n, 0n), b, U32.and(U32.shrn(_, U32.to_nat(U32.shln(c4(3n), 3n))), 255)) : U32}
  %Equal.sym(U32, b, By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), hb) : {U32.and(U32.shrn(U32.or(By.b4(Word.zero(8n), By.byte1(old), By.byte2(old), By.byte3(old)), U32.shln(_, U32.to_nat(U32.shln(c4(0n), 3n)))), U32.to_nat(U32.shln(c4(3n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(3n, 0n), _, U32.and(U32.shrn(By.b4(Word.zero(8n), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(3n), 3n))), 255)) : U32}
  W.c03(By.byte1(old), By.byte2(old), By.byte3(old), B)

def W.c10(+o0: Word(8n), +o2: Word(8n), +o3: Word(8n), +B: Word(8n)) -> {U32.and(U32.shrn(U32.or(By.b4(o0, Word.zero(8n), o2, o3), U32.shln(By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.to_nat(U32.shln(c4(1n), 3n)))), U32.to_nat(U32.shln(c4(0n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(0n, 1n), By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.and(U32.shrn(By.b4(o0, Word.zero(8n), o2, o3), U32.to_nat(U32.shln(c4(0n), 3n))), 255)) : U32}:
  Equal.trans(U32, U32.and(U32.shrn(U32.or(By.b4(o0, Word.zero(8n), o2, o3), U32.shln(By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.to_nat(U32.shln(c4(1n), 3n)))), U32.to_nat(U32.shln(c4(0n), 3n))), 255), By.b4(o0, Word.zero(8n), Word.zero(8n), Word.zero(8n)), Bool.pick(U32, Nat.is_eq(0n, 1n), By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.and(U32.shrn(By.b4(o0, Word.zero(8n), o2, o3), U32.to_nat(U32.shln(c4(0n), 3n))), 255)), By.get_put_1_0(o0, o2, o3, B), Equal.sym(U32, U32.and(U32.shrn(By.b4(o0, Word.zero(8n), o2, o3), U32.to_nat(U32.shln(c4(0n), 3n))), 255), By.b4(o0, Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.get0(o0, Word.zero(8n), o2, o3)))

def W.u10(+old: U32, +b: U32, +B: Word(8n), hb: {b == By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)) : U32}, hz: {U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(1n), 3n))), 255) == 0 : U32}) -> {U32.and(U32.shrn(U32.or(old, U32.shln(b, U32.to_nat(U32.shln(c4(1n), 3n)))), U32.to_nat(U32.shln(c4(0n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(0n, 1n), b, U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(0n), 3n))), 255)) : U32}:
  +e_split = By.split(old)
  +g = By.get1(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old))
  hz2 = Equal.trans(U32, U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(1n), 3n))), 255), U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(1n), 3n))), 255), 0,
    Equal.sym(U32, U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(1n), 3n))), 255), U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(1n), 3n))), 255), Equal.cong(U32, U32, x => U32.and(U32.shrn(x, U32.to_nat(U32.shln(c4(1n), 3n))), 255), old, By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), e_split)), hz)
  e0 = Equal.trans(U32, By.b4(By.byte1(old), Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(1n), 3n))), 255), 0, Equal.sym(U32, U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(1n), 3n))), 255), By.b4(By.byte1(old), Word.zero(8n), Word.zero(8n), Word.zero(8n)), g), hz2)
  ez = Equal.trans(Word(8n), By.byte1(old), By.byte0(By.b4(By.byte1(old), Word.zero(8n), Word.zero(8n), Word.zero(8n))), Word.zero(8n), Equal.sym(Word(8n), By.byte0(By.b4(By.byte1(old), Word.zero(8n), Word.zero(8n), Word.zero(8n))), By.byte1(old), By.byte0_b4(By.byte1(old), Word.zero(8n), Word.zero(8n), Word.zero(8n))), Equal.cong(U32, Word(8n), x => By.byte0(x), By.b4(By.byte1(old), Word.zero(8n), Word.zero(8n), Word.zero(8n)), 0, e0))
  e_old = Equal.trans(U32, old, By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), By.b4(By.byte0(old), Word.zero(8n), By.byte2(old), By.byte3(old)), e_split, Equal.cong(Word(8n), U32, x => By.b4(By.byte0(old), x, By.byte2(old), By.byte3(old)), By.byte1(old), Word.zero(8n), ez))
  %Equal.sym(U32, old, By.b4(By.byte0(old), Word.zero(8n), By.byte2(old), By.byte3(old)), e_old) : {U32.and(U32.shrn(U32.or(_, U32.shln(b, U32.to_nat(U32.shln(c4(1n), 3n)))), U32.to_nat(U32.shln(c4(0n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(0n, 1n), b, U32.and(U32.shrn(_, U32.to_nat(U32.shln(c4(0n), 3n))), 255)) : U32}
  %Equal.sym(U32, b, By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), hb) : {U32.and(U32.shrn(U32.or(By.b4(By.byte0(old), Word.zero(8n), By.byte2(old), By.byte3(old)), U32.shln(_, U32.to_nat(U32.shln(c4(1n), 3n)))), U32.to_nat(U32.shln(c4(0n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(0n, 1n), _, U32.and(U32.shrn(By.b4(By.byte0(old), Word.zero(8n), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(0n), 3n))), 255)) : U32}
  W.c10(By.byte0(old), By.byte2(old), By.byte3(old), B)

def W.c11(+o0: Word(8n), +o2: Word(8n), +o3: Word(8n), +B: Word(8n)) -> {U32.and(U32.shrn(U32.or(By.b4(o0, Word.zero(8n), o2, o3), U32.shln(By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.to_nat(U32.shln(c4(1n), 3n)))), U32.to_nat(U32.shln(c4(1n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(1n, 1n), By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.and(U32.shrn(By.b4(o0, Word.zero(8n), o2, o3), U32.to_nat(U32.shln(c4(1n), 3n))), 255)) : U32}:
  By.get_put_1_1(o0, o2, o3, B)

def W.u11(+old: U32, +b: U32, +B: Word(8n), hb: {b == By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)) : U32}, hz: {U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(1n), 3n))), 255) == 0 : U32}) -> {U32.and(U32.shrn(U32.or(old, U32.shln(b, U32.to_nat(U32.shln(c4(1n), 3n)))), U32.to_nat(U32.shln(c4(1n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(1n, 1n), b, U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(1n), 3n))), 255)) : U32}:
  +e_split = By.split(old)
  +g = By.get1(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old))
  hz2 = Equal.trans(U32, U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(1n), 3n))), 255), U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(1n), 3n))), 255), 0,
    Equal.sym(U32, U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(1n), 3n))), 255), U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(1n), 3n))), 255), Equal.cong(U32, U32, x => U32.and(U32.shrn(x, U32.to_nat(U32.shln(c4(1n), 3n))), 255), old, By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), e_split)), hz)
  e0 = Equal.trans(U32, By.b4(By.byte1(old), Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(1n), 3n))), 255), 0, Equal.sym(U32, U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(1n), 3n))), 255), By.b4(By.byte1(old), Word.zero(8n), Word.zero(8n), Word.zero(8n)), g), hz2)
  ez = Equal.trans(Word(8n), By.byte1(old), By.byte0(By.b4(By.byte1(old), Word.zero(8n), Word.zero(8n), Word.zero(8n))), Word.zero(8n), Equal.sym(Word(8n), By.byte0(By.b4(By.byte1(old), Word.zero(8n), Word.zero(8n), Word.zero(8n))), By.byte1(old), By.byte0_b4(By.byte1(old), Word.zero(8n), Word.zero(8n), Word.zero(8n))), Equal.cong(U32, Word(8n), x => By.byte0(x), By.b4(By.byte1(old), Word.zero(8n), Word.zero(8n), Word.zero(8n)), 0, e0))
  e_old = Equal.trans(U32, old, By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), By.b4(By.byte0(old), Word.zero(8n), By.byte2(old), By.byte3(old)), e_split, Equal.cong(Word(8n), U32, x => By.b4(By.byte0(old), x, By.byte2(old), By.byte3(old)), By.byte1(old), Word.zero(8n), ez))
  %Equal.sym(U32, old, By.b4(By.byte0(old), Word.zero(8n), By.byte2(old), By.byte3(old)), e_old) : {U32.and(U32.shrn(U32.or(_, U32.shln(b, U32.to_nat(U32.shln(c4(1n), 3n)))), U32.to_nat(U32.shln(c4(1n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(1n, 1n), b, U32.and(U32.shrn(_, U32.to_nat(U32.shln(c4(1n), 3n))), 255)) : U32}
  %Equal.sym(U32, b, By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), hb) : {U32.and(U32.shrn(U32.or(By.b4(By.byte0(old), Word.zero(8n), By.byte2(old), By.byte3(old)), U32.shln(_, U32.to_nat(U32.shln(c4(1n), 3n)))), U32.to_nat(U32.shln(c4(1n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(1n, 1n), _, U32.and(U32.shrn(By.b4(By.byte0(old), Word.zero(8n), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(1n), 3n))), 255)) : U32}
  W.c11(By.byte0(old), By.byte2(old), By.byte3(old), B)

def W.c12(+o0: Word(8n), +o2: Word(8n), +o3: Word(8n), +B: Word(8n)) -> {U32.and(U32.shrn(U32.or(By.b4(o0, Word.zero(8n), o2, o3), U32.shln(By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.to_nat(U32.shln(c4(1n), 3n)))), U32.to_nat(U32.shln(c4(2n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(2n, 1n), By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.and(U32.shrn(By.b4(o0, Word.zero(8n), o2, o3), U32.to_nat(U32.shln(c4(2n), 3n))), 255)) : U32}:
  Equal.trans(U32, U32.and(U32.shrn(U32.or(By.b4(o0, Word.zero(8n), o2, o3), U32.shln(By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.to_nat(U32.shln(c4(1n), 3n)))), U32.to_nat(U32.shln(c4(2n), 3n))), 255), By.b4(o2, Word.zero(8n), Word.zero(8n), Word.zero(8n)), Bool.pick(U32, Nat.is_eq(2n, 1n), By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.and(U32.shrn(By.b4(o0, Word.zero(8n), o2, o3), U32.to_nat(U32.shln(c4(2n), 3n))), 255)), By.get_put_1_2(o0, o2, o3, B), Equal.sym(U32, U32.and(U32.shrn(By.b4(o0, Word.zero(8n), o2, o3), U32.to_nat(U32.shln(c4(2n), 3n))), 255), By.b4(o2, Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.get2(o0, Word.zero(8n), o2, o3)))

def W.u12(+old: U32, +b: U32, +B: Word(8n), hb: {b == By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)) : U32}, hz: {U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(1n), 3n))), 255) == 0 : U32}) -> {U32.and(U32.shrn(U32.or(old, U32.shln(b, U32.to_nat(U32.shln(c4(1n), 3n)))), U32.to_nat(U32.shln(c4(2n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(2n, 1n), b, U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(2n), 3n))), 255)) : U32}:
  +e_split = By.split(old)
  +g = By.get1(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old))
  hz2 = Equal.trans(U32, U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(1n), 3n))), 255), U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(1n), 3n))), 255), 0,
    Equal.sym(U32, U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(1n), 3n))), 255), U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(1n), 3n))), 255), Equal.cong(U32, U32, x => U32.and(U32.shrn(x, U32.to_nat(U32.shln(c4(1n), 3n))), 255), old, By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), e_split)), hz)
  e0 = Equal.trans(U32, By.b4(By.byte1(old), Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(1n), 3n))), 255), 0, Equal.sym(U32, U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(1n), 3n))), 255), By.b4(By.byte1(old), Word.zero(8n), Word.zero(8n), Word.zero(8n)), g), hz2)
  ez = Equal.trans(Word(8n), By.byte1(old), By.byte0(By.b4(By.byte1(old), Word.zero(8n), Word.zero(8n), Word.zero(8n))), Word.zero(8n), Equal.sym(Word(8n), By.byte0(By.b4(By.byte1(old), Word.zero(8n), Word.zero(8n), Word.zero(8n))), By.byte1(old), By.byte0_b4(By.byte1(old), Word.zero(8n), Word.zero(8n), Word.zero(8n))), Equal.cong(U32, Word(8n), x => By.byte0(x), By.b4(By.byte1(old), Word.zero(8n), Word.zero(8n), Word.zero(8n)), 0, e0))
  e_old = Equal.trans(U32, old, By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), By.b4(By.byte0(old), Word.zero(8n), By.byte2(old), By.byte3(old)), e_split, Equal.cong(Word(8n), U32, x => By.b4(By.byte0(old), x, By.byte2(old), By.byte3(old)), By.byte1(old), Word.zero(8n), ez))
  %Equal.sym(U32, old, By.b4(By.byte0(old), Word.zero(8n), By.byte2(old), By.byte3(old)), e_old) : {U32.and(U32.shrn(U32.or(_, U32.shln(b, U32.to_nat(U32.shln(c4(1n), 3n)))), U32.to_nat(U32.shln(c4(2n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(2n, 1n), b, U32.and(U32.shrn(_, U32.to_nat(U32.shln(c4(2n), 3n))), 255)) : U32}
  %Equal.sym(U32, b, By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), hb) : {U32.and(U32.shrn(U32.or(By.b4(By.byte0(old), Word.zero(8n), By.byte2(old), By.byte3(old)), U32.shln(_, U32.to_nat(U32.shln(c4(1n), 3n)))), U32.to_nat(U32.shln(c4(2n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(2n, 1n), _, U32.and(U32.shrn(By.b4(By.byte0(old), Word.zero(8n), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(2n), 3n))), 255)) : U32}
  W.c12(By.byte0(old), By.byte2(old), By.byte3(old), B)

def W.c13(+o0: Word(8n), +o2: Word(8n), +o3: Word(8n), +B: Word(8n)) -> {U32.and(U32.shrn(U32.or(By.b4(o0, Word.zero(8n), o2, o3), U32.shln(By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.to_nat(U32.shln(c4(1n), 3n)))), U32.to_nat(U32.shln(c4(3n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(3n, 1n), By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.and(U32.shrn(By.b4(o0, Word.zero(8n), o2, o3), U32.to_nat(U32.shln(c4(3n), 3n))), 255)) : U32}:
  Equal.trans(U32, U32.and(U32.shrn(U32.or(By.b4(o0, Word.zero(8n), o2, o3), U32.shln(By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.to_nat(U32.shln(c4(1n), 3n)))), U32.to_nat(U32.shln(c4(3n), 3n))), 255), By.b4(o3, Word.zero(8n), Word.zero(8n), Word.zero(8n)), Bool.pick(U32, Nat.is_eq(3n, 1n), By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.and(U32.shrn(By.b4(o0, Word.zero(8n), o2, o3), U32.to_nat(U32.shln(c4(3n), 3n))), 255)), By.get_put_1_3(o0, o2, o3, B), Equal.sym(U32, U32.and(U32.shrn(By.b4(o0, Word.zero(8n), o2, o3), U32.to_nat(U32.shln(c4(3n), 3n))), 255), By.b4(o3, Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.get3(o0, Word.zero(8n), o2, o3)))

def W.u13(+old: U32, +b: U32, +B: Word(8n), hb: {b == By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)) : U32}, hz: {U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(1n), 3n))), 255) == 0 : U32}) -> {U32.and(U32.shrn(U32.or(old, U32.shln(b, U32.to_nat(U32.shln(c4(1n), 3n)))), U32.to_nat(U32.shln(c4(3n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(3n, 1n), b, U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(3n), 3n))), 255)) : U32}:
  +e_split = By.split(old)
  +g = By.get1(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old))
  hz2 = Equal.trans(U32, U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(1n), 3n))), 255), U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(1n), 3n))), 255), 0,
    Equal.sym(U32, U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(1n), 3n))), 255), U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(1n), 3n))), 255), Equal.cong(U32, U32, x => U32.and(U32.shrn(x, U32.to_nat(U32.shln(c4(1n), 3n))), 255), old, By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), e_split)), hz)
  e0 = Equal.trans(U32, By.b4(By.byte1(old), Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(1n), 3n))), 255), 0, Equal.sym(U32, U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(1n), 3n))), 255), By.b4(By.byte1(old), Word.zero(8n), Word.zero(8n), Word.zero(8n)), g), hz2)
  ez = Equal.trans(Word(8n), By.byte1(old), By.byte0(By.b4(By.byte1(old), Word.zero(8n), Word.zero(8n), Word.zero(8n))), Word.zero(8n), Equal.sym(Word(8n), By.byte0(By.b4(By.byte1(old), Word.zero(8n), Word.zero(8n), Word.zero(8n))), By.byte1(old), By.byte0_b4(By.byte1(old), Word.zero(8n), Word.zero(8n), Word.zero(8n))), Equal.cong(U32, Word(8n), x => By.byte0(x), By.b4(By.byte1(old), Word.zero(8n), Word.zero(8n), Word.zero(8n)), 0, e0))
  e_old = Equal.trans(U32, old, By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), By.b4(By.byte0(old), Word.zero(8n), By.byte2(old), By.byte3(old)), e_split, Equal.cong(Word(8n), U32, x => By.b4(By.byte0(old), x, By.byte2(old), By.byte3(old)), By.byte1(old), Word.zero(8n), ez))
  %Equal.sym(U32, old, By.b4(By.byte0(old), Word.zero(8n), By.byte2(old), By.byte3(old)), e_old) : {U32.and(U32.shrn(U32.or(_, U32.shln(b, U32.to_nat(U32.shln(c4(1n), 3n)))), U32.to_nat(U32.shln(c4(3n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(3n, 1n), b, U32.and(U32.shrn(_, U32.to_nat(U32.shln(c4(3n), 3n))), 255)) : U32}
  %Equal.sym(U32, b, By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), hb) : {U32.and(U32.shrn(U32.or(By.b4(By.byte0(old), Word.zero(8n), By.byte2(old), By.byte3(old)), U32.shln(_, U32.to_nat(U32.shln(c4(1n), 3n)))), U32.to_nat(U32.shln(c4(3n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(3n, 1n), _, U32.and(U32.shrn(By.b4(By.byte0(old), Word.zero(8n), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(3n), 3n))), 255)) : U32}
  W.c13(By.byte0(old), By.byte2(old), By.byte3(old), B)

def W.c20(+o0: Word(8n), +o1: Word(8n), +o3: Word(8n), +B: Word(8n)) -> {U32.and(U32.shrn(U32.or(By.b4(o0, o1, Word.zero(8n), o3), U32.shln(By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.to_nat(U32.shln(c4(2n), 3n)))), U32.to_nat(U32.shln(c4(0n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(0n, 2n), By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.and(U32.shrn(By.b4(o0, o1, Word.zero(8n), o3), U32.to_nat(U32.shln(c4(0n), 3n))), 255)) : U32}:
  Equal.trans(U32, U32.and(U32.shrn(U32.or(By.b4(o0, o1, Word.zero(8n), o3), U32.shln(By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.to_nat(U32.shln(c4(2n), 3n)))), U32.to_nat(U32.shln(c4(0n), 3n))), 255), By.b4(o0, Word.zero(8n), Word.zero(8n), Word.zero(8n)), Bool.pick(U32, Nat.is_eq(0n, 2n), By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.and(U32.shrn(By.b4(o0, o1, Word.zero(8n), o3), U32.to_nat(U32.shln(c4(0n), 3n))), 255)), By.get_put_2_0(o0, o1, o3, B), Equal.sym(U32, U32.and(U32.shrn(By.b4(o0, o1, Word.zero(8n), o3), U32.to_nat(U32.shln(c4(0n), 3n))), 255), By.b4(o0, Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.get0(o0, o1, Word.zero(8n), o3)))

def W.u20(+old: U32, +b: U32, +B: Word(8n), hb: {b == By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)) : U32}, hz: {U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(2n), 3n))), 255) == 0 : U32}) -> {U32.and(U32.shrn(U32.or(old, U32.shln(b, U32.to_nat(U32.shln(c4(2n), 3n)))), U32.to_nat(U32.shln(c4(0n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(0n, 2n), b, U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(0n), 3n))), 255)) : U32}:
  +e_split = By.split(old)
  +g = By.get2(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old))
  hz2 = Equal.trans(U32, U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(2n), 3n))), 255), U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(2n), 3n))), 255), 0,
    Equal.sym(U32, U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(2n), 3n))), 255), U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(2n), 3n))), 255), Equal.cong(U32, U32, x => U32.and(U32.shrn(x, U32.to_nat(U32.shln(c4(2n), 3n))), 255), old, By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), e_split)), hz)
  e0 = Equal.trans(U32, By.b4(By.byte2(old), Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(2n), 3n))), 255), 0, Equal.sym(U32, U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(2n), 3n))), 255), By.b4(By.byte2(old), Word.zero(8n), Word.zero(8n), Word.zero(8n)), g), hz2)
  ez = Equal.trans(Word(8n), By.byte2(old), By.byte0(By.b4(By.byte2(old), Word.zero(8n), Word.zero(8n), Word.zero(8n))), Word.zero(8n), Equal.sym(Word(8n), By.byte0(By.b4(By.byte2(old), Word.zero(8n), Word.zero(8n), Word.zero(8n))), By.byte2(old), By.byte0_b4(By.byte2(old), Word.zero(8n), Word.zero(8n), Word.zero(8n))), Equal.cong(U32, Word(8n), x => By.byte0(x), By.b4(By.byte2(old), Word.zero(8n), Word.zero(8n), Word.zero(8n)), 0, e0))
  e_old = Equal.trans(U32, old, By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), By.b4(By.byte0(old), By.byte1(old), Word.zero(8n), By.byte3(old)), e_split, Equal.cong(Word(8n), U32, x => By.b4(By.byte0(old), By.byte1(old), x, By.byte3(old)), By.byte2(old), Word.zero(8n), ez))
  %Equal.sym(U32, old, By.b4(By.byte0(old), By.byte1(old), Word.zero(8n), By.byte3(old)), e_old) : {U32.and(U32.shrn(U32.or(_, U32.shln(b, U32.to_nat(U32.shln(c4(2n), 3n)))), U32.to_nat(U32.shln(c4(0n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(0n, 2n), b, U32.and(U32.shrn(_, U32.to_nat(U32.shln(c4(0n), 3n))), 255)) : U32}
  %Equal.sym(U32, b, By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), hb) : {U32.and(U32.shrn(U32.or(By.b4(By.byte0(old), By.byte1(old), Word.zero(8n), By.byte3(old)), U32.shln(_, U32.to_nat(U32.shln(c4(2n), 3n)))), U32.to_nat(U32.shln(c4(0n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(0n, 2n), _, U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), Word.zero(8n), By.byte3(old)), U32.to_nat(U32.shln(c4(0n), 3n))), 255)) : U32}
  W.c20(By.byte0(old), By.byte1(old), By.byte3(old), B)

def W.c21(+o0: Word(8n), +o1: Word(8n), +o3: Word(8n), +B: Word(8n)) -> {U32.and(U32.shrn(U32.or(By.b4(o0, o1, Word.zero(8n), o3), U32.shln(By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.to_nat(U32.shln(c4(2n), 3n)))), U32.to_nat(U32.shln(c4(1n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(1n, 2n), By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.and(U32.shrn(By.b4(o0, o1, Word.zero(8n), o3), U32.to_nat(U32.shln(c4(1n), 3n))), 255)) : U32}:
  Equal.trans(U32, U32.and(U32.shrn(U32.or(By.b4(o0, o1, Word.zero(8n), o3), U32.shln(By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.to_nat(U32.shln(c4(2n), 3n)))), U32.to_nat(U32.shln(c4(1n), 3n))), 255), By.b4(o1, Word.zero(8n), Word.zero(8n), Word.zero(8n)), Bool.pick(U32, Nat.is_eq(1n, 2n), By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.and(U32.shrn(By.b4(o0, o1, Word.zero(8n), o3), U32.to_nat(U32.shln(c4(1n), 3n))), 255)), By.get_put_2_1(o0, o1, o3, B), Equal.sym(U32, U32.and(U32.shrn(By.b4(o0, o1, Word.zero(8n), o3), U32.to_nat(U32.shln(c4(1n), 3n))), 255), By.b4(o1, Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.get1(o0, o1, Word.zero(8n), o3)))

def W.u21(+old: U32, +b: U32, +B: Word(8n), hb: {b == By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)) : U32}, hz: {U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(2n), 3n))), 255) == 0 : U32}) -> {U32.and(U32.shrn(U32.or(old, U32.shln(b, U32.to_nat(U32.shln(c4(2n), 3n)))), U32.to_nat(U32.shln(c4(1n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(1n, 2n), b, U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(1n), 3n))), 255)) : U32}:
  +e_split = By.split(old)
  +g = By.get2(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old))
  hz2 = Equal.trans(U32, U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(2n), 3n))), 255), U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(2n), 3n))), 255), 0,
    Equal.sym(U32, U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(2n), 3n))), 255), U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(2n), 3n))), 255), Equal.cong(U32, U32, x => U32.and(U32.shrn(x, U32.to_nat(U32.shln(c4(2n), 3n))), 255), old, By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), e_split)), hz)
  e0 = Equal.trans(U32, By.b4(By.byte2(old), Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(2n), 3n))), 255), 0, Equal.sym(U32, U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(2n), 3n))), 255), By.b4(By.byte2(old), Word.zero(8n), Word.zero(8n), Word.zero(8n)), g), hz2)
  ez = Equal.trans(Word(8n), By.byte2(old), By.byte0(By.b4(By.byte2(old), Word.zero(8n), Word.zero(8n), Word.zero(8n))), Word.zero(8n), Equal.sym(Word(8n), By.byte0(By.b4(By.byte2(old), Word.zero(8n), Word.zero(8n), Word.zero(8n))), By.byte2(old), By.byte0_b4(By.byte2(old), Word.zero(8n), Word.zero(8n), Word.zero(8n))), Equal.cong(U32, Word(8n), x => By.byte0(x), By.b4(By.byte2(old), Word.zero(8n), Word.zero(8n), Word.zero(8n)), 0, e0))
  e_old = Equal.trans(U32, old, By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), By.b4(By.byte0(old), By.byte1(old), Word.zero(8n), By.byte3(old)), e_split, Equal.cong(Word(8n), U32, x => By.b4(By.byte0(old), By.byte1(old), x, By.byte3(old)), By.byte2(old), Word.zero(8n), ez))
  %Equal.sym(U32, old, By.b4(By.byte0(old), By.byte1(old), Word.zero(8n), By.byte3(old)), e_old) : {U32.and(U32.shrn(U32.or(_, U32.shln(b, U32.to_nat(U32.shln(c4(2n), 3n)))), U32.to_nat(U32.shln(c4(1n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(1n, 2n), b, U32.and(U32.shrn(_, U32.to_nat(U32.shln(c4(1n), 3n))), 255)) : U32}
  %Equal.sym(U32, b, By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), hb) : {U32.and(U32.shrn(U32.or(By.b4(By.byte0(old), By.byte1(old), Word.zero(8n), By.byte3(old)), U32.shln(_, U32.to_nat(U32.shln(c4(2n), 3n)))), U32.to_nat(U32.shln(c4(1n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(1n, 2n), _, U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), Word.zero(8n), By.byte3(old)), U32.to_nat(U32.shln(c4(1n), 3n))), 255)) : U32}
  W.c21(By.byte0(old), By.byte1(old), By.byte3(old), B)

def W.c22(+o0: Word(8n), +o1: Word(8n), +o3: Word(8n), +B: Word(8n)) -> {U32.and(U32.shrn(U32.or(By.b4(o0, o1, Word.zero(8n), o3), U32.shln(By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.to_nat(U32.shln(c4(2n), 3n)))), U32.to_nat(U32.shln(c4(2n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(2n, 2n), By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.and(U32.shrn(By.b4(o0, o1, Word.zero(8n), o3), U32.to_nat(U32.shln(c4(2n), 3n))), 255)) : U32}:
  By.get_put_2_2(o0, o1, o3, B)

def W.u22(+old: U32, +b: U32, +B: Word(8n), hb: {b == By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)) : U32}, hz: {U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(2n), 3n))), 255) == 0 : U32}) -> {U32.and(U32.shrn(U32.or(old, U32.shln(b, U32.to_nat(U32.shln(c4(2n), 3n)))), U32.to_nat(U32.shln(c4(2n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(2n, 2n), b, U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(2n), 3n))), 255)) : U32}:
  +e_split = By.split(old)
  +g = By.get2(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old))
  hz2 = Equal.trans(U32, U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(2n), 3n))), 255), U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(2n), 3n))), 255), 0,
    Equal.sym(U32, U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(2n), 3n))), 255), U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(2n), 3n))), 255), Equal.cong(U32, U32, x => U32.and(U32.shrn(x, U32.to_nat(U32.shln(c4(2n), 3n))), 255), old, By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), e_split)), hz)
  e0 = Equal.trans(U32, By.b4(By.byte2(old), Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(2n), 3n))), 255), 0, Equal.sym(U32, U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(2n), 3n))), 255), By.b4(By.byte2(old), Word.zero(8n), Word.zero(8n), Word.zero(8n)), g), hz2)
  ez = Equal.trans(Word(8n), By.byte2(old), By.byte0(By.b4(By.byte2(old), Word.zero(8n), Word.zero(8n), Word.zero(8n))), Word.zero(8n), Equal.sym(Word(8n), By.byte0(By.b4(By.byte2(old), Word.zero(8n), Word.zero(8n), Word.zero(8n))), By.byte2(old), By.byte0_b4(By.byte2(old), Word.zero(8n), Word.zero(8n), Word.zero(8n))), Equal.cong(U32, Word(8n), x => By.byte0(x), By.b4(By.byte2(old), Word.zero(8n), Word.zero(8n), Word.zero(8n)), 0, e0))
  e_old = Equal.trans(U32, old, By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), By.b4(By.byte0(old), By.byte1(old), Word.zero(8n), By.byte3(old)), e_split, Equal.cong(Word(8n), U32, x => By.b4(By.byte0(old), By.byte1(old), x, By.byte3(old)), By.byte2(old), Word.zero(8n), ez))
  %Equal.sym(U32, old, By.b4(By.byte0(old), By.byte1(old), Word.zero(8n), By.byte3(old)), e_old) : {U32.and(U32.shrn(U32.or(_, U32.shln(b, U32.to_nat(U32.shln(c4(2n), 3n)))), U32.to_nat(U32.shln(c4(2n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(2n, 2n), b, U32.and(U32.shrn(_, U32.to_nat(U32.shln(c4(2n), 3n))), 255)) : U32}
  %Equal.sym(U32, b, By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), hb) : {U32.and(U32.shrn(U32.or(By.b4(By.byte0(old), By.byte1(old), Word.zero(8n), By.byte3(old)), U32.shln(_, U32.to_nat(U32.shln(c4(2n), 3n)))), U32.to_nat(U32.shln(c4(2n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(2n, 2n), _, U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), Word.zero(8n), By.byte3(old)), U32.to_nat(U32.shln(c4(2n), 3n))), 255)) : U32}
  W.c22(By.byte0(old), By.byte1(old), By.byte3(old), B)

def W.c23(+o0: Word(8n), +o1: Word(8n), +o3: Word(8n), +B: Word(8n)) -> {U32.and(U32.shrn(U32.or(By.b4(o0, o1, Word.zero(8n), o3), U32.shln(By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.to_nat(U32.shln(c4(2n), 3n)))), U32.to_nat(U32.shln(c4(3n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(3n, 2n), By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.and(U32.shrn(By.b4(o0, o1, Word.zero(8n), o3), U32.to_nat(U32.shln(c4(3n), 3n))), 255)) : U32}:
  Equal.trans(U32, U32.and(U32.shrn(U32.or(By.b4(o0, o1, Word.zero(8n), o3), U32.shln(By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.to_nat(U32.shln(c4(2n), 3n)))), U32.to_nat(U32.shln(c4(3n), 3n))), 255), By.b4(o3, Word.zero(8n), Word.zero(8n), Word.zero(8n)), Bool.pick(U32, Nat.is_eq(3n, 2n), By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.and(U32.shrn(By.b4(o0, o1, Word.zero(8n), o3), U32.to_nat(U32.shln(c4(3n), 3n))), 255)), By.get_put_2_3(o0, o1, o3, B), Equal.sym(U32, U32.and(U32.shrn(By.b4(o0, o1, Word.zero(8n), o3), U32.to_nat(U32.shln(c4(3n), 3n))), 255), By.b4(o3, Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.get3(o0, o1, Word.zero(8n), o3)))

def W.u23(+old: U32, +b: U32, +B: Word(8n), hb: {b == By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)) : U32}, hz: {U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(2n), 3n))), 255) == 0 : U32}) -> {U32.and(U32.shrn(U32.or(old, U32.shln(b, U32.to_nat(U32.shln(c4(2n), 3n)))), U32.to_nat(U32.shln(c4(3n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(3n, 2n), b, U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(3n), 3n))), 255)) : U32}:
  +e_split = By.split(old)
  +g = By.get2(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old))
  hz2 = Equal.trans(U32, U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(2n), 3n))), 255), U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(2n), 3n))), 255), 0,
    Equal.sym(U32, U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(2n), 3n))), 255), U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(2n), 3n))), 255), Equal.cong(U32, U32, x => U32.and(U32.shrn(x, U32.to_nat(U32.shln(c4(2n), 3n))), 255), old, By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), e_split)), hz)
  e0 = Equal.trans(U32, By.b4(By.byte2(old), Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(2n), 3n))), 255), 0, Equal.sym(U32, U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(2n), 3n))), 255), By.b4(By.byte2(old), Word.zero(8n), Word.zero(8n), Word.zero(8n)), g), hz2)
  ez = Equal.trans(Word(8n), By.byte2(old), By.byte0(By.b4(By.byte2(old), Word.zero(8n), Word.zero(8n), Word.zero(8n))), Word.zero(8n), Equal.sym(Word(8n), By.byte0(By.b4(By.byte2(old), Word.zero(8n), Word.zero(8n), Word.zero(8n))), By.byte2(old), By.byte0_b4(By.byte2(old), Word.zero(8n), Word.zero(8n), Word.zero(8n))), Equal.cong(U32, Word(8n), x => By.byte0(x), By.b4(By.byte2(old), Word.zero(8n), Word.zero(8n), Word.zero(8n)), 0, e0))
  e_old = Equal.trans(U32, old, By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), By.b4(By.byte0(old), By.byte1(old), Word.zero(8n), By.byte3(old)), e_split, Equal.cong(Word(8n), U32, x => By.b4(By.byte0(old), By.byte1(old), x, By.byte3(old)), By.byte2(old), Word.zero(8n), ez))
  %Equal.sym(U32, old, By.b4(By.byte0(old), By.byte1(old), Word.zero(8n), By.byte3(old)), e_old) : {U32.and(U32.shrn(U32.or(_, U32.shln(b, U32.to_nat(U32.shln(c4(2n), 3n)))), U32.to_nat(U32.shln(c4(3n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(3n, 2n), b, U32.and(U32.shrn(_, U32.to_nat(U32.shln(c4(3n), 3n))), 255)) : U32}
  %Equal.sym(U32, b, By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), hb) : {U32.and(U32.shrn(U32.or(By.b4(By.byte0(old), By.byte1(old), Word.zero(8n), By.byte3(old)), U32.shln(_, U32.to_nat(U32.shln(c4(2n), 3n)))), U32.to_nat(U32.shln(c4(3n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(3n, 2n), _, U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), Word.zero(8n), By.byte3(old)), U32.to_nat(U32.shln(c4(3n), 3n))), 255)) : U32}
  W.c23(By.byte0(old), By.byte1(old), By.byte3(old), B)

def W.c30(+o0: Word(8n), +o1: Word(8n), +o2: Word(8n), +B: Word(8n)) -> {U32.and(U32.shrn(U32.or(By.b4(o0, o1, o2, Word.zero(8n)), U32.shln(By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.to_nat(U32.shln(c4(3n), 3n)))), U32.to_nat(U32.shln(c4(0n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(0n, 3n), By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.and(U32.shrn(By.b4(o0, o1, o2, Word.zero(8n)), U32.to_nat(U32.shln(c4(0n), 3n))), 255)) : U32}:
  Equal.trans(U32, U32.and(U32.shrn(U32.or(By.b4(o0, o1, o2, Word.zero(8n)), U32.shln(By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.to_nat(U32.shln(c4(3n), 3n)))), U32.to_nat(U32.shln(c4(0n), 3n))), 255), By.b4(o0, Word.zero(8n), Word.zero(8n), Word.zero(8n)), Bool.pick(U32, Nat.is_eq(0n, 3n), By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.and(U32.shrn(By.b4(o0, o1, o2, Word.zero(8n)), U32.to_nat(U32.shln(c4(0n), 3n))), 255)), By.get_put_3_0(o0, o1, o2, B), Equal.sym(U32, U32.and(U32.shrn(By.b4(o0, o1, o2, Word.zero(8n)), U32.to_nat(U32.shln(c4(0n), 3n))), 255), By.b4(o0, Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.get0(o0, o1, o2, Word.zero(8n))))

def W.u30(+old: U32, +b: U32, +B: Word(8n), hb: {b == By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)) : U32}, hz: {U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(3n), 3n))), 255) == 0 : U32}) -> {U32.and(U32.shrn(U32.or(old, U32.shln(b, U32.to_nat(U32.shln(c4(3n), 3n)))), U32.to_nat(U32.shln(c4(0n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(0n, 3n), b, U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(0n), 3n))), 255)) : U32}:
  +e_split = By.split(old)
  +g = By.get3(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old))
  hz2 = Equal.trans(U32, U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(3n), 3n))), 255), U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(3n), 3n))), 255), 0,
    Equal.sym(U32, U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(3n), 3n))), 255), U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(3n), 3n))), 255), Equal.cong(U32, U32, x => U32.and(U32.shrn(x, U32.to_nat(U32.shln(c4(3n), 3n))), 255), old, By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), e_split)), hz)
  e0 = Equal.trans(U32, By.b4(By.byte3(old), Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(3n), 3n))), 255), 0, Equal.sym(U32, U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(3n), 3n))), 255), By.b4(By.byte3(old), Word.zero(8n), Word.zero(8n), Word.zero(8n)), g), hz2)
  ez = Equal.trans(Word(8n), By.byte3(old), By.byte0(By.b4(By.byte3(old), Word.zero(8n), Word.zero(8n), Word.zero(8n))), Word.zero(8n), Equal.sym(Word(8n), By.byte0(By.b4(By.byte3(old), Word.zero(8n), Word.zero(8n), Word.zero(8n))), By.byte3(old), By.byte0_b4(By.byte3(old), Word.zero(8n), Word.zero(8n), Word.zero(8n))), Equal.cong(U32, Word(8n), x => By.byte0(x), By.b4(By.byte3(old), Word.zero(8n), Word.zero(8n), Word.zero(8n)), 0, e0))
  e_old = Equal.trans(U32, old, By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), By.b4(By.byte0(old), By.byte1(old), By.byte2(old), Word.zero(8n)), e_split, Equal.cong(Word(8n), U32, x => By.b4(By.byte0(old), By.byte1(old), By.byte2(old), x), By.byte3(old), Word.zero(8n), ez))
  %Equal.sym(U32, old, By.b4(By.byte0(old), By.byte1(old), By.byte2(old), Word.zero(8n)), e_old) : {U32.and(U32.shrn(U32.or(_, U32.shln(b, U32.to_nat(U32.shln(c4(3n), 3n)))), U32.to_nat(U32.shln(c4(0n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(0n, 3n), b, U32.and(U32.shrn(_, U32.to_nat(U32.shln(c4(0n), 3n))), 255)) : U32}
  %Equal.sym(U32, b, By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), hb) : {U32.and(U32.shrn(U32.or(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), Word.zero(8n)), U32.shln(_, U32.to_nat(U32.shln(c4(3n), 3n)))), U32.to_nat(U32.shln(c4(0n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(0n, 3n), _, U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), Word.zero(8n)), U32.to_nat(U32.shln(c4(0n), 3n))), 255)) : U32}
  W.c30(By.byte0(old), By.byte1(old), By.byte2(old), B)

def W.c31(+o0: Word(8n), +o1: Word(8n), +o2: Word(8n), +B: Word(8n)) -> {U32.and(U32.shrn(U32.or(By.b4(o0, o1, o2, Word.zero(8n)), U32.shln(By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.to_nat(U32.shln(c4(3n), 3n)))), U32.to_nat(U32.shln(c4(1n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(1n, 3n), By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.and(U32.shrn(By.b4(o0, o1, o2, Word.zero(8n)), U32.to_nat(U32.shln(c4(1n), 3n))), 255)) : U32}:
  Equal.trans(U32, U32.and(U32.shrn(U32.or(By.b4(o0, o1, o2, Word.zero(8n)), U32.shln(By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.to_nat(U32.shln(c4(3n), 3n)))), U32.to_nat(U32.shln(c4(1n), 3n))), 255), By.b4(o1, Word.zero(8n), Word.zero(8n), Word.zero(8n)), Bool.pick(U32, Nat.is_eq(1n, 3n), By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.and(U32.shrn(By.b4(o0, o1, o2, Word.zero(8n)), U32.to_nat(U32.shln(c4(1n), 3n))), 255)), By.get_put_3_1(o0, o1, o2, B), Equal.sym(U32, U32.and(U32.shrn(By.b4(o0, o1, o2, Word.zero(8n)), U32.to_nat(U32.shln(c4(1n), 3n))), 255), By.b4(o1, Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.get1(o0, o1, o2, Word.zero(8n))))

def W.u31(+old: U32, +b: U32, +B: Word(8n), hb: {b == By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)) : U32}, hz: {U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(3n), 3n))), 255) == 0 : U32}) -> {U32.and(U32.shrn(U32.or(old, U32.shln(b, U32.to_nat(U32.shln(c4(3n), 3n)))), U32.to_nat(U32.shln(c4(1n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(1n, 3n), b, U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(1n), 3n))), 255)) : U32}:
  +e_split = By.split(old)
  +g = By.get3(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old))
  hz2 = Equal.trans(U32, U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(3n), 3n))), 255), U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(3n), 3n))), 255), 0,
    Equal.sym(U32, U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(3n), 3n))), 255), U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(3n), 3n))), 255), Equal.cong(U32, U32, x => U32.and(U32.shrn(x, U32.to_nat(U32.shln(c4(3n), 3n))), 255), old, By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), e_split)), hz)
  e0 = Equal.trans(U32, By.b4(By.byte3(old), Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(3n), 3n))), 255), 0, Equal.sym(U32, U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(3n), 3n))), 255), By.b4(By.byte3(old), Word.zero(8n), Word.zero(8n), Word.zero(8n)), g), hz2)
  ez = Equal.trans(Word(8n), By.byte3(old), By.byte0(By.b4(By.byte3(old), Word.zero(8n), Word.zero(8n), Word.zero(8n))), Word.zero(8n), Equal.sym(Word(8n), By.byte0(By.b4(By.byte3(old), Word.zero(8n), Word.zero(8n), Word.zero(8n))), By.byte3(old), By.byte0_b4(By.byte3(old), Word.zero(8n), Word.zero(8n), Word.zero(8n))), Equal.cong(U32, Word(8n), x => By.byte0(x), By.b4(By.byte3(old), Word.zero(8n), Word.zero(8n), Word.zero(8n)), 0, e0))
  e_old = Equal.trans(U32, old, By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), By.b4(By.byte0(old), By.byte1(old), By.byte2(old), Word.zero(8n)), e_split, Equal.cong(Word(8n), U32, x => By.b4(By.byte0(old), By.byte1(old), By.byte2(old), x), By.byte3(old), Word.zero(8n), ez))
  %Equal.sym(U32, old, By.b4(By.byte0(old), By.byte1(old), By.byte2(old), Word.zero(8n)), e_old) : {U32.and(U32.shrn(U32.or(_, U32.shln(b, U32.to_nat(U32.shln(c4(3n), 3n)))), U32.to_nat(U32.shln(c4(1n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(1n, 3n), b, U32.and(U32.shrn(_, U32.to_nat(U32.shln(c4(1n), 3n))), 255)) : U32}
  %Equal.sym(U32, b, By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), hb) : {U32.and(U32.shrn(U32.or(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), Word.zero(8n)), U32.shln(_, U32.to_nat(U32.shln(c4(3n), 3n)))), U32.to_nat(U32.shln(c4(1n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(1n, 3n), _, U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), Word.zero(8n)), U32.to_nat(U32.shln(c4(1n), 3n))), 255)) : U32}
  W.c31(By.byte0(old), By.byte1(old), By.byte2(old), B)

def W.c32(+o0: Word(8n), +o1: Word(8n), +o2: Word(8n), +B: Word(8n)) -> {U32.and(U32.shrn(U32.or(By.b4(o0, o1, o2, Word.zero(8n)), U32.shln(By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.to_nat(U32.shln(c4(3n), 3n)))), U32.to_nat(U32.shln(c4(2n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(2n, 3n), By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.and(U32.shrn(By.b4(o0, o1, o2, Word.zero(8n)), U32.to_nat(U32.shln(c4(2n), 3n))), 255)) : U32}:
  Equal.trans(U32, U32.and(U32.shrn(U32.or(By.b4(o0, o1, o2, Word.zero(8n)), U32.shln(By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.to_nat(U32.shln(c4(3n), 3n)))), U32.to_nat(U32.shln(c4(2n), 3n))), 255), By.b4(o2, Word.zero(8n), Word.zero(8n), Word.zero(8n)), Bool.pick(U32, Nat.is_eq(2n, 3n), By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.and(U32.shrn(By.b4(o0, o1, o2, Word.zero(8n)), U32.to_nat(U32.shln(c4(2n), 3n))), 255)), By.get_put_3_2(o0, o1, o2, B), Equal.sym(U32, U32.and(U32.shrn(By.b4(o0, o1, o2, Word.zero(8n)), U32.to_nat(U32.shln(c4(2n), 3n))), 255), By.b4(o2, Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.get2(o0, o1, o2, Word.zero(8n))))

def W.u32(+old: U32, +b: U32, +B: Word(8n), hb: {b == By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)) : U32}, hz: {U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(3n), 3n))), 255) == 0 : U32}) -> {U32.and(U32.shrn(U32.or(old, U32.shln(b, U32.to_nat(U32.shln(c4(3n), 3n)))), U32.to_nat(U32.shln(c4(2n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(2n, 3n), b, U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(2n), 3n))), 255)) : U32}:
  +e_split = By.split(old)
  +g = By.get3(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old))
  hz2 = Equal.trans(U32, U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(3n), 3n))), 255), U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(3n), 3n))), 255), 0,
    Equal.sym(U32, U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(3n), 3n))), 255), U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(3n), 3n))), 255), Equal.cong(U32, U32, x => U32.and(U32.shrn(x, U32.to_nat(U32.shln(c4(3n), 3n))), 255), old, By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), e_split)), hz)
  e0 = Equal.trans(U32, By.b4(By.byte3(old), Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(3n), 3n))), 255), 0, Equal.sym(U32, U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(3n), 3n))), 255), By.b4(By.byte3(old), Word.zero(8n), Word.zero(8n), Word.zero(8n)), g), hz2)
  ez = Equal.trans(Word(8n), By.byte3(old), By.byte0(By.b4(By.byte3(old), Word.zero(8n), Word.zero(8n), Word.zero(8n))), Word.zero(8n), Equal.sym(Word(8n), By.byte0(By.b4(By.byte3(old), Word.zero(8n), Word.zero(8n), Word.zero(8n))), By.byte3(old), By.byte0_b4(By.byte3(old), Word.zero(8n), Word.zero(8n), Word.zero(8n))), Equal.cong(U32, Word(8n), x => By.byte0(x), By.b4(By.byte3(old), Word.zero(8n), Word.zero(8n), Word.zero(8n)), 0, e0))
  e_old = Equal.trans(U32, old, By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), By.b4(By.byte0(old), By.byte1(old), By.byte2(old), Word.zero(8n)), e_split, Equal.cong(Word(8n), U32, x => By.b4(By.byte0(old), By.byte1(old), By.byte2(old), x), By.byte3(old), Word.zero(8n), ez))
  %Equal.sym(U32, old, By.b4(By.byte0(old), By.byte1(old), By.byte2(old), Word.zero(8n)), e_old) : {U32.and(U32.shrn(U32.or(_, U32.shln(b, U32.to_nat(U32.shln(c4(3n), 3n)))), U32.to_nat(U32.shln(c4(2n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(2n, 3n), b, U32.and(U32.shrn(_, U32.to_nat(U32.shln(c4(2n), 3n))), 255)) : U32}
  %Equal.sym(U32, b, By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), hb) : {U32.and(U32.shrn(U32.or(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), Word.zero(8n)), U32.shln(_, U32.to_nat(U32.shln(c4(3n), 3n)))), U32.to_nat(U32.shln(c4(2n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(2n, 3n), _, U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), Word.zero(8n)), U32.to_nat(U32.shln(c4(2n), 3n))), 255)) : U32}
  W.c32(By.byte0(old), By.byte1(old), By.byte2(old), B)

def W.c33(+o0: Word(8n), +o1: Word(8n), +o2: Word(8n), +B: Word(8n)) -> {U32.and(U32.shrn(U32.or(By.b4(o0, o1, o2, Word.zero(8n)), U32.shln(By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.to_nat(U32.shln(c4(3n), 3n)))), U32.to_nat(U32.shln(c4(3n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(3n, 3n), By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.and(U32.shrn(By.b4(o0, o1, o2, Word.zero(8n)), U32.to_nat(U32.shln(c4(3n), 3n))), 255)) : U32}:
  By.get_put_3_3(o0, o1, o2, B)

def W.u33(+old: U32, +b: U32, +B: Word(8n), hb: {b == By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)) : U32}, hz: {U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(3n), 3n))), 255) == 0 : U32}) -> {U32.and(U32.shrn(U32.or(old, U32.shln(b, U32.to_nat(U32.shln(c4(3n), 3n)))), U32.to_nat(U32.shln(c4(3n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(3n, 3n), b, U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(3n), 3n))), 255)) : U32}:
  +e_split = By.split(old)
  +g = By.get3(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old))
  hz2 = Equal.trans(U32, U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(3n), 3n))), 255), U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(3n), 3n))), 255), 0,
    Equal.sym(U32, U32.and(U32.shrn(old, U32.to_nat(U32.shln(c4(3n), 3n))), 255), U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(3n), 3n))), 255), Equal.cong(U32, U32, x => U32.and(U32.shrn(x, U32.to_nat(U32.shln(c4(3n), 3n))), 255), old, By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), e_split)), hz)
  e0 = Equal.trans(U32, By.b4(By.byte3(old), Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(3n), 3n))), 255), 0, Equal.sym(U32, U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), U32.to_nat(U32.shln(c4(3n), 3n))), 255), By.b4(By.byte3(old), Word.zero(8n), Word.zero(8n), Word.zero(8n)), g), hz2)
  ez = Equal.trans(Word(8n), By.byte3(old), By.byte0(By.b4(By.byte3(old), Word.zero(8n), Word.zero(8n), Word.zero(8n))), Word.zero(8n), Equal.sym(Word(8n), By.byte0(By.b4(By.byte3(old), Word.zero(8n), Word.zero(8n), Word.zero(8n))), By.byte3(old), By.byte0_b4(By.byte3(old), Word.zero(8n), Word.zero(8n), Word.zero(8n))), Equal.cong(U32, Word(8n), x => By.byte0(x), By.b4(By.byte3(old), Word.zero(8n), Word.zero(8n), Word.zero(8n)), 0, e0))
  e_old = Equal.trans(U32, old, By.b4(By.byte0(old), By.byte1(old), By.byte2(old), By.byte3(old)), By.b4(By.byte0(old), By.byte1(old), By.byte2(old), Word.zero(8n)), e_split, Equal.cong(Word(8n), U32, x => By.b4(By.byte0(old), By.byte1(old), By.byte2(old), x), By.byte3(old), Word.zero(8n), ez))
  %Equal.sym(U32, old, By.b4(By.byte0(old), By.byte1(old), By.byte2(old), Word.zero(8n)), e_old) : {U32.and(U32.shrn(U32.or(_, U32.shln(b, U32.to_nat(U32.shln(c4(3n), 3n)))), U32.to_nat(U32.shln(c4(3n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(3n, 3n), b, U32.and(U32.shrn(_, U32.to_nat(U32.shln(c4(3n), 3n))), 255)) : U32}
  %Equal.sym(U32, b, By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)), hb) : {U32.and(U32.shrn(U32.or(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), Word.zero(8n)), U32.shln(_, U32.to_nat(U32.shln(c4(3n), 3n)))), U32.to_nat(U32.shln(c4(3n), 3n))), 255) == Bool.pick(U32, Nat.is_eq(3n, 3n), _, U32.and(U32.shrn(By.b4(By.byte0(old), By.byte1(old), By.byte2(old), Word.zero(8n)), U32.to_nat(U32.shln(c4(3n), 3n))), 255)) : U32}
  W.c33(By.byte0(old), By.byte1(old), By.byte2(old), B)

# reading byte r of word q, and byte k
def M.byte_at(+d: Nat, +t: Arr.D.BT, +q: Nat, +r: Nat) -> U32:
  U32.and(U32.shrn(Arr.AR.A.at(d, t, q), U32.to_nat(U32.shln(c4(r), 3n))), 255)

def M.byte(+d: Nat, +t: Arr.D.BT, +k: Nat) -> U32:
  M.byte_at(d, t, q4(k), r4(k))

def r4.lt(k: Nat) -> {Nat.is_lt(r4(k), 4n) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n+x:
      r4.lt(x)

def lt0(x: Nat) -> {Nat.is_lt(x, 0n) == False{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+y:
      {==}

# no x makes 4 + x below 4
def lt4.no(-A: Type, x: Nat, h: {Nat.is_lt(4n+x, 4n) == True{} : Bool}) -> A:
  Arr.C1.Bool.clash.ft(A, Equal.trans(Bool, False{}, Nat.is_lt(x, 0n), True{}, Equal.sym(Bool, Nat.is_lt(x, 0n), False{}, lt0(x)), h))

def eq.refl(k: Nat) -> {Nat.is_eq(k, k) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+x:
      eq.refl(x)

# a byte written into another word leaves this one
def RP.other(+d: Nat, +t: Arr.D.BT, +qk: Nat, +rk: Nat, +qj: Nat, +rj: Nat, +b: U32, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hk: {Nat.is_lt(qk, Arr.AR.P2(d)) == True{} : Bool}, +hj: {Nat.is_lt(qj, Arr.AR.P2(d)) == True{} : Bool}, +ne: {Nat.is_eq(qj, qk) == False{} : Bool}) -> {M.byte_at(d, M.put_at(d, t, qk, rk, b), qj, rj) == M.byte_at(d, t, qj, rj) : U32}:
  +w = U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(rk), 3n))))
  Equal.cong(U32, U32, x => U32.and(U32.shrn(x, U32.to_nat(U32.shln(c4(rj), 3n))), 255), Arr.AR.A.at(d, Arr.AR.A.put(d, t, qk, w), qj), Arr.AR.A.at(d, t, qj), Arr.AR.at.put.other(d, t, qk, qj, w, h, hk, hj, ne))

# a byte written into this word, whose byte rk was zero
def RP.same(+d: Nat, +t: Arr.D.BT, +qk: Nat, +rk: Nat, +rj: Nat, +b: U32, +B: Word(8n), +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hb: {b == By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)) : U32}, +hz: {M.byte_at(d, t, qk, rk) == 0 : U32}, hrk: {Nat.is_lt(rk, 4n) == True{} : Bool}, hrj: {Nat.is_lt(rj, 4n) == True{} : Bool}) -> {M.byte_at(d, M.put_at(d, t, qk, rk, b), qk, rj) == Bool.pick(U32, Nat.is_eq(rj, rk), b, M.byte_at(d, t, qk, rj)) : U32}:
  match rk rj:
    case 0n 0n:
      Equal.trans(U32, M.byte_at(d, M.put_at(d, t, qk, 0n, b), qk, 0n), U32.and(U32.shrn(U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(0n), 3n)))), U32.to_nat(U32.shln(c4(0n), 3n))), 255), Bool.pick(U32, Nat.is_eq(0n, 0n), b, M.byte_at(d, t, qk, 0n)),
        Equal.cong(U32, U32, x => U32.and(U32.shrn(x, U32.to_nat(U32.shln(c4(0n), 3n))), 255), Arr.AR.A.at(d, Arr.AR.A.put(d, t, qk, U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(0n), 3n))))), qk), U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(0n), 3n)))), Arr.AR.at.put.same(d, t, qk, U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(0n), 3n)))), h)),
        W.u00(Arr.AR.A.at(d, t, qk), b, B, hb, hz))
    case 0n 1n:
      Equal.trans(U32, M.byte_at(d, M.put_at(d, t, qk, 0n, b), qk, 1n), U32.and(U32.shrn(U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(0n), 3n)))), U32.to_nat(U32.shln(c4(1n), 3n))), 255), Bool.pick(U32, Nat.is_eq(1n, 0n), b, M.byte_at(d, t, qk, 1n)),
        Equal.cong(U32, U32, x => U32.and(U32.shrn(x, U32.to_nat(U32.shln(c4(1n), 3n))), 255), Arr.AR.A.at(d, Arr.AR.A.put(d, t, qk, U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(0n), 3n))))), qk), U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(0n), 3n)))), Arr.AR.at.put.same(d, t, qk, U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(0n), 3n)))), h)),
        W.u01(Arr.AR.A.at(d, t, qk), b, B, hb, hz))
    case 0n 2n:
      Equal.trans(U32, M.byte_at(d, M.put_at(d, t, qk, 0n, b), qk, 2n), U32.and(U32.shrn(U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(0n), 3n)))), U32.to_nat(U32.shln(c4(2n), 3n))), 255), Bool.pick(U32, Nat.is_eq(2n, 0n), b, M.byte_at(d, t, qk, 2n)),
        Equal.cong(U32, U32, x => U32.and(U32.shrn(x, U32.to_nat(U32.shln(c4(2n), 3n))), 255), Arr.AR.A.at(d, Arr.AR.A.put(d, t, qk, U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(0n), 3n))))), qk), U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(0n), 3n)))), Arr.AR.at.put.same(d, t, qk, U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(0n), 3n)))), h)),
        W.u02(Arr.AR.A.at(d, t, qk), b, B, hb, hz))
    case 0n 3n:
      Equal.trans(U32, M.byte_at(d, M.put_at(d, t, qk, 0n, b), qk, 3n), U32.and(U32.shrn(U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(0n), 3n)))), U32.to_nat(U32.shln(c4(3n), 3n))), 255), Bool.pick(U32, Nat.is_eq(3n, 0n), b, M.byte_at(d, t, qk, 3n)),
        Equal.cong(U32, U32, x => U32.and(U32.shrn(x, U32.to_nat(U32.shln(c4(3n), 3n))), 255), Arr.AR.A.at(d, Arr.AR.A.put(d, t, qk, U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(0n), 3n))))), qk), U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(0n), 3n)))), Arr.AR.at.put.same(d, t, qk, U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(0n), 3n)))), h)),
        W.u03(Arr.AR.A.at(d, t, qk), b, B, hb, hz))
    case 0n 4n+x:
      lt4.no({M.byte_at(d, M.put_at(d, t, qk, 0n, b), qk, 4n+x) == Bool.pick(U32, Nat.is_eq(4n+x, 0n), b, M.byte_at(d, t, qk, 4n+x)) : U32}, x, hrj)
    case 1n 0n:
      Equal.trans(U32, M.byte_at(d, M.put_at(d, t, qk, 1n, b), qk, 0n), U32.and(U32.shrn(U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(1n), 3n)))), U32.to_nat(U32.shln(c4(0n), 3n))), 255), Bool.pick(U32, Nat.is_eq(0n, 1n), b, M.byte_at(d, t, qk, 0n)),
        Equal.cong(U32, U32, x => U32.and(U32.shrn(x, U32.to_nat(U32.shln(c4(0n), 3n))), 255), Arr.AR.A.at(d, Arr.AR.A.put(d, t, qk, U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(1n), 3n))))), qk), U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(1n), 3n)))), Arr.AR.at.put.same(d, t, qk, U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(1n), 3n)))), h)),
        W.u10(Arr.AR.A.at(d, t, qk), b, B, hb, hz))
    case 1n 1n:
      Equal.trans(U32, M.byte_at(d, M.put_at(d, t, qk, 1n, b), qk, 1n), U32.and(U32.shrn(U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(1n), 3n)))), U32.to_nat(U32.shln(c4(1n), 3n))), 255), Bool.pick(U32, Nat.is_eq(1n, 1n), b, M.byte_at(d, t, qk, 1n)),
        Equal.cong(U32, U32, x => U32.and(U32.shrn(x, U32.to_nat(U32.shln(c4(1n), 3n))), 255), Arr.AR.A.at(d, Arr.AR.A.put(d, t, qk, U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(1n), 3n))))), qk), U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(1n), 3n)))), Arr.AR.at.put.same(d, t, qk, U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(1n), 3n)))), h)),
        W.u11(Arr.AR.A.at(d, t, qk), b, B, hb, hz))
    case 1n 2n:
      Equal.trans(U32, M.byte_at(d, M.put_at(d, t, qk, 1n, b), qk, 2n), U32.and(U32.shrn(U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(1n), 3n)))), U32.to_nat(U32.shln(c4(2n), 3n))), 255), Bool.pick(U32, Nat.is_eq(2n, 1n), b, M.byte_at(d, t, qk, 2n)),
        Equal.cong(U32, U32, x => U32.and(U32.shrn(x, U32.to_nat(U32.shln(c4(2n), 3n))), 255), Arr.AR.A.at(d, Arr.AR.A.put(d, t, qk, U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(1n), 3n))))), qk), U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(1n), 3n)))), Arr.AR.at.put.same(d, t, qk, U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(1n), 3n)))), h)),
        W.u12(Arr.AR.A.at(d, t, qk), b, B, hb, hz))
    case 1n 3n:
      Equal.trans(U32, M.byte_at(d, M.put_at(d, t, qk, 1n, b), qk, 3n), U32.and(U32.shrn(U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(1n), 3n)))), U32.to_nat(U32.shln(c4(3n), 3n))), 255), Bool.pick(U32, Nat.is_eq(3n, 1n), b, M.byte_at(d, t, qk, 3n)),
        Equal.cong(U32, U32, x => U32.and(U32.shrn(x, U32.to_nat(U32.shln(c4(3n), 3n))), 255), Arr.AR.A.at(d, Arr.AR.A.put(d, t, qk, U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(1n), 3n))))), qk), U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(1n), 3n)))), Arr.AR.at.put.same(d, t, qk, U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(1n), 3n)))), h)),
        W.u13(Arr.AR.A.at(d, t, qk), b, B, hb, hz))
    case 1n 4n+x:
      lt4.no({M.byte_at(d, M.put_at(d, t, qk, 1n, b), qk, 4n+x) == Bool.pick(U32, Nat.is_eq(4n+x, 1n), b, M.byte_at(d, t, qk, 4n+x)) : U32}, x, hrj)
    case 2n 0n:
      Equal.trans(U32, M.byte_at(d, M.put_at(d, t, qk, 2n, b), qk, 0n), U32.and(U32.shrn(U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(2n), 3n)))), U32.to_nat(U32.shln(c4(0n), 3n))), 255), Bool.pick(U32, Nat.is_eq(0n, 2n), b, M.byte_at(d, t, qk, 0n)),
        Equal.cong(U32, U32, x => U32.and(U32.shrn(x, U32.to_nat(U32.shln(c4(0n), 3n))), 255), Arr.AR.A.at(d, Arr.AR.A.put(d, t, qk, U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(2n), 3n))))), qk), U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(2n), 3n)))), Arr.AR.at.put.same(d, t, qk, U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(2n), 3n)))), h)),
        W.u20(Arr.AR.A.at(d, t, qk), b, B, hb, hz))
    case 2n 1n:
      Equal.trans(U32, M.byte_at(d, M.put_at(d, t, qk, 2n, b), qk, 1n), U32.and(U32.shrn(U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(2n), 3n)))), U32.to_nat(U32.shln(c4(1n), 3n))), 255), Bool.pick(U32, Nat.is_eq(1n, 2n), b, M.byte_at(d, t, qk, 1n)),
        Equal.cong(U32, U32, x => U32.and(U32.shrn(x, U32.to_nat(U32.shln(c4(1n), 3n))), 255), Arr.AR.A.at(d, Arr.AR.A.put(d, t, qk, U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(2n), 3n))))), qk), U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(2n), 3n)))), Arr.AR.at.put.same(d, t, qk, U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(2n), 3n)))), h)),
        W.u21(Arr.AR.A.at(d, t, qk), b, B, hb, hz))
    case 2n 2n:
      Equal.trans(U32, M.byte_at(d, M.put_at(d, t, qk, 2n, b), qk, 2n), U32.and(U32.shrn(U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(2n), 3n)))), U32.to_nat(U32.shln(c4(2n), 3n))), 255), Bool.pick(U32, Nat.is_eq(2n, 2n), b, M.byte_at(d, t, qk, 2n)),
        Equal.cong(U32, U32, x => U32.and(U32.shrn(x, U32.to_nat(U32.shln(c4(2n), 3n))), 255), Arr.AR.A.at(d, Arr.AR.A.put(d, t, qk, U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(2n), 3n))))), qk), U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(2n), 3n)))), Arr.AR.at.put.same(d, t, qk, U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(2n), 3n)))), h)),
        W.u22(Arr.AR.A.at(d, t, qk), b, B, hb, hz))
    case 2n 3n:
      Equal.trans(U32, M.byte_at(d, M.put_at(d, t, qk, 2n, b), qk, 3n), U32.and(U32.shrn(U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(2n), 3n)))), U32.to_nat(U32.shln(c4(3n), 3n))), 255), Bool.pick(U32, Nat.is_eq(3n, 2n), b, M.byte_at(d, t, qk, 3n)),
        Equal.cong(U32, U32, x => U32.and(U32.shrn(x, U32.to_nat(U32.shln(c4(3n), 3n))), 255), Arr.AR.A.at(d, Arr.AR.A.put(d, t, qk, U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(2n), 3n))))), qk), U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(2n), 3n)))), Arr.AR.at.put.same(d, t, qk, U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(2n), 3n)))), h)),
        W.u23(Arr.AR.A.at(d, t, qk), b, B, hb, hz))
    case 2n 4n+x:
      lt4.no({M.byte_at(d, M.put_at(d, t, qk, 2n, b), qk, 4n+x) == Bool.pick(U32, Nat.is_eq(4n+x, 2n), b, M.byte_at(d, t, qk, 4n+x)) : U32}, x, hrj)
    case 3n 0n:
      Equal.trans(U32, M.byte_at(d, M.put_at(d, t, qk, 3n, b), qk, 0n), U32.and(U32.shrn(U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(3n), 3n)))), U32.to_nat(U32.shln(c4(0n), 3n))), 255), Bool.pick(U32, Nat.is_eq(0n, 3n), b, M.byte_at(d, t, qk, 0n)),
        Equal.cong(U32, U32, x => U32.and(U32.shrn(x, U32.to_nat(U32.shln(c4(0n), 3n))), 255), Arr.AR.A.at(d, Arr.AR.A.put(d, t, qk, U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(3n), 3n))))), qk), U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(3n), 3n)))), Arr.AR.at.put.same(d, t, qk, U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(3n), 3n)))), h)),
        W.u30(Arr.AR.A.at(d, t, qk), b, B, hb, hz))
    case 3n 1n:
      Equal.trans(U32, M.byte_at(d, M.put_at(d, t, qk, 3n, b), qk, 1n), U32.and(U32.shrn(U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(3n), 3n)))), U32.to_nat(U32.shln(c4(1n), 3n))), 255), Bool.pick(U32, Nat.is_eq(1n, 3n), b, M.byte_at(d, t, qk, 1n)),
        Equal.cong(U32, U32, x => U32.and(U32.shrn(x, U32.to_nat(U32.shln(c4(1n), 3n))), 255), Arr.AR.A.at(d, Arr.AR.A.put(d, t, qk, U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(3n), 3n))))), qk), U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(3n), 3n)))), Arr.AR.at.put.same(d, t, qk, U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(3n), 3n)))), h)),
        W.u31(Arr.AR.A.at(d, t, qk), b, B, hb, hz))
    case 3n 2n:
      Equal.trans(U32, M.byte_at(d, M.put_at(d, t, qk, 3n, b), qk, 2n), U32.and(U32.shrn(U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(3n), 3n)))), U32.to_nat(U32.shln(c4(2n), 3n))), 255), Bool.pick(U32, Nat.is_eq(2n, 3n), b, M.byte_at(d, t, qk, 2n)),
        Equal.cong(U32, U32, x => U32.and(U32.shrn(x, U32.to_nat(U32.shln(c4(2n), 3n))), 255), Arr.AR.A.at(d, Arr.AR.A.put(d, t, qk, U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(3n), 3n))))), qk), U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(3n), 3n)))), Arr.AR.at.put.same(d, t, qk, U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(3n), 3n)))), h)),
        W.u32(Arr.AR.A.at(d, t, qk), b, B, hb, hz))
    case 3n 3n:
      Equal.trans(U32, M.byte_at(d, M.put_at(d, t, qk, 3n, b), qk, 3n), U32.and(U32.shrn(U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(3n), 3n)))), U32.to_nat(U32.shln(c4(3n), 3n))), 255), Bool.pick(U32, Nat.is_eq(3n, 3n), b, M.byte_at(d, t, qk, 3n)),
        Equal.cong(U32, U32, x => U32.and(U32.shrn(x, U32.to_nat(U32.shln(c4(3n), 3n))), 255), Arr.AR.A.at(d, Arr.AR.A.put(d, t, qk, U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(3n), 3n))))), qk), U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(3n), 3n)))), Arr.AR.at.put.same(d, t, qk, U32.or(Arr.AR.A.at(d, t, qk), U32.shln(b, U32.to_nat(U32.shln(c4(3n), 3n)))), h)),
        W.u33(Arr.AR.A.at(d, t, qk), b, B, hb, hz))
    case 3n 4n+x:
      lt4.no({M.byte_at(d, M.put_at(d, t, qk, 3n, b), qk, 4n+x) == Bool.pick(U32, Nat.is_eq(4n+x, 3n), b, M.byte_at(d, t, qk, 4n+x)) : U32}, x, hrj)
    case 4n+x rj:
      lt4.no({M.byte_at(d, M.put_at(d, t, qk, 4n+x, b), qk, rj) == Bool.pick(U32, Nat.is_eq(rj, 4n+x), b, M.byte_at(d, t, qk, rj)) : U32}, x, hrk)

# read after write at byte positions: the byte written at k, any other
# position as it was (when the target byte was zero)
def RP.go(+d: Nat, +t: Arr.D.BT, +k: Nat, +j: Nat, +b: U32, +B: Word(8n), +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hk: {Nat.is_lt(q4(k), Arr.AR.P2(d)) == True{} : Bool}, +hj: {Nat.is_lt(q4(j), Arr.AR.P2(d)) == True{} : Bool}, +hb: {b == By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)) : U32}, +hz: {M.byte(d, t, k) == 0 : U32}, qe: Bool, +eqe: {Nat.is_eq(q4(j), q4(k)) == qe : Bool}) -> {M.byte(d, M.put(d, t, k, b), j) == Bool.pick(U32, Nat.is_eq(j, k), b, M.byte(d, t, j)) : U32}:
  match qe:
    case False{}:
      +ec = Equal.trans(Bool, Nat.is_eq(j, k), Bool.and(Nat.is_eq(q4(j), q4(k)), Nat.is_eq(r4(j), r4(k))), False{}, eq.qr(j, k),
        Equal.cong(Bool, Bool, z => Bool.and(z, Nat.is_eq(r4(j), r4(k))), Nat.is_eq(q4(j), q4(k)), False{}, eqe))
      Equal.trans(U32, M.byte(d, M.put(d, t, k, b), j), M.byte(d, t, j), Bool.pick(U32, Nat.is_eq(j, k), b, M.byte(d, t, j)),
        RP.other(d, t, q4(k), r4(k), q4(j), r4(j), b, h, hk, hj, eqe),
        Equal.sym(U32, Bool.pick(U32, Nat.is_eq(j, k), b, M.byte(d, t, j)), M.byte(d, t, j),
          Equal.cong(Bool, U32, c => Bool.pick(U32, c, b, M.byte(d, t, j)), Nat.is_eq(j, k), False{}, ec)))
    case True{}:
      +eq = eq.true(q4(j), q4(k), eqe)
      +ec2 = Equal.trans(Bool, Nat.is_eq(j, k), Bool.and(Nat.is_eq(q4(j), q4(k)), Nat.is_eq(r4(j), r4(k))), Nat.is_eq(r4(j), r4(k)), eq.qr(j, k),
        Equal.cong(Bool, Bool, z => Bool.and(z, Nat.is_eq(r4(j), r4(k))), Nat.is_eq(q4(j), q4(k)), True{}, eqe))
      %Equal.sym(Nat, q4(j), q4(k), eq) : {M.byte_at(d, M.put_at(d, t, q4(k), r4(k), b), _, r4(j)) == Bool.pick(U32, Nat.is_eq(j, k), b, M.byte_at(d, t, _, r4(j))) : U32}
      %Equal.sym(Bool, Nat.is_eq(j, k), Nat.is_eq(r4(j), r4(k)), ec2) : {M.byte_at(d, M.put_at(d, t, q4(k), r4(k), b), q4(k), r4(j)) == Bool.pick(U32, _, b, M.byte_at(d, t, q4(k), r4(j))) : U32}
      RP.same(d, t, q4(k), r4(k), r4(j), b, B, h, hb, hz, r4.lt(k), r4.lt(j))

def RP(+d: Nat, +t: Arr.D.BT, +k: Nat, +j: Nat, +b: U32, +B: Word(8n), +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hk: {Nat.is_lt(q4(k), Arr.AR.P2(d)) == True{} : Bool}, +hj: {Nat.is_lt(q4(j), Arr.AR.P2(d)) == True{} : Bool}, +hb: {b == By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)) : U32}, +hz: {M.byte(d, t, k) == 0 : U32}) -> {M.byte(d, M.put(d, t, k, b), j) == Bool.pick(U32, Nat.is_eq(j, k), b, M.byte(d, t, j)) : U32}:
  RP.go(d, t, k, j, b, B, h, hk, hj, hb, hz, Nat.is_eq(q4(j), q4(k)), {==})

# The all-zero array, as Array.new(U32, d, 0) makes it
# a node over one subtree twice: a conversion that meets Zt(d) on both
# sides compares d levels, not 2^d leaves (the two halves are one cell)
def Zt.two(+t: Arr.D.BT) -> Arr.D.BT:
  Arr.BTN{t, t}

def Zt(+d: Nat) -> Arr.D.BT:
  match d:
    case 0n:
      Arr.BTL{0}
    case 1n+e:
      Zt.two(Zt(e))

def Zt.new(+d: Nat) -> {Array.new(U32, d, 0) == Arr.AR.toArr(Zt(d)) : Array<U32>}:
  match d:
    case 0n:
      {==}
    case 1n+p:
      %Zt.new(p) : {ANode{Array.new(U32, p, 0), Array.new(U32, p, 0)} == ANode{_, _} : Array<U32>}
      {==}

def Zt.perf(+d: Nat) -> {Arr.AR.perf(d, Zt(d)) == True{} : Bool}:
  match d:
    case 0n:
      {==}
    case 1n+e:
      Equal.cong(Bool, Bool, z => Bool.and(z, z), Arr.AR.perf(e, Zt(e)), True{}, Zt.perf(e))

def pick.same(c: Bool, +x: U32) -> {Bool.pick(U32, c, x, x) == x : U32}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def Zt.at(+d: Nat, +k: Nat) -> {Arr.AR.A.at(d, Zt(d), k) == 0 : U32}:
  match d:
    case 0n:
      {==}
    case 1n+e:
      +c = Nat.is_lt(k, Arr.AR.P2(e))
      +k2 = Nat.sub(k, Arr.AR.P2(e))
      +e1 = Equal.cong(U32, U32, z => Bool.pick(U32, c, z, Arr.AR.A.at(e, Zt(e), k2)), Arr.AR.A.at(e, Zt(e), k), 0, Zt.at(e, k))
      +e2 = Equal.cong(U32, U32, z => Bool.pick(U32, c, 0, z), Arr.AR.A.at(e, Zt(e), k2), 0, Zt.at(e, k2))
      Equal.trans(U32, Bool.pick(U32, c, Arr.AR.A.at(e, Zt(e), k), Arr.AR.A.at(e, Zt(e), k2)), Bool.pick(U32, c, 0, Arr.AR.A.at(e, Zt(e), k2)), 0, e1,
        Equal.trans(U32, Bool.pick(U32, c, 0, Arr.AR.A.at(e, Zt(e), k2)), Bool.pick(U32, c, 0, 0), 0, e2, pick.same(c, 0)))

def shrn0(+n: Nat) -> {U32.shrn(0, n) == 0 : U32}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(U32, U32, z => U32.shr(z), U32.shrn(0, p), 0, shrn0(p))

def Zt.byte(+d: Nat, +k: Nat) -> {M.byte(d, Zt(d), k) == 0 : U32}:
  +s = U32.to_nat(U32.shln(c4(r4(k)), 3n))
  Equal.trans(U32, U32.and(U32.shrn(Arr.AR.A.at(d, Zt(d), q4(k)), s), 255), U32.and(U32.shrn(0, s), 255), 0,
    Equal.cong(U32, U32, z => U32.and(U32.shrn(z, s), 255), Arr.AR.A.at(d, Zt(d), q4(k)), 0, Zt.at(d, q4(k))),
    Equal.cong(U32, U32, z => U32.and(z, 255), U32.shrn(0, s), 0, shrn0(s)))

# Bounds: a position below 4P is in a word below P; n + 1 below Y means n is
def lt.pred(+n: Nat, +Y: Nat, h: {Nat.is_lt(1n+n, Y) == True{} : Bool}) -> {Nat.is_lt(n, Y) == True{} : Bool}:
  match n Y:
    case 0n 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, 0n) == True{} : Bool}, h)
    case 0n 1n+y:
      {==}
    case 1n+m 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(1n+m, 0n) == True{} : Bool}, h)
    case 1n+m 1n+y:
      lt.pred(m, y, h)

def q4.lt(+x: Nat, +P: Nat, h: {Nat.is_lt(x, Nat.double(Nat.double(P))) == True{} : Bool}) -> {Nat.is_lt(q4(x), P) == True{} : Bool}:
  match x P:
    case 0n 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, 0n) == True{} : Bool}, h)
    case 0n 1n+p:
      {==}
    case 1n 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, 0n) == True{} : Bool}, h)
    case 1n 1n+p:
      {==}
    case 2n 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, 0n) == True{} : Bool}, h)
    case 2n 1n+p:
      {==}
    case 3n 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, 0n) == True{} : Bool}, h)
    case 3n 1n+p:
      {==}
    case 4n+m 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(q4(4n+m), 0n) == True{} : Bool}, h)
    case 4n+m 1n+p:
      q4.lt(m, p, h)

# the mask a Sink stores a byte through, in byte form
def mask.b4(+b: U32) -> {U32.and(b, 255) == By.b4(By.byte0(b), Word.zero(8n), Word.zero(8n), Word.zero(8n)) : U32}:
  +o = By.b4(By.byte0(b), By.byte1(b), By.byte2(b), By.byte3(b))
  Equal.trans(U32, U32.and(b, 255), U32.and(o, 255), By.b4(By.byte0(b), Word.zero(8n), Word.zero(8n), Word.zero(8n)),
    Equal.cong(U32, U32, z => U32.and(z, 255), b, o, By.split(b)),
    By.get0(By.byte0(b), By.byte1(b), By.byte2(b), By.byte3(b)))

# Packing a list, last byte on top: packr(b <> rs) writes b at len(rs) into
# packr(rs). Sp is what each position then reads.
def lenn(rs: List<&2, U32>) -> Nat:
  match rs:
    case Nil{}:
      0n
    case Con{b, r}:
      1n+lenn(r)

def packr(+d: Nat, rs: List<&2, U32>) -> Arr.D.BT:
  match rs:
    case Nil{}:
      Zt(d)
    case Con{+b, +r}:
      M.put(d, packr(d, r), lenn(r), U32.and(b, 255))

def Sp(rs: List<&2, U32>, +j: Nat) -> U32:
  match rs:
    case Nil{}:
      0
    case Con{+b, +r}:
      Bool.pick(U32, Nat.is_eq(j, lenn(r)), U32.and(b, 255), Sp(r, j))

def lt.irrefl(n: Nat) -> {Nat.is_lt(n, n) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+m:
      lt.irrefl(m)

# j at or past 1 + n: at or past n, and not n
def ge.pred(+j: Nat, +n: Nat, h: {Nat.is_lt(j, 1n+n) == False{} : Bool}) -> {Nat.is_lt(j, n) == False{} : Bool}:
  match j n:
    case 0n 0n:
      {==}
    case 0n 1n+m:
      Arr.C1.Bool.clash.tf({Nat.is_lt(0n, 1n+m) == False{} : Bool}, h)
    case 1n+i 0n:
      {==}
    case 1n+i 1n+m:
      ge.pred(i, m, h)

def ge.ne(+j: Nat, +n: Nat, h: {Nat.is_lt(j, 1n+n) == False{} : Bool}) -> {Nat.is_eq(j, n) == False{} : Bool}:
  match j n:
    case 0n 0n:
      Arr.C1.Bool.clash.tf({Nat.is_eq(0n, 0n) == False{} : Bool}, h)
    case 0n 1n+m:
      {==}
    case 1n+i 0n:
      {==}
    case 1n+i 1n+m:
      ge.ne(i, m, h)

# past the end of the list, a position reads zero
def Sp.high(rs: List<&2, U32>, +j: Nat, +h: {Nat.is_lt(j, lenn(rs)) == False{} : Bool}) -> {Sp(rs, j) == 0 : U32}:
  match rs:
    case Nil{}:
      {==}
    case Con{+b, +r}:
      +ne = ge.ne(j, lenn(r), h)
      +ih = Sp.high(r, j, ge.pred(j, lenn(r), h))
      Equal.trans(U32, Bool.pick(U32, Nat.is_eq(j, lenn(r)), U32.and(b, 255), Sp(r, j)), Bool.pick(U32, False{}, U32.and(b, 255), Sp(r, j)), 0,
        Equal.cong(Bool, U32, c => Bool.pick(U32, c, U32.and(b, 255), Sp(r, j)), Nat.is_eq(j, lenn(r)), False{}, ne), ih)

def packr.perf(+d: Nat, rs: List<&2, U32>) -> {Arr.AR.perf(d, packr(d, rs)) == True{} : Bool}:
  match rs:
    case Nil{}:
      Zt.perf(d)
    case Con{+b, +r}:
      Arr.AR.perf.put(d, packr(d, r), q4(lenn(r)), U32.or(Arr.AR.A.at(d, packr(d, r), q4(lenn(r))), U32.shln(U32.and(b, 255), U32.to_nat(U32.shln(c4(r4(lenn(r))), 3n)))), packr.perf(d, r))

# Every position of a packed list reads its byte, past the end zero
def Read(+d: Nat, rs: List<&2, U32>, +j: Nat, +hj: {Nat.is_lt(q4(j), Arr.AR.P2(d)) == True{} : Bool}, +hl: {Nat.is_lt(lenn(rs), Nat.double(Nat.double(Arr.AR.P2(d)))) == True{} : Bool}) -> {M.byte(d, packr(d, rs), j) == Sp(rs, j) : U32}:
  match rs:
    case Nil{}:
      Zt.byte(d, j)
    case Con{+b, +r}:
      +t = packr(d, r)
      +n = lenn(r)
      +hl2 = lt.pred(n, Nat.double(Nat.double(Arr.AR.P2(d))), hl)
      +hk = q4.lt(n, Arr.AR.P2(d), hl2)
      +hz = Equal.trans(U32, M.byte(d, t, n), Sp(r, n), 0, Read(d, r, n, hk, hl2), Sp.high(r, n, lt.irrefl(n)))
      +rp = RP(d, t, n, j, U32.and(b, 255), By.byte0(b), packr.perf(d, r), hk, hj, mask.b4(b), hz)
      Equal.trans(U32, M.byte(d, M.put(d, t, n, U32.and(b, 255)), j), Bool.pick(U32, Nat.is_eq(j, n), U32.and(b, 255), M.byte(d, t, j)), Bool.pick(U32, Nat.is_eq(j, n), U32.and(b, 255), Sp(r, j)), rp,
        Equal.cong(U32, U32, z => Bool.pick(U32, Nat.is_eq(j, n), U32.and(b, 255), z), M.byte(d, t, j), Sp(r, j), Read(d, r, j, hj, hl2)))
