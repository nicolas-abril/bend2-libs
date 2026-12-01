# L2: packed bytes. A byte position k is byte r4(k) of word q4(k); the code
# computes them as p >> 2 and p & 3. See PROOF-PLAN.md.
import Base
import ./bits.bend as Bits
import ./array.bend as Arr
import gralha-byte-words@0.1.0.0/words.bend as Words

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
def M.put(+d: Nat, +t: Arr.D.BT, +k: Nat, +b: U32) -> Arr.D.BT:
  +q = q4(k)
  Arr.AR.A.put(d, t, q, U32.or(Arr.AR.A.at(d, t, q), U32.shln(b, U32.to_nat(U32.shln(c4(r4(k)), 3n)))))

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
