# Lists and numbers for the SPEC lemmas (PAR-PLAN.md): appends, lengths,
# SPEC's at and copy over a prefix, and the order facts they need. Nothing
# here mentions a decoder; SPEC.bend's definitions only.
import Base
import ../../deflate/SPEC.bend as S
import ../../proof-kit/array.bend as Arr

# Nats
# ----

def le0(+b: Nat) -> {Nat.is_le(0n, b) == True{} : Bool}:
  match b:
    case 0n:
      {==}
    case 1n+(+q):
      {==}

def le.succ(+a: Nat, +b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(a, 1n+b) == True{} : Bool}:
  match a b:
    case 0n b:
      le0(1n+b)
    case 1n+(+p) 0n:
      Arr.C1.Bool.clash.ft({Nat.is_le(1n+p, 1n) == True{} : Bool}, h)
    case 1n+(+p) 1n+(+q):
      le.succ(p, q, h)

def le.refl(+a: Nat) -> {Nat.is_le(a, a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      le.refl(p)

def le.trans(+a: Nat, +b: Nat, +c: Nat, h1: {Nat.is_le(a, b) == True{} : Bool}, h2: {Nat.is_le(b, c) == True{} : Bool}) -> {Nat.is_le(a, c) == True{} : Bool}:
  match a b c:
    case 0n b c:
      le0(c)
    case 1n+(+p) 0n c:
      Arr.C1.Bool.clash.ft({Nat.is_le(1n+p, c) == True{} : Bool}, h1)
    case 1n+(+p) 1n+(+q) 0n:
      Arr.C1.Bool.clash.ft({Nat.is_le(1n+p, 0n) == True{} : Bool}, h2)
    case 1n+(+p) 1n+(+q) 1n+(+r):
      le.trans(p, q, r, h1, h2)

# a <= h + a
def le.addl(+h: Nat, +a: Nat) -> {Nat.is_le(a, Nat.add(h, a)) == True{} : Bool}:
  match h:
    case 0n:
      le.refl(a)
    case 1n+(+p):
      le.succ(a, Nat.add(p, a), le.addl(p, a))

# a <= a + h
def le.addr(+a: Nat, +h: Nat) -> {Nat.is_le(a, Nat.add(a, h)) == True{} : Bool}:
  match a:
    case 0n:
      le0(h)
    case 1n+(+p):
      le.addr(p, h)

# a + (1 + b) = 1 + (a + b)
def add.succ(+a: Nat, +b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, 1n+b), 1n+Nat.add(p, b), add.succ(p, b))

def sub0(+a: Nat) -> {Nat.sub(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      {==}

# (a + b) - d = a + (b - d), for d <= b
def sub.add(+a: Nat, +b: Nat, +d: Nat, h: {Nat.is_le(d, b) == True{} : Bool}) -> {Nat.sub(Nat.add(a, b), d) == Nat.add(a, Nat.sub(b, d)) : Nat}:
  match b d:
    case b 0n:
      Equal.trans(Nat, Nat.sub(Nat.add(a, b), 0n), Nat.add(a, b), Nat.add(a, Nat.sub(b, 0n)), sub0(Nat.add(a, b)),
        Equal.cong(Nat, Nat, z => Nat.add(a, z), b, Nat.sub(b, 0n), Equal.sym(Nat, Nat.sub(b, 0n), b, sub0(b))))
    case 0n 1n+(+e):
      Arr.C1.Bool.clash.ft({Nat.sub(Nat.add(a, 0n), 1n+e) == Nat.add(a, Nat.sub(0n, 1n+e)) : Nat}, h)
    case 1n+(+q) 1n+(+e):
      Equal.trans(Nat, Nat.sub(Nat.add(a, 1n+q), 1n+e), Nat.sub(1n+Nat.add(a, q), 1n+e), Nat.add(a, Nat.sub(q, e)),
        Equal.cong(Nat, Nat, z => Nat.sub(z, 1n+e), Nat.add(a, 1n+q), 1n+Nat.add(a, q), add.succ(a, q)),
        sub.add(a, q, e, h))

# Lists
# -----

def len.app(+h: List<&2, U32>, +o: List<&2, U32>) -> {List.length(&2, U32, List.append(&2, U32, h, o)) == Nat.add(List.length(&2, U32, h), List.length(&2, U32, o)) : Nat}:
  match h:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, List.append(&2, U32, t, o)), Nat.add(List.length(&2, U32, t), List.length(&2, U32, o)), len.app(t, o))

def app.assoc(+a: List<&2, U32>, +b: List<&2, U32>, +c: List<&2, U32>) -> {List.append(&2, U32, List.append(&2, U32, a, b), c) == List.append(&2, U32, a, List.append(&2, U32, b, c)) : List<&2, U32>}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{x, z}, List.append(&2, U32, List.append(&2, U32, t, b), c), List.append(&2, U32, t, List.append(&2, U32, b, c)), app.assoc(t, b, c))

def app.nil(+a: List<&2, U32>) -> {List.append(&2, U32, a, []) == a : List<&2, U32>}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{x, z}, List.append(&2, U32, t, []), t, app.nil(t))

def len.snoc(+o: List<&2, U32>, +x: U32) -> {List.length(&2, U32, List.append(&2, U32, o, [x])) == 1n+List.length(&2, U32, o) : Nat}:
  match o:
    case Nil{}:
      {==}
    case Con{+y, +t}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, List.append(&2, U32, t, [x])), 1n+List.length(&2, U32, t), len.snoc(t, x))

# at past a prefix
def at.app(+h: List<&2, U32>, +o: List<&2, U32>, +i: Nat) -> {S.at(List.append(&2, U32, h, o), Nat.add(List.length(&2, U32, h), i)) == S.at(o, i) : U32}:
  match h:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      at.app(t, o, i)

# d <= |o| gives d <= |o ++ [x]|
def le.snoc(+d: Nat, +o: List<&2, U32>, +x: U32, h: {Nat.is_le(d, List.length(&2, U32, o)) == True{} : Bool}) -> {Nat.is_le(d, List.length(&2, U32, List.append(&2, U32, o, [x]))) == True{} : Bool}:
  +e = Equal.sym(Nat, List.length(&2, U32, List.append(&2, U32, o, [x])), 1n+List.length(&2, U32, o), len.snoc(o, x))
  %e : {Nat.is_le(d, _) == True{} : Bool}
  le.succ(d, List.length(&2, U32, o), h)

# SPEC's copy over a prefix: a copy that reaches no further back than o
# copies the same elements after h ++ o
def copy.ext(l: Nat, +h: List<&2, U32>, +o: List<&2, U32>, +d: Nat, +hd: {Nat.is_le(d, List.length(&2, U32, o)) == True{} : Bool}) -> {S.copy(l, List.append(&2, U32, h, o), d) == List.append(&2, U32, h, S.copy(l, o, d)) : List<&2, U32>}:
  match l:
    case 0n:
      {==}
    case 1n+(+k):
      +ho = List.append(&2, U32, h, o)
      +LH = List.length(&2, U32, h)
      +LO = List.length(&2, U32, o)
      +a = S.at(o, Nat.sub(LO, d))
      +e1 = Equal.trans(Nat, Nat.sub(List.length(&2, U32, ho), d), Nat.sub(Nat.add(LH, LO), d), Nat.add(LH, Nat.sub(LO, d)),
        Equal.cong(Nat, Nat, z => Nat.sub(z, d), List.length(&2, U32, ho), Nat.add(LH, LO), len.app(h, o)),
        sub.add(LH, LO, d, hd))
      +e2 = Equal.trans(U32, S.at(ho, Nat.sub(List.length(&2, U32, ho), d)), S.at(ho, Nat.add(LH, Nat.sub(LO, d))), a,
        Equal.cong(Nat, U32, z => S.at(ho, z), Nat.sub(List.length(&2, U32, ho), d), Nat.add(LH, Nat.sub(LO, d)), e1),
        at.app(h, o, Nat.sub(LO, d)))
      +e3 = Equal.trans(List<&2, U32>, List.append(&2, U32, ho, [S.at(ho, Nat.sub(List.length(&2, U32, ho), d))]), List.append(&2, U32, ho, [a]), List.append(&2, U32, h, List.append(&2, U32, o, [a])),
        Equal.cong(U32, List<&2, U32>, z => List.append(&2, U32, ho, [z]), S.at(ho, Nat.sub(List.length(&2, U32, ho), d)), a, e2),
        app.assoc(h, o, [a]))
      Equal.trans(List<&2, U32>, S.copy(k, List.append(&2, U32, ho, [S.at(ho, Nat.sub(List.length(&2, U32, ho), d))]), d), S.copy(k, List.append(&2, U32, h, List.append(&2, U32, o, [a])), d), List.append(&2, U32, h, S.copy(k, List.append(&2, U32, o, [a]), d)),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => S.copy(k, z, d), List.append(&2, U32, ho, [S.at(ho, Nat.sub(List.length(&2, U32, ho), d))]), List.append(&2, U32, h, List.append(&2, U32, o, [a])), e3),
        copy.ext(k, h, List.append(&2, U32, o, [a]), d, le.snoc(d, o, a, hd)))

# a copy only grows the output: |copy(l, o, d)| = l + |o|
def copy.len(l: Nat, +o: List<&2, U32>, +d: Nat) -> {List.length(&2, U32, S.copy(l, o, d)) == Nat.add(l, List.length(&2, U32, o)) : Nat}:
  match l:
    case 0n:
      {==}
    case 1n+(+k):
      +a = S.at(o, Nat.sub(List.length(&2, U32, o), d))
      Equal.trans(Nat, List.length(&2, U32, S.copy(k, List.append(&2, U32, o, [a]), d)), Nat.add(k, List.length(&2, U32, List.append(&2, U32, o, [a]))), 1n+Nat.add(k, List.length(&2, U32, o)),
        copy.len(k, List.append(&2, U32, o, [a]), d),
        Equal.trans(Nat, Nat.add(k, List.length(&2, U32, List.append(&2, U32, o, [a]))), Nat.add(k, 1n+List.length(&2, U32, o)), 1n+Nat.add(k, List.length(&2, U32, o)),
          Equal.cong(Nat, Nat, z => Nat.add(k, z), List.length(&2, U32, List.append(&2, U32, o, [a])), 1n+List.length(&2, U32, o), len.snoc(o, a)),
          add.succ(k, List.length(&2, U32, o))))

# K <= |o| gives K <= |copy(l, o, d)| and K <= |o ++ ys|
def le.copy(+K: Nat, +l: Nat, +o: List<&2, U32>, +d: Nat, h: {Nat.is_le(K, List.length(&2, U32, o)) == True{} : Bool}) -> {Nat.is_le(K, List.length(&2, U32, S.copy(l, o, d))) == True{} : Bool}:
  +e = Equal.sym(Nat, List.length(&2, U32, S.copy(l, o, d)), Nat.add(l, List.length(&2, U32, o)), copy.len(l, o, d))
  %e : {Nat.is_le(K, _) == True{} : Bool}
  le.trans(K, List.length(&2, U32, o), Nat.add(l, List.length(&2, U32, o)), h, le.addl(l, List.length(&2, U32, o)))

def le.app(+K: Nat, +o: List<&2, U32>, +ys: List<&2, U32>, h: {Nat.is_le(K, List.length(&2, U32, o)) == True{} : Bool}) -> {Nat.is_le(K, List.length(&2, U32, List.append(&2, U32, o, ys))) == True{} : Bool}:
  +e = Equal.sym(Nat, List.length(&2, U32, List.append(&2, U32, o, ys)), Nat.add(List.length(&2, U32, o), List.length(&2, U32, ys)), len.app(o, ys))
  %e : {Nat.is_le(K, _) == True{} : Bool}
  le.trans(K, List.length(&2, U32, o), Nat.add(List.length(&2, U32, o), List.length(&2, U32, ys)), h, le.addr(List.length(&2, U32, o), List.length(&2, U32, ys)))

# a copy appends: copy(l, o, d) = o ++ y for some y
def copy.tail(l: Nat, +o: List<&2, U32>, +d: Nat) -> List<&2, U32>:
  match l:
    case 0n:
      []
    case 1n+(+k):
      +a = S.at(o, Nat.sub(List.length(&2, U32, o), d))
      Con{a, copy.tail(k, List.append(&2, U32, o, [a]), d)}

def copy.app(l: Nat, +o: List<&2, U32>, +d: Nat) -> {S.copy(l, o, d) == List.append(&2, U32, o, copy.tail(l, o, d)) : List<&2, U32>}:
  match l:
    case 0n:
      Equal.sym(List<&2, U32>, List.append(&2, U32, o, []), o, app.nil(o))
    case 1n+(+k):
      +a = S.at(o, Nat.sub(List.length(&2, U32, o), d))
      Equal.trans(List<&2, U32>, S.copy(k, List.append(&2, U32, o, [a]), d), List.append(&2, U32, List.append(&2, U32, o, [a]), copy.tail(k, List.append(&2, U32, o, [a]), d)), List.append(&2, U32, o, Con{a, copy.tail(k, List.append(&2, U32, o, [a]), d)}),
        copy.app(k, List.append(&2, U32, o, [a]), d),
        app.assoc(o, [a], copy.tail(k, List.append(&2, U32, o, [a]), d)))

# More order facts
# ----------------

def lt.addk(+i: Nat, +k: Nat) -> {Nat.is_lt(i, Nat.add(1n+i, k)) == True{} : Bool}:
  match i:
    case 0n:
      {==}
    case 1n+(+p):
      lt.addk(p, k)

def le.lt1(+a: Nat, +b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_lt(a, 1n+b) == True{} : Bool}:
  match a b:
    case 0n b:
      {==}
    case 1n+(+p) 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(1n+p, 1n) == True{} : Bool}, h)
    case 1n+(+p) 1n+(+q):
      le.lt1(p, q, h)

def lt.succ(+a: Nat, +b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(a, 1n+b) == True{} : Bool}:
  match a b:
    case a 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(a, 1n) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(a, 0n), True{}, Equal.sym(Bool, Nat.is_lt(a, 0n), False{}, Arr.V.Lt.no0(a)), h))
    case 0n 1n+(+q):
      {==}
    case 1n+(+p) 1n+(+q):
      lt.succ(p, q, h)

# a marker 256 + i with i + 1 + k <= 32768 is far below 2^32
def lt.add256(+i: Nat, +k: Nat, +h: {Nat.is_le(Nat.add(1n+i, k), 32768n) == True{} : Bool}) -> {Nat.is_lt(1n+Nat.add(256n, i), 33026n) == True{} : Bool}:
  +h1 = le.trans(1n+i, Nat.add(1n+i, k), 32768n, le.addr(1n+i, k), h)
  lt.succ(i, 32768n, le.lt1(i, 32767n, h1))
