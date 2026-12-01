# A word write on the packed model: four byte puts collapse into the
# code's one or two word puts (PROOF-PLAN.md, Writer layer).
import Base
import ./bits.bend as Bits
import ./array.bend as Arr
import ./bytes.bend as By
import ./packed.bend as Pk
import ./sink.bend as Sk
import ./word.bend as Wd

# putting twice at k keeps the second
def put.put(+d: Nat, +t: Arr.D.BT, +k: Nat, +x: U32, +y: U32, c: Bool, +ec: {Nat.is_lt(k, Arr.AR.H(d)) == c : Bool}) -> {Arr.AR.A.put(d, Arr.AR.A.put(d, t, k, x), k, y) == Arr.AR.A.put(d, t, k, y) : Arr.D.BT}:
  match d t:
    case 0n Arr.BTL{+z}:
      {==}
    case 1n+(+e) Arr.BTN{+l, +r}:
      match c:
        case True{}:
          +P = Arr.AR.P2(e)
          +j = Nat.sub(k, P)
          +s1 = Equal.cong(Bool, Arr.D.BT, c2 => Bool.pick(Arr.D.BT, c2, Arr.BTN{Arr.AR.A.put(e, l, k, x), r}, Arr.BTN{l, Arr.AR.A.put(e, r, j, x)}), Nat.is_lt(k, P), True{}, ec)
          +L1 = Arr.AR.A.put(e, l, k, x)
          +s2 = Equal.cong(Bool, Arr.D.BT, c2 => Bool.pick(Arr.D.BT, c2, Arr.BTN{Arr.AR.A.put(e, L1, k, y), r}, Arr.BTN{L1, Arr.AR.A.put(e, r, j, y)}), Nat.is_lt(k, P), True{}, ec)
          +s3 = Equal.cong(Bool, Arr.D.BT, c2 => Bool.pick(Arr.D.BT, c2, Arr.BTN{Arr.AR.A.put(e, l, k, y), r}, Arr.BTN{l, Arr.AR.A.put(e, r, j, y)}), Nat.is_lt(k, P), True{}, ec)
          +ih = put.put(e, l, k, x, y, Nat.is_lt(k, Arr.AR.H(e)), {==})
          Equal.trans(Arr.D.BT, Arr.AR.A.put(1n+e, Arr.AR.A.put(1n+e, Arr.BTN{l, r}, k, x), k, y), Arr.AR.A.put(1n+e, Arr.BTN{L1, r}, k, y), Arr.AR.A.put(1n+e, Arr.BTN{l, r}, k, y),
            Equal.cong(Arr.D.BT, Arr.D.BT, z => Arr.AR.A.put(1n+e, z, k, y), Arr.AR.A.put(1n+e, Arr.BTN{l, r}, k, x), Arr.BTN{L1, r}, s1),
            Equal.trans(Arr.D.BT, Arr.AR.A.put(1n+e, Arr.BTN{L1, r}, k, y), Arr.BTN{Arr.AR.A.put(e, L1, k, y), r}, Arr.AR.A.put(1n+e, Arr.BTN{l, r}, k, y), s2,
              Equal.trans(Arr.D.BT, Arr.BTN{Arr.AR.A.put(e, L1, k, y), r}, Arr.BTN{Arr.AR.A.put(e, l, k, y), r}, Arr.AR.A.put(1n+e, Arr.BTN{l, r}, k, y),
                Equal.cong(Arr.D.BT, Arr.D.BT, z => Arr.BTN{z, r}, Arr.AR.A.put(e, L1, k, y), Arr.AR.A.put(e, l, k, y), ih),
                Equal.sym(Arr.D.BT, Arr.AR.A.put(1n+e, Arr.BTN{l, r}, k, y), Arr.BTN{Arr.AR.A.put(e, l, k, y), r}, s3))))
        case False{}:
          +P = Arr.AR.P2(e)
          +j = Nat.sub(k, P)
          +s1 = Equal.cong(Bool, Arr.D.BT, c2 => Bool.pick(Arr.D.BT, c2, Arr.BTN{Arr.AR.A.put(e, l, k, x), r}, Arr.BTN{l, Arr.AR.A.put(e, r, j, x)}), Nat.is_lt(k, P), False{}, ec)
          +R1 = Arr.AR.A.put(e, r, j, x)
          +s2 = Equal.cong(Bool, Arr.D.BT, c2 => Bool.pick(Arr.D.BT, c2, Arr.BTN{Arr.AR.A.put(e, l, k, y), R1}, Arr.BTN{l, Arr.AR.A.put(e, R1, j, y)}), Nat.is_lt(k, P), False{}, ec)
          +s3 = Equal.cong(Bool, Arr.D.BT, c2 => Bool.pick(Arr.D.BT, c2, Arr.BTN{Arr.AR.A.put(e, l, k, y), r}, Arr.BTN{l, Arr.AR.A.put(e, r, j, y)}), Nat.is_lt(k, P), False{}, ec)
          +ih = put.put(e, r, j, x, y, Nat.is_lt(j, Arr.AR.H(e)), {==})
          Equal.trans(Arr.D.BT, Arr.AR.A.put(1n+e, Arr.AR.A.put(1n+e, Arr.BTN{l, r}, k, x), k, y), Arr.AR.A.put(1n+e, Arr.BTN{l, R1}, k, y), Arr.AR.A.put(1n+e, Arr.BTN{l, r}, k, y),
            Equal.cong(Arr.D.BT, Arr.D.BT, z => Arr.AR.A.put(1n+e, z, k, y), Arr.AR.A.put(1n+e, Arr.BTN{l, r}, k, x), Arr.BTN{l, R1}, s1),
            Equal.trans(Arr.D.BT, Arr.AR.A.put(1n+e, Arr.BTN{l, R1}, k, y), Arr.BTN{l, Arr.AR.A.put(e, R1, j, y)}, Arr.AR.A.put(1n+e, Arr.BTN{l, r}, k, y), s2,
              Equal.trans(Arr.D.BT, Arr.BTN{l, Arr.AR.A.put(e, R1, j, y)}, Arr.BTN{l, Arr.AR.A.put(e, r, j, y)}, Arr.AR.A.put(1n+e, Arr.BTN{l, r}, k, y),
                Equal.cong(Arr.D.BT, Arr.D.BT, z => Arr.BTN{l, z}, Arr.AR.A.put(e, R1, j, y), Arr.AR.A.put(e, r, j, y), ih),
                Equal.sym(Arr.D.BT, Arr.AR.A.put(1n+e, Arr.BTN{l, r}, k, y), Arr.BTN{l, Arr.AR.A.put(e, r, j, y)}, s3))))
    case 0n Arr.BTN{+l, +r}:
      {==}
    case 1n+(+e) Arr.BTL{+z}:
      {==}

def sh(+s: Nat) -> Nat:
  U32.to_nat(U32.shln(Pk.c4(s), 3n))

# a byte put into the word just put
def PP(+d: Nat, +t: Arr.D.BT, +q: Nat, +x: U32, +s: Nat, +b: U32, +h: {Arr.AR.perf(d, t) == True{} : Bool}) -> {Pk.M.put_at(d, Arr.AR.A.put(d, t, q, x), q, s, b) == Arr.AR.A.put(d, t, q, U32.or(x, U32.shln(b, sh(s)))) : Arr.D.BT}:
  +t1 = Arr.AR.A.put(d, t, q, x)
  Equal.trans(Arr.D.BT, Arr.AR.A.put(d, t1, q, U32.or(Arr.AR.A.at(d, t1, q), U32.shln(b, sh(s)))), Arr.AR.A.put(d, t1, q, U32.or(x, U32.shln(b, sh(s)))), Arr.AR.A.put(d, t, q, U32.or(x, U32.shln(b, sh(s)))),
    Equal.cong(U32, Arr.D.BT, z => Arr.AR.A.put(d, t1, q, U32.or(z, U32.shln(b, sh(s)))), Arr.AR.A.at(d, t1, q), x, Arr.AR.at.put.same(d, t, q, x, h)),
    put.put(d, t, q, x, U32.or(x, U32.shln(b, sh(s))), Nat.is_lt(q, Arr.AR.H(d)), {==}))

def neq.succ(+q: Nat) -> {Nat.is_eq(1n+q, q) == False{} : Bool}:
  match q:
    case 0n:
      {==}
    case 1n+p:
      neq.succ(p)

# a byte put into the next word
def PO(+d: Nat, +t: Arr.D.BT, +q: Nat, +x: U32, +s: Nat, +b: U32, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hq: {Nat.is_lt(q, Arr.AR.P2(d)) == True{} : Bool}, +hq1: {Nat.is_lt(1n+q, Arr.AR.P2(d)) == True{} : Bool}) -> {Pk.M.put_at(d, Arr.AR.A.put(d, t, q, x), 1n+q, s, b) == Arr.AR.A.put(d, Arr.AR.A.put(d, t, q, x), 1n+q, U32.or(Arr.AR.A.at(d, t, 1n+q), U32.shln(b, sh(s)))) : Arr.D.BT}:
  +t1 = Arr.AR.A.put(d, t, q, x)
  Equal.cong(U32, Arr.D.BT, z => Arr.AR.A.put(d, t1, 1n+q, U32.or(z, U32.shln(b, sh(s)))), Arr.AR.A.at(d, t1, 1n+q), Arr.AR.A.at(d, t, 1n+q), Arr.AR.at.put.other(d, t, q, 1n+q, x, h, hq, hq1, neq.succ(q)))

def pick.s(c: Bool, +a: Nat, +b: Nat) -> {1n+Bool.pick(Nat, c, a, b) == Bool.pick(Nat, c, 1n+a, 1n+b) : Nat}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def qs(+n: Nat) -> {Pk.q4(1n+n) == Bool.pick(Nat, Nat.is_eq(Pk.r4(n), 3n), 1n+Pk.q4(n), Pk.q4(n)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n+(+x):
      Equal.trans(Nat, 1n+Pk.q4(1n+x), 1n+Bool.pick(Nat, Nat.is_eq(Pk.r4(x), 3n), 1n+Pk.q4(x), Pk.q4(x)), Bool.pick(Nat, Nat.is_eq(Pk.r4(x), 3n), 2n+Pk.q4(x), 1n+Pk.q4(x)),
        Equal.cong(Nat, Nat, z => 1n+z, Pk.q4(1n+x), Bool.pick(Nat, Nat.is_eq(Pk.r4(x), 3n), 1n+Pk.q4(x), Pk.q4(x)), qs(x)), pick.s(Nat.is_eq(Pk.r4(x), 3n), 1n+Pk.q4(x), Pk.q4(x)))

def rs(+n: Nat) -> {Pk.r4(1n+n) == Bool.pick(Nat, Nat.is_eq(Pk.r4(n), 3n), 0n, 1n+Pk.r4(n)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n+(+x):
      rs(x)

# one position on, with n's word q and byte r known
def qsucc(+n: Nat, +q: Nat, +r: Nat, +eq: {Pk.q4(n) == q : Nat}, +er: {Pk.r4(n) == r : Nat}) -> {Pk.q4(1n+n) == Bool.pick(Nat, Nat.is_eq(r, 3n), 1n+q, q) : Nat}:
  Equal.trans(Nat, Pk.q4(1n+n), Bool.pick(Nat, Nat.is_eq(Pk.r4(n), 3n), 1n+Pk.q4(n), Pk.q4(n)), Bool.pick(Nat, Nat.is_eq(r, 3n), 1n+q, q), qs(n),
    Equal.trans(Nat, Bool.pick(Nat, Nat.is_eq(Pk.r4(n), 3n), 1n+Pk.q4(n), Pk.q4(n)), Bool.pick(Nat, Nat.is_eq(r, 3n), 1n+Pk.q4(n), Pk.q4(n)), Bool.pick(Nat, Nat.is_eq(r, 3n), 1n+q, q),
      Equal.cong(Nat, Nat, z => Bool.pick(Nat, Nat.is_eq(z, 3n), 1n+Pk.q4(n), Pk.q4(n)), Pk.r4(n), r, er),
      Equal.cong(Nat, Nat, z => Bool.pick(Nat, Nat.is_eq(r, 3n), 1n+z, z), Pk.q4(n), q, eq)))

def rsucc(+n: Nat, +r: Nat, +er: {Pk.r4(n) == r : Nat}) -> {Pk.r4(1n+n) == Bool.pick(Nat, Nat.is_eq(r, 3n), 0n, 1n+r) : Nat}:
  Equal.trans(Nat, Pk.r4(1n+n), Bool.pick(Nat, Nat.is_eq(Pk.r4(n), 3n), 0n, 1n+Pk.r4(n)), Bool.pick(Nat, Nat.is_eq(r, 3n), 0n, 1n+r), rs(n),
    Equal.cong(Nat, Nat, z => Bool.pick(Nat, Nat.is_eq(z, 3n), 0n, 1n+z), Pk.r4(n), r, er))

# M.put at k is M.put_at its word and byte
def MPq(+d: Nat, +t: Arr.D.BT, +k: Nat, +Q: Nat, +R: Nat, +b: U32, +eq: {Pk.q4(k) == Q : Nat}, +er: {Pk.r4(k) == R : Nat}) -> {Pk.M.put(d, t, k, b) == Pk.M.put_at(d, t, Q, R, b) : Arr.D.BT}:
  Equal.trans(Arr.D.BT, Pk.M.put_at(d, t, Pk.q4(k), Pk.r4(k), b), Pk.M.put_at(d, t, Q, Pk.r4(k), b), Pk.M.put_at(d, t, Q, R, b),
    Equal.cong(Nat, Arr.D.BT, z => Pk.M.put_at(d, t, z, Pk.r4(k), b), Pk.q4(k), Q, eq),
    Equal.cong(Nat, Arr.D.BT, z => Pk.M.put_at(d, t, Q, z, b), Pk.r4(k), R, er))
