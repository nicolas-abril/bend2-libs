# A member's count mod 2^32 (laws source_complete / source_rejected;
# gralha-deflate's PROOF-PLAN.md, "Streaming"). The reader counts a
# member's output in a U32 (cnt + k, wrapping) and checks it against
# ISIZE = U32.from_nat(|o|) (SPEC.bend, RFC 1952: the size mod 2^32). CNT:
# adding k to from_nat(L) is from_nat(L + k), for any L (no bound): so the
# count stays from_nat of the bytes so far. From U32.from_nat's increments
# (U1: from_nat(a + b) is a increments of from_nat(b)), 2^32 increments of
# zero are zero (W3, generic in the word's width: no closed 2^32 is
# compared), and u64's A32 (the carry of an add).
import Base
import ../../u64/u64.bend as U64
import ../../u64/proof/word.bend as Wx
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

# a increments of x
def uit(+a: Nat, x: U32) -> U32:
  match a:
    case 0n:
      x
    case 1n+p:
      U32.inc(uit(p, x))

def U1(a: Nat, +b: Nat) -> {U32.from_nat(Nat.add(a, b)) == uit(a, U32.from_nat(b)) : U32}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(U32, U32, x => U32.inc(x), U32.from_nat(Nat.add(p, b)), uit(p, U32.from_nat(b)), U1(p, b))

# 2^n increments of the n-bit zero word are zero
def W3(n: Nat) -> {Nt.wfn(n, U64.up(n, 1n)) == Word.zero(n) : Word(n)}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Word(1n+p), Nt.wfn(1n+p, Nat.double(U64.up(p, 1n))), WCon{False{}, Nt.wfn(p, U64.up(p, 1n))}, WCon{False{}, Word.zero(p)}, Nt.wfn.dbl(p, U64.up(p, 1n)),
        Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Nt.wfn(p, U64.up(p, 1n)), Word.zero(p), W3(p)))

def UZ() -> {U32.from_nat(U64.up(32n, 1n)) == U32{Word.zero(32n)} : U32}:
  Equal.trans(U32, U32.from_nat(U64.up(32n, 1n)), U32{Nt.wfn(32n, U64.up(32n, 1n))}, U32{Word.zero(32n)}, Nt.fn.w(U64.up(32n, 1n)),
    Equal.cong(Word(32n), U32, w => U32{w}, Nt.wfn(32n, U64.up(32n, 1n)), Word.zero(32n), W3(32n)))

# from_nat is 2^32-periodic
def PER(+x: Nat) -> {U32.from_nat(Nat.add(x, U64.up(32n, 1n))) == U32.from_nat(x) : U32}:
  +e1 = Equal.cong(U32, U32, y => uit(x, y), U32.from_nat(U64.up(32n, 1n)), U32{Word.zero(32n)}, UZ())
  +e2 = Equal.sym(U32, U32.from_nat(Nat.add(x, 0n)), uit(x, U32{Word.zero(32n)}), U1(x, 0n))
  +e3 = Equal.cong(Nat, U32, m => U32.from_nat(m), Nat.add(x, 0n), x, Arr.C4.Nat.add_zero(x))
  Equal.trans(U32, U32.from_nat(Nat.add(x, U64.up(32n, 1n))), uit(x, U32.from_nat(U64.up(32n, 1n))), U32.from_nat(x), U1(x, U64.up(32n, 1n)),
    Equal.trans(U32, uit(x, U32.from_nat(U64.up(32n, 1n))), uit(x, U32{Word.zero(32n)}), U32.from_nat(x), e1,
      Equal.trans(U32, uit(x, U32{Word.zero(32n)}), U32.from_nat(Nat.add(x, 0n)), U32.from_nat(x), e2, e3)))

def PERB(+x: Nat, c: Bool) -> {U32.from_nat(Nat.add(x, U64.up(32n, U64.bit(c)))) == U32.from_nat(x) : U32}:
  match c:
    case False{}:
      Equal.cong(Nat, U32, m => U32.from_nat(m), Nat.add(x, 0n), x, Arr.C4.Nat.add_zero(x))
    case True{}:
      Equal.trans(U32, U32.from_nat(Nat.add(x, U64.up(32n, U64.bit(True{})))), U32.from_nat(Nat.add(x, U64.up(32n, 1n))), U32.from_nat(x),
        Equal.cong(Nat, U32, v => U32.from_nat(Nat.add(x, U64.up(32n, v))), U64.bit(True{}), 1n, {==}), PER(x))

# from_nat of a sum of U32s is their add
def FAD(+a: U32, +b: U32) -> {U32.from_nat(Nat.add(U32.to_nat(a), U32.to_nat(b))) == U32.add(a, b) : U32}:
  +s = U32.add(a, b)
  +B = U64.up(32n, U64.bit(U32.is_lt(U32.add(a, b), a)))
  Equal.trans(U32, U32.from_nat(Nat.add(U32.to_nat(a), U32.to_nat(b))), U32.from_nat(Nat.add(U32.to_nat(s), B)), s,
    Equal.cong(Nat, U32, m => U32.from_nat(m), Nat.add(U32.to_nat(a), U32.to_nat(b)), Nat.add(U32.to_nat(s), B), Equal.sym(Nat, Nat.add(U32.to_nat(s), B), Nat.add(U32.to_nat(a), U32.to_nat(b)), Wx.A32(a, b))),
    Equal.trans(U32, U32.from_nat(Nat.add(U32.to_nat(s), B)), U32.from_nat(U32.to_nat(s)), s, PERB(U32.to_nat(s), U32.is_lt(U32.add(a, b), a)), Nt.fn.tn(s)))

# Exported: the count goes on mod 2^32
def CNT(+L: Nat, +k: U32) -> {U32.add(U32.from_nat(L), k) == U32.from_nat(Nat.add(L, U32.to_nat(k))) : U32}:
  +a = U32.from_nat(L)
  +K = U32.to_nat(k)
  +e1 = Equal.sym(U32, U32.from_nat(Nat.add(U32.to_nat(a), K)), U32.add(a, k), FAD(a, k))
  +e2 = Equal.cong(Nat, U32, m => U32.from_nat(m), Nat.add(U32.to_nat(a), K), Nat.add(K, U32.to_nat(a)), Arr.C4.Nat.add_comm(U32.to_nat(a), K))
  +e3 = U1(K, U32.to_nat(a))
  +e4 = Equal.cong(U32, U32, y => uit(K, y), U32.from_nat(U32.to_nat(a)), a, Nt.fn.tn(a))
  +e5 = Equal.sym(U32, U32.from_nat(Nat.add(K, L)), uit(K, a), U1(K, L))
  +e6 = Equal.cong(Nat, U32, m => U32.from_nat(m), Nat.add(K, L), Nat.add(L, K), Arr.C4.Nat.add_comm(K, L))
  Equal.trans(U32, U32.add(a, k), U32.from_nat(Nat.add(U32.to_nat(a), K)), U32.from_nat(Nat.add(L, K)), e1,
    Equal.trans(U32, U32.from_nat(Nat.add(U32.to_nat(a), K)), U32.from_nat(Nat.add(K, U32.to_nat(a))), U32.from_nat(Nat.add(L, K)), e2,
      Equal.trans(U32, U32.from_nat(Nat.add(K, U32.to_nat(a))), uit(K, U32.from_nat(U32.to_nat(a))), U32.from_nat(Nat.add(L, K)), e3,
        Equal.trans(U32, uit(K, U32.from_nat(U32.to_nat(a))), uit(K, a), U32.from_nat(Nat.add(L, K)), e4,
          Equal.trans(U32, uit(K, a), U32.from_nat(Nat.add(K, L)), U32.from_nat(Nat.add(L, K)), e5, e6)))))

# the reader's form, (cnt + k : U32)
def CNT.r(+L: Nat, +k: U32) -> {(U32.from_nat(L) + k : U32) == U32.from_nat(Nat.add(L, U32.to_nat(k))) : U32}:
  CNT(L, k)
