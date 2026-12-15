# What the resolve step's arrays hold (PAR-PLAN.md, lemma D). An array is
# the array of a mirror tree t (proof-kit's AR.toArr; gget.bend's TOFS:
# every array is one), read with D.bt.get as Array.get reads it. Lanes are
# 16-bit, two to a word; the window's bytes are packed four to a word, as
# gralha-byte-words packs them. Definitions only.
import Base
import ../proof-kit/array.bend as Arr
import ../deflate/SPEC.bend as S
import ./plan.bend as P

# The planner's bounds, as LAWS.bend's plan_* state them
# ------------------------------------------------------

# a batch of 1 to 16 units of 64 KiB
def u16(+u: Nat) -> Bool:
  Bool.and(Nat.is_le(1n, u), Nat.is_le(u, 16n))

# step s plans batch b from beg, and the next batch starts where it ends
def tl(+s: P.Step, +beg: Nat, +b: Nat) -> Bool:
  Bool.and(Nat.is_eq(P.Batch.beg(P.Step.bt(s)), beg), Bool.and(Nat.is_eq(P.PSt.beg(P.Step.st(s)), P.Batch.end(P.Step.bt(s))), Nat.is_eq(P.PSt.b(P.Step.st(s)), 1n+b)))

# the next probe p2 is the old one p, or at most 64 batches past b
def pr.ok(+p2: Nat, +p: Nat, +b: Nat) -> Bool:
  Bool.or(Nat.is_eq(p2, p), Nat.is_le(p2, Nat.add(b, 64n)))

# not SPEC, and the next probe is 1 to 64 batches past b
def r3.ok(+sp2: Bool, +p: Nat, +b: Nat) -> Bool:
  Bool.and(Bool.not(sp2), Bool.and(Nat.is_le(1n+b, p), Nat.is_le(p, Nat.add(b, 64n))))


# lane j of the words of t
def L16(+t: Arr.D.BT, +j: U32) -> U32:
  (U32.shrn(Arr.D.bt.get(t, (j >> 1n : U32)), U32.to_nat(((j .&. 1) << 4n : U32))) .&. 65535 : U32)

# byte k of the words of t
def B8(+t: Arr.D.BT, +k: U32) -> U32:
  (U32.shrn(Arr.D.bt.get(t, (k >> 2n : U32)), U32.to_nat(((k .&. 3) << 3n : U32))) .&. 255 : U32)

# the lanes of t from j are ys
def holds16(ys: List<&2, U32>, +t: Arr.D.BT, +j: U32) -> Bool:
  match ys:
    case Nil{}:
      True{}
    case Con{+x, r}:
      Bool.and(U32.is_eq(L16(t, j), x), holds16(r, t, (j + 1 : U32)))

# the n bytes of t from k are SPEC.bend's at(wl, _); the window tree t holds
# the window wl when wok(U32.to_nat(32768), t, wl, 0) (0 past wl's end).
# (No wrapper with the 32768 inside: the stock checker would unfold it.)
def wok(n: Nat, +t: Arr.D.BT, +wl: List<&2, U32>, +k: U32) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+m:
      Bool.and(U32.is_eq(B8(t, k), S.at(wl, U32.to_nat(k))), wok(m, t, wl, (k + 1 : U32)))
