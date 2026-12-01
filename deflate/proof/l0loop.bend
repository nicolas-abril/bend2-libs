# Level 0, part 2 (PROOF-PLAN.md, "Level 0"): the stored-block loop
# (sb_loop, stored_out) and the top statement for level 0.
import Base
import ./spec.bend as S
import ./stream.bend as St
import ./array.bend as Arr
import ./bytes.bend as By
import ./packed.bend as Pk
import ./link.bend as Lk
import ./sink.bend as Sk
import ./wsink.bend as Ws
import ./ubits.bend as U
import ./writer.bend as Wr
import ./stored.bend as Sd
import ./level0.bend as L0
import ../deflate.bend as D
import gralha-byte-words@0.1.0.0/words.bend as Words

# from_nat after to_nat
# ---------------------

# m increments of the zero word
def wfn(+n: Nat, m: Nat) -> Word(n):
  match m:
    case 0n:
      Word.zero(n)
    case 1n+k:
      Word.inc(n, wfn(n, k))

def wfn.dbl(+p: Nat, m: Nat) -> {wfn(1n+p, Nat.double(m)) == WCon{False{}, wfn(p, m)} : Word(1n+p)}:
  match m:
    case 0n:
      {==}
    case 1n+k:
      Equal.cong(Word(1n+p), Word(1n+p), x => Word.inc(1n+p, Word.inc(1n+p, x)), wfn(1n+p, Nat.double(k)), WCon{False{}, wfn(p, k)}, wfn.dbl(p, k))

law wfn.tn:
  for n: Nat
  for w: Word(n)
  {wfn(n, Word.to_nat(n, w)) == w : Word(n)}

def wfn.tn(n, w):
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+(+p):
      match w:
        case WCon{False{}, +t}:
          +e1 = wfn.dbl(p, Word.to_nat(p, t))
          +e2 = Equal.cong(Word(p), Word(1n+p), x => WCon{False{}, x}, wfn(p, Word.to_nat(p, t)), t, wfn.tn(p, t))
          Equal.trans(Word(1n+p), wfn(1n+p, Nat.double(Word.to_nat(p, t))), WCon{False{}, wfn(p, Word.to_nat(p, t))}, WCon{False{}, t}, e1, e2)
        case WCon{True{}, +t}:
          +e1 = Equal.cong(Word(1n+p), Word(1n+p), x => Word.inc(1n+p, x), wfn(1n+p, Nat.double(Word.to_nat(p, t))), WCon{False{}, wfn(p, Word.to_nat(p, t))}, wfn.dbl(p, Word.to_nat(p, t)))
          +e2 = Equal.cong(Word(p), Word(1n+p), x => WCon{True{}, x}, wfn(p, Word.to_nat(p, t)), t, wfn.tn(p, t))
          Equal.trans(Word(1n+p), Word.inc(1n+p, wfn(1n+p, Nat.double(Word.to_nat(p, t)))), WCon{True{}, wfn(p, Word.to_nat(p, t))}, WCon{True{}, t}, e1, e2)

def fn.w(m: Nat) -> {U32.from_nat(m) == U32{wfn(32n, m)} : U32}:
  match m:
    case 0n:
      {==}
    case 1n+k:
      Equal.cong(U32, U32, x => U32.inc(x), U32.from_nat(k), U32{wfn(32n, k)}, fn.w(k))

# from_nat inverts to_nat
def fn.tn(+x: U32) -> {U32.from_nat(U32.to_nat(x)) == x : U32}:
  match x:
    case U32{w}:
      Equal.trans(U32, U32.from_nat(Word.to_nat(32n, w)), U32{wfn(32n, Word.to_nat(32n, w))}, U32{w}, fn.w(Word.to_nat(32n, w)),
        Equal.cong(Word(32n), U32, y => U32{y}, wfn(32n, Word.to_nat(32n, w)), w, wfn.tn(32n, w)))

# the hypothesis BLK.view takes
def hfl(+len: U32, +L: Nat, +hL: {U32.to_nat(len) == L : Nat}) -> {U32.from_nat(L) == len : U32}:
  Equal.trans(U32, U32.from_nat(L), U32.from_nat(U32.to_nat(len)), len, Equal.cong(Nat, U32, z => U32.from_nat(z), L, U32.to_nat(len), Equal.sym(Nat, U32.to_nat(len), L, hL)), fn.tn(len))
