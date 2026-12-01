# L0: U32 arithmetic lemmas (sub_add's cases generated; see PROOF-PLAN.md).
import Base

# Subtracting then adding c gives a back. Word.sub is adc with the second
# operand inverted and carry True, Word.add is adc with carry False; when the
# subtraction's carry is k, the addition's is Bool.not(k), bit after bit.
law sub_add_w:
  for n: Nat
  for a: Word(n)
  for c: Word(n)
  for k: Bool
  {Word.adc(n, Word.adc(n, a, c, True{}, k), c, False{}, Bool.not(k)) == a : Word(n)}

def sub_add_w(n, a, c, k):
  match n:
    case 0n:
      match a c:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match a c k:
        case WCon{False{}, at} WCon{False{}, ct} False{}:
          %sub_add_w(p, at, ct, False{}) : {WCon{False{}, Word.adc(p, Word.adc(p, at, ct, True{}, False{}), ct, False{}, True{})} == WCon{False{}, _} : Word(1n+p)}
          {==}
        case WCon{False{}, at} WCon{False{}, ct} True{}:
          %sub_add_w(p, at, ct, True{}) : {WCon{False{}, Word.adc(p, Word.adc(p, at, ct, True{}, True{}), ct, False{}, False{})} == WCon{False{}, _} : Word(1n+p)}
          {==}
        case WCon{False{}, at} WCon{True{}, ct} False{}:
          %sub_add_w(p, at, ct, False{}) : {WCon{False{}, Word.adc(p, Word.adc(p, at, ct, True{}, False{}), ct, False{}, True{})} == WCon{False{}, _} : Word(1n+p)}
          {==}
        case WCon{False{}, at} WCon{True{}, ct} True{}:
          %sub_add_w(p, at, ct, False{}) : {WCon{False{}, Word.adc(p, Word.adc(p, at, ct, True{}, False{}), ct, False{}, True{})} == WCon{False{}, _} : Word(1n+p)}
          {==}
        case WCon{True{}, at} WCon{False{}, ct} False{}:
          %sub_add_w(p, at, ct, True{}) : {WCon{True{}, Word.adc(p, Word.adc(p, at, ct, True{}, True{}), ct, False{}, False{})} == WCon{True{}, _} : Word(1n+p)}
          {==}
        case WCon{True{}, at} WCon{False{}, ct} True{}:
          %sub_add_w(p, at, ct, True{}) : {WCon{True{}, Word.adc(p, Word.adc(p, at, ct, True{}, True{}), ct, False{}, False{})} == WCon{True{}, _} : Word(1n+p)}
          {==}
        case WCon{True{}, at} WCon{True{}, ct} False{}:
          %sub_add_w(p, at, ct, False{}) : {WCon{True{}, Word.adc(p, Word.adc(p, at, ct, True{}, False{}), ct, False{}, True{})} == WCon{True{}, _} : Word(1n+p)}
          {==}
        case WCon{True{}, at} WCon{True{}, ct} True{}:
          %sub_add_w(p, at, ct, True{}) : {WCon{True{}, Word.adc(p, Word.adc(p, at, ct, True{}, True{}), ct, False{}, False{})} == WCon{True{}, _} : Word(1n+p)}
          {==}

law sub_add:
  for a: U32
  for c: U32
  {U32.add(U32.sub(a, c), c) == a : U32}

def sub_add(a, c):
  match a c:
    case U32{x} U32{y}:
      Equal.cong(Word(32n), U32, v => U32{v}, Word.adc(32n, Word.adc(32n, x, y, True{}, True{}), y, False{}, False{}), x, sub_add_w(32n, x, y, True{}))

