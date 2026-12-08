# L0: bit lemmas over Word(n), least significant bit first. Each is proven
# by induction on the word length and a case split on the head bit.
import Base

law and_zero:
  for n: Nat
  for a: Word(n)
  {Word.and(n, a, Word.zero(n)) == Word.zero(n) : Word(n)}

def and_zero(n, a):
  match n:
    case 0n:
      match a:
        case WNil{}:
          {==}
    case 1n+p:
      match a:
        case WCon{False{}, t}:
          %and_zero(p, t) : {WCon{False{}, Word.and(p, t, Word.zero(p))} == WCon{False{}, _} : Word(1n+p)}
          {==}
        case WCon{True{}, t}:
          %and_zero(p, t) : {WCon{False{}, Word.and(p, t, Word.zero(p))} == WCon{False{}, _} : Word(1n+p)}
          {==}

law or_zero:
  for n: Nat
  for a: Word(n)
  {Word.or(n, a, Word.zero(n)) == a : Word(n)}

def or_zero(n, a):
  match n:
    case 0n:
      match a:
        case WNil{}:
          {==}
    case 1n+p:
      match a:
        case WCon{False{}, t}:
          %or_zero(p, t) : {WCon{False{}, Word.or(p, t, Word.zero(p))} == WCon{False{}, _} : Word(1n+p)}
          {==}
        case WCon{True{}, t}:
          %or_zero(p, t) : {WCon{True{}, Word.or(p, t, Word.zero(p))} == WCon{True{}, _} : Word(1n+p)}
          {==}

law and_comm:
  for n: Nat
  for a: Word(n)
  for b: Word(n)
  {Word.and(n, a, b) == Word.and(n, b, a) : Word(n)}

def and_comm(n, a, b):
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match a b:
        case WCon{False{}, at} WCon{False{}, bt}:
          %and_comm(p, at, bt) : {WCon{False{}, Word.and(p, at, bt)} == WCon{False{}, _} : Word(1n+p)}
          {==}
        case WCon{False{}, at} WCon{True{}, bt}:
          %and_comm(p, at, bt) : {WCon{False{}, Word.and(p, at, bt)} == WCon{False{}, _} : Word(1n+p)}
          {==}
        case WCon{True{}, at} WCon{False{}, bt}:
          %and_comm(p, at, bt) : {WCon{False{}, Word.and(p, at, bt)} == WCon{False{}, _} : Word(1n+p)}
          {==}
        case WCon{True{}, at} WCon{True{}, bt}:
          %and_comm(p, at, bt) : {WCon{True{}, Word.and(p, at, bt)} == WCon{True{}, _} : Word(1n+p)}
          {==}

# Bit k of a word, least significant first; False past the word's length.
def at(n: Nat, w: Word(n), k: Nat) -> Bool:
  match n:
    case 0n:
      False{}
    case 1n+p:
      match w:
        case WCon{b, t}:
          match k:
            case 0n:
              b
            case 1n+q:
              at(p, t, q)

law at_and:
  for n: Nat
  for a: Word(n)
  for b: Word(n)
  for k: Nat
  {at(n, Word.and(n, a, b), k) == Bool.and(at(n, a, k), at(n, b, k)) : Bool}

def at_and(n, a, b, k):
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match a b:
        case WCon{x, at} WCon{y, bt}:
          match k:
            case 0n:
              {==}
            case 1n+q:
              at_and(p, at, bt, q)

law at_or:
  for n: Nat
  for a: Word(n)
  for b: Word(n)
  for k: Nat
  {at(n, Word.or(n, a, b), k) == Bool.or(at(n, a, k), at(n, b, k)) : Bool}

def at_or(n, a, b, k):
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match a b:
        case WCon{x, at} WCon{y, bt}:
          match k:
            case 0n:
              {==}
            case 1n+q:
              at_or(p, at, bt, q)

law at_zero:
  for n: Nat
  for k: Nat
  {at(n, Word.zero(n), k) == False{} : Bool}

def at_zero(n, k):
  match n:
    case 0n:
      {==}
    case 1n+p:
      match k:
        case 0n:
          {==}
        case 1n+q:
          at_zero(p, q)
