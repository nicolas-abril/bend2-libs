# resolve.bend's rmap_go against specx.bend's rmap: a 40-byte window
# packed four bytes to a word, lanes holding literals, markers into the
# window, a marker past it (0) and the last marker 256 + 32767.
import Base
import ../resolve.bend as R
import ../specx.bend as X
import ../../deflate/SPEC.bend as S
import ../../byte-words/words.bend as Words

def win(n: Nat, +i: Nat) -> List<&2, U32>:
  match n:
    case 0n:
      []
    case 1n+m:
      Con{(U32.from_nat(Nat.add(Nat.mul(i, 7n), 3n)) .&. 255 : U32), win(m, 1n+i)}

# word q of xs, per elements of `bits` bits to a word
def word(r: Nat, +xs: List<&2, U32>, +q: Nat, +per: Nat, +bits: Nat) -> U32:
  match r:
    case 0n:
      0
    case 1n+(+m):
      +x = S.at(xs, Nat.add(Nat.mul(q, per), m))
      (word(m, xs, q, per, bits) .|. (x << Nat.mul(m, bits) : U32) : U32)

# words 0 .. n-1 of xs into a
def pack(n: Nat, +xs: List<&2, U32>, a: Array<U32>, +q: Nat, +per: Nat, +bits: Nat) -> Array<U32>:
  match n:
    case 0n:
      a
    case 1n+m:
      pack(m, xs, Array.set(U32, a, U32.from_nat(q), word(per, xs, q, per, bits)), 1n+q, per, bits)

def YS() -> List<&2, U32>:
  [65, 256, 261, 66, 295, 356, 255, 33023, 0, 258]

def bytes(n: Nat, r: Array<U32> & U32, +j: U32) -> List<&2, U32>:
  match n:
    case 0n:
      []
    case 1n+m:
      (a, b) = r
      +bb = b
      Con{bb, bytes(m, Words.byte_at(a, j), (j + 1 : U32))}

def sink_bytes(s: Words.Sink) -> List<&2, U32>:
  match s:
    case Words.Sink{a, cap, pos}:
      +p = pos
      bytes(U32.to_nat(p), Words.byte_at(a, 0), 1)

def rs_out(st: R.Rs) -> Words.Sink:
  match st:
    case R.Rs{w, y, out}:
      out

def shows(xs: List<&2, U32>) -> String:
  match xs:
    case Nil{}:
      ""
    case Con{+h, t}:
      U32.show(h) ++ " " ++ shows(t)

def same(xs: List<&2, U32>, ys: List<&2, U32>) -> Bool:
  match xs ys:
    case Nil{} Nil{}:
      True{}
    case Con{+a, r} Con{+b, q}:
      Bool.and(U32.is_eq(a, b), same(r, q))
    case _ _:
      False{}

def main() -> String:
  +wl = win(40n, 0n)
  w = pack(10n, wl, Array.new(U32, 13n, 0), 0n, 4n, 8n)
  y = pack(5n, YS(), Array.new(U32, 4n, 0), 0n, 2n, 16n)
  +got = sink_bytes(rs_out(R.rmap_go(List.length(&2, U32, YS()), R.Rs{w, y, Words.sink_new()}, 0)))
  +want = sink_bytes(R.put_all(X.rmap(wl, YS()), Words.sink_new()))
  "got " ++ shows(got) ++ "\nok " ++ Bool.show(same(got, want))
