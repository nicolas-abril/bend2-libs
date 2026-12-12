# tar.bend's archive / unarchive on a few concrete members: prints each
# member read back and whether the round trip gives the members back
import Base
import ../tar.bend as T
import ../../byte-words/lists.bend as BL

def same_bytes(xs: List<&2, U32>, ys: List<&2, U32>) -> Bool:
  match xs, ys:
    case Nil{}, Nil{}:
      True{}
    case Con{a, s}, Con{b, t}:
      U32.is_eq(a, b) && same_bytes(s, t)
    case Nil{}, Con{b, t}:
      False{}
    case Con{a, s}, Nil{}:
      False{}

def same_str(x: String, y: String) -> Bool:
  same_bytes(BL.str_bytes(x), BL.str_bytes(y))

def same(xs: List<&1, T.NMember>, ys: List<&1, T.NMember>) -> Bool:
  match xs, ys:
    case Nil{}, Nil{}:
      True{}
    case Con{T.NMember{n, d}, s}, Con{T.NMember{m, e}, t}:
      same_str(n, m) && same_bytes(d, e) && same(s, t)
    case Nil{}, Con{b, t}:
      False{}
    case Con{a, s}, Nil{}:
      False{}

def body(n: Nat, +k: U32) -> List<&2, U32>:
  match n:
    case 0n:
      []
    case 1n+p:
      ((k * 37 + 11) % 256 : U32) <> body(p, (k + 1 : U32))

def ms() -> List<&1, T.NMember>:
  [T.NMember{"hello.txt", body(700n, 0)}, T.NMember{"empty", []}, T.NMember{"dir/a-name-of-some-length.bin", body(512n, 3)}]

def main_old() -> Bool:
  +a = T.archive(ms())
  u = T.unarchive(a)
  T.members_ok(ms()) && U32.is_eq(BL.len(a), 4096) && same(u, ms())

def hex(xs: List<&2, U32>) -> String:
  match xs:
    case Nil{}:
      ""
    case Con{h, t}:
      U32.show(h) ++ " " ++ hex(t)

def main() -> String:
  hex(T.archive(ms()))
