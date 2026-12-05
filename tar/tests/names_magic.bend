# Names that need a pax header. tar x detects gzip by the magic 1f 8b,
# with or without z (as bsdtar does), so tar c puts a first name starting
# with those two bytes in a pax header, and the archive never starts with
# it. A name over 100 bytes (here 300, with '/'s, and 4096) goes in a pax
# header too; one over 4096 bytes is refused (tar c dies, writes nothing).
# Prints [magic plain, magic gzip'd, 300 plain, 300 gzip'd, 4096 plain,
# 4097 dies]: 1 for each as described; expected [1, 1, 1, 1, 1, 1].
# names.bend has the other edge cases. Run it compiled (bend -o): the
# interpreter takes minutes on the 4096-byte names.
import Base
import ../core.bend as Tar

def leq(xs: List<&2, U32>, ys: List<&2, U32>, ok: Bool) -> Bool:
  match xs, ys:
    case Nil{}, Nil{}:
      ok
    case Con{x, xt}, Con{y, yt}:
      leq(xt, yt, ok && U32.is_eq(x, y))
    case a, b:
      False{}

def same(xs: List<&2, Tar.Wf>, ys: List<&2, Tar.Wf>, ok: Bool) -> Bool:
  match xs, ys:
    case Nil{}, Nil{}:
      ok
    case Con{Tar.Wf{n, b}, xt}, Con{Tar.Wf{m, c}, yt}:
      same(xt, yt, ok && String.eq(n, m) && leq(b, c, True{}))
    case a, b:
      False{}

def b2u(b: Bool) -> U32:
  match b:
    case True{}:
      1
    case False{}:
      0

def names(ws: List<&2, Tar.Wf>) -> List<&2, String>:
  match ws:
    case Nil{}:
      []
    case Con{Tar.Wf{n, b}, t}:
      n <> names(t)

def rt(+w: List<&2, Tar.Wf>, +gz: Bool) -> U32:
  b2u(same(Tar.run_extract(Tar.run_create(w, names(w), gz, 6, 1), gz), w, True{}))

def magic() -> List<&2, Tar.Wf>:
  [Tar.Wf{SCon{Chr{31}, SCon{Chr{139}, "x"}}, [1, 2, 3]}]

def empty() -> List<&2, Tar.Wf>:
  [Tar.Wf{"", [5]}, Tar.Wf{"b", [6]}]

def high() -> List<&2, Tar.Wf>:
  [Tar.Wf{SCon{Chr{255}, SCon{Chr{128}, SCon{Chr{1}, ""}}}, [255, 0, 128]}]

# n copies of "abcdefghi/" in front of tail
def long(n: Nat, tail: String) -> String:
  match n:
    case 0n:
      tail
    case 1n+p:
      "abcdefghi/" ++ long(p, tail)

def lw(+name: String) -> List<&2, Tar.Wf>:
  [Tar.Wf{"short", [7, 8]}, Tar.Wf{name, [1, 2, 3, 4]}, Tar.Wf{"after", [9]}]

def dies(+w: List<&2, Tar.Wf>) -> U32:
  b2u(Tar.create_died(w, names(w), False{}, 6, 1))

def main() -> List<&2, U32>:
  [rt(magic(), False{}), rt(magic(), True{}), rt(lw(long(30n, "")), False{}), rt(lw(long(30n, "")), True{}), rt(lw(long(409n, "abcdef")), False{}), dies(lw(long(409n, "abcdefg")))]
