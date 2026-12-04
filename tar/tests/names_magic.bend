# Names at the edges of world_ok. tar x detects gzip by the magic 1f 8b,
# with or without z (as bsdtar does), so a plain archive whose first name
# starts with those two bytes is taken for gzip and does not extract:
# world_ok excludes it. An empty name and characters up to 255 round-trip.
# Prints [magic name plain, magic name gzip'd]: 1 for a round trip, 0
# otherwise; expected [0, 1]. names.bend has the other edge cases.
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

def main() -> List<&2, U32>:
  [rt(magic(), False{}), rt(magic(), True{})]
