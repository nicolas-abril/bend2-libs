# tar create's spine, part 0: the start and the manifest. The worker count
# answered, create_cfg sets the batches up (S0); each name costs a turn for
# its size (MAN1, MAN); the output opened, the first batch starts (END).
import Base
import ../../deflate/proof/array.bend as Arr
import ../../deflate/proof/packed.bend as Pk
import ../../deflate/proof/link.bend as Lk
import ../../deflate/roundtrip.bend as R
import ../../deflate/tar.bend as T
import ../../ustar/ustar.bend as Ustar
import ../../byte-words/words.bend as Words
import ../core.bend as Tar
import ./fm.bend as M

# a create's settings, verbose off, written to "out"
def cfg(+gz: Bool, +level: U32, +dep: U32, +pay: U32) -> Tar.Cfg:
  Tar.Cfg{gz, False{}, "out", level, dep, Tar.batch_cap(dep), pay}

# one name of the manifest: its size request, answered
def MAN1(+h: String, t: List<&2, String>, acc: List<&1, Ustar.Tm>, +gz: Bool, +level: U32, +dep: U32, +pay: U32, +out: List<&2, U32>, +W: List<&2, Tar.Wf>, +th: U32, p: Nat)
    -> {Tar.wc_go(1n+p, Tar.wc_turn(Tar.man_next(Con{h, t}, acc, cfg(gz, level, dep, pay)), out, W, th), W, th) == Tar.wc_go(p, Tar.wc_turn(Tar.man_next(t, Con{Ustar.Tm{h, Tar.llen(Tar.look(W, h), 0)}, acc}, cfg(gz, level, dep, pay)), out, W, th), W, th) : List<&2, U32>}:
  {==}

def S0(names: List<&2, String>, +gz: Bool, +level: U32, +W: List<&2, Tar.Wf>, +th: U32, p: Nat)
    -> {Tar.wc_go(1n+p, Tar.wc_turn(Tar.create_start(names, gz, False{}, "out", level), [], W, th), W, th) == Tar.wc_go(p, Tar.wc_turn(Tar.man_next(names, [], cfg(gz, level, Tar.batch_depth(Tar.batch_chunk_budget(th)), (Tar.batch_chunk_budget(th) * 253952 : U32))), [], W, th), W, th) : List<&2, U32>}:
  {==}

def nlen(xs: List<&2, String>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{h, t}:
      1n+nlen(t)

# the manifest so far, most recent first
def mrev(+W: List<&2, Tar.Wf>, xs: List<&2, String>, acc: List<&2, M.TmD>) -> List<&2, M.TmD>:
  match xs:
    case Nil{}:
      acc
    case Con{h, t}:
      +nm = h
      mrev(W, t, Con{M.TmD{nm, Tar.llen(Tar.look(W, nm), 0)}, acc})

def MAN(+names: List<&2, String>, +A: List<&2, M.TmD>, +gz: Bool, +level: U32, +dep: U32, +pay: U32, +out: List<&2, U32>, +W: List<&2, Tar.Wf>, +th: U32, +p: Nat)
    -> {Tar.wc_go(Nat.add(nlen(names), p), Tar.wc_turn(Tar.man_next(names, M.tup(A), cfg(gz, level, dep, pay)), out, W, th), W, th) == Tar.wc_go(p, Tar.wc_turn(Tar.man_next([], M.tup(mrev(W, names, A)), cfg(gz, level, dep, pay)), out, W, th), W, th) : List<&2, U32>}:
  match names:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.trans(List<&2, U32>, Tar.wc_go(Nat.add(nlen(Con{h, t}), p), Tar.wc_turn(Tar.man_next(Con{h, t}, M.tup(A), cfg(gz, level, dep, pay)), out, W, th), W, th),
        Tar.wc_go(Nat.add(nlen(t), p), Tar.wc_turn(Tar.man_next(t, M.tup(Con{M.TmD{h, Tar.llen(Tar.look(W, h), 0)}, A}), cfg(gz, level, dep, pay)), out, W, th), W, th),
        Tar.wc_go(p, Tar.wc_turn(Tar.man_next([], M.tup(mrev(W, t, Con{M.TmD{h, Tar.llen(Tar.look(W, h), 0)}, A})), cfg(gz, level, dep, pay)), out, W, th), W, th),
        MAN1(h, t, M.tup(A), gz, level, dep, pay, out, W, th, Nat.add(nlen(t), p)),
        MAN(t, Con{M.TmD{h, Tar.llen(Tar.look(W, h), 0)}, A}, gz, level, dep, pay, out, W, th, p))

# the output opened, the body begins
def END(+A: List<&2, M.TmD>, +gz: Bool, +level: U32, +dep: U32, +pay: U32, +out: List<&2, U32>, +W: List<&2, Tar.Wf>, +th: U32, +p: Nat)
    -> {Tar.wc_go(1n+p, Tar.wc_turn(Tar.man_next([], M.tup(A), cfg(gz, level, dep, pay)), out, W, th), W, th) == Tar.wc_go(p, Tar.wc_turn(Tar.begin_body(gz, List.reverse(&1, Ustar.Tm, M.tup(A)), cfg(gz, level, dep, pay)), out, W, th), W, th) : List<&2, U32>}:
  {==}

def rgo(x: List<&2, M.TmD>, +y: List<&2, M.TmD>) -> {List.reverse.go(&1, Ustar.Tm, M.tup(x), M.tup(y)) == M.tup(List.reverse.go(&2, M.TmD, x, y)) : List<&1, Ustar.Tm>}:
  match x:
    case Nil{}:
      {==}
    case Con{M.TmD{+n, +s}, +t}:
      rgo(t, Con{M.TmD{n, s}, y})

def REV(+x: List<&2, M.TmD>) -> {List.reverse(&1, Ustar.Tm, M.tup(x)) == M.tup(List.reverse(&2, M.TmD, x)) : List<&1, Ustar.Tm>}:
  rgo(x, [])
