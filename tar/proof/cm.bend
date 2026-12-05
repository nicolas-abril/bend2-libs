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

# every name has a file
def allf(+W: List<&2, Tar.Wf>, xs: List<&2, String>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{h, t}:
      +nm = h
      Bool.and(Tar.found(W, nm), allf(W, t))

# a file's size as tar c is told it
def sz(+W: List<&2, Tar.Wf>, +h: String) -> U32:
  Tar.lsize(Tar.look(W, h), 0)

# one name of the manifest: its size request, answered (the file found)
def MAN1(+h: String, t: List<&2, String>, acc: List<&1, Ustar.Tm>, +gz: Bool, +level: U32, +dep: U32, +pay: U32, +out: List<&2, U32>, +W: List<&2, Tar.Wf>, +th: U32, p: Nat, +hf: {Tar.found(W, h) == True{} : Bool})
    -> {Tar.wc_go(1n+p, Tar.wc_turn(Tar.man_next(Con{h, t}, acc, cfg(gz, level, dep, pay)), out, W, th), W, th) == Tar.wc_go(p, Tar.wc_turn(Tar.man_next(t, Con{Ustar.Tm{h, sz(W, h)}, acc}, cfg(gz, level, dep, pay)), out, W, th), W, th) : List<&2, U32>}:
  %Equal.sym(Bool, Tar.found(W, h), True{}, hf) : {Tar.wc_go(1n+p, Tar.Wt{Tar.SMan{h, t, acc, cfg(gz, level, dep, pay)}, Tar.wc_size(_, Tar.lsize(Tar.look(W, h), 0), out)}, W, th) == Tar.wc_go(p, Tar.wc_turn(Tar.man_next(t, Con{Ustar.Tm{h, sz(W, h)}, acc}, cfg(gz, level, dep, pay)), out, W, th), W, th) : List<&2, U32>}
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
      mrev(W, t, Con{M.TmD{nm, sz(W, nm)}, acc})

def MAN(+names: List<&2, String>, +A: List<&2, M.TmD>, +gz: Bool, +level: U32, +dep: U32, +pay: U32, +out: List<&2, U32>, +W: List<&2, Tar.Wf>, +th: U32, +p: Nat, +hf: {allf(W, names) == True{} : Bool})
    -> {Tar.wc_go(Nat.add(nlen(names), p), Tar.wc_turn(Tar.man_next(names, M.tup(A), cfg(gz, level, dep, pay)), out, W, th), W, th) == Tar.wc_go(p, Tar.wc_turn(Tar.man_next([], M.tup(mrev(W, names, A)), cfg(gz, level, dep, pay)), out, W, th), W, th) : List<&2, U32>}:
  match names:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.trans(List<&2, U32>, Tar.wc_go(Nat.add(nlen(Con{h, t}), p), Tar.wc_turn(Tar.man_next(Con{h, t}, M.tup(A), cfg(gz, level, dep, pay)), out, W, th), W, th),
        Tar.wc_go(Nat.add(nlen(t), p), Tar.wc_turn(Tar.man_next(t, M.tup(Con{M.TmD{h, sz(W, h)}, A}), cfg(gz, level, dep, pay)), out, W, th), W, th),
        Tar.wc_go(p, Tar.wc_turn(Tar.man_next([], M.tup(mrev(W, t, Con{M.TmD{h, sz(W, h)}, A})), cfg(gz, level, dep, pay)), out, W, th), W, th),
        MAN1(h, t, M.tup(A), gz, level, dep, pay, out, W, th, Nat.add(nlen(t), p), Arr.BP.and.l(Tar.found(W, h), allf(W, t), hf)),
        MAN(t, Con{M.TmD{h, sz(W, h)}, A}, gz, level, dep, pay, out, W, th, p, Arr.BP.and.r(Tar.found(W, h), allf(W, t), hf)))

# the manifest's check (Tar.ck_go) over a Data copy: acc onto B, seen the
# names put back so far
def ckf(B: List<&2, M.TmD>, ok: Bool) -> Bool:
  match B:
    case Nil{}:
      ok
    case Con{M.TmD{n, s}, t}:
      Bool.and(Bool.not(Tar.magic(n)), ok)

def ckok(A: List<&2, M.TmD>, B: List<&2, M.TmD>, +seen: List<&2, String>, +tot: U32, ok: Bool) -> Bool:
  match A:
    case Nil{}:
      ckf(B, Bool.and(ok, U32.is_le(tot, 1073740800)))
    case Con{M.TmD{n, s}, t}:
      +nm = n
      +z = s
      ckok(t, Con{M.TmD{nm, z}, B}, Con{nm, seen}, Tar.tot_add(tot, z), Bool.and(Bool.and(Tar.tm_ok(nm, z), Tar.unseen(nm, seen)), ok))

def CKL(A: List<&2, M.TmD>, +B: List<&2, M.TmD>, +seen: List<&2, String>, +tot: U32, ok: Bool) -> {Tar.ck_go(M.tup(A), M.tup(B), seen, tot, ok) == Tar.Ck{ckok(A, B, seen, tot, ok), M.tup(List.reverse.go(&2, M.TmD, A, B))} : Tar.Ck}:
  match A:
    case Nil{}:
      match B:
        case Nil{}:
          {==}
        case Con{M.TmD{n, s}, t}:
          {==}
    case Con{M.TmD{+n, +s}, +t}:
      CKL(t, Con{M.TmD{n, s}, B}, Con{n, seen}, Tar.tot_add(tot, s), Bool.and(Bool.and(Tar.tm_ok(n, s), Tar.unseen(n, seen)), ok))

# the manifest checked, the output opened, the body begins
def END(+A: List<&2, M.TmD>, +gz: Bool, +level: U32, +dep: U32, +pay: U32, +out: List<&2, U32>, +W: List<&2, Tar.Wf>, +th: U32, +p: Nat, +hok: {ckok(A, [], [], 0, True{}) == True{} : Bool})
    -> {Tar.wc_go(1n+p, Tar.wc_turn(Tar.man_next([], M.tup(A), cfg(gz, level, dep, pay)), out, W, th), W, th) == Tar.wc_go(p, Tar.wc_turn(Tar.begin_body(gz, M.tup(List.reverse(&2, M.TmD, A)), cfg(gz, level, dep, pay)), out, W, th), W, th) : List<&2, U32>}:
  %Equal.sym(Tar.Ck, Tar.ck_go(M.tup(A), [], [], 0, True{}), Tar.Ck{ckok(A, [], [], 0, True{}), M.tup(List.reverse.go(&2, M.TmD, A, []))}, CKL(A, [], [], 0, True{})) : {Tar.wc_go(1n+p, Tar.wc_turn(Tar.man_end(_, cfg(gz, level, dep, pay)), out, W, th), W, th) == Tar.wc_go(p, Tar.wc_turn(Tar.begin_body(gz, M.tup(List.reverse(&2, M.TmD, A)), cfg(gz, level, dep, pay)), out, W, th), W, th) : List<&2, U32>}
  %Equal.sym(Bool, ckok(A, [], [], 0, True{}), True{}, hok) : {Tar.wc_go(1n+p, Tar.wc_turn(Tar.man_go(_, M.tup(List.reverse.go(&2, M.TmD, A, [])), cfg(gz, level, dep, pay)), out, W, th), W, th) == Tar.wc_go(p, Tar.wc_turn(Tar.begin_body(gz, M.tup(List.reverse(&2, M.TmD, A)), cfg(gz, level, dep, pay)), out, W, th), W, th) : List<&2, U32>}
  {==}

def rgo(x: List<&2, M.TmD>, +y: List<&2, M.TmD>) -> {List.reverse.go(&1, Ustar.Tm, M.tup(x), M.tup(y)) == M.tup(List.reverse.go(&2, M.TmD, x, y)) : List<&1, Ustar.Tm>}:
  match x:
    case Nil{}:
      {==}
    case Con{M.TmD{+n, +s}, +t}:
      rgo(t, Con{M.TmD{n, s}, y})

def REV(+x: List<&2, M.TmD>) -> {List.reverse(&1, Ustar.Tm, M.tup(x)) == M.tup(List.reverse(&2, M.TmD, x)) : List<&1, Ustar.Tm>}:
  rgo(x, [])
