# tar create's stream is the model's archive: the manifest of a world's
# names (mrev, reversed by first_batch) is tms, and with distinct names
# each look finds the file itself, so ms over it is T.archive (GL).
import Base
import ../../deflate/proof/array.bend as Arr
import ../../deflate/proof/packed.bend as Pk
import ../../deflate/proof/tar1.bend as T1
import ../../deflate/proof/tar2.bend as T2
import ../../deflate/tar.bend as T
import ../../deflate/roundtrip.bend as R
import ../../ustar/ustar.bend as Ustar
import ../core.bend as Tar
import ../world.bend as Wo
import ./fm.bend as M
import ./cm.bend as CM

# the manifest of xs, in order
def tms(+W: List<&2, Tar.Wf>, xs: List<&2, String>) -> List<&2, M.TmD>:
  match xs:
    case Nil{}:
      []
    case Con{h, t}:
      +nm = h
      M.TmD{nm, Tar.llen(Tar.look(W, nm), 0)} <> tms(W, t)

# the manifest of xs as tar c is told it (sizes by Tar.lsize)
def tmsL(+W: List<&2, Tar.Wf>, xs: List<&2, String>) -> List<&2, M.TmD>:
  match xs:
    case Nil{}:
      []
    case Con{h, t}:
      +nm = h
      M.TmD{nm, CM.sz(W, nm)} <> tmsL(W, t)

def MR(+W: List<&2, Tar.Wf>, xs: List<&2, String>, +acc: List<&2, M.TmD>) -> {CM.mrev(W, xs, acc) == List.reverse.go(&2, M.TmD, tmsL(W, xs), acc) : List<&2, M.TmD>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      MR(W, t, Con{M.TmD{h, CM.sz(W, h)}, acc})

def RR(a: List<&2, M.TmD>, +b: List<&2, M.TmD>) -> {List.reverse.go(&2, M.TmD, List.reverse.go(&2, M.TmD, a, b), []) == List.reverse.go(&2, M.TmD, b, a) : List<&2, M.TmD>}:
  match a:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      RR(t, Con{h, b})

# the members first_batch starts from
def MEM(+W: List<&2, Tar.Wf>, +xs: List<&2, String>) -> {List.reverse(&2, M.TmD, CM.mrev(W, xs, [])) == tmsL(W, xs) : List<&2, M.TmD>}:
  Equal.trans(List<&2, M.TmD>, List.reverse(&2, M.TmD, CM.mrev(W, xs, [])), List.reverse.go(&2, M.TmD, List.reverse.go(&2, M.TmD, tmsL(W, xs), []), []), tmsL(W, xs),
    Equal.cong(List<&2, M.TmD>, List<&2, M.TmD>, z => List.reverse.go(&2, M.TmD, z, []), CM.mrev(W, xs, []), List.reverse.go(&2, M.TmD, tmsL(W, xs), []), MR(W, xs, [])),
    RR(tmsL(W, xs), []))

# Sizes
# -----

# every file of xs at most 2^30 bytes, as tar c is told
def small(+W: List<&2, Tar.Wf>, xs: List<&2, String>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{h, t}:
      +nm = h
      Bool.and(U32.is_le(CM.sz(W, nm), 1073741824), small(W, t))

# a saturated count stays saturated
def LMAX(xs: List<&2, U32>) -> {Tar.lsize(xs, 4294967295) == 4294967295 : U32}:
  match xs:
    case Nil{}:
      {==}
    case Con{h, t}:
      LMAX(t)

# a size at most 2^30 is the length
def LSZ(xs: List<&2, U32>, +a: U32, b: Bool, +e: {U32.is_eq(a, 4294967295) == b : Bool}, +h: {U32.is_le(Tar.lsize(xs, a), 1073741824) == True{} : Bool}) -> {Tar.lsize(xs, a) == Tar.llen(xs, a) : U32}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, +t}:
      match b:
        case False{}:
          +ep = Equal.cong(Bool, U32, c => Tar.pick(c, a, (a + 1 : U32)), U32.is_eq(a, 4294967295), False{}, e)
          +h1 = Equal.trans(Bool, U32.is_le(Tar.lsize(t, (a + 1 : U32)), 1073741824), U32.is_le(Tar.lsize(t, Tar.pick(U32.is_eq(a, 4294967295), a, (a + 1 : U32))), 1073741824), True{}, Equal.cong(U32, Bool, z => U32.is_le(Tar.lsize(t, z), 1073741824), (a + 1 : U32), Tar.pick(U32.is_eq(a, 4294967295), a, (a + 1 : U32)), Equal.sym(U32, Tar.pick(U32.is_eq(a, 4294967295), a, (a + 1 : U32)), (a + 1 : U32), ep)), h)
          Equal.trans(U32, Tar.lsize(t, Tar.pick(U32.is_eq(a, 4294967295), a, (a + 1 : U32))), Tar.lsize(t, (a + 1 : U32)), Tar.llen(t, (a + 1 : U32)), Equal.cong(U32, U32, z => Tar.lsize(t, z), Tar.pick(U32.is_eq(a, 4294967295), a, (a + 1 : U32)), (a + 1 : U32), ep), LSZ(t, (a + 1 : U32), U32.is_eq((a + 1 : U32), 4294967295), {==}, h1))
        case True{}:
          +ea = T2.ueq(a, 4294967295, e)
          +ep = Equal.trans(U32, Tar.pick(U32.is_eq(a, 4294967295), a, (a + 1 : U32)), Tar.pick(True{}, a, (a + 1 : U32)), 4294967295, Equal.cong(Bool, U32, c => Tar.pick(c, a, (a + 1 : U32)), U32.is_eq(a, 4294967295), True{}, e), ea)
          +ex = Equal.trans(U32, Tar.lsize(t, Tar.pick(U32.is_eq(a, 4294967295), a, (a + 1 : U32))), Tar.lsize(t, 4294967295), 4294967295, Equal.cong(U32, U32, z => Tar.lsize(t, z), Tar.pick(U32.is_eq(a, 4294967295), a, (a + 1 : U32)), 4294967295, ep), LMAX(t))
          Arr.C1.Bool.clash.ft({Tar.lsize(Con{x, t}, a) == Tar.llen(Con{x, t}, a) : U32}, Equal.trans(Bool, False{}, U32.is_le(Tar.lsize(t, Tar.pick(U32.is_eq(a, 4294967295), a, (a + 1 : U32))), 1073741824), True{}, Equal.cong(U32, Bool, z => U32.is_le(z, 1073741824), 4294967295, Tar.lsize(t, Tar.pick(U32.is_eq(a, 4294967295), a, (a + 1 : U32))), Equal.sym(U32, Tar.lsize(t, Tar.pick(U32.is_eq(a, 4294967295), a, (a + 1 : U32))), 4294967295, ex)), h))

# with every size at most 2^30, the manifest tar c is told is the files'
def TL(+W: List<&2, Tar.Wf>, xs: List<&2, String>, +h: {small(W, xs) == True{} : Bool}) -> {tmsL(W, xs) == tms(W, xs) : List<&2, M.TmD>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +e = LSZ(Tar.look(W, x), 0, U32.is_eq(0, 4294967295), {==}, Arr.BP.and.l(U32.is_le(CM.sz(W, x), 1073741824), small(W, t), h))
      Equal.trans(List<&2, M.TmD>, Con{M.TmD{x, CM.sz(W, x)}, tmsL(W, t)}, Con{M.TmD{x, Tar.llen(Tar.look(W, x), 0)}, tmsL(W, t)}, Con{M.TmD{x, Tar.llen(Tar.look(W, x), 0)}, tms(W, t)},
        Equal.cong(U32, List<&2, M.TmD>, z => Con{M.TmD{x, z}, tmsL(W, t)}, CM.sz(W, x), Tar.llen(Tar.look(W, x), 0), e),
        Equal.cong(List<&2, M.TmD>, List<&2, M.TmD>, z => Con{M.TmD{x, Tar.llen(Tar.look(W, x), 0)}, z}, tmsL(W, t), tms(W, t), TL(W, t, Arr.BP.and.r(U32.is_le(CM.sz(W, x), 1073741824), small(W, t), h))))

# Names
# -----

def ncmp(n: Nat) -> {Nat.cmp(n, n) == EQ{} : Cmp}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      ncmp(p)

def ucmp(+x: U32) -> {U32.cmp(x, x) == EQ{} : Cmp}:
  Equal.trans(Cmp, U32.cmp(x, x), Nat.cmp(U32.to_nat(x), U32.to_nat(x)), EQ{}, Equal.sym(Cmp, Nat.cmp(U32.to_nat(x), U32.to_nat(x)), U32.cmp(x, x), Arr.BP.U.cmp(x, x)), ncmp(U32.to_nat(x)))

def ueqr(+x: U32) -> {U32.is_eq(x, x) == True{} : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), U32.cmp(x, x), EQ{}, ucmp(x))

def seq(s: String) -> {String.eq(s, s) == True{} : Bool}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+x}, +t}:
      Equal.trans(Bool, String.eq.go(t, t, U32.is_eq(x, x)), String.eq.go(t, t, True{}), True{},
        Equal.cong(Bool, Bool, c => String.eq.go(t, t, c), U32.is_eq(x, x), True{}, ueqr(x)), seq(t))

def nott(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def andl(a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      Arr.C1.Bool.clash.ft({False{} == True{} : Bool}, h)

def andr(a: Bool, +b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      Arr.C1.Bool.clash.ft({b == True{} : Bool}, h)

# a look past a file of another name
def lk.sk(+n: String, +b: List<&2, U32>, +t: List<&2, Tar.Wf>, +x: String, +h: {String.eq(n, x) == False{} : Bool}) -> {Tar.look(Con{Tar.Wf{n, b}, t}, x) == Tar.look(t, x) : List<&2, U32>}:
  Equal.cong(Bool, List<&2, U32>, c => Tar.lsel(c, b, Tar.look(t, x)), String.eq(n, x), False{}, h)

def lk.me(+n: String, +b: List<&2, U32>, +t: List<&2, Tar.Wf>) -> {Tar.look(Con{Tar.Wf{n, b}, t}, n) == b : List<&2, U32>}:
  Equal.cong(Bool, List<&2, U32>, c => Tar.lsel(c, b, Tar.look(t, n)), String.eq(n, n), True{}, seq(n))

# The stream
# ----------

# one member's bytes, then rest, as ms writes them
def mb(+n: String, +x: List<&2, U32>, +rest: List<&2, U32>) -> List<&2, U32>:
  T.app(M.hbytes(n, Tar.llen(x, 0)), T.app(x, T.app(T.zeros(U32.to_nat(Ustar.padding(Tar.llen(x, 0)))), rest)))

# past a file whose name xs do not have, ms is the same
def SH(+n: String, +b: List<&2, U32>, +t: List<&2, Tar.Wf>, xs: List<&2, String>, +h: {Wo.fresh(n, xs) == True{} : Bool}) -> {M.ms(Con{Tar.Wf{n, b}, t}, tms(Con{Tar.Wf{n, b}, t}, xs)) == M.ms(t, tms(t, xs)) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      +P = Bool.not(String.eq(n, x))
      +el = lk.sk(n, b, t, x, nott(String.eq(n, x), andl(P, Wo.fresh(n, r), h)))
      +ih = SH(n, b, t, r, andr(P, Wo.fresh(n, r), h))
      Equal.trans(List<&2, U32>, mb(x, Tar.look(Con{Tar.Wf{n, b}, t}, x), M.ms(Con{Tar.Wf{n, b}, t}, tms(Con{Tar.Wf{n, b}, t}, r))), mb(x, Tar.look(t, x), M.ms(Con{Tar.Wf{n, b}, t}, tms(Con{Tar.Wf{n, b}, t}, r))), mb(x, Tar.look(t, x), M.ms(t, tms(t, r))),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => mb(x, z, M.ms(Con{Tar.Wf{n, b}, t}, tms(Con{Tar.Wf{n, b}, t}, r))), Tar.look(Con{Tar.Wf{n, b}, t}, x), Tar.look(t, x), el),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => mb(x, Tar.look(t, x), z), M.ms(Con{Tar.Wf{n, b}, t}, tms(Con{Tar.Wf{n, b}, t}, r)), M.ms(t, tms(t, r)), ih))

def ll.len(xs: List<&2, U32>, +a: U32) -> {Tar.llen(xs, a) == R.len_go(xs, a) : U32}:
  match xs:
    case Nil{}:
      {==}
    case Con{h, t}:
      ll.len(t, (a + 1 : U32))

# a member as ms writes it is T's member_bytes
def MB(+n: String, +b: List<&2, U32>, +rest: List<&2, U32>) -> {mb(n, b, rest) == T.app(T.member_bytes(n, b), rest) : List<&2, U32>}:
  -L = List<&2, U32>
  +hb = T.str_bytes(Ustar.header(n, R.len(b)))
  +z = T.zeros(U32.to_nat(Ustar.padding(R.len(b))))
  +e1 = Equal.cong(U32, L, k => T.app(T.str_bytes(Ustar.header(n, k)), T.app(b, T.app(T.zeros(U32.to_nat(Ustar.padding(k))), rest))), Tar.llen(b, 0), R.len(b), ll.len(b, 0))
  +e2 = Equal.cong(L, L, w => T.app(hb, w), T.app(b, T.app(z, rest)), T.app(T.app(b, z), rest), Equal.sym(L, T.app(T.app(b, z), rest), T.app(b, T.app(z, rest)), T1.app.assoc(b, z, rest)))
  +e3 = Equal.sym(L, T.app(T.app(hb, T.app(b, z)), rest), T.app(hb, T.app(T.app(b, z), rest)), T1.app.assoc(hb, T.app(b, z), rest))
  Equal.trans(L, mb(n, b, rest), T.app(hb, T.app(b, T.app(z, rest))), T.app(T.app(hb, T.app(b, z)), rest), e1,
    Equal.trans(L, T.app(hb, T.app(b, T.app(z, rest))), T.app(hb, T.app(T.app(b, z), rest)), T.app(T.app(hb, T.app(b, z)), rest), e2, e3))

# the stream of a world's manifest is its archive
def GL(+W: List<&2, Tar.Wf>, +h: {Wo.distinct(W) == True{} : Bool}) -> {M.ms(W, tms(W, Wo.names(W))) == T.archive(Wo.members(W)) : List<&2, U32>}:
  match W:
    case Nil{}:
      {==}
    case Con{Tar.Wf{+n, +b}, +t}:
      -L = List<&2, U32>
      +F = Wo.fresh(n, Wo.names(t))
      +ih = GL(t, andr(F, Wo.distinct(t), h))
      +es = SH(n, b, t, Wo.names(t), andl(F, Wo.distinct(t), h))
      +R1 = M.ms(Con{Tar.Wf{n, b}, t}, tms(Con{Tar.Wf{n, b}, t}, Wo.names(t)))
      +R2 = M.ms(t, tms(t, Wo.names(t)))
      Equal.trans(L, mb(n, Tar.look(Con{Tar.Wf{n, b}, t}, n), R1), mb(n, b, R1), T.app(T.member_bytes(n, b), T.archive(Wo.members(t))),
        Equal.cong(L, L, z => mb(n, z, R1), Tar.look(Con{Tar.Wf{n, b}, t}, n), b, lk.me(n, b, t)),
        Equal.trans(L, mb(n, b, R1), mb(n, b, T.archive(Wo.members(t))), T.app(T.member_bytes(n, b), T.archive(Wo.members(t))),
          Equal.cong(L, L, z => mb(n, b, z), R1, T.archive(Wo.members(t)), Equal.trans(L, R1, R2, T.archive(Wo.members(t)), es, ih)),
          MB(n, b, T.archive(Wo.members(t)))))
