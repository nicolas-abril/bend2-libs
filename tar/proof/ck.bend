# tar c's check (Tar.ck_go, as cm's ckok over the manifest) is
# Wo.create_ok (BR); what passing it gives the round trip (DG, NM, SMG,
# NMG, AF).
import Base
import ../../deflate/proof/array.bend as Arr
import ../../deflate/tar.bend as T
import ../../deflate/roundtrip.bend as R
import ../core.bend as Tar
import ../world.bend as Wo
import ./fm.bend as M
import ./cm.bend as CM
import ./gl.bend as GL
import ./wk1.bend as W1
import ./sf.bend as Sf

# The check
# ---------

def nmsT(L: List<&2, M.TmD>) -> List<&2, String>:
  match L:
    case Nil{}:
      []
    case Con{M.TmD{n, s}, t}:
      n <> nmsT(t)

def totL(L: List<&2, M.TmD>) -> U32:
  match L:
    case Nil{}:
      0
    case Con{M.TmD{n, s}, t}:
      Tar.tot_add(totL(t), s)

def okL(L: List<&2, M.TmD>) -> Bool:
  match L:
    case Nil{}:
      True{}
    case Con{M.TmD{+n, +s}, +t}:
      Bool.and(Bool.and(Tar.tm_ok(n, s), Tar.unseen(n, nmsT(t))), okL(t))

# the check walks the manifest from its last member
def REVL(L: List<&2, M.TmD>, R: List<&2, M.TmD>) -> {CM.ckok(List.reverse.go(&2, M.TmD, L, R), [], [], 0, True{}) == CM.ckok(R, L, nmsT(L), totL(L), okL(L)) : Bool}:
  match L:
    case Nil{}:
      {==}
    case Con{M.TmD{+n, +s}, +t}:
      REVL(t, Con{M.TmD{n, s}, R})

def NT(+W: List<&2, Tar.Wf>, xs: List<&2, String>) -> {nmsT(GL.tmsL(W, xs)) == xs : List<&2, String>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(List<&2, String>, List<&2, String>, z => Con{h, z}, nmsT(GL.tmsL(W, t)), t, NT(W, t))

def TT(+W: List<&2, Tar.Wf>, xs: List<&2, String>) -> {totL(GL.tmsL(W, xs)) == Wo.total(W, xs) : U32}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(U32, U32, z => Tar.tot_add(z, CM.sz(W, h)), totL(GL.tmsL(W, t)), Wo.total(W, t), TT(W, t))

def OG(+W: List<&2, Tar.Wf>, xs: List<&2, String>) -> {okL(GL.tmsL(W, xs)) == Wo.good(W, xs) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +e1 = Equal.cong(List<&2, String>, Bool, z => Bool.and(Bool.and(Tar.tm_ok(h, CM.sz(W, h)), Tar.unseen(h, z)), okL(GL.tmsL(W, t))), nmsT(GL.tmsL(W, t)), t, NT(W, t))
      +e2 = Equal.cong(Bool, Bool, z => Bool.and(Bool.and(Tar.tm_ok(h, CM.sz(W, h)), Tar.unseen(h, t)), z), okL(GL.tmsL(W, t)), Wo.good(W, t), OG(W, t))
      Equal.trans(Bool, Bool.and(Bool.and(Tar.tm_ok(h, CM.sz(W, h)), Tar.unseen(h, nmsT(GL.tmsL(W, t)))), okL(GL.tmsL(W, t))), Bool.and(Bool.and(Tar.tm_ok(h, CM.sz(W, h)), Tar.unseen(h, t)), okL(GL.tmsL(W, t))), Bool.and(Bool.and(Tar.tm_ok(h, CM.sz(W, h)), Tar.unseen(h, t)), Wo.good(W, t)), e1, e2)

def CF(+W: List<&2, Tar.Wf>, xs: List<&2, String>, X: Bool) -> {CM.ckf(GL.tmsL(W, xs), X) == Bool.and(Wo.first_ok(xs), X) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{h, t}:
      {==}

# tar c's verdict on a world's names is create_ok
def BR(+W: List<&2, Tar.Wf>) -> {CM.ckok(CM.mrev(W, Wo.names(W), []), [], [], 0, True{}) == Wo.create_ok(W) : Bool}:
  -ML = List<&2, M.TmD>
  +N = Wo.names(W)
  +L = GL.tmsL(W, N)
  +e1 = Equal.cong(ML, Bool, z => CM.ckok(z, [], [], 0, True{}), CM.mrev(W, N, []), List.reverse.go(&2, M.TmD, L, []), GL.MR(W, N, []))
  +e2 = REVL(L, [])
  +e3 = Equal.cong(Bool, Bool, z => CM.ckf(L, Bool.and(z, U32.is_le(totL(L), 1073740800))), okL(L), Wo.good(W, N), OG(W, N))
  +e4 = Equal.cong(U32, Bool, z => CM.ckf(L, Bool.and(Wo.good(W, N), U32.is_le(z, 1073740800))), totL(L), Wo.total(W, N), TT(W, N))
  +e5 = CF(W, N, Bool.and(Wo.good(W, N), U32.is_le(Wo.total(W, N), 1073740800)))
  Equal.trans(Bool, CM.ckok(CM.mrev(W, N, []), [], [], 0, True{}), CM.ckok(List.reverse.go(&2, M.TmD, L, []), [], [], 0, True{}), Wo.create_ok(W), e1,
    Equal.trans(Bool, CM.ckok(List.reverse.go(&2, M.TmD, L, []), [], [], 0, True{}), CM.ckf(L, Bool.and(okL(L), U32.is_le(totL(L), 1073740800))), Wo.create_ok(W), e2,
      Equal.trans(Bool, CM.ckf(L, Bool.and(okL(L), U32.is_le(totL(L), 1073740800))), CM.ckf(L, Bool.and(Wo.good(W, N), U32.is_le(totL(L), 1073740800))), Wo.create_ok(W), e3,
        Equal.trans(Bool, CM.ckf(L, Bool.and(Wo.good(W, N), U32.is_le(totL(L), 1073740800))), CM.ckf(L, Bool.and(Wo.good(W, N), U32.is_le(Wo.total(W, N), 1073740800))), Wo.create_ok(W), e4, e5))))

# What passing it gives
# ---------------------

def UF(+n: String, xs: List<&2, String>) -> {Tar.unseen(n, xs) == Wo.fresh(n, xs) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.cong(Bool, Bool, z => Bool.and(Bool.not(String.eq(n, x)), z), Tar.unseen(n, t), Wo.fresh(n, t), UF(n, t))

# no name twice
def DG(+W: List<&2, Tar.Wf>, V: List<&2, Tar.Wf>, +h: {Wo.good(W, Wo.names(V)) == True{} : Bool}) -> {Wo.distinct(V) == True{} : Bool}:
  match V:
    case Nil{}:
      {==}
    case Con{Tar.Wf{+n, +b}, +t}:
      +a = Bool.and(Tar.tm_ok(n, Wo.size_of(W, n)), Tar.unseen(n, Wo.names(t)))
      +ha = Arr.BP.and.l(a, Wo.good(W, Wo.names(t)), h)
      +hu = Arr.BP.and.r(Tar.tm_ok(n, Wo.size_of(W, n)), Tar.unseen(n, Wo.names(t)), ha)
      +hf = Equal.trans(Bool, Wo.fresh(n, Wo.names(t)), Tar.unseen(n, Wo.names(t)), True{}, Equal.sym(Bool, Tar.unseen(n, Wo.names(t)), Wo.fresh(n, Wo.names(t)), UF(n, Wo.names(t))), hu)
      Sf.amk(Wo.fresh(n, Wo.names(t)), Wo.distinct(t), hf, DG(W, t, Arr.BP.and.r(a, Wo.good(W, Wo.names(t)), h)))

# every name safe
def NM(+W: List<&2, Tar.Wf>, V: List<&2, Tar.Wf>, +h: {Wo.good(W, Wo.names(V)) == True{} : Bool}) -> {W1.nm_ok(Wo.members(V)) == True{} : Bool}:
  match V:
    case Nil{}:
      {==}
    case Con{Tar.Wf{+n, +b}, +t}:
      +a = Bool.and(Tar.tm_ok(n, Wo.size_of(W, n)), Tar.unseen(n, Wo.names(t)))
      +ha = Arr.BP.and.l(a, Wo.good(W, Wo.names(t)), h)
      +ht = Arr.BP.and.l(Tar.tm_ok(n, Wo.size_of(W, n)), Tar.unseen(n, Wo.names(t)), ha)
      +hn = Arr.BP.and.l(Tar.name_ok(n), Bool.and(Tar.fits(100n, n), U32.is_le(Wo.size_of(W, n), 1073741824)), ht)
      Sf.amk(Tar.name_ok(n), W1.nm_ok(Wo.members(t)), hn, NM(W, t, Arr.BP.and.r(a, Wo.good(W, Wo.names(t)), h)))

# every file at most 2^30 bytes
def SMG(+W: List<&2, Tar.Wf>, xs: List<&2, String>, +h: {Wo.good(W, xs) == True{} : Bool}) -> {GL.small(W, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +a = Bool.and(Tar.tm_ok(x, Wo.size_of(W, x)), Tar.unseen(x, t))
      +ha = Arr.BP.and.l(a, Wo.good(W, t), h)
      +ht = Arr.BP.and.l(Tar.tm_ok(x, Wo.size_of(W, x)), Tar.unseen(x, t), ha)
      +hb = Arr.BP.and.r(Tar.name_ok(x), Bool.and(Tar.fits(100n, x), U32.is_le(Wo.size_of(W, x), 1073741824)), ht)
      +hs = Arr.BP.and.r(Tar.fits(100n, x), U32.is_le(Wo.size_of(W, x), 1073741824), hb)
      Sf.amk(U32.is_le(CM.sz(W, x), 1073741824), GL.small(W, t), hs, SMG(W, t, Arr.BP.and.r(a, Wo.good(W, t), h)))

def UM(s: String) -> {Wo.unmagic(s) == Bool.not(Tar.magic(s)) : Bool}:
  match s:
    case SNil{}:
      {==}
    case SCon{c, r}:
      match c:
        case Chr{a}:
          match r:
            case SNil{}:
              {==}
            case SCon{d, q}:
              match d:
                case Chr{b}:
                  {==}

# the first name not gzip's magic
def NMG(V: List<&2, Tar.Wf>, +h: {Wo.first_ok(Wo.names(V)) == True{} : Bool}) -> {Wo.no_magic(V) == True{} : Bool}:
  match V:
    case Nil{}:
      {==}
    case Con{Tar.Wf{+n, b}, t}:
      Equal.trans(Bool, Wo.unmagic(n), Bool.not(Tar.magic(n)), True{}, UM(n), h)

def OR1(a: Bool) -> {Bool.or(a, True{}) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def AF1(+n: String, +b: List<&2, U32>, +V: List<&2, Tar.Wf>, xs: List<&2, String>, +h: {CM.allf(V, xs) == True{} : Bool}) -> {CM.allf(Con{Tar.Wf{n, b}, V}, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +hx = Arr.BP.and.l(Tar.found(V, x), CM.allf(V, t), h)
      +f = Equal.trans(Bool, Bool.or(String.eq(n, x), Tar.found(V, x)), Bool.or(String.eq(n, x), True{}), True{}, Equal.cong(Bool, Bool, z => Bool.or(String.eq(n, x), z), Tar.found(V, x), True{}, hx), OR1(String.eq(n, x)))
      Sf.amk(Tar.found(Con{Tar.Wf{n, b}, V}, x), CM.allf(Con{Tar.Wf{n, b}, V}, t), f, AF1(n, b, V, t, Arr.BP.and.r(Tar.found(V, x), CM.allf(V, t), h)))

# every name has a file
def AF(V: List<&2, Tar.Wf>) -> {CM.allf(V, Wo.names(V)) == True{} : Bool}:
  match V:
    case Nil{}:
      {==}
    case Con{Tar.Wf{+n, +b}, +t}:
      +f = Equal.cong(Bool, Bool, z => Bool.or(z, Tar.found(t, n)), String.eq(n, n), True{}, GL.seq(n))
      Sf.amk(Tar.found(Con{Tar.Wf{n, b}, t}, n), CM.allf(Con{Tar.Wf{n, b}, t}, Wo.names(t)), f, AF1(n, b, t, Wo.names(t), AF(t)))
