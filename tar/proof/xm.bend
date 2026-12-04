# tar x, plain: the world as the walk's metadata (md, MU, WM), and the
# world's archive does not start with gzip's magic (HMW).
import Base
import ../../deflate/proof/array.bend as Arr
import ../../deflate/proof/tar1.bend as T1
import ../../deflate/proof/tar2.bend as T2
import ../../deflate/proof/tar3.bend as T3
import ../../deflate/proof/tar5.bend as T5
import ../../deflate/tar.bend as T
import ../../ustar/ustar.bend as Ustar
import ../../deflate/roundtrip.bend as R
import ../core.bend as Tar
import ../world.bend as Wo
import ./wk1.bend as W1
import ./pl.bend as PL

def md(ws: List<&2, Tar.Wf>) -> List<&2, T5.Md>:
  match ws:
    case Nil{}:
      []
    case Con{Tar.Wf{n, b}, t}:
      Con{T5.Md{n, b}, md(t)}

def MU(ws: List<&2, Tar.Wf>) -> {T5.mup(md(ws)) == Wo.members(ws) : List<&1, T.Member>}:
  match ws:
    case Nil{}:
      {==}
    case Con{Tar.Wf{+n, +b}, +t}:
      Equal.cong(List<&1, T.Member>, List<&1, T.Member>, l => Con{T.Member{n, b}, l}, T5.mup(md(t)), Wo.members(t), MU(t))

def WM(ws: List<&2, Tar.Wf>) -> {W1.wfs(Wo.members(ws)) == ws : List<&2, Tar.Wf>}:
  match ws:
    case Nil{}:
      {==}
    case Con{Tar.Wf{+n, +b}, +t}:
      Equal.cong(List<&2, Tar.Wf>, List<&2, Tar.Wf>, l => Con{Tar.Wf{n, b}, l}, W1.wfs(Wo.members(t)), t, WM(t))

def andF(x: Bool) -> {Bool.and(x, False{}) == False{} : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

def notT(x: Bool, h: {Bool.not(x) == True{} : Bool}) -> {x == False{} : Bool}:
  match x:
    case True{}:
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def mg(+t: List<&2, U32>) -> Bool:
  Bool.and(U32.is_eq(T3.at(t, 0n), 31), U32.is_eq(T3.at(t, 1n), 139))

# a member's name decides the archive's first two bytes
def HMN(n: String, +b: List<&2, U32>, +R: List<&2, U32>, +hs: {T.str_ok(n, 0) == True{} : Bool}, +nm: {Wo.unmagic(n) == True{} : Bool}) -> {mg(T.app(T.member_bytes(n, b), R)) == False{} : Bool}:
  match n:
    case SNil{}:
      {==}
    case SCon{Chr{+a}, SNil{}}:
      andF(U32.is_eq(U32.and(a, 255), 31))
    case SCon{Chr{+a}, SCon{Chr{+c}, +s}}:
      +ha = T1.so.b(0, a, SCon{Chr{c}, s}, hs)
      +hc = T1.so.b(1, c, s, T1.so.t(0, a, SCon{Chr{c}, s}, hs))
      +hl = T1.name.len(SCon{Chr{a}, SCon{Chr{c}, s}}, hs)
      +ea = T2.M255(a, ha)
      +ec = T2.M255(c, hc)
      +X0 = mg(T.app(T.member_bytes(SCon{Chr{a}, SCon{Chr{c}, s}}, b), R))
      +X1 = Bool.and(U32.is_eq(U32.and(a, 255), 31), U32.is_eq(U32.and(c, 255), 139))
      +X2 = Bool.and(U32.is_eq(a, 31), U32.is_eq(U32.and(c, 255), 139))
      +X3 = Bool.and(U32.is_eq(a, 31), U32.is_eq(c, 139))
      +E = Equal.trans(String, Ustar.header(SCon{Chr{a}, SCon{Chr{c}, s}}, R.len(b)), String.append(Ustar.field(100, SCon{Chr{a}, SCon{Chr{c}, s}}), T1.HT(Ustar.field(100, SCon{Chr{a}, SCon{Chr{c}, s}}), R.len(b))), String.append(String.append(SCon{Chr{a}, SCon{Chr{c}, s}}, Ustar.sfill(T1.fsn(SCon{Chr{a}, SCon{Chr{c}, s}}), 0, SNil{})), T1.HT(Ustar.field(100, SCon{Chr{a}, SCon{Chr{c}, s}}), R.len(b))),
        T1.HEQ(SCon{Chr{a}, SCon{Chr{c}, s}}, R.len(b), hl),
        Equal.cong(String, String, z => String.append(z, T1.HT(Ustar.field(100, SCon{Chr{a}, SCon{Chr{c}, s}}), R.len(b))), Ustar.field(100, SCon{Chr{a}, SCon{Chr{c}, s}}), String.append(SCon{Chr{a}, SCon{Chr{c}, s}}, Ustar.sfill(T1.fsn(SCon{Chr{a}, SCon{Chr{c}, s}}), 0, SNil{})), T1.FLD(SCon{Chr{a}, SCon{Chr{c}, s}}, hl)))
      +e0 = Equal.cong(String, Bool, z => mg(T.app(T.app(T.str_bytes(z), T.app(b, T.zeros(U32.to_nat(Ustar.padding(R.len(b)))))), R)), Ustar.header(SCon{Chr{a}, SCon{Chr{c}, s}}, R.len(b)), String.append(String.append(SCon{Chr{a}, SCon{Chr{c}, s}}, Ustar.sfill(T1.fsn(SCon{Chr{a}, SCon{Chr{c}, s}}), 0, SNil{})), T1.HT(Ustar.field(100, SCon{Chr{a}, SCon{Chr{c}, s}}), R.len(b))), E)
      +e1 = Equal.cong(U32, Bool, z => Bool.and(U32.is_eq(z, 31), U32.is_eq(U32.and(c, 255), 139)), U32.and(a, 255), a, ea)
      +e2 = Equal.cong(U32, Bool, z => Bool.and(U32.is_eq(a, 31), U32.is_eq(z, 139)), U32.and(c, 255), c, ec)
      +e3 = notT(X3, nm)
      Equal.trans(Bool, X0, X1, False{}, e0, Equal.trans(Bool, X1, X2, False{}, e1, Equal.trans(Bool, X2, X3, False{}, e2, e3)))

def HMW(ws: List<&2, Tar.Wf>, +ok: {T.members_ok(Wo.members(ws)) == True{} : Bool}, +nm: {Wo.no_magic(ws) == True{} : Bool}) -> {mg(T.archive(Wo.members(ws))) == False{} : Bool}:
  match ws:
    case Nil{}:
      {==}
    case Con{Tar.Wf{+n, +b}, +t}:
      +hs = PL.andl(T.str_ok(n, 0), T.bytes_ok(b), PL.andl(Bool.and(T.str_ok(n, 0), T.bytes_ok(b)), T.members_ok(Wo.members(t)), ok))
      HMN(n, b, T.archive(Wo.members(t)), hs, nm)
