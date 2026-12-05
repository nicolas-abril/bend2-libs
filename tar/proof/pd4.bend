# tar c's plain batches from the world (pd.bend), part 4: the first
# batch's stream from world_ok. Its members' facts (gok), its bytes, its
# length below Bd(29) (the archive is at most 2^30 bytes) and the number
# of names below 2^30.
import Base
import ../../deflate/proof/array.bend as Arr
import ../../deflate/proof/packed.bend as Pk
import ../../deflate/proof/link.bend as Lk
import ../../deflate/proof/chunks2.bend as C2
import ../../deflate/proof/tar1.bend as T1
import ../../deflate/proof/tar2.bend as T2
import ../../deflate/proof/stl2.bend as B2
import ../../deflate/tar.bend as T
import ../../deflate/roundtrip.bend as R
import ../../ustar/ustar.bend as Ustar
import ../core.bend as Tar
import ../world.bend as Wo
import ./fm.bend as M
import ./fi.bend as I
import ./gl.bend as GL
import ./cm.bend as CM
import ./pc.bend as PC
import ./pd2.bend as A

# Bytes
# -----

def bz(n: Nat) -> {T.bytes_ok(T.zeros(n)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      bz(p)

def bapp(a: List<&2, U32>, +b: List<&2, U32>, +ha: {T.bytes_ok(a) == True{} : Bool}, +hb: {T.bytes_ok(b) == True{} : Bool}) -> {T.bytes_ok(T.app(a, b)) == True{} : Bool}:
  match a:
    case Nil{}:
      hb
    case Con{+x, +t}:
      I.andI(U32.is_lt(x, 256), T.bytes_ok(T.app(t, b)), I.andl(U32.is_lt(x, 256), T.bytes_ok(t), ha), bapp(t, b, I.andr(U32.is_lt(x, 256), T.bytes_ok(t), ha), hb))

def bsb(s: String, +h: {T2.cok(s) == True{} : Bool}) -> {T.bytes_ok(T.str_bytes(s)) == True{} : Bool}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      I.andI(U32.is_lt(c, 256), T.bytes_ok(T.str_bytes(t)), I.andl(U32.is_lt(c, 256), T2.cok(t), h), bsb(t, I.andr(U32.is_lt(c, 256), T2.cok(t), h)))

# a header's characters are bytes (tar5's ARB)
def HCOK(+name: String, +sz: U32, +hs: {T.str_ok(name, 0) == True{} : Bool}) -> {T2.cok(Ustar.header(name, sz)) == True{} : Bool}:
  +hln = T1.name.len(name, hs)
  +F = Ustar.field(100, name)
  +Hs = Ustar.header(name, sz)
  +cokF = Equal.trans(Bool, T2.cok(F), T2.cok(String.append(name, Ustar.sfill(T1.fsn(name), 0, SNil{}))), True{}, Equal.cong(String, Bool, s => T2.cok(s), F, String.append(name, Ustar.sfill(T1.fsn(name), 0, SNil{})), T1.FLD(name, hln)), T2.cok.F(name, hs))
  Equal.trans(Bool, T2.cok(Hs), T2.cok(String.append(F, T1.HT(F, sz))), True{}, Equal.cong(String, Bool, s => T2.cok(s), Hs, String.append(F, T1.HT(F, sz)), T1.HEQ(name, sz, hln)), T2.cok.app(F, T1.HT(F, sz), cokF, T2.cok.HT(F, sz)))

# the archive's bytes
def BOKW(W: List<&2, Tar.Wf>, +hm: {T.members_ok(Wo.members(W)) == True{} : Bool}) -> {T.bytes_ok(T.archive(Wo.members(W))) == True{} : Bool}:
  match W:
    case Nil{}:
      bz(1024n)
    case Con{Tar.Wf{+n, +b}, +t}:
      +S = Bool.and(T.str_ok(n, 0), T.bytes_ok(b))
      +hs = I.andl(T.str_ok(n, 0), T.bytes_ok(b), I.andl(S, T.members_ok(Wo.members(t)), hm))
      +hbd = I.andr(T.str_ok(n, 0), T.bytes_ok(b), I.andl(S, T.members_ok(Wo.members(t)), hm))
      +hmt = I.andr(S, T.members_ok(Wo.members(t)), hm)
      +z = T.zeros(U32.to_nat(Ustar.padding(R.len(b))))
      +hb = T.str_bytes(Ustar.header(n, R.len(b)))
      +hmb = bapp(hb, T.app(b, z), bsb(Ustar.header(n, R.len(b)), HCOK(n, R.len(b), hs)), bapp(b, z, hbd, bz(U32.to_nat(Ustar.padding(R.len(b))))))
      bapp(T.member_bytes(n, b), T.archive(Wo.members(t)), hmb, BOKW(t, hmt))

# Lengths
# -------

def LAPPL(+x: List<&2, U32>, +y: List<&2, U32>) -> {Nat.is_lt(Pk.lenn(x), 1n+Pk.lenn(T.app(x, y))) == True{} : Bool}:
  C2.le.rwr(Pk.lenn(T.app(x, y)), Nat.add(Pk.lenn(x), Pk.lenn(y)), Pk.lenn(x), T1.lenn.app(x, y), C2.le.addr(Pk.lenn(x), Pk.lenn(y)))

def LAPPR(+x: List<&2, U32>, +y: List<&2, U32>) -> {Nat.is_lt(Pk.lenn(y), 1n+Pk.lenn(T.app(x, y))) == True{} : Bool}:
  C2.le.rwr(Pk.lenn(T.app(x, y)), Nat.add(Pk.lenn(x), Pk.lenn(y)), Pk.lenn(y), T1.lenn.app(x, y), C2.le.addl(Pk.lenn(x), Pk.lenn(y)))

# fewer names than archive bytes (a member's header is 512 bytes)
def NLW(W: List<&2, Tar.Wf>, +hm: {T.members_ok(Wo.members(W)) == True{} : Bool}) -> {Nat.is_lt(CM.nlen(Wo.names(W)), 1n+Pk.lenn(T.archive(Wo.members(W)))) == True{} : Bool}:
  match W:
    case Nil{}:
      {==}
    case Con{Tar.Wf{+n, +b}, +t}:
      +S = Bool.and(T.str_ok(n, 0), T.bytes_ok(b))
      +hs = I.andl(T.str_ok(n, 0), T.bytes_ok(b), I.andl(S, T.members_ok(Wo.members(t)), hm))
      +hmt = I.andr(S, T.members_ok(Wo.members(t)), hm)
      +N = CM.nlen(Wo.names(t))
      +At = T.archive(Wo.members(t))
      +A = Pk.lenn(At)
      +MB = T.member_bytes(n, b)
      +Z = T.app(b, T.zeros(U32.to_nat(Ustar.padding(R.len(b)))))
      +hb = T.str_bytes(Ustar.header(n, R.len(b)))
      +LZ = Pk.lenn(Z)
      +emb = Equal.trans(Nat, Pk.lenn(MB), Nat.add(Pk.lenn(hb), LZ), Nat.add(512n, LZ), T1.lenn.app(hb, Z), Equal.cong(Nat, Nat, z => Nat.add(z, LZ), Pk.lenn(hb), 512n, I.LHB(n, R.len(b), T1.name.len(n, hs))))
      +h0 = I.ltR(A, Nat.add(Nat.add(512n, LZ), A), Nat.add(Pk.lenn(MB), A), True{}, Equal.cong(Nat, Nat, z => Nat.add(z, A), Nat.add(512n, LZ), Pk.lenn(MB), Equal.sym(Nat, Pk.lenn(MB), Nat.add(512n, LZ), emb)), C2.le.addl(Nat.add(511n, LZ), A))
      +h1 = I.ltR(A, Nat.add(Pk.lenn(MB), A), Pk.lenn(T.app(MB, At)), True{}, Equal.sym(Nat, Pk.lenn(T.app(MB, At)), Nat.add(Pk.lenn(MB), A), T1.lenn.app(MB, At)), h0)
      A.ltS(N, Pk.lenn(T.app(MB, At)), C2.lelt(N, A, Pk.lenn(T.app(MB, At)), NLW(t, hmt), h1))

# the manifest's turns, quiet: fewer than archive bytes
def NLV.F(W: List<&2, Tar.Wf>, +hm: {T.members_ok(Wo.members(W)) == True{} : Bool}) -> {Nat.is_lt(CM.nlv(False{}, Wo.names(W)), 1n+Pk.lenn(T.archive(Wo.members(W)))) == True{} : Bool}:
  match W:
    case Nil{}:
      {==}
    case Con{Tar.Wf{+n, +b}, +t}:
      +S = Bool.and(T.str_ok(n, 0), T.bytes_ok(b))
      +hs = I.andl(T.str_ok(n, 0), T.bytes_ok(b), I.andl(S, T.members_ok(Wo.members(t)), hm))
      +hmt = I.andr(S, T.members_ok(Wo.members(t)), hm)
      +N = CM.nlv(False{}, Wo.names(t))
      +At = T.archive(Wo.members(t))
      +A = Pk.lenn(At)
      +MB = T.member_bytes(n, b)
      +Z = T.app(b, T.zeros(U32.to_nat(Ustar.padding(R.len(b)))))
      +hb = T.str_bytes(Ustar.header(n, R.len(b)))
      +LZ = Pk.lenn(Z)
      +emb = Equal.trans(Nat, Pk.lenn(MB), Nat.add(Pk.lenn(hb), LZ), Nat.add(512n, LZ), T1.lenn.app(hb, Z), Equal.cong(Nat, Nat, z => Nat.add(z, LZ), Pk.lenn(hb), 512n, I.LHB(n, R.len(b), T1.name.len(n, hs))))
      +h0 = I.ltR(A, Nat.add(Nat.add(512n, LZ), A), Nat.add(Pk.lenn(MB), A), True{}, Equal.cong(Nat, Nat, z => Nat.add(z, A), Nat.add(512n, LZ), Pk.lenn(MB), Equal.sym(Nat, Pk.lenn(MB), Nat.add(512n, LZ), emb)), C2.le.addl(Nat.add(511n, LZ), A))
      +h1 = I.ltR(A, Nat.add(Pk.lenn(MB), A), Pk.lenn(T.app(MB, At)), True{}, Equal.sym(Nat, Pk.lenn(T.app(MB, At)), Nat.add(Pk.lenn(MB), A), T1.lenn.app(MB, At)), h0)
      A.ltS(N, Pk.lenn(T.app(MB, At)), C2.lelt(N, A, Pk.lenn(T.app(MB, At)), NLV.F(t, hmt), h1))

# the manifest's turns, verbose (two a name): fewer than archive bytes
def NLV.T(W: List<&2, Tar.Wf>, +hm: {T.members_ok(Wo.members(W)) == True{} : Bool}) -> {Nat.is_lt(CM.nlv(True{}, Wo.names(W)), 1n+Pk.lenn(T.archive(Wo.members(W)))) == True{} : Bool}:
  match W:
    case Nil{}:
      {==}
    case Con{Tar.Wf{+n, +b}, +t}:
      +S = Bool.and(T.str_ok(n, 0), T.bytes_ok(b))
      +hs = I.andl(T.str_ok(n, 0), T.bytes_ok(b), I.andl(S, T.members_ok(Wo.members(t)), hm))
      +hmt = I.andr(S, T.members_ok(Wo.members(t)), hm)
      +N = CM.nlv(True{}, Wo.names(t))
      +At = T.archive(Wo.members(t))
      +A = Pk.lenn(At)
      +MB = T.member_bytes(n, b)
      +Z = T.app(b, T.zeros(U32.to_nat(Ustar.padding(R.len(b)))))
      +hb = T.str_bytes(Ustar.header(n, R.len(b)))
      +LZ = Pk.lenn(Z)
      +emb = Equal.trans(Nat, Pk.lenn(MB), Nat.add(Pk.lenn(hb), LZ), Nat.add(512n, LZ), T1.lenn.app(hb, Z), Equal.cong(Nat, Nat, z => Nat.add(z, LZ), Pk.lenn(hb), 512n, I.LHB(n, R.len(b), T1.name.len(n, hs))))
      +g0 = A.ltS(1n+A, 2n+Nat.add(Nat.add(510n, LZ), A), A.ltS(A, 1n+Nat.add(Nat.add(510n, LZ), A), C2.le.addl(Nat.add(510n, LZ), A)))
      +L = Pk.lenn(T.app(MB, At))
      +eL = Equal.trans(Nat, Nat.add(Nat.add(512n, LZ), A), Nat.add(Pk.lenn(MB), A), L, Equal.cong(Nat, Nat, z => Nat.add(z, A), Nat.add(512n, LZ), Pk.lenn(MB), Equal.sym(Nat, Pk.lenn(MB), Nat.add(512n, LZ), emb)), Equal.sym(Nat, L, Nat.add(Pk.lenn(MB), A), T1.lenn.app(MB, At)))
      +g1 = I.ltR(2n+A, 1n+Nat.add(Nat.add(512n, LZ), A), 1n+L, True{}, Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Nat.add(512n, LZ), A), L, eL), g0)
      C2.le.trans(2n+N, 2n+A, L, A.ltS(1n+N, 2n+A, A.ltS(N, 1n+A, NLV.T(t, hmt))), g1)

def NLV(+vb: Bool, W: List<&2, Tar.Wf>, +hm: {T.members_ok(Wo.members(W)) == True{} : Bool}) -> {Nat.is_lt(CM.nlv(vb, Wo.names(W)), 1n+Pk.lenn(T.archive(Wo.members(W)))) == True{} : Bool}:
  match vb:
    case True{}:
      NLV.T(W, hm)
    case False{}:
      NLV.F(W, hm)

# The members' facts
# ------------------

def mh(+n: String, +L: List<&2, U32>, +Q: Bool) -> Bool:
  Bool.and(Nat.is_eq(U32.to_nat(Tar.llen(L, 0)), Pk.lenn(L)), Bool.and(Nat.is_lt(String.length(n), 101n), Bool.and(T2.cok(Ustar.header(n, Tar.llen(L, 0))), Q)))

# past a file whose name xs do not have, mok is the same (gl's SH)
def MSK(+n: String, +b: List<&2, U32>, +t: List<&2, Tar.Wf>, xs: List<&2, String>, +h: {Wo.fresh(n, xs) == True{} : Bool}) -> {I.mok(Con{Tar.Wf{n, b}, t}, GL.tms(Con{Tar.Wf{n, b}, t}, xs)) == I.mok(t, GL.tms(t, xs)) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      +P = Bool.not(String.eq(n, x))
      +el = GL.lk.sk(n, b, t, x, GL.nott(String.eq(n, x), GL.andl(P, Wo.fresh(n, r), h)))
      +ih = MSK(n, b, t, r, GL.andr(P, Wo.fresh(n, r), h))
      Equal.trans(Bool, mh(x, Tar.look(Con{Tar.Wf{n, b}, t}, x), I.mok(Con{Tar.Wf{n, b}, t}, GL.tms(Con{Tar.Wf{n, b}, t}, r))), mh(x, Tar.look(t, x), I.mok(Con{Tar.Wf{n, b}, t}, GL.tms(Con{Tar.Wf{n, b}, t}, r))), mh(x, Tar.look(t, x), I.mok(t, GL.tms(t, r))),
        Equal.cong(List<&2, U32>, Bool, z => mh(x, z, I.mok(Con{Tar.Wf{n, b}, t}, GL.tms(Con{Tar.Wf{n, b}, t}, r))), Tar.look(Con{Tar.Wf{n, b}, t}, x), Tar.look(t, x), el),
        Equal.cong(Bool, Bool, z => mh(x, Tar.look(t, x), z), I.mok(Con{Tar.Wf{n, b}, t}, GL.tms(Con{Tar.Wf{n, b}, t}, r)), I.mok(t, GL.tms(t, r)), ih))

# the manifest's facts, for an archive below Bd(29)
def MOKW(W: List<&2, Tar.Wf>, +hd: {Wo.distinct(W) == True{} : Bool}, +hm: {T.members_ok(Wo.members(W)) == True{} : Bool}, +hL: {Nat.is_lt(Pk.lenn(T.archive(Wo.members(W))), Lk.Bd(29n)) == True{} : Bool})
    -> {I.mok(W, GL.tms(W, Wo.names(W))) == True{} : Bool}:
  match W:
    case Nil{}:
      {==}
    case Con{Tar.Wf{+n, +b}, +t}:
      +S = Bool.and(T.str_ok(n, 0), T.bytes_ok(b))
      +hs = I.andl(T.str_ok(n, 0), T.bytes_ok(b), I.andl(S, T.members_ok(Wo.members(t)), hm))
      +hmt = I.andr(S, T.members_ok(Wo.members(t)), hm)
      +Fr = Wo.fresh(n, Wo.names(t))
      +hdt = GL.andr(Fr, Wo.distinct(t), hd)
      +hfr = GL.andl(Fr, Wo.distinct(t), hd)
      +At = T.archive(Wo.members(t))
      +MB = T.member_bytes(n, b)
      +z = T.zeros(U32.to_nat(Ustar.padding(R.len(b))))
      +hb = T.str_bytes(Ustar.header(n, R.len(b)))
      +LA = Pk.lenn(T.app(MB, At))
      +hL1 = I.ltL(Pk.lenn(T.archive(Wo.members(Con{Tar.Wf{n, b}, t}))), LA, Lk.Bd(29n), True{}, Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), T.archive(Wo.members(Con{Tar.Wf{n, b}, t})), T.app(MB, At), {==}), hL)
      +hLt = C2.lelt(Pk.lenn(At), LA, Lk.Bd(29n), LAPPR(MB, At), hL1)
      +hbl = C2.le.trans(Pk.lenn(b), Pk.lenn(T.app(b, z)), LA, LAPPL(b, z), C2.le.trans(Pk.lenn(T.app(b, z)), Pk.lenn(MB), LA, LAPPR(hb, T.app(b, z)), LAPPL(MB, At)))
      +hbB = C2.lelt(Pk.lenn(b), LA, Lk.Bd(29n), hbl, hL1)
      +esz = Equal.trans(Nat, U32.to_nat(Tar.llen(b, 0)), U32.to_nat(R.len(b)), Pk.lenn(b), Equal.cong(U32, Nat, u => U32.to_nat(u), Tar.llen(b, 0), R.len(b), GL.ll.len(b, 0)), T2.len.v(b, 29n, {==}, hbB))
      +M1 = I.mok(Con{Tar.Wf{n, b}, t}, GL.tms(Con{Tar.Wf{n, b}, t}, Wo.names(t)))
      +hM1 = Equal.trans(Bool, M1, I.mok(t, GL.tms(t, Wo.names(t))), True{}, MSK(n, b, t, Wo.names(t), hfr), MOKW(t, hdt, hmt, hLt))
      +hc = I.andI(Nat.is_eq(U32.to_nat(Tar.llen(b, 0)), Pk.lenn(b)), Bool.and(Nat.is_lt(String.length(n), 101n), Bool.and(T2.cok(Ustar.header(n, Tar.llen(b, 0))), M1)), I.EQT(U32.to_nat(Tar.llen(b, 0)), Pk.lenn(b), esz),
        I.andI(Nat.is_lt(String.length(n), 101n), Bool.and(T2.cok(Ustar.header(n, Tar.llen(b, 0))), M1), T1.name.len(n, hs),
          I.andI(T2.cok(Ustar.header(n, Tar.llen(b, 0))), M1, HCOK(n, Tar.llen(b, 0), hs), hM1)))
      Equal.trans(Bool, mh(n, Tar.look(Con{Tar.Wf{n, b}, t}, n), M1), mh(n, b, M1), True{}, Equal.cong(List<&2, U32>, Bool, z => mh(n, z, M1), Tar.look(Con{Tar.Wf{n, b}, t}, n), b, GL.lk.me(n, b, t)), hc)

# The world
# ---------

def hW(+W: List<&2, Tar.Wf>, +ok: {Wo.world_ok(W) == True{} : Bool}) -> {Wo.distinct(W) == True{} : Bool}:
  I.andl(Wo.distinct(W), Bool.and(T.members_ok(Wo.members(W)), Bool.and(Wo.no_magic(W), R.large(T.archive(Wo.members(W))))), ok)

def mo(+W: List<&2, Tar.Wf>, +ok: {Wo.world_ok(W) == True{} : Bool}) -> {T.members_ok(Wo.members(W)) == True{} : Bool}:
  +X = Bool.and(T.members_ok(Wo.members(W)), Bool.and(Wo.no_magic(W), R.large(T.archive(Wo.members(W)))))
  I.andl(T.members_ok(Wo.members(W)), Bool.and(Wo.no_magic(W), R.large(T.archive(Wo.members(W)))), I.andr(Wo.distinct(W), X, ok))

def big(+W: List<&2, Tar.Wf>, +ok: {Wo.world_ok(W) == True{} : Bool}) -> {R.large(T.archive(Wo.members(W))) == True{} : Bool}:
  +Y = Bool.and(Wo.no_magic(W), R.large(T.archive(Wo.members(W))))
  +X = Bool.and(T.members_ok(Wo.members(W)), Y)
  I.andr(Wo.no_magic(W), R.large(T.archive(Wo.members(W))), I.andr(T.members_ok(Wo.members(W)), Y, I.andr(Wo.distinct(W), X, ok)))

# the archive is at most 2^30 bytes
def LA(+W: List<&2, Tar.Wf>, +ok: {Wo.world_ok(W) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(T.archive(Wo.members(W))), 1n+Arr.AR.P2(1n+29n)) == True{} : Bool}:
  B2.large.bd(29n, {==}, {==}, {==}, T.archive(Wo.members(W)), big(W, ok))

def LB(+W: List<&2, Tar.Wf>, +ok: {Wo.world_ok(W) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(T.archive(Wo.members(W))), Lk.Bd(29n)) == True{} : Bool}:
  Lk.lt.bd(29n, Pk.lenn(T.archive(Wo.members(W))), LA(W, ok))

# the first batch's stream: its facts, its bytes, its length
def gok0(+W: List<&2, Tar.Wf>, +ok: {Wo.world_ok(W) == True{} : Bool}) -> {I.gok(W, PC.g0(W)) == True{} : Bool}:
  MOKW(W, hW(W, ok), mo(W, ok), LB(W, ok))

def bs0(+W: List<&2, Tar.Wf>, +ok: {Wo.world_ok(W) == True{} : Bool}) -> {T.bytes_ok(M.gs(W, PC.g0(W))) == True{} : Bool}:
  +S = M.gs(W, PC.g0(W))
  +X = T.archive(Wo.members(W))
  Equal.trans(Bool, T.bytes_ok(S), T.bytes_ok(X), True{}, Equal.cong(List<&2, U32>, Bool, l => T.bytes_ok(l), S, X, GL.GL(W, hW(W, ok))), BOKW(W, mo(W, ok)))

def G0(+W: List<&2, Tar.Wf>, +ok: {Wo.world_ok(W) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(M.gs(W, PC.g0(W))), Lk.Bd(29n)) == True{} : Bool}:
  +S = M.gs(W, PC.g0(W))
  +X = T.archive(Wo.members(W))
  I.ltL(Pk.lenn(X), Pk.lenn(S), Lk.Bd(29n), True{}, Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), X, S, Equal.sym(List<&2, U32>, S, X, GL.GL(W, hW(W, ok)))), LB(W, ok))

# at most 2^30 names
def NL(+W: List<&2, Tar.Wf>, +ok: {Wo.world_ok(W) == True{} : Bool}) -> {Nat.is_lt(CM.nlen(Wo.names(W)), 1n+Arr.AR.P2(1n+29n)) == True{} : Bool}:
  C2.le.trans(CM.nlen(Wo.names(W)), Pk.lenn(T.archive(Wo.members(W))), Arr.AR.P2(1n+29n), NLW(W, mo(W, ok)), LA(W, ok))

# at most 2^30 turns for the names, verbose or not
def NLv(+vb: Bool, +W: List<&2, Tar.Wf>, +ok: {Wo.world_ok(W) == True{} : Bool}) -> {Nat.is_lt(CM.nlv(vb, Wo.names(W)), 1n+Arr.AR.P2(1n+29n)) == True{} : Bool}:
  C2.le.trans(CM.nlv(vb, Wo.names(W)), Pk.lenn(T.archive(Wo.members(W))), Arr.AR.P2(1n+29n), NLV(vb, W, mo(W, ok)), LA(W, ok))
