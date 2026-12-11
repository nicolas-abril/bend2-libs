# head_spec, assembled (HEAD): str_bytes(Hd.head(h)) is SPEC's bsd_head
# of spec_of(h). From the records (proof/br5's RECSl: Hd.recs is
# bsd_recs, given 4b's Lens bounds and path_pax, proof/bs12's PP), the
# 'x' header and the member's header (proof/bs15), and the records'
# padding (cf2's PADN). Hypotheses still explicit here (to be discharged
# from T.h_ok's bounds, session 6b's parameterized form): U = 2^32 (eU,
# never evaluated), 2048 + |path| < U (hP), |link| < U (hl), and the
# records' length below U (hR: no lemma bounds Hd.recs' length yet).
import Base
import ../SPEC.bend as U
import ../ustar.bend as Ustar
import ../hdr.bend as Hd
import ../tar.bend as T
import ../../u64/u64.bend as U64
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ./cf2.bend as C2
import ./bs5.bend as B5
import ./bs6.bend as B6
import ./bs7.bend as B7
import ./bs8.bend as B8
import ./bs10.bend as B10
import ./bs12.bend as B12
import ./bs15.bend as B15
import ./br5.bend as R5
import ./br6.bend as R6
import ./br8.bend as R8
import ../../proof-kit/lists.bend as Lk

def LEN(+S: List<&2, U32>) -> Nat:
  List.length(&2, U32, S)

# the records' padding
def PADB(+r: String, +R: List<&2, U32>, +eR: {BL.str_bytes(r) == R : List<&2, U32>}, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +hR: {Nat.is_lt(LEN(BL.str_bytes(r)), U) == True{} : Bool}) -> {BL.str_bytes(Hd.pad(Hd.slen(r))) == List.replicate(U32, U.pad512(LEN(R)), 0) : List<&2, U32>}:
  +n = Hd.slen(r)
  +K = U32.to_nat(Ustar.pad32(n))
  +hs = B8.SLB(r, U, eU, hR)
  +eK = Equal.trans(Nat, K, U.pad512(U32.to_nat(n)), U.pad512(LEN(R)), C2.PADN(n),
    Equal.trans(Nat, U.pad512(U32.to_nat(n)), U.pad512(LEN(BL.str_bytes(r))), U.pad512(LEN(R)), Equal.cong(Nat, Nat, z => U.pad512(z), U32.to_nat(n), LEN(BL.str_bytes(r)), hs), Equal.cong(List<&2, U32>, Nat, z => U.pad512(LEN(z)), BL.str_bytes(r), R, eR)))
  Equal.trans(List<&2, U32>, BL.str_bytes(Ustar.sfill(K, 0, "")), List.append(&2, U32, List.replicate(U32, K, 0), []), List.replicate(U32, U.pad512(LEN(R)), 0), B5.SFR(K, 0, ""),
    Equal.trans(List<&2, U32>, List.append(&2, U32, List.replicate(U32, K, 0), []), List.replicate(U32, K, 0), List.replicate(U32, U.pad512(LEN(R)), 0), B5.ANL(List.replicate(U32, K, 0)),
      Equal.cong(Nat, List<&2, U32>, z => List.replicate(U32, z, 0), K, U.pad512(LEN(R)), eK)))

def HI(none: Bool, +path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, +r: String, +R: List<&2, U32>, +eR: {BL.str_bytes(r) == R : List<&2, U32>}, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +hP: {Nat.is_lt(Nat.add(2048n, LEN(BL.str_bytes(path))), U) == True{} : Bool}, +hl: {Nat.is_lt(LEN(BL.str_bytes(link)), U) == True{} : Bool}, +hR: {Nat.is_lt(LEN(BL.str_bytes(r)), U) == True{} : Bool}) -> {BL.str_bytes(Hd.head_if(none, Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, r)) == U.bsd_head.if(none, T.spec_of(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}), R) : List<&2, U32>}:
  match none:
    case True{}:
      B15.MBLK(path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, U, eU, hP, hl)
    case False{}:
      +m : Hd.Mh = Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}
      +b = T.spec_of(m)
      +hr32 = Nt.lt.rw(String.length(r), LEN(BL.str_bytes(r)), Arr.C4.Nat.up(32n, 1n), Equal.sym(Nat, LEN(BL.str_bytes(r)), String.length(r), B5.SNL(r)), Nt.to32(LEN(BL.str_bytes(r)), U, Equal.sym(Nat, Arr.C4.Nat.up(32n, 1n), U, eU), hR))
      +ex = Equal.trans(List<&2, U32>, BL.str_bytes(Hd.x_block(m, r)), U.bsd_xblock(b, BL.str_bytes(r)), U.bsd_xblock(b, R), B15.XBLK(path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, r, U, eU, hP, hr32), Equal.cong(List<&2, U32>, List<&2, U32>, z => U.bsd_xblock(b, z), BL.str_bytes(r), R, eR))
      +PD = List.replicate(U32, U.pad512(LEN(R)), 0)
      +e3 = B6.SBAC(Hd.pad(Hd.slen(r)), Hd.m_block(m), PD, U.bsd_mblock(b), PADB(r, R, eR, U, eU, hR), B15.MBLK(path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, U, eU, hP, hl))
      +e2 = B6.SBAC(r, Hd.pad(Hd.slen(r)) ++ Hd.m_block(m), R, List.append(&2, U32, PD, U.bsd_mblock(b)), eR, e3)
      B6.SBAC(Hd.x_block(m, r), r ++ Hd.pad(Hd.slen(r)) ++ Hd.m_block(m), U.bsd_xblock(b, R), List.append(&2, U32, R, List.append(&2, U32, PD, U.bsd_mblock(b))), ex, e2)

# the head is bsdtar's
def HEAD(+path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, ls: R5.Lens<path, uname, gname, link>, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +hP: {Nat.is_lt(Nat.add(2048n, LEN(BL.str_bytes(path))), U) == True{} : Bool}, +hl: {Nat.is_lt(LEN(BL.str_bytes(link)), U) == True{} : Bool}, +hR: {Nat.is_lt(LEN(BL.str_bytes(Hd.recs(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}))), U) == True{} : Bool}) -> {BL.str_bytes(Hd.head(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min})) == U.bsd_head(T.spec_of(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min})) : List<&2, U32>}:
  +m : Hd.Mh = Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}
  +b = T.spec_of(m)
  +r = Hd.recs(m)
  +R = U.bsd_recs(b)
  +M = LEN(BL.str_bytes(path))
  +pp = B12.PP(path, U, eU, B10.BNDM(M, M, U, Nt.le.refl(M), B15.W512(M, U, hP)))
  +eR = R5.RECSl(path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, ls, pp)
  +hs = B8.SLB(r, U, eU, hR)
  +ec = Equal.trans(Bool, U32.is_eq(Hd.slen(r), 0), Nat.is_eq(LEN(BL.str_bytes(r)), 0n), List.is_empty(&2, U32, R), B7.UEQ(Hd.slen(r), 0, LEN(BL.str_bytes(r)), 0n, hs, {==}),
    Equal.trans(Bool, Nat.is_eq(LEN(BL.str_bytes(r)), 0n), List.is_empty(&2, U32, BL.str_bytes(r)), List.is_empty(&2, U32, R), B12.EMP(BL.str_bytes(r)), Equal.cong(List<&2, U32>, Bool, z => List.is_empty(&2, U32, z), BL.str_bytes(r), R, eR)))
  Equal.trans(List<&2, U32>, BL.str_bytes(Hd.head_if(U32.is_eq(Hd.slen(r), 0), m, r)), BL.str_bytes(Hd.head_if(List.is_empty(&2, U32, R), m, r)), U.bsd_head.if(List.is_empty(&2, U32, R), b, R),
    Equal.cong(Bool, List<&2, U32>, z => BL.str_bytes(Hd.head_if(z, m, r)), U32.is_eq(Hd.slen(r), 0), List.is_empty(&2, U32, R), ec),
    HI(List.is_empty(&2, U32, R), path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, r, R, eR, U, eU, hP, hl, hR))

# The bounds from h_okn
# ---------------------

# 2048 + x below 8 X, for x at most 4 X and X past 512
def PB(+x: Nat, +X: Nat, +hx: {Nat.is_lt(x, 1n+Nat.double(Nat.double(X))) == True{} : Bool}, +hX: {Nat.is_lt(512n, X) == True{} : Bool}) -> {Nat.is_lt(Nat.add(2048n, x), Nat.double(Nat.double(Nat.double(X)))) == True{} : Bool}:
  +D = Nat.double(Nat.double(X))
  +h1 = Nt.LTLE(2048n, 2052n, D, {==}, Nt.DM(1026n, Nat.double(X), Nt.DM(513n, X, hX)))
  +h2 = Nt.lt.add2(2048n, D, D, D, h1, Nt.le.refl(D))
  Nt.lt.sub2(Nat.add(2048n, x), Nat.double(D), Nat.add(D, D), Nt.dbl.add(D), Nt.le.lt(Nat.add(2048n, x), Nat.add(2048n, D), Nat.add(D, D), Nt.add.le.r(2048n, x, D, hx), h2))

# a string at most 4 X long, X past 512, 8 X below U: 2048 + its length below U
def P32g(+s: String, +X: Nat, +hX: {Nat.is_lt(512n, X) == True{} : Bool}, +U: Nat, +hU: {Nat.is_lt(Arr.C4.Nat.up(3n, X), U) == True{} : Bool}, +h: {Nat.is_lt(String.length(s), 1n+Nat.double(Nat.double(X))) == True{} : Bool}) -> {Nat.is_lt(Nat.add(2048n, LEN(BL.str_bytes(s))), U) == True{} : Bool}:
  +x = LEN(BL.str_bytes(s))
  +hx = Nt.le.rw(x, String.length(s), Nat.double(Nat.double(X)), B5.SNL(s), h)
  Nt.lelt(Nat.add(2048n, x), Nat.double(Nat.double(Nat.double(X))), U, Nt.lt.le1(Nat.add(2048n, x), Nat.double(Nat.double(Nat.double(X))), PB(x, X, hx, hX)), hU)

# 8 * 2^14 below 2^32 (every step an equation: no closed power is compared)
def U17() -> {Nat.is_lt(Arr.C4.Nat.up(3n, Arr.C4.Nat.up(14n, 1n)), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  +A = Arr.C4.Nat.up(3n, Arr.C4.Nat.up(14n, 1n))
  +A17 = Arr.C4.Nat.up(17n, 1n)
  +B = Arr.C4.Nat.up(32n, 1n)
  +B17 = Arr.C4.Nat.up(17n, Arr.C4.Nat.up(15n, 1n))
  +ea = Equal.trans(Nat, A, Arr.C4.Nat.up(Nat.add(3n, 14n), 1n), A17, Nt.upa(3n, 14n, 1n), Equal.cong(Nat, Nat, z => Arr.C4.Nat.up(z, 1n), Nat.add(3n, 14n), 17n, {==}))
  +eb = Equal.trans(Nat, B, Arr.C4.Nat.up(Nat.add(17n, 15n), 1n), B17, Equal.cong(Nat, Nat, z => Arr.C4.Nat.up(z, 1n), 32n, Nat.add(17n, 15n), {==}), Equal.sym(Nat, B17, Arr.C4.Nat.up(Nat.add(17n, 15n), 1n), Nt.upa(17n, 15n, 1n)))
  Equal.trans(Bool, Nat.is_lt(A, B), Nat.is_lt(A17, B17), True{},
    Equal.trans(Bool, Nat.is_lt(A, B), Nat.is_lt(A17, B), Nat.is_lt(A17, B17), Equal.cong(Nat, Bool, z => Nat.is_lt(z, B), A, A17, ea), Equal.cong(Nat, Bool, z => Nat.is_lt(A17, z), B, B17, eb)),
    Equal.trans(Bool, Nat.is_lt(A17, B17), Nat.is_lt(1n, Arr.C4.Nat.up(15n, 1n)), True{}, Nt.upLt(17n, 1n, Arr.C4.Nat.up(15n, 1n)), {==}))

# Bd and P2 unfolded, at a variable exponent (an instance at 14 is then
# syntactic: a closed equation would normalize 2^16)
def BDE(+d: Nat) -> {Nat.double(Nat.double(Arr.AR.P2(d))) == Lk.Bd(d) : Nat}:
  {==}

def P2E(+d: Nat) -> {Arr.AR.P2(d) == Arr.C4.Nat.up(d, 1n) : Nat}:
  {==}

# a string below 1 + Bd(14): 2048 + its length below 2^32
def P32(+s: String, +h: {Nat.is_lt(String.length(s), 1n+Lk.Bd(14n)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(2048n, LEN(BL.str_bytes(s))), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  +X = Arr.AR.P2(14n)
  +U = Arr.C4.Nat.up(32n, 1n)
  +h2 = Equal.trans(Bool, Nat.is_lt(String.length(s), 1n+Nat.double(Nat.double(X))), Nat.is_lt(String.length(s), 1n+Lk.Bd(14n)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(String.length(s), 1n+z), Nat.double(Nat.double(X)), Lk.Bd(14n), BDE(14n)), h)
  +hU = Equal.trans(Bool, Nat.is_lt(Arr.C4.Nat.up(3n, X), U), Nat.is_lt(Arr.C4.Nat.up(3n, Arr.C4.Nat.up(14n, 1n)), U), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Arr.C4.Nat.up(3n, z), U), X, Arr.C4.Nat.up(14n, 1n), P2E(14n)), U17())
  P32g(s, X, {==}, U, hU, h2)

def HEADL(+path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, ls: R5.Lens<path, uname, gname, link>, +hR: {Nat.is_lt(String.length(Hd.recs(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min})), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {BL.str_bytes(Hd.head(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min})) == U.bsd_head(T.spec_of(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min})) : List<&2, U32>}:
  match ls:
    case R5.Lens{+hp, +hu, +hg, +hl}:
      +r = Hd.recs(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min})
      +U = Arr.C4.Nat.up(32n, 1n)
      +hL = Nt.lt.k(2048n, LEN(BL.str_bytes(link)), U, P32(link, hl))
      +hR2 = Nt.lt.rw(LEN(BL.str_bytes(r)), String.length(r), U, B5.SNL(r), hR)
      HEAD(path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, R5.Lens{hp, hu, hg, hl}, U, {==}, P32(path, hp), hL, hR2)

# head_spec's statement: for any header h_okn accepts
def HEADN(h: Hd.Mh, +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +ok: {T.h_okn(N, h) == True{} : Bool}) -> {BL.str_bytes(Hd.head(h)) == U.bsd_head(T.spec_of(h)) : List<&2, U32>}:
  match h:
    case Hd.Mh{+path, +kind, +mode, +uid, +gid, +size, +mtime, +ns, +uname, +gname, +link, +maj, +min}:
      HEADL(path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, R6.OKL(N, eN, path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, ok), R8.RLEN32(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, N, eN, ok))
