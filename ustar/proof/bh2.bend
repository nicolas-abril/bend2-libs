# head_len (HLEN): the head is head_len(h) bytes, for any header h_okn
# accepts. Without records it is the member's block (512 bytes, bh1's
# MBL through bs15's MBLK); with records r, bs_head's HI gives SPEC's
# bsd_head.if, 1024 + |r| + pad512(|r|) bytes (bh1's HDL), and the U32 sum
# 1024 + slen(r) + pad32(slen(r)) does not wrap: |r| < Bd(25) (br8's RLEN).
import Base
import ./ux2.bend as UX2
import ../SPEC.bend as U
import ../ustar.bend as Ustar
import ../hdr.bend as Hd
import ../tar.bend as T
import ../../u64/u64.bend as U64
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/lists.bend as Lk
import ./cf2.bend as C2
import ./hx.bend as HX
import ./bs5.bend as B5
import ./bs8.bend as B8
import ./bs9.bend as B9
import ./bs15.bend as B15
import ./bs_head.bend as BH
import ./br5.bend as R5
import ./br6.bend as R6
import ./br8.bend as R8
import ./bh1.bend as H1

def LEN(+S: List<&2, U32>) -> Nat:
  List.length(&2, U32, S)

# 2048 <= Bd(15 + e)
def B2K(e: Nat) -> {Nat.is_lt(2047n, Lk.Bd(15n+e)) == True{} : Bool}:
  match e:
    case 0n:
      {==}
    case 1n+(+f):
      Nt.lt.le(Lk.Bd(15n+f), 2047n, Lk.Bd(16n+f), B2K(f), Nt.LE2(Lk.Bd(15n+f)))

# Bd doubled, at a variable exponent
def BDD(+d: Nat) -> {Nat.double(Lk.Bd(d)) == Lk.Bd(1n+d) : Nat}:
  {==}

# (1024 + A) + P below Bd(1 + D) for A below Bd(D), P below 512, D at
# least 2048
def SUMB(+D: Nat, +A: Nat, +P: Nat, +hD: {Nat.is_lt(2047n, Lk.Bd(D)) == True{} : Bool}, +hA: {Nat.is_lt(A, Lk.Bd(D)) == True{} : Bool}, +hP: {Nat.is_lt(P, 512n) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.add(1024n, A), P), Lk.Bd(1n+D)) == True{} : Bool}:
  +B = Lk.Bd(D)
  +h1k = Nt.LTLE(P, 512n, 1024n, hP, {==})
  +hK = Equal.trans(Bool, Nat.is_lt(Nat.add(1024n, P), 2048n), Nat.is_lt(P, 1024n), True{}, {==}, h1k)
  +hKB = Nt.ltB(Nat.add(1024n, P), 2047n, B, hK, hD)
  +hs = Nt.addlt(Nat.add(1024n, P), A, B, Nt.lt.le1(Nat.add(1024n, P), B, hKB), hA)
  +e = Equal.cong(Nat, Nat, z => Nat.add(1024n, z), Nat.add(A, P), Nat.add(P, A), Arr.C4.Nat.add_comm(A, P))
  +hs2 = Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.add(1024n, P), A), Lk.Bd(1n+D)), Nat.is_lt(Nat.add(Nat.add(1024n, P), A), Nat.double(B)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(Nat.add(1024n, P), A), z), Lk.Bd(1n+D), Nat.double(B), Equal.sym(Nat, Nat.double(B), Lk.Bd(1n+D), BDD(D))), hs)
  Nt.lt.sub(Nat.add(Nat.add(1024n, A), P), Nat.add(Nat.add(1024n, P), A), Lk.Bd(1n+D), e, hs2)

# 512 + (A + (P + 512)) = (1024 + A) + P
def ARI(+A: Nat, +P: Nat) -> {Nat.add(512n, Nat.add(A, Nat.add(P, 512n))) == Nat.add(Nat.add(1024n, A), P) : Nat}:
  Equal.cong(Nat, Nat, z => Nat.add(512n, z), Nat.add(A, Nat.add(P, 512n)), Nat.add(512n, Nat.add(A, P)),
    Equal.trans(Nat, Nat.add(A, Nat.add(P, 512n)), Nat.add(Nat.add(A, P), 512n), Nat.add(512n, Nat.add(A, P)), Equal.sym(Nat, Nat.add(Nat.add(A, P), 512n), Nat.add(A, Nat.add(P, 512n)), Arr.C4.Nat.add_assoc(A, P, 512n)), Arr.C4.Nat.add_comm(Nat.add(A, P), 512n)))

# the head's length, either way of head_if
def HLI(c: Bool, +path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, +r: String, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +hP: {Nat.is_lt(Nat.add(2048n, BH.LEN(BL.str_bytes(path))), U) == True{} : Bool}, +hl: {Nat.is_lt(BH.LEN(BL.str_bytes(link)), U) == True{} : Bool}, +hR: {Nat.is_lt(BH.LEN(BL.str_bytes(r)), U) == True{} : Bool}, +hB: {Nat.is_lt(String.length(r), Lk.Bd(15n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+0n)))))))))))) == True{} : Bool}) -> {String.length(Hd.head_if(c, Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, r)) == U32.to_nat(Hd.pick(c, 512, (1024 + Hd.slen(r) + Ustar.pad32(Hd.slen(r)) : U32))) : Nat}:
  match c:
    case True{}:
      +m : Hd.Mh = Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}
      +M = Hd.m_block(m)
      Equal.trans(Nat, String.length(M), LEN(BL.str_bytes(M)), 512n, Equal.sym(Nat, LEN(BL.str_bytes(M)), String.length(M), B5.SNL(M)),
        Equal.trans(Nat, LEN(BL.str_bytes(M)), LEN(U.bsd_mblock(T.spec_of(m))), 512n, Equal.cong(List<&2, U32>, Nat, z => LEN(z), BL.str_bytes(M), U.bsd_mblock(T.spec_of(m)), B15.MBLK(path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, U, eU, hP, hl)),
          H1.MBL(T.spec_of(m))))
    case False{}:
      +m : Hd.Mh = Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}
      +R = BL.str_bytes(r)
      +A = LEN(R)
      +P = U.pad512(A)
      +n = Hd.slen(r)
      +H = Hd.head_if(False{}, m, r)
      +eA = B8.SLB(r, U, eU, hR)
      +eP = Equal.trans(Nat, U32.to_nat(Ustar.pad32(n)), U.pad512(U32.to_nat(n)), P, C2.PADN(n), Equal.cong(Nat, Nat, z => U.pad512(z), U32.to_nat(n), A, eA))
      +hP5 = Nt.lt.rw(P, U32.to_nat(Ustar.pad32(n)), 512n, Equal.sym(Nat, U32.to_nat(Ustar.pad32(n)), P, eP), HX.PDL(n))
      +E : Nat = 15n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+0n))))))))))
      +hA = Nt.lt.rw(A, String.length(r), Lk.Bd(E), B5.SNL(r), hB)
      +hS = SUMB(E, A, P, B2K((1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+0n))))))))))), hA, hP5)
      +hS32 = Nt.lelt(Nat.add(Nat.add(1024n, A), P), Lk.Bd(1n+E), U, Nt.lt.le1(Nat.add(Nat.add(1024n, A), P), Lk.Bd(1n+E), hS), UX2.LQ2(Lk.Bd(1n+E), Arr.C4.Nat.up(32n, 1n), U, eU, Lk.Bd.lt(1n+E, {==})))
      +hI32 = Nt.ltB(Nat.add(1024n, A), Nat.add(Nat.add(1024n, A), P), U, Nt.le.addr(Nat.add(1024n, A), P), hS32)
      +u1 = B9.UADD(1024, n, 1024n, A, {==}, eA, U, eU, hI32)
      +u2 = B9.UADD((1024 + n : U32), Ustar.pad32(n), Nat.add(1024n, A), P, u1, eP, U, eU, hS32)
      +eH = Equal.trans(Nat, String.length(H), LEN(BL.str_bytes(H)), Nat.add(512n, Nat.add(A, Nat.add(P, 512n))), Equal.sym(Nat, LEN(BL.str_bytes(H)), String.length(H), B5.SNL(H)),
        Equal.trans(Nat, LEN(BL.str_bytes(H)), LEN(U.bsd_head.if(False{}, T.spec_of(m), R)), Nat.add(512n, Nat.add(A, Nat.add(P, 512n))), Equal.cong(List<&2, U32>, Nat, z => LEN(z), BL.str_bytes(H), U.bsd_head.if(False{}, T.spec_of(m), R), BH.HI(False{}, path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, r, R, {==}, U, eU, hP, hl, hR)),
          H1.HDL(T.spec_of(m), R)))
      Equal.trans(Nat, String.length(H), Nat.add(Nat.add(1024n, A), P), U32.to_nat((1024 + n + Ustar.pad32(n) : U32)),
        Equal.trans(Nat, String.length(H), Nat.add(512n, Nat.add(A, Nat.add(P, 512n))), Nat.add(Nat.add(1024n, A), P), eH, ARI(A, P)),
        Equal.sym(Nat, U32.to_nat((1024 + n + Ustar.pad32(n) : U32)), Nat.add(Nat.add(1024n, A), P), u2))

def HLENl(+path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, ls: R5.Lens<path, uname, gname, link>, +hR: {Nat.is_lt(String.length(Hd.recs(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min})), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +hB: {Nat.is_lt(String.length(Hd.recs(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min})), Lk.Bd(15n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+(1n+0n)))))))))))) == True{} : Bool}) -> {String.length(Hd.head(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min})) == U32.to_nat(Hd.head_len(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min})) : Nat}:
  match ls:
    case R5.Lens{+hp, +hu, +hg, +hl}:
      +r = Hd.recs(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min})
      +U = Arr.C4.Nat.up(32n, 1n)
      +hL = Nt.lt.k(2048n, BH.LEN(BL.str_bytes(link)), U, BH.P32(link, hl))
      +hR2 = Nt.lt.rw(BH.LEN(BL.str_bytes(r)), String.length(r), U, B5.SNL(r), hR)
      HLI(U32.is_eq(Hd.slen(r), 0), path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, r, U, {==}, BH.P32(path, hp), hL, hR2, hB)

# head_len's statement: for any header h_okn accepts
def HLEN(h: Hd.Mh, +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +ok: {T.h_okn(N, h) == True{} : Bool}) -> {String.length(Hd.head(h)) == U32.to_nat(Hd.head_len(h)) : Nat}:
  match h:
    case Hd.Mh{+path, +kind, +mode, +uid, +gid, +size, +mtime, +ns, +uname, +gname, +link, +maj, +min}:
      HLENl(path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, R6.OKL(N, eN, path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, ok), R8.RLEN32(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, N, eN, ok), R8.RLEN(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, N, eN, ok))
