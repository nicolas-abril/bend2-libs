# gzip-frame soundness (PROOF-PLAN S6, xgs 12 task 0): the frame's side of
# deflate's J.FAR. MSOUND (deflate's s5mtop) runs a member's deflate data
# and hands the run's result to the frame's continuation Kx; on a reader
# more than 4 bytes past the input window's end (a far reader: its bits are
# zeros the window does not hold) the deflate side cannot rule out a full
# output window, and asks its caller (hfw: J.FAR) that the frame never
# ends done from such a full window. This file proves it for the frame's
# Kx (the source's done point after mem_new, Gx9.pt), whatever the fuels:
# - a full window (FW1-FW3): its bytes taken (get_bytes), the window slid
#   by the drop request, and the reader on (the drive's next window);
# - the reader on (MW, MWK): go's yield, or a run of the member's slices
#   on the far reader (deflate's FRUN, the far walk: fhd's SR), whose
#   result is
#   - a bad or short end (SDead, SHd, SHf, SSt, SIn, SEd not last): damage
#     (gxa's MCPN);
#   - a full window again (SFu): the walk goes on (MW's recursion, on the
#     drive's fuel);
#   - the member's end (SEd, last): the trailer at the reader's byte e
#     (TRL; N < e < E), whose ISIZE and CRC32 checks either fail
#     (RBadSize, RBadCrc) or put the reader at e + 8 > N, where a member's
#     header is looked for (HDR): not the input's end (e + 8 > N), so a
#     header, whose magic fails (damage) or whose body starts at q >= N
#     (gx6's CH, gx5's OW), where gxa's QFAR says no drive ends done.
# Every lemma states the done point is False with the output array used
# once (the walk never computes the Bool it refutes).
import Base
import ../reader.bend as Rr
import ../drive.bend as Dr
import ../head.bend as Gzh
import ../../deflate/deflate.bend as D
import ../../deflate/window.bend as W
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/hblock.bend as Hb
import ../../deflate/proof/fhd.bend as Fh
import ../../deflate/proof/fwalk.bend as Fwk
import ../../deflate/proof/s5jm.bend as J
import ../../deflate/proof/s5rm.bend as S5r
import ../../deflate/proof/sh3.bend as Sh3
import ../../deflate/proof/ffz.bend as Fz
import ../../deflate/proof/ffl.bend as Ffl
import ../../deflate/proof/cs2.bend as C2
import ../../deflate/proof/wfar.bend as Wfar
import ../../deflate/proof/wfill.bend as Wf
import ../../crc32/crc32.bend as Crc32
import ../../u64/u64.bend as U64
import ../../byte-words/words.bend as Words
import ./gx3.bend as Gx3
import ./gx5.bend as Gx5
import ./gx6.bend as Gx6
import ./gx9.bend as Gx9
import ./gxa.bend as Gxa
import ./gso.bend as Go
import ./gsk.bend as Gsk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/lists.bend as Lk

# Numbers
# -------

# a - b <= a
def SUBLE(a: Nat, b: Nat) -> {Nat.is_lt(Nat.sub(a, b), 1n+a) == True{} : Bool}:
  match a b:
    case 0n b:
      {==}
    case 1n+(+x) 0n:
      Nt.le.refl(1n+x)
    case 1n+(+x) 1n+(+y):
      Nt.lt.succ(Nat.sub(x, y), 1n+x, SUBLE(x, y))

# x < c from x + k < c
def LEA(+x: Nat, +k: Nat, +c: Nat, +h: {Nat.is_lt(Nat.add(x, k), c) == True{} : Bool}) -> {Nat.is_lt(x, c) == True{} : Bool}:
  Nt.le.lt(x, Nat.add(x, k), c, Nt.le.addr(x, k), h)

# the header's bound from the trailer's byte X: X + 8 (the header), + 10
# (its fixed part), + 2 + 2^16 (FEXTRA), + 2 (gx5's OW). P stays a
# variable here: a conversion that meets 2^16 on both sides expands it
def TAIL(+X: Nat, +P: Nat) -> {Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(X, 8n), 10n), 2n), P), 2n) == Nat.add(X, Nat.add(Nat.add(20n, P), 2n)) : Nat}:
  +e1 = Equal.cong(Nat, Nat, t => Nat.add(Nat.add(Nat.add(t, 2n), P), 2n), Nat.add(Nat.add(X, 8n), 10n), Nat.add(X, 18n), Arr.C4.Nat.add_assoc(X, 8n, 10n))
  +e2 = Equal.cong(Nat, Nat, t => Nat.add(Nat.add(t, P), 2n), Nat.add(Nat.add(X, 18n), 2n), Nat.add(X, 20n), Arr.C4.Nat.add_assoc(X, 18n, 2n))
  +e3 = Equal.cong(Nat, Nat, t => Nat.add(t, 2n), Nat.add(Nat.add(X, 20n), P), Nat.add(X, Nat.add(20n, P)), Arr.C4.Nat.add_assoc(X, 20n, P))
  +e4 = Arr.C4.Nat.add_assoc(X, Nat.add(20n, P), 2n)
  Equal.trans(Nat, Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(X, 8n), 10n), 2n), P), 2n), Nat.add(Nat.add(Nat.add(Nat.add(X, 18n), 2n), P), 2n), Nat.add(X, Nat.add(Nat.add(20n, P), 2n)), e1,
    Equal.trans(Nat, Nat.add(Nat.add(Nat.add(Nat.add(X, 18n), 2n), P), 2n), Nat.add(Nat.add(Nat.add(X, 20n), P), 2n), Nat.add(X, Nat.add(Nat.add(20n, P), 2n)), e2,
      Equal.trans(Nat, Nat.add(Nat.add(Nat.add(X, 20n), P), 2n), Nat.add(Nat.add(X, Nat.add(20n, P)), 2n), Nat.add(X, Nat.add(Nat.add(20n, P), 2n)), e3, e4)))

def K22() -> {Nat.is_lt(Nat.add(Nat.add(20n, Arr.AR.P2(16n)), 2n), 131072n) == True{} : Bool}:
  {==}

# X < E, E + 2^17 < 2^32: the header's bound from X below 2^32
def X5U(+X: Nat, +E: Nat, +h: {Nat.is_lt(X, E) == True{} : Bool}, +hEU: {Nat.is_lt(Nat.add(E, 131072n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(X, 8n), 10n), 2n), Arr.AR.P2(16n)), 2n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  +P = Arr.AR.P2(16n)
  +h1 = Gsk.ADDR(X, E, 8n, h)
  +h2 = Gsk.ADDR(Nat.add(X, 8n), Nat.add(E, 8n), 10n, h1)
  +h3 = Gsk.ADDR(Nat.add(Nat.add(X, 8n), 10n), Nat.add(Nat.add(E, 8n), 10n), 2n, h2)
  +h4 = Gsk.ADDR(Nat.add(Nat.add(Nat.add(X, 8n), 10n), 2n), Nat.add(Nat.add(Nat.add(E, 8n), 10n), 2n), P, h3)
  +h5 = Gsk.ADDR(Nat.add(Nat.add(Nat.add(Nat.add(X, 8n), 10n), 2n), P), Nat.add(Nat.add(Nat.add(Nat.add(E, 8n), 10n), 2n), P), 2n, h4)
  +c = Nat.add(Nat.add(20n, P), 2n)
  +hc = Arr.BP.lt.trans(Nat.add(E, c), Nat.add(E, 131072n), Arr.C4.Nat.up(32n, 1n), Nt.lt.addl(E, c, 131072n, K22()), hEU)
  +hE = Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(E, 8n), 10n), 2n), Arr.AR.P2(16n)), 2n), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(Nat.add(E, c), Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, Arr.C4.Nat.up(32n, 1n)), Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(E, 8n), 10n), 2n), Arr.AR.P2(16n)), 2n), Nat.add(E, c), TAIL(E, P)), hc)
  Arr.BP.lt.trans(Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(X, 8n), 10n), 2n), Arr.AR.P2(16n)), 2n), Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(E, 8n), 10n), 2n), Arr.AR.P2(16n)), 2n), Arr.C4.Nat.up(32n, 1n), h5, hE)

# a U32 above another is not equal to it
def NEQR.go(c: Bool, +a: U32, +b: U32, +A: Nat, +B: Nat, +ha: {U32.to_nat(a) == A : Nat}, +hb: {U32.to_nat(b) == B : Nat}, +h: {Nat.is_lt(B, A) == True{} : Bool}, +e: {U32.is_eq(a, b) == c : Bool}) -> {U32.is_eq(a, b) == False{} : Bool}:
  match c:
    case False{}:
      e
    case True{}:
      +eab = Nt.ueq(a, b, e)
      +eBA = Equal.trans(Nat, B, U32.to_nat(b), A, Equal.sym(Nat, U32.to_nat(b), B, hb), Equal.trans(Nat, U32.to_nat(b), U32.to_nat(a), A, Equal.cong(U32, Nat, x => U32.to_nat(x), b, a, Equal.sym(U32, a, b, eab)), ha))
      Arr.C1.Bool.clash.tf({U32.is_eq(a, b) == False{} : Bool}, Equal.trans(Bool, True{}, Nat.is_lt(B, A), False{}, Equal.sym(Bool, Nat.is_lt(B, A), True{}, h),
        Equal.trans(Bool, Nat.is_lt(B, A), Nat.is_lt(B, B), False{}, Equal.cong(Nat, Bool, x => Nat.is_lt(B, x), A, B, Equal.sym(Nat, B, A, eBA)), Pk.lt.irrefl(B))))

def NEQR(+a: U32, +b: U32, +A: Nat, +B: Nat, +ha: {U32.to_nat(a) == A : Nat}, +hb: {U32.to_nat(b) == B : Nat}, +h: {Nat.is_lt(B, A) == True{} : Bool}) -> {U32.is_eq(a, b) == False{} : Bool}:
  NEQR.go(U32.is_eq(a, b), a, b, A, B, ha, hb, h, {==})

# a far reader is before E (the view's bits reach past it)
def PEB(+zw: List<&2, U32>, +E: Nat, +r: Hb.RS, +hi: {Hb.rinv(r) == True{} : Bool}, +h33: {Nat.is_lt(S.blen(Hb.rview(Lk.rev_onto(zw, []), E, r)), 33n) == False{} : Bool}) -> {Nat.is_lt(Hb.rP(r), E) == True{} : Bool}:
  +C = Hb.rC(r)
  +P = Hb.rP(r)
  Fwk.PE(E, P, C, Hb.ri.c33(r, hi), Equal.trans(Bool, Nat.is_lt(Nat.add(C, Nat.mul(Nat.sub(E, P), 8n)), 33n), Nat.is_lt(S.blen(Hb.rview(Lk.rev_onto(zw, []), E, r)), 33n), False{},
    Equal.cong(Nat, Bool, x => Nat.is_lt(x, 33n), Nat.add(C, Nat.mul(Nat.sub(E, P), 8n)), S.blen(Hb.rview(Lk.rev_onto(zw, []), E, r)), Equal.sym(Nat, S.blen(Hb.rview(Lk.rev_onto(zw, []), E, r)), Nat.add(C, Nat.mul(Nat.sub(E, P), 8n)), Fwk.VLR(Lk.rev_onto(zw, []), E, r))), h33))

# The member's next start
# -----------------------

# a member's header at byte p > N, the bytes from p on read as zeros: its
# magic fails (damage), or its CRC16 does (damage), or the member's data
# starts at q >= N (QFAR)
def HDC(F1: Nat, k2: Nat, rb: Array<U32> & Bool, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +zw: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(zw, [])), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(Lk.rev_onto(zw, [])) : Nat}, +hN8: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +hMh: {Nat.is_lt(Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n)), 8n), Nat.add(3n, Nat.add(71n, Nat.add(7n, Sh3.wm(320n))))) == False{} : Bool}, +hMf: {Nat.is_lt(Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n)), 8n), Nat.add(Fz.N52(8n), Nat.add(Ffl.N80(9n), 200n))) == False{} : Bool}, +hEU: {Nat.is_lt(Nat.add(E, 131072n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +lim: U32, +g: Rr.Gi, +z: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(K, Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 4n)), 8n)) == True{} : Bool}, +hNU: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 1536n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +p: U32, +q: U32, +hQN: {Nat.is_lt(U32.to_nat(q), Pk.lenn(Lk.rev_onto(zw, []))) == False{} : Bool}, o: Array<U32>, +pos: U32, +total: U32, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Dr.Wv>)
    -> {Gx9.pt(1n+F1, Rr.hd_hc(rb, o, p, q, pos, n, total, True{}, Rr.AHdr{}), k2, g, ss, base, acc, z, lim) == False{} : Bool}:
  match rb:
    case (a2, ok):
      match ok:
        case True{}:
          Gxa.QFAR(1n+F1, k2, a2, q, n, o, pos, 0, 0, total, pos, 0, g, ss, base, acc, z, lim, U32.to_nat(q), Pk.lenn(Lk.rev_onto(zw, [])), {==}, hn, hQN, hNU)
        case False{}:
          Gxa.NBD(1n+F1, k2, Rr.at_byte(a2, p, n, o, pos), 0, 0, total, pos, Rr.AHdr{}, True{}, g, ss, base, acc, z, lim)

def HDM(F1: Nat, k2: Nat, b: Bool, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +zw: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(zw, [])), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(Lk.rev_onto(zw, [])) : Nat}, +hN8: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +hMh: {Nat.is_lt(Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n)), 8n), Nat.add(3n, Nat.add(71n, Nat.add(7n, Sh3.wm(320n))))) == False{} : Bool}, +hMf: {Nat.is_lt(Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n)), 8n), Nat.add(Fz.N52(8n), Nat.add(Ffl.N80(9n), 200n))) == False{} : Bool}, +hEU: {Nat.is_lt(Nat.add(E, 131072n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +lim: U32, +g: Rr.Gi, +z: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(K, Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 4n)), 8n)) == True{} : Bool}, +hNU: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 1536n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +p: U32, +P: Nat, +hp: {U32.to_nat(p) == P : Nat}, +hNP: {Nat.is_lt(Pk.lenn(Lk.rev_onto(zw, [])), P) == True{} : Bool}, +hPB: {Nat.is_lt(Nat.add(Nat.add(Nat.add(Nat.add(P, 10n), 2n), Arr.AR.P2(16n)), 2n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool},
    o: Array<U32>, +pos: U32, +total: U32, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Dr.Wv>)
    -> {Gx9.pt(1n+F1, Rr.hd_magic((Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(zw, []))), b), o, p, pos, n, total, True{}, Rr.AHdr{}), k2, g, ss, base, acc, z, lim) == False{} : Bool}:
  match b:
    case False{}:
      Gxa.NBD(1n+F1, k2, Rr.at_byte(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(zw, []))), p, n, o, pos), 0, 0, total, pos, Rr.AHdr{}, True{}, g, ss, base, acc, z, lim)
    case True{}:
      +xq = Gx6.xq(d, zw, p, n)
      +S0 = Nat.add(P, 10n)
      +B = Nat.add(Nat.add(S0, 2n), Arr.AR.P2(16n))
      +hS = LEA(S0, 2n, Arr.C4.Nat.up(32n, 1n), LEA(Nat.add(S0, 2n), Arr.AR.P2(16n), Arr.C4.Nat.up(32n, 1n), LEA(B, 2n, Arr.C4.Nat.up(32n, 1n), hPB)))
      +hs = Gx5.NWB(p, P, hp, 10, 10n, {==}, hS)
      +hNS = Nt.lt.le(P, Pk.lenn(Lk.rev_onto(zw, [])), S0, hNP, Nt.le.addr(P, 10n))
      +hge = Nt.le.nlt(Pk.lenn(Lk.rev_onto(zw, [])), S0, Nt.lt.le1(Pk.lenn(Lk.rev_onto(zw, [])), S0, hNS))
      +f = Gx6.fl(d, zw, p)
      +hO = Gx5.OW(d, zw, (p + 10 : U32), S0, hs, n, Pk.lenn(Lk.rev_onto(zw, [])), hn, hge, B, Nt.le.refl(B), hPB, U32.is_ne(U32.and(f, 4), 0), U32.is_ne(U32.and(f, 8), 0), U32.is_ne(U32.and(f, 16), 0), U32.is_ne(U32.and(f, 2), 0), Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(zw, []))), xq, Gx6.G1E(d, zw, (p + 10 : U32), n, f))
      +hSq = Nt.nlt.le(S0, U32.to_nat(xq), hO)
      +hQN = Nt.le.nlt(Pk.lenn(Lk.rev_onto(zw, [])), U32.to_nat(xq), Nt.lt.le1(Pk.lenn(Lk.rev_onto(zw, [])), U32.to_nat(xq), Nt.lt.le(S0, Pk.lenn(Lk.rev_onto(zw, [])), U32.to_nat(xq), hNS, hSq)))
      Equal.trans(Bool, Gx9.pt(1n+F1, Rr.hd_fits(Gzh.gz_body_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(zw, []))), p, n), o, p, pos, n, total, True{}, Rr.AHdr{}), k2, g, ss, base, acc, z, lim), Gx9.pt(1n+F1, Rr.hd_fits((Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(zw, []))), xq), o, p, pos, n, total, True{}, Rr.AHdr{}), k2, g, ss, base, acc, z, lim), False{},
        Equal.cong(Array<U32> & U32, Bool, w => Gx9.pt(1n+F1, Rr.hd_fits(w, o, p, pos, n, total, True{}, Rr.AHdr{}), k2, g, ss, base, acc, z, lim), Gzh.gz_body_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(zw, []))), p, n), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(zw, []))), xq), Gx6.CH(d, zw, p, n)),
        HDC(F1, k2, Gzh.hcrc_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(zw, []))), p, xq), d, hd, h2, zw, hl, n, hn, hN8, dE, hdE, E, hEd, Q, hQ, hMh, hMf, hEU, lim, g, z, K, hK, hNU, p, xq, hQN, o, pos, total, ss, base, acc))

# Exported: the reader where a member may start, at byte p > N of the window
# (whatever the fuels): no drive from there ends done
def HDR(F: Nat, kg: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +zw: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(zw, [])), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(Lk.rev_onto(zw, [])) : Nat}, +hN8: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +hMh: {Nat.is_lt(Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n)), 8n), Nat.add(3n, Nat.add(71n, Nat.add(7n, Sh3.wm(320n))))) == False{} : Bool}, +hMf: {Nat.is_lt(Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n)), 8n), Nat.add(Fz.N52(8n), Nat.add(Ffl.N80(9n), 200n))) == False{} : Bool}, +hEU: {Nat.is_lt(Nat.add(E, 131072n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +lim: U32, +g: Rr.Gi, +z: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(K, Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 4n)), 8n)) == True{} : Bool}, +hNU: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 1536n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +p: U32, +P: Nat, +hp: {U32.to_nat(p) == P : Nat}, +hNP: {Nat.is_lt(Pk.lenn(Lk.rev_onto(zw, [])), P) == True{} : Bool}, +hPB: {Nat.is_lt(Nat.add(Nat.add(Nat.add(Nat.add(P, 10n), 2n), Arr.AR.P2(16n)), 2n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool},
    o: Array<U32>, +pos: U32, +total: U32, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Dr.Wv>)
    -> {Gx9.pt(F, Rr.Rd{Rr.at_byte(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(zw, []))), p, n, o, pos), 0, 0, total, pos, Rr.AHdr{}, True{}, Rr.RGo{}}, kg, g, ss, base, acc, z, lim) == False{} : Bool}:
  match F:
    case 0n:
      {==}
    case 1n+(+F1):
      match kg:
        case 0n:
          HDR(F1, Nat.add(U32.to_nat(n), 8n), d, hd, h2, zw, hl, n, hn, hN8, dE, hdE, E, hEd, Q, hQ, hMh, hMf, hEU, lim, g, z, K, hK, hNU, p, P, hp, hNP, hPB, o, pos, total, ss, base, acc)
        case 1n+(+k2):
          +hne = NEQR(p, n, P, Pk.lenn(Lk.rev_onto(zw, [])), hp, hn, hNP)
          +v = Gx3.sq(Words.le32_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(zw, []))), p))
          +mb = Bool.and(U32.is_eq((v .&. 65535 : U32), 35615), Bool.and(U32.is_eq(((v >> 16n : U32) .&. 255 : U32), 8), U32.is_lt(((v >> 24n : U32) .&. 255 : U32), 32)))
          Equal.trans(Bool, Gx9.pt(1n+F1, Rr.hd_at(U32.is_eq(p, n), True{}, Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(zw, []))), o, p, pos, n, total, True{}, Rr.AHdr{}, Rr.RDone{}), k2, g, ss, base, acc, z, lim), Gx9.pt(1n+F1, Rr.hd_at(False{}, True{}, Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(zw, []))), o, p, pos, n, total, True{}, Rr.AHdr{}, Rr.RDone{}), k2, g, ss, base, acc, z, lim), False{},
            Equal.cong(Bool, Bool, b => Gx9.pt(1n+F1, Rr.hd_at(b, True{}, Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(zw, []))), o, p, pos, n, total, True{}, Rr.AHdr{}, Rr.RDone{}), k2, g, ss, base, acc, z, lim), U32.is_eq(p, n), False{}, hne),
            Equal.trans(Bool, Gx9.pt(1n+F1, Rr.hd_magic(Gzh.gz_head(Words.le32_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(zw, []))), p)), o, p, pos, n, total, True{}, Rr.AHdr{}), k2, g, ss, base, acc, z, lim), Gx9.pt(1n+F1, Rr.hd_magic(Gzh.gz_head((Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(zw, []))), v)), o, p, pos, n, total, True{}, Rr.AHdr{}), k2, g, ss, base, acc, z, lim), False{},
              Equal.cong(Array<U32> & U32, Bool, w => Gx9.pt(1n+F1, Rr.hd_magic(Gzh.gz_head(w), o, p, pos, n, total, True{}, Rr.AHdr{}), k2, g, ss, base, acc, z, lim), Words.le32_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(zw, []))), p), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(zw, []))), v), Gx6.LA(Pk.packr(d, Lk.rev_onto(zw, [])), p)),
              HDM(F1, k2, mb, d, hd, h2, zw, hl, n, hn, hN8, dE, hdE, E, hEd, Q, hQ, hMh, hMf, hEU, lim, g, z, K, hK, hNU, p, P, hp, hNP, hPB, o, pos, total, ss, base, acc)))

# The member's trailer
# --------------------

# the CRC32 read: wrong (RBadCrc), or right: the reader at e + 8
def TRC(F1: Nat, k2: Nat, b: Bool, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +zw: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(zw, [])), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(Lk.rev_onto(zw, [])) : Nat}, +hN8: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +hMh: {Nat.is_lt(Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n)), 8n), Nat.add(3n, Nat.add(71n, Nat.add(7n, Sh3.wm(320n))))) == False{} : Bool}, +hMf: {Nat.is_lt(Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n)), 8n), Nat.add(Fz.N52(8n), Nat.add(Ffl.N80(9n), 200n))) == False{} : Bool}, +hEU: {Nat.is_lt(Nat.add(E, 131072n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +lim: U32, +g: Rr.Gi, +z: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(K, Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 4n)), 8n)) == True{} : Bool}, +hNU: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 1536n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +e: U32, +eN: Nat, +he: {U32.to_nat(e) == eN : Nat}, +hNe: {Nat.is_lt(Pk.lenn(Lk.rev_onto(zw, [])), eN) == True{} : Bool}, +heE: {Nat.is_lt(eN, E) == True{} : Bool},
    o: Array<U32>, +pos: U32, +total: U32, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Dr.Wv>)
    -> {Gx9.pt(1n+F1, Rr.tr_crc_ok(b, Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(zw, []))), o, e, pos, n, total, True{}), k2, g, ss, base, acc, z, lim) == False{} : Bool}:
  match b:
    case False{}:
      Gxa.NBC(1n+F1, k2, Rr.at_byte(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(zw, []))), e, n, o, pos), 0, 0, total, pos, Rr.ATrl{}, True{}, g, ss, base, acc, z, lim)
    case True{}:
      +P = Nat.add(eN, 8n)
      +hPB = X5U(eN, E, heE, hEU)
      +hP8 = LEA(P, 10n, Arr.C4.Nat.up(32n, 1n), LEA(Nat.add(P, 10n), 2n, Arr.C4.Nat.up(32n, 1n), LEA(Nat.add(Nat.add(P, 10n), 2n), Arr.AR.P2(16n), Arr.C4.Nat.up(32n, 1n), LEA(Nat.add(Nat.add(Nat.add(P, 10n), 2n), Arr.AR.P2(16n)), 2n, Arr.C4.Nat.up(32n, 1n), hPB))))
      +hp = Gx5.NWB(e, eN, he, 8, 8n, {==}, hP8)
      +hNP = Nt.lt.le(eN, Pk.lenn(Lk.rev_onto(zw, [])), P, hNe, Nt.le.addr(eN, 8n))
      HDR(1n+F1, k2, d, hd, h2, zw, hl, n, hn, hN8, dE, hdE, E, hEd, Q, hQ, hMh, hMf, hEU, lim, g, z, K, hK, hNU, (e + 8 : U32), P, hp, hNP, hPB, o, pos, total, ss, base, acc)

# ISIZE read: wrong (RBadSize), or right: the CRC32 next
def TRS(F1: Nat, k2: Nat, b: Bool, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +zw: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(zw, [])), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(Lk.rev_onto(zw, [])) : Nat}, +hN8: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +hMh: {Nat.is_lt(Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n)), 8n), Nat.add(3n, Nat.add(71n, Nat.add(7n, Sh3.wm(320n))))) == False{} : Bool}, +hMf: {Nat.is_lt(Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n)), 8n), Nat.add(Fz.N52(8n), Nat.add(Ffl.N80(9n), 200n))) == False{} : Bool}, +hEU: {Nat.is_lt(Nat.add(E, 131072n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +lim: U32, +g: Rr.Gi, +z: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(K, Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 4n)), 8n)) == True{} : Bool}, +hNU: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 1536n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +e: U32, +eN: Nat, +he: {U32.to_nat(e) == eN : Nat}, +hNe: {Nat.is_lt(Pk.lenn(Lk.rev_onto(zw, [])), eN) == True{} : Bool}, +heE: {Nat.is_lt(eN, E) == True{} : Bool},
    o: Array<U32>, +pos: U32, +c: U32, +total: U32, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Dr.Wv>)
    -> {Gx9.pt(1n+F1, Rr.tr_size_ok(b, Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(zw, []))), o, c, e, pos, n, total, True{}), k2, g, ss, base, acc, z, lim) == False{} : Bool}:
  match b:
    case False{}:
      Gxa.NBS(1n+F1, k2, Rr.at_byte(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(zw, []))), e, n, o, pos), 0, 0, total, pos, Rr.ATrl{}, True{}, g, ss, base, acc, z, lim)
    case True{}:
      +v0 = Gx3.sq(Words.le32_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(zw, []))), e))
      Equal.trans(Bool, Gx9.pt(1n+F1, Rr.tr_crc(Words.le32_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(zw, []))), e), o, c, e, pos, n, total, True{}), k2, g, ss, base, acc, z, lim), Gx9.pt(1n+F1, Rr.tr_crc((Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(zw, []))), v0), o, c, e, pos, n, total, True{}), k2, g, ss, base, acc, z, lim), False{},
        Equal.cong(Array<U32> & U32, Bool, w => Gx9.pt(1n+F1, Rr.tr_crc(w, o, c, e, pos, n, total, True{}), k2, g, ss, base, acc, z, lim), Words.le32_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(zw, []))), e), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(zw, []))), v0), Gx6.LA(Pk.packr(d, Lk.rev_onto(zw, [])), e)),
        TRC(F1, k2, U32.is_eq(v0, c), d, hd, h2, zw, hl, n, hn, hN8, dE, hdE, E, hEd, Q, hQ, hMh, hMf, hEU, lim, g, z, K, hK, hNU, e, eN, he, hNe, heE, o, pos, total, ss, base, acc))

# Exported: the reader at the trailer, at byte e (N < e < E) of the window
# (whatever the fuels): no drive from there ends done
def TRL(F: Nat, kg: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +zw: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(zw, [])), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(Lk.rev_onto(zw, [])) : Nat}, +hN8: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +hMh: {Nat.is_lt(Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n)), 8n), Nat.add(3n, Nat.add(71n, Nat.add(7n, Sh3.wm(320n))))) == False{} : Bool}, +hMf: {Nat.is_lt(Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n)), 8n), Nat.add(Fz.N52(8n), Nat.add(Ffl.N80(9n), 200n))) == False{} : Bool}, +hEU: {Nat.is_lt(Nat.add(E, 131072n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +lim: U32, +g: Rr.Gi, +z: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(K, Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 4n)), 8n)) == True{} : Bool}, +hNU: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 1536n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +e: U32, +eN: Nat, +he: {U32.to_nat(e) == eN : Nat}, +hNe: {Nat.is_lt(Pk.lenn(Lk.rev_onto(zw, [])), eN) == True{} : Bool}, +heE: {Nat.is_lt(eN, E) == True{} : Bool},
    o: Array<U32>, +pos: U32, +c: U32, +cnt: U32, +total: U32, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Dr.Wv>)
    -> {Gx9.pt(F, Rr.Rd{Rr.at_byte(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(zw, []))), e, n, o, pos), c, cnt, total, pos, Rr.ATrl{}, True{}, Rr.RGo{}}, kg, g, ss, base, acc, z, lim) == False{} : Bool}:
  match F:
    case 0n:
      {==}
    case 1n+(+F1):
      match kg:
        case 0n:
          TRL(F1, Nat.add(U32.to_nat(n), 8n), d, hd, h2, zw, hl, n, hn, hN8, dE, hdE, E, hEd, Q, hQ, hMh, hMf, hEU, lim, g, z, K, hK, hNU, e, eN, he, hNe, heE, o, pos, c, cnt, total, ss, base, acc)
        case 1n+(+k2):
          +v4 = Gx3.sq(Words.le32_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(zw, []))), (e + 4 : U32)))
          Equal.trans(Bool, Gx9.pt(1n+F1, Rr.tr_size(Words.le32_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(zw, []))), (e + 4 : U32)), o, c, cnt, e, pos, n, total, True{}), k2, g, ss, base, acc, z, lim), Gx9.pt(1n+F1, Rr.tr_size((Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(zw, []))), v4), o, c, cnt, e, pos, n, total, True{}), k2, g, ss, base, acc, z, lim), False{},
            Equal.cong(Array<U32> & U32, Bool, w => Gx9.pt(1n+F1, Rr.tr_size(w, o, c, cnt, e, pos, n, total, True{}), k2, g, ss, base, acc, z, lim), Words.le32_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(zw, []))), (e + 4 : U32)), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(zw, []))), v4), Gx6.LA(Pk.packr(d, Lk.rev_onto(zw, [])), (e + 4 : U32))),
            TRS(F1, k2, U32.is_eq(v4, cnt), d, hd, h2, zw, hl, n, hn, hN8, dE, hdE, E, hEd, Q, hQ, hMh, hMf, hEU, lim, g, z, K, hK, hNU, e, eN, he, hNe, heE, o, pos, c, total, ss, base, acc))

# the member's end (SEd, last) on a far reader: the trailer at its byte e,
# the reader's byte less its whole buffered bytes: N < e < E
def TRA(F1: Nat, k1: Nat, rc: Array<U32> & U32, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +zw: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(zw, [])), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(Lk.rev_onto(zw, [])) : Nat}, +hN8: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +hMh: {Nat.is_lt(Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n)), 8n), Nat.add(3n, Nat.add(71n, Nat.add(7n, Sh3.wm(320n))))) == False{} : Bool}, +hMf: {Nat.is_lt(Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n)), 8n), Nat.add(Fz.N52(8n), Nat.add(Ffl.N80(9n), 200n))) == False{} : Bool}, +hEU: {Nat.is_lt(Nat.add(E, 131072n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +lim: U32, +g: Rr.Gi, +z: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(K, Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 4n)), 8n)) == True{} : Bool}, +hNU: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 1536n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +r: Hb.RS, +hi: {Hb.rinv(r) == True{} : Bool}, +hle: {Nat.is_lt(S.blen(Hb.rview(Lk.rev_onto(zw, []), E, r)), 1n+K) == True{} : Bool}, +h33: {Nat.is_lt(S.blen(Hb.rview(Lk.rev_onto(zw, []), E, r)), 33n) == False{} : Bool}, +pos: U32, +cnt: U32, +total: U32, +seen: U32, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Dr.Wv>)
    -> {Gx9.pt(1n+F1, Rr.mem_crc(rc, Hb.BR(d, Lk.rev_onto(zw, []), n, r), W.PEnd{}, pos, True{}, cnt, total, True{}, seen), k1, g, ss, base, acc, z, lim) == False{} : Bool}:
  match rc:
    case (o, +c):
      +C = Hb.rC(r)
      +P = Hb.rP(r)
      +h = C2.halfk(3n, C)
      +hP = Fwk.FARP(Lk.rev_onto(zw, []), E, r, Pk.lenn(Lk.rev_onto(zw, [])), K, hK, hle)
      +h4 = Fwk.HK4(C, Hb.ri.c33(r, hi))
      +hfar = Nt.lelt(Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), h), Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 4n), P, Nt.add.le.r(Pk.lenn(Lk.rev_onto(zw, [])), h, 4n, h4), hP)
      +hNe = Wfar.SUBQ(Pk.lenn(Lk.rev_onto(zw, [])), h, P, hfar)
      +heE = Nt.le.lt(Nat.sub(P, h), P, E, SUBLE(P, h), PEB(zw, E, r, hi, h33))
      +hhP = Nt.le.lt(h, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 4n), P, Nt.le.trans(h, 4n, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 4n), h4, Nt.le.addl(Pk.lenn(Lk.rev_onto(zw, [])), 4n)), hP)
      +hx = Equal.trans(Nat, U32.to_nat((Hb.rcnt(r) >> 3n : U32)), C2.halfk(3n, U32.to_nat(Hb.rcnt(r))), h, C2.shrn.nat(Hb.rcnt(r), 3n), Equal.cong(Nat, Nat, x => C2.halfk(3n, x), U32.to_nat(Hb.rcnt(r)), C, Hb.ri.C(r, hi)))
      +he = Wf.USUB(Hb.rpos(r), (Hb.rcnt(r) >> 3n : U32), P, h, Hb.ri.P(r, hi), hx, Nt.le.nlt(h, P, Nt.lt.le1(h, P, hhP)))
      TRL(1n+F1, k1, d, hd, h2, zw, hl, n, hn, hN8, dE, hdE, E, hEd, Q, hQ, hMh, hMf, hEU, lim, g, z, K, hK, hNU, (Hb.rpos(r) - (Hb.rcnt(r) >> 3n : U32) : U32), Nat.sub(P, h), he, hNe, heE, o, pos, c, cnt, total, ss, base, acc)

# the trailer at the reader's byte e = P - h (N < e < E) at the input's
# end, whatever the reader's distance (TRA's for a far reader; xgs 16)
def TRE(F1: Nat, k1: Nat, rc: Array<U32> & U32, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +zw: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(zw, [])), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(Lk.rev_onto(zw, [])) : Nat}, +hN8: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +hMh: {Nat.is_lt(Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n)), 8n), Nat.add(3n, Nat.add(71n, Nat.add(7n, Sh3.wm(320n))))) == False{} : Bool}, +hMf: {Nat.is_lt(Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n)), 8n), Nat.add(Fz.N52(8n), Nat.add(Ffl.N80(9n), 200n))) == False{} : Bool}, +hEU: {Nat.is_lt(Nat.add(E, 131072n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +lim: U32, +g: Rr.Gi, +z: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(K, Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 4n)), 8n)) == True{} : Bool}, +hNU: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 1536n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +r: Hb.RS, +hi: {Hb.rinv(r) == True{} : Bool}, +pos: U32, +cnt: U32, +total: U32, +seen: U32, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Dr.Wv>,
    +hhP: {Nat.is_lt(Hb.rP(r), C2.halfk(3n, Hb.rC(r))) == False{} : Bool}, +hNe: {Nat.is_lt(Pk.lenn(Lk.rev_onto(zw, [])), Nat.sub(Hb.rP(r), C2.halfk(3n, Hb.rC(r)))) == True{} : Bool}, +heE: {Nat.is_lt(Nat.sub(Hb.rP(r), C2.halfk(3n, Hb.rC(r))), E) == True{} : Bool})
    -> {Gx9.pt(1n+F1, Rr.mem_crc(rc, Hb.BR(d, Lk.rev_onto(zw, []), n, r), W.PEnd{}, pos, True{}, cnt, total, True{}, seen), k1, g, ss, base, acc, z, lim) == False{} : Bool}:
  match rc:
    case (o, +c):
      +h = C2.halfk(3n, Hb.rC(r))
      +hx = Equal.trans(Nat, U32.to_nat((Hb.rcnt(r) >> 3n : U32)), C2.halfk(3n, U32.to_nat(Hb.rcnt(r))), h, C2.shrn.nat(Hb.rcnt(r), 3n), Equal.cong(Nat, Nat, x => C2.halfk(3n, x), U32.to_nat(Hb.rcnt(r)), Hb.rC(r), Hb.ri.C(r, hi)))
      +he = Wf.USUB(Hb.rpos(r), (Hb.rcnt(r) >> 3n : U32), Hb.rP(r), h, Hb.ri.P(r, hi), hx, hhP)
      TRL(1n+F1, k1, d, hd, h2, zw, hl, n, hn, hN8, dE, hdE, E, hEd, Q, hQ, hMh, hMf, hEU, lim, g, z, K, hK, hNU, (Hb.rpos(r) - (Hb.rcnt(r) >> 3n : U32) : U32), Nat.sub(Hb.rP(r), h), he, hNe, heE, o, pos, c, cnt, total, ss, base, acc)

# Exported: the member's end (last) at the input's end with the reader's
# byte e = P - h past the window (N < e < E): the done point after mem_new
# is False (TRE; gxd's AEL)
def TRZ(F1: Nat, kg: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +zw: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(zw, [])), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(Lk.rev_onto(zw, [])) : Nat}, +hN8: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +hMh: {Nat.is_lt(Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n)), 8n), Nat.add(3n, Nat.add(71n, Nat.add(7n, Sh3.wm(320n))))) == False{} : Bool}, +hMf: {Nat.is_lt(Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n)), 8n), Nat.add(Fz.N52(8n), Nat.add(Ffl.N80(9n), 200n))) == False{} : Bool}, +hEU: {Nat.is_lt(Nat.add(E, 131072n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +lim: U32, +g: Rr.Gi, +z: List<&2, U32>, +hK0: {Nat.is_lt(0n, Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 4n)), 8n)) == True{} : Bool},
    +crc: U32, +cnt: U32, +total: U32, +from: U32, +seen: U32, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Dr.Wv>, +r: Hb.RS, out: Array<U32>, +pos: U32, +hi: {Hb.rinv(r) == True{} : Bool},
    +hhP: {Nat.is_lt(Hb.rP(r), C2.halfk(3n, Hb.rC(r))) == False{} : Bool}, +hNe: {Nat.is_lt(Pk.lenn(Lk.rev_onto(zw, [])), Nat.sub(Hb.rP(r), C2.halfk(3n, Hb.rC(r)))) == True{} : Bool}, +heE: {Nat.is_lt(Nat.sub(Hb.rP(r), C2.halfk(3n, Hb.rC(r))), E) == True{} : Bool})
    -> {Gx9.pt(1n+F1, Rr.mem_new(W.Wz{Hb.BR(d, Lk.rev_onto(zw, []), n, r), out, pos, W.PEnd{}, True{}}, crc, cnt, total, from, True{}, seen), kg, g, ss, base, acc, z, lim) == False{} : Bool}:
  +hNE = Arr.BP.lt.trans(Pk.lenn(Lk.rev_onto(zw, [])), Nat.sub(Hb.rP(r), C2.halfk(3n, Hb.rC(r))), E, hNe, heE)
  +hNU = Arr.BP.lt.trans(Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 1536n), Nat.add(E, 1536n), Arr.C4.Nat.up(32n, 1n), Gsk.ADDR(Pk.lenn(Lk.rev_onto(zw, [])), E, 1536n, hNE), Arr.BP.lt.trans(Nat.add(E, 1536n), Nat.add(E, 131072n), Arr.C4.Nat.up(32n, 1n), Nt.lt.addl(E, 1536n, 131072n, {==}), hEU))
  TRE(F1, kg, Crc32.fast(out, from, (pos - from : U32), crc), d, hd, h2, zw, hl, n, hn, hN8, dE, hdE, E, hEd, Q, hQ, hMh, hMf, hEU, lim, g, z, 0n, hK0, hNU, r, hi, pos, (cnt + (pos - from : U32) : U32), (total + (pos - from : U32) : U32), Rr.mem_seen(seen, (pos - from : U32)), ss, base, acc, hhP, hNe, heE)

# The walk
# --------

# the walk's state at drive fuel F: the done point X is False (NE), or X
# is the done point of the reader on in a member's data on a far reader
# (go fuel kg; NQ)
type NF<-d: Nat, -zw: List<&2, U32>, -n: U32, -E: Nat, -Q: Nat, -K: Nat, -g: Rr.Gi, -z: List<&2, U32>, -lim: U32, -F: Nat, -X: Bool> is Type:
  NE{e: {X == False{} : Bool}}
  NQ{+r: Hb.RS, +hi: {Hb.rinv(r) == True{} : Bool}, +hle: {Nat.is_lt(S.blen(Hb.rview(Lk.rev_onto(zw, []), E, r)), 1n+K) == True{} : Bool}, +h33: {Nat.is_lt(S.blen(Hb.rview(Lk.rev_onto(zw, []), E, r)), 33n) == False{} : Bool}, out: Array<U32>, +pos: U32, -ph: W.Ph, k: Fh.PK<Q, ph>, +last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, +seen: U32, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Dr.Wv>, +kg: Nat,
    he: {X == Gx9.pt(F, Rr.Rd{W.Wz{Hb.BR(d, Lk.rev_onto(zw, []), n, r), out, pos, ph, last}, crc, cnt, total, from, Rr.AMem{seen}, True{}, Rr.RGo{}}, kg, g, ss, base, acc, z, lim) : Bool}}

def NF.tr(-d: Nat, -zw: List<&2, U32>, -n: U32, -E: Nat, -Q: Nat, -K: Nat, -g: Rr.Gi, -z: List<&2, U32>, -lim: U32, -F: Nat, -X: Bool, -Y: Bool, +e: {X == Y : Bool}, h: NF<d, zw, n, E, Q, K, g, z, lim, F, Y>) -> NF<d, zw, n, E, Q, K, g, z, lim, F, X>:
  match h:
    case NE{e2}:
      NE{Equal.trans(Bool, X, Y, False{}, e, e2)}
    case NQ{+r, +hi, +hle, +h33, out, +pos, ph, k, +last, +crc, +cnt, +total, +from, +seen, +ss, +base, +acc, +kg, he}:
      NQ{r, hi, hle, h33, out, pos, ph, k, last, crc, cnt, total, from, seen, ss, base, acc, kg, Equal.trans(Bool, X, Y, Gx9.pt(F, Rr.Rd{W.Wz{Hb.BR(d, Lk.rev_onto(zw, []), n, r), out, pos, ph, last}, crc, cnt, total, from, Rr.AMem{seen}, True{}, Rr.RGo{}}, kg, g, ss, base, acc, z, lim), e, he)}

# a full window: the drop request asked, the window slid, the reader on
# (go fuel n + 8)
def FW3(F1: Nat, ss: List<&2, U32>, a: Array<U32>, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +zw: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(zw, [])), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(Lk.rev_onto(zw, [])) : Nat}, +hN8: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +hMh: {Nat.is_lt(Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n)), 8n), Nat.add(3n, Nat.add(71n, Nat.add(7n, Sh3.wm(320n))))) == False{} : Bool}, +hMf: {Nat.is_lt(Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n)), 8n), Nat.add(Fz.N52(8n), Nat.add(Ffl.N80(9n), 200n))) == False{} : Bool}, +hEU: {Nat.is_lt(Nat.add(E, 131072n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +lim: U32, +g: Rr.Gi, +z: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(K, Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 4n)), 8n)) == True{} : Bool}, +hNU: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 1536n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +r: Hb.RS, +hi: {Hb.rinv(r) == True{} : Bool}, +hle: {Nat.is_lt(S.blen(Hb.rview(Lk.rev_onto(zw, []), E, r)), 1n+K) == True{} : Bool}, +h33: {Nat.is_lt(S.blen(Hb.rview(Lk.rev_onto(zw, []), E, r)), 33n) == False{} : Bool}, -q: W.Ph, k: Fh.PK<Q, q>, +pos: U32, +last: Bool, +c: U32, +cnt: U32, +total: U32, +seen: U32, +base: U64.U64, +acc: List<&2, Dr.Wv>)
    -> NF<d, zw, n, E, Q, K, g, z, lim, F1, Gx9.dn(Dr.drive(F1, Dr.dw_next(Dr.ask(ss), a, pos, Rr.Gs{Rr.Rd{W.Wz{Hb.BR(d, Lk.rev_onto(zw, []), n, r), Array.new(U32, 0n, 0), pos, W.PFull{q}, last}, c, cnt, total, pos, Rr.AMem{seen}, True{}, Rr.RFull{}}, g}, base, acc, lim), z, lim))>:
  match ss:
    case []:
      NQ{r, hi, hle, h33, W.shift(a, (Rr.drop_for(pos, 4294967295) .&. 4294967292 : U32), pos), (pos - (Rr.drop_for(pos, 4294967295) .&. 4294967292 : U32) : U32), q, k, last, c, cnt, total, (pos - Rr.drop_for(pos, 4294967295) : U32), seen, [], U64.add_u32(base, Rr.drop_for(pos, 4294967295)), acc, Nat.add(U32.to_nat(n), 8n), {==}}
    case Con{+h, +t}:
      NQ{r, hi, hle, h33, W.shift(a, (Rr.drop_for(pos, h) .&. 4294967292 : U32), pos), (pos - (Rr.drop_for(pos, h) .&. 4294967292 : U32) : U32), q, k, last, c, cnt, total, (pos - Rr.drop_for(pos, h) : U32), seen, t, U64.add_u32(base, Rr.drop_for(pos, h)), acc, Nat.add(U32.to_nat(n), 8n), {==}}

# a full window: its bytes taken
def FW2(F1: Nat, gb: Dr.Gb, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +zw: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(zw, [])), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(Lk.rev_onto(zw, [])) : Nat}, +hN8: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +hMh: {Nat.is_lt(Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n)), 8n), Nat.add(3n, Nat.add(71n, Nat.add(7n, Sh3.wm(320n))))) == False{} : Bool}, +hMf: {Nat.is_lt(Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n)), 8n), Nat.add(Fz.N52(8n), Nat.add(Ffl.N80(9n), 200n))) == False{} : Bool}, +hEU: {Nat.is_lt(Nat.add(E, 131072n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +lim: U32, +g: Rr.Gi, +z: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(K, Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 4n)), 8n)) == True{} : Bool}, +hNU: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 1536n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +r: Hb.RS, +hi: {Hb.rinv(r) == True{} : Bool}, +hle: {Nat.is_lt(S.blen(Hb.rview(Lk.rev_onto(zw, []), E, r)), 1n+K) == True{} : Bool}, +h33: {Nat.is_lt(S.blen(Hb.rview(Lk.rev_onto(zw, []), E, r)), 33n) == False{} : Bool}, -q: W.Ph, k: Fh.PK<Q, q>, +pos: U32, +last: Bool, +c: U32, +cnt: U32, +total: U32, +seen: U32, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Dr.Wv>)
    -> NF<d, zw, n, E, Q, K, g, z, lim, F1, Gx9.dn(Dr.drive(F1, Dr.dw_win(gb, pos, False{}, Rr.Gs{Rr.Rd{W.Wz{Hb.BR(d, Lk.rev_onto(zw, []), n, r), Array.new(U32, 0n, 0), pos, W.PFull{q}, last}, c, cnt, total, pos, Rr.AMem{seen}, True{}, Rr.RFull{}}, g}, ss, base, acc, lim), z, lim))>:
  match gb:
    case Dr.Gb{a, +bs}:
      FW3(F1, ss, a, d, hd, h2, zw, hl, n, hn, hN8, dE, hdE, E, hEd, Q, hQ, hMh, hMf, hEU, lim, g, z, K, hK, hNU, r, hi, hle, h33, q, k, pos, last, c, cnt, total, seen, base, Dr.Wv{base, List.reverse(&2, U32, bs)} <> acc)

# a full window on a far reader (mem_crc's pair: the CRC run): the drive
# asks for its bytes (whatever go's fuel)
def FW1(F1: Nat, +kgo: Nat, rc: Array<U32> & U32, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +zw: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(zw, [])), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(Lk.rev_onto(zw, [])) : Nat}, +hN8: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +hMh: {Nat.is_lt(Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n)), 8n), Nat.add(3n, Nat.add(71n, Nat.add(7n, Sh3.wm(320n))))) == False{} : Bool}, +hMf: {Nat.is_lt(Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n)), 8n), Nat.add(Fz.N52(8n), Nat.add(Ffl.N80(9n), 200n))) == False{} : Bool}, +hEU: {Nat.is_lt(Nat.add(E, 131072n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +lim: U32, +g: Rr.Gi, +z: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(K, Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 4n)), 8n)) == True{} : Bool}, +hNU: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 1536n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +r: Hb.RS, +hi: {Hb.rinv(r) == True{} : Bool}, +hle: {Nat.is_lt(S.blen(Hb.rview(Lk.rev_onto(zw, []), E, r)), 1n+K) == True{} : Bool}, +h33: {Nat.is_lt(S.blen(Hb.rview(Lk.rev_onto(zw, []), E, r)), 33n) == False{} : Bool}, -q: W.Ph, k: Fh.PK<Q, q>, +pos: U32, +last: Bool, +cnt: U32, +total: U32, +seen: U32, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Dr.Wv>)
    -> NF<d, zw, n, E, Q, K, g, z, lim, F1, Gx9.pt(1n+F1, Rr.mem_crc(rc, Hb.BR(d, Lk.rev_onto(zw, []), n, r), W.PFull{q}, pos, last, cnt, total, True{}, seen), kgo, g, ss, base, acc, z, lim)>:
  match rc:
    case (o, +c):
      NF.tr(d, zw, n, E, Q, K, g, z, lim, F1, Gx9.pt(1n+F1, Rr.Rd{W.Wz{Hb.BR(d, Lk.rev_onto(zw, []), n, r), o, pos, W.PFull{q}, last}, c, cnt, total, pos, Rr.AMem{seen}, True{}, Rr.RFull{}}, kgo, g, ss, base, acc, z, lim),
        Gx9.dn(Dr.drive(F1, Dr.dw_win(Dr.get_bytes(U32.to_nat(pos), Dr.Gb{o, []}, 0), pos, False{}, Rr.Gs{Rr.Rd{W.Wz{Hb.BR(d, Lk.rev_onto(zw, []), n, r), Array.new(U32, 0n, 0), pos, W.PFull{q}, last}, c, cnt, total, pos, Rr.AMem{seen}, True{}, Rr.RFull{}}, g}, ss, base, acc, lim), z, lim)),
        Equal.cong(Rr.Rd, Bool, x => Gx9.dn(Dr.drive(1n+F1, Dr.DQ{Rr.gs_after(x, g), ss, base, acc}, z, lim)), Rr.go(kgo, Rr.Rd{W.Wz{Hb.BR(d, Lk.rev_onto(zw, []), n, r), o, pos, W.PFull{q}, last}, c, cnt, total, pos, Rr.AMem{seen}, True{}, Rr.RFull{}}, lim), Rr.Rd{W.Wz{Hb.BR(d, Lk.rev_onto(zw, []), n, r), o, pos, W.PFull{q}, last}, c, cnt, total, pos, Rr.AMem{seen}, True{}, Rr.RFull{}},
          Go.GO.F(kgo, W.Wz{Hb.BR(d, Lk.rev_onto(zw, []), n, r), o, pos, W.PFull{q}, last}, c, cnt, total, pos, Rr.AMem{seen}, True{}, lim)),
        FW2(F1, Dr.get_bytes(U32.to_nat(pos), Dr.Gb{o, []}, 0), d, hd, h2, zw, hl, n, hn, hN8, dE, hdE, E, hEd, Q, hQ, hMh, hMf, hEU, lim, g, z, K, hK, hNU, r, hi, hle, h33, q, k, pos, last, c, cnt, total, seen, ss, base, acc))

# more input wanted at the input's end: damage (the phase erased: gxa's
# MCPN matches it)
def MCI(+F: Nat, +k: Nat, rc: Array<U32> & U32, -br: D.Br, -q: W.Ph, +pos: U32, -last: Bool, +cnt: U32, +total: U32, +seen: U32, +g: Rr.Gi, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Dr.Wv>, +z: List<&2, U32>, +lim: U32)
    -> {Gx9.pt(F, Rr.mem_crc(rc, br, W.PIn{q}, pos, last, cnt, total, True{}, seen), k, g, ss, base, acc, z, lim) == False{} : Bool}:
  match rc:
    case (o, +c):
      Gxa.NBD(F, k, W.Wz{br, o, pos, W.PIn{q}, last}, c, cnt, total, pos, Rr.AMem{seen}, True{}, g, ss, base, acc, z, lim)

# the member's end: the trailer if it was the last block, else damage
def SEL(F1: Nat, k1: Nat, last: Bool, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +zw: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(zw, [])), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(Lk.rev_onto(zw, [])) : Nat}, +hN8: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +hMh: {Nat.is_lt(Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n)), 8n), Nat.add(3n, Nat.add(71n, Nat.add(7n, Sh3.wm(320n))))) == False{} : Bool}, +hMf: {Nat.is_lt(Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n)), 8n), Nat.add(Fz.N52(8n), Nat.add(Ffl.N80(9n), 200n))) == False{} : Bool}, +hEU: {Nat.is_lt(Nat.add(E, 131072n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +lim: U32, +g: Rr.Gi, +z: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(K, Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 4n)), 8n)) == True{} : Bool}, +hNU: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 1536n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +r: Hb.RS, +hi: {Hb.rinv(r) == True{} : Bool}, +hle: {Nat.is_lt(S.blen(Hb.rview(Lk.rev_onto(zw, []), E, r)), 1n+K) == True{} : Bool}, +h33: {Nat.is_lt(S.blen(Hb.rview(Lk.rev_onto(zw, []), E, r)), 33n) == False{} : Bool}, out: Array<U32>, +pos: U32, +crc: U32, +cnt: U32, +total: U32, +from: U32, +seen: U32, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Dr.Wv>)
    -> NF<d, zw, n, E, Q, K, g, z, lim, F1, Gxa.AP(1n+F1, k1, W.Wz{Hb.BR(d, Lk.rev_onto(zw, []), n, r), out, pos, W.PEnd{}, last}, crc, cnt, total, from, seen, g, ss, base, acc, z, lim)>:
  match last:
    case False{}:
      NE{Gxa.MCPN(1n+F1, k1, Crc32.fast(out, from, (pos - from : U32), crc), Hb.BR(d, Lk.rev_onto(zw, []), n, r), W.PEnd{}, pos, False{}, (cnt + (pos - from : U32) : U32), (total + (pos - from : U32) : U32), True{}, Rr.mem_seen(seen, (pos - from : U32)), g, ss, base, acc, z, lim, {==})}
    case True{}:
      NE{TRA(F1, k1, Crc32.fast(out, from, (pos - from : U32), crc), d, hd, h2, zw, hl, n, hn, hN8, dE, hdE, E, hEd, Q, hQ, hMh, hMf, hEU, lim, g, z, K, hK, hNU, r, hi, hle, h33, pos, (cnt + (pos - from : U32) : U32), (total + (pos - from : U32) : U32), Rr.mem_seen(seen, (pos - from : U32)), ss, base, acc)}

# a run's result on a far reader (fhd's SR)
def STEP(F1: Nat, k1: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +zw: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(zw, [])), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(Lk.rev_onto(zw, [])) : Nat}, +hN8: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +hMh: {Nat.is_lt(Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n)), 8n), Nat.add(3n, Nat.add(71n, Nat.add(7n, Sh3.wm(320n))))) == False{} : Bool}, +hMf: {Nat.is_lt(Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n)), 8n), Nat.add(Fz.N52(8n), Nat.add(Ffl.N80(9n), 200n))) == False{} : Bool}, +hEU: {Nat.is_lt(Nat.add(E, 131072n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +lim: U32, +g: Rr.Gi, +z: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(K, Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 4n)), 8n)) == True{} : Bool}, +hNU: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 1536n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +crc: U32, +cnt: U32, +total: U32, +from: U32, +seen: U32, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Dr.Wv>, -y: W.Wz, s: Fh.SR<d, Lk.rev_onto(zw, []), n, E, Q, K, y>)
    -> NF<d, zw, n, E, Q, K, g, z, lim, F1, Gxa.AP(1n+F1, k1, y, crc, cnt, total, from, seen, g, ss, base, acc, z, lim)>:
  match s:
    case Fh.SDead{br, out, +pos, he}:
      NF.tr(d, zw, n, E, Q, K, g, z, lim, F1, Gxa.AP(1n+F1, k1, y, crc, cnt, total, from, seen, g, ss, base, acc, z, lim), Gxa.AP(1n+F1, k1, W.Wz{br, out, pos, W.PEnd{}, False{}}, crc, cnt, total, from, seen, g, ss, base, acc, z, lim), Equal.cong(W.Wz, Bool, v => Gxa.AP(1n+F1, k1, v, crc, cnt, total, from, seen, g, ss, base, acc, z, lim), y, W.Wz{br, out, pos, W.PEnd{}, False{}}, he), NE{Gxa.MCPN(1n+F1, k1, Crc32.fast(out, from, (pos - from : U32), crc), br, W.PEnd{}, pos, False{}, (cnt + (pos - from : U32) : U32), (total + (pos - from : U32) : U32), True{}, Rr.mem_seen(seen, (pos - from : U32)), g, ss, base, acc, z, lim, {==})})
    case Fh.SHd{+r, out, +pos, +last, +hi, +hle, +h33, he}:
      NF.tr(d, zw, n, E, Q, K, g, z, lim, F1, Gxa.AP(1n+F1, k1, y, crc, cnt, total, from, seen, g, ss, base, acc, z, lim), Gxa.AP(1n+F1, k1, W.Wz{Hb.BR(d, Lk.rev_onto(zw, []), n, r), out, pos, W.PHead{}, last}, crc, cnt, total, from, seen, g, ss, base, acc, z, lim), Equal.cong(W.Wz, Bool, v => Gxa.AP(1n+F1, k1, v, crc, cnt, total, from, seen, g, ss, base, acc, z, lim), y, W.Wz{Hb.BR(d, Lk.rev_onto(zw, []), n, r), out, pos, W.PHead{}, last}, he), NE{Gxa.MCPN(1n+F1, k1, Crc32.fast(out, from, (pos - from : U32), crc), Hb.BR(d, Lk.rev_onto(zw, []), n, r), W.PHead{}, pos, last, (cnt + (pos - from : U32) : U32), (total + (pos - from : U32) : U32), True{}, Rr.mem_seen(seen, (pos - from : U32)), g, ss, base, acc, z, lim, {==})})
    case Fh.SHf{+r, out, +pos, +last, +hi, +hle, +h33, +dl1, +Lt1, +l1, +nU1, +ht1, +dl2, +Lt2, +l2, +nU2, +ht2, he}:
      NF.tr(d, zw, n, E, Q, K, g, z, lim, F1, Gxa.AP(1n+F1, k1, y, crc, cnt, total, from, seen, g, ss, base, acc, z, lim), Gxa.AP(1n+F1, k1, W.Wz{Hb.BR(d, Lk.rev_onto(zw, []), n, r), out, pos, W.PHuf{D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}}, last}, crc, cnt, total, from, seen, g, ss, base, acc, z, lim), Equal.cong(W.Wz, Bool, v => Gxa.AP(1n+F1, k1, v, crc, cnt, total, from, seen, g, ss, base, acc, z, lim), y, W.Wz{Hb.BR(d, Lk.rev_onto(zw, []), n, r), out, pos, W.PHuf{D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}}, last}, he), NE{Gxa.MCPN(1n+F1, k1, Crc32.fast(out, from, (pos - from : U32), crc), Hb.BR(d, Lk.rev_onto(zw, []), n, r), W.PHuf{D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}}, pos, last, (cnt + (pos - from : U32) : U32), (total + (pos - from : U32) : U32), True{}, Rr.mem_seen(seen, (pos - from : U32)), g, ss, base, acc, z, lim, {==})})
    case Fh.SSt{+r, out, +pos, +last, +hi, +hle, +h33, +left, he}:
      NF.tr(d, zw, n, E, Q, K, g, z, lim, F1, Gxa.AP(1n+F1, k1, y, crc, cnt, total, from, seen, g, ss, base, acc, z, lim), Gxa.AP(1n+F1, k1, W.Wz{Hb.BR(d, Lk.rev_onto(zw, []), n, r), out, pos, W.PSto{left}, last}, crc, cnt, total, from, seen, g, ss, base, acc, z, lim), Equal.cong(W.Wz, Bool, v => Gxa.AP(1n+F1, k1, v, crc, cnt, total, from, seen, g, ss, base, acc, z, lim), y, W.Wz{Hb.BR(d, Lk.rev_onto(zw, []), n, r), out, pos, W.PSto{left}, last}, he), NE{Gxa.MCPN(1n+F1, k1, Crc32.fast(out, from, (pos - from : U32), crc), Hb.BR(d, Lk.rev_onto(zw, []), n, r), W.PSto{left}, pos, last, (cnt + (pos - from : U32) : U32), (total + (pos - from : U32) : U32), True{}, Rr.mem_seen(seen, (pos - from : U32)), g, ss, base, acc, z, lim, {==})})
    case Fh.SEd{+r, out, +pos, +last, +hi, +hle, +h33, he}:
      NF.tr(d, zw, n, E, Q, K, g, z, lim, F1, Gxa.AP(1n+F1, k1, y, crc, cnt, total, from, seen, g, ss, base, acc, z, lim), Gxa.AP(1n+F1, k1, W.Wz{Hb.BR(d, Lk.rev_onto(zw, []), n, r), out, pos, W.PEnd{}, last}, crc, cnt, total, from, seen, g, ss, base, acc, z, lim), Equal.cong(W.Wz, Bool, v => Gxa.AP(1n+F1, k1, v, crc, cnt, total, from, seen, g, ss, base, acc, z, lim), y, W.Wz{Hb.BR(d, Lk.rev_onto(zw, []), n, r), out, pos, W.PEnd{}, last}, he), SEL(F1, k1, last, d, hd, h2, zw, hl, n, hn, hN8, dE, hdE, E, hEd, Q, hQ, hMh, hMf, hEU, lim, g, z, K, hK, hNU, r, hi, hle, h33, out, pos, crc, cnt, total, from, seen, ss, base, acc))
    case Fh.SFu{+r, out, +pos, +last, +hi, +hle, +h33, q, k, he}:
      NF.tr(d, zw, n, E, Q, K, g, z, lim, F1, Gxa.AP(1n+F1, k1, y, crc, cnt, total, from, seen, g, ss, base, acc, z, lim), Gxa.AP(1n+F1, k1, W.Wz{Hb.BR(d, Lk.rev_onto(zw, []), n, r), out, pos, W.PFull{q}, last}, crc, cnt, total, from, seen, g, ss, base, acc, z, lim), Equal.cong(W.Wz, Bool, v => Gxa.AP(1n+F1, k1, v, crc, cnt, total, from, seen, g, ss, base, acc, z, lim), y, W.Wz{Hb.BR(d, Lk.rev_onto(zw, []), n, r), out, pos, W.PFull{q}, last}, he), FW1(F1, k1, Crc32.fast(out, from, (pos - from : U32), crc), d, hd, h2, zw, hl, n, hn, hN8, dE, hdE, E, hEd, Q, hQ, hMh, hMf, hEU, lim, g, z, K, hK, hNU, r, hi, hle, h33, q, k, pos, last, (cnt + (pos - from : U32) : U32), (total + (pos - from : U32) : U32), Rr.mem_seen(seen, (pos - from : U32)), ss, base, acc))
    case Fh.SIn{+r, out, +pos, +last, +hi, +hle, +h33, q, k, he}:
      NF.tr(d, zw, n, E, Q, K, g, z, lim, F1, Gxa.AP(1n+F1, k1, y, crc, cnt, total, from, seen, g, ss, base, acc, z, lim), Gxa.AP(1n+F1, k1, W.Wz{Hb.BR(d, Lk.rev_onto(zw, []), n, r), out, pos, W.PIn{q}, last}, crc, cnt, total, from, seen, g, ss, base, acc, z, lim), Equal.cong(W.Wz, Bool, v => Gxa.AP(1n+F1, k1, v, crc, cnt, total, from, seen, g, ss, base, acc, z, lim), y, W.Wz{Hb.BR(d, Lk.rev_onto(zw, []), n, r), out, pos, W.PIn{q}, last}, he), NE{MCI(1n+F1, k1, Crc32.fast(out, from, (pos - from : U32), crc), Hb.BR(d, Lk.rev_onto(zw, []), n, r), q, pos, last, (cnt + (pos - from : U32) : U32), (total + (pos - from : U32) : U32), Rr.mem_seen(seen, (pos - from : U32)), g, ss, base, acc, z, lim)})

# the reader on (go fuel kg): go's yield (fuel n + 8 again), or a run of the
# member's slices on the far reader (FRUN)
def MWK(F1: Nat, kg: Nat, -X: Bool, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +zw: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(zw, [])), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(Lk.rev_onto(zw, [])) : Nat}, +hN8: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +hMh: {Nat.is_lt(Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n)), 8n), Nat.add(3n, Nat.add(71n, Nat.add(7n, Sh3.wm(320n))))) == False{} : Bool}, +hMf: {Nat.is_lt(Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n)), 8n), Nat.add(Fz.N52(8n), Nat.add(Ffl.N80(9n), 200n))) == False{} : Bool}, +hEU: {Nat.is_lt(Nat.add(E, 131072n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +lim: U32, +g: Rr.Gi, +z: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(K, Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 4n)), 8n)) == True{} : Bool}, +hNU: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 1536n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +r: Hb.RS, +hi: {Hb.rinv(r) == True{} : Bool}, +hle: {Nat.is_lt(S.blen(Hb.rview(Lk.rev_onto(zw, []), E, r)), 1n+K) == True{} : Bool}, +h33: {Nat.is_lt(S.blen(Hb.rview(Lk.rev_onto(zw, []), E, r)), 33n) == False{} : Bool}, out: Array<U32>, +pos: U32, -ph: W.Ph, k: Fh.PK<Q, ph>, +last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, +seen: U32, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Dr.Wv>,
    he: {X == Gx9.pt(1n+F1, Rr.Rd{W.Wz{Hb.BR(d, Lk.rev_onto(zw, []), n, r), out, pos, ph, last}, crc, cnt, total, from, Rr.AMem{seen}, True{}, Rr.RGo{}}, kg, g, ss, base, acc, z, lim) : Bool}) -> NF<d, zw, n, E, Q, K, g, z, lim, F1, X>:
  match kg:
    case 0n:
      NQ{r, hi, hle, h33, out, pos, ph, k, last, crc, cnt, total, from, seen, ss, base, acc, Nat.add(U32.to_nat(n), 8n), he}
    case 1n+(+k1):
      NF.tr(d, zw, n, E, Q, K, g, z, lim, F1, X, Gxa.AP(1n+F1, k1, W.run(Rr.fuel(n, lim), W.Wz{Hb.BR(d, Lk.rev_onto(zw, []), n, r), out, pos, ph, last}, lim, True{}, Rr.mem_floor(from, seen)), crc, cnt, total, from, seen, g, ss, base, acc, z, lim), he,
        STEP(F1, k1, d, hd, h2, zw, hl, n, hn, hN8, dE, hdE, E, hEd, Q, hQ, hMh, hMf, hEU, lim, g, z, K, hK, hNU, crc, cnt, total, from, seen, ss, base, acc, W.run(Rr.fuel(n, lim), W.Wz{Hb.BR(d, Lk.rev_onto(zw, []), n, r), out, pos, ph, last}, lim, True{}, Rr.mem_floor(from, seen)),
          Fwk.FRUN(Rr.fuel(n, lim), d, hd, h2, Lk.rev_onto(zw, []), hl, n, hn, hN8, dE, hdE, E, hEd, Q, hQ, K, hK, hMh, hMf, lim, Rr.mem_floor(from, seen), W.Wz{Hb.BR(d, Lk.rev_onto(zw, []), n, r), out, pos, ph, last}, Fh.PKSR(d, Lk.rev_onto(zw, []), n, E, Q, K, ph, k, r, out, pos, last, hi, hle, h33))))

# Exported: the walk's state at drive fuel F: its done point is False
def MW(F: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +zw: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(zw, [])), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(Lk.rev_onto(zw, [])) : Nat}, +hN8: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +hMh: {Nat.is_lt(Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n)), 8n), Nat.add(3n, Nat.add(71n, Nat.add(7n, Sh3.wm(320n))))) == False{} : Bool}, +hMf: {Nat.is_lt(Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n)), 8n), Nat.add(Fz.N52(8n), Nat.add(Ffl.N80(9n), 200n))) == False{} : Bool}, +hEU: {Nat.is_lt(Nat.add(E, 131072n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +lim: U32, +g: Rr.Gi, +z: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(K, Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 4n)), 8n)) == True{} : Bool}, +hNU: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 1536n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, -X: Bool, nx: NF<d, zw, n, E, Q, K, g, z, lim, F, X>) -> {X == False{} : Bool}:
  match F:
    case 0n:
      match nx:
        case NE{e}:
          e
        case NQ{+r, +hi, +hle, +h33, out, +pos, ph, k, +last, +crc, +cnt, +total, +from, +seen, +ss, +base, +acc, +kg, he}:
          Equal.trans(Bool, X, Gx9.pt(0n, Rr.Rd{W.Wz{Hb.BR(d, Lk.rev_onto(zw, []), n, r), out, pos, ph, last}, crc, cnt, total, from, Rr.AMem{seen}, True{}, Rr.RGo{}}, kg, g, ss, base, acc, z, lim), False{}, he, {==})
    case 1n+(+F1):
      match nx:
        case NE{e}:
          e
        case NQ{+r, +hi, +hle, +h33, out, +pos, ph, k, +last, +crc, +cnt, +total, +from, +seen, +ss, +base, +acc, +kg, he}:
          MW(F1, d, hd, h2, zw, hl, n, hn, hN8, dE, hdE, E, hEd, Q, hQ, hMh, hMf, hEU, lim, g, z, K, hK, hNU, X, MWK(F1, kg, X, d, hd, h2, zw, hl, n, hn, hN8, dE, hdE, E, hEd, Q, hQ, hMh, hMf, hEU, lim, g, z, K, hK, hNU, r, hi, hle, h33, out, pos, ph, k, last, crc, cnt, total, from, seen, ss, base, acc, he))

# The frame's J.FAR
# -----------------

# the full window at the far reader's J.FAR state: the window not the
# input's last (eof False), or the walk
def FJ1(eof: Bool, F: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +zw: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(zw, [])), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(Lk.rev_onto(zw, [])) : Nat}, +hN8: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +hMh: {Nat.is_lt(Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n)), 8n), Nat.add(3n, Nat.add(71n, Nat.add(7n, Sh3.wm(320n))))) == False{} : Bool}, +hMf: {Nat.is_lt(Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n)), 8n), Nat.add(Fz.N52(8n), Nat.add(Ffl.N80(9n), 200n))) == False{} : Bool}, +hEU: {Nat.is_lt(Nat.add(E, 131072n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +lim: U32, +g: Rr.Gi, +z: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(K, Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 4n)), 8n)) == True{} : Bool}, +crc: U32, +cnt: U32, +total: U32, +from: U32, +seen: U32, +kg: Nat, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Dr.Wv>,
    +r: Hb.RS, out: Array<U32>, +pos: U32, +last: Bool, +hi: {Hb.rinv(r) == True{} : Bool}, +hle: {Nat.is_lt(S.blen(Hb.rview(Lk.rev_onto(zw, []), E, r)), 1n+K) == True{} : Bool}, +h33: {Nat.is_lt(S.blen(Hb.rview(Lk.rev_onto(zw, []), E, r)), 33n) == False{} : Bool}, -p: W.Ph, k: Fh.PK<Q, p>)
    -> {Bool.and(eof, Gx9.pt(F, Rr.mem_new(W.Wz{Hb.BR(d, Lk.rev_onto(zw, []), n, r), out, pos, W.PFull{p}, last}, crc, cnt, total, from, eof, seen), kg, g, ss, base, acc, z, lim)) == False{} : Bool}:
  match eof:
    case False{}:
      {==}
    case True{}:
      match F:
        case 0n:
          {==}
        case 1n+(+F1):
          +hNP = Nt.le.lt(Pk.lenn(Lk.rev_onto(zw, [])), Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 4n), Hb.rP(r), Nt.le.addr(Pk.lenn(Lk.rev_onto(zw, [])), 4n), Fwk.FARP(Lk.rev_onto(zw, []), E, r, Pk.lenn(Lk.rev_onto(zw, [])), K, hK, hle))
          +hNE = Arr.BP.lt.trans(Pk.lenn(Lk.rev_onto(zw, [])), Hb.rP(r), E, hNP, PEB(zw, E, r, hi, h33))
          +hNU = Arr.BP.lt.trans(Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 1536n), Nat.add(E, 1536n), Arr.C4.Nat.up(32n, 1n), Gsk.ADDR(Pk.lenn(Lk.rev_onto(zw, [])), E, 1536n, hNE), Arr.BP.lt.trans(Nat.add(E, 1536n), Nat.add(E, 131072n), Arr.C4.Nat.up(32n, 1n), Nt.lt.addl(E, 1536n, 131072n, {==}), hEU))
          MW(F1, d, hd, h2, zw, hl, n, hn, hN8, dE, hdE, E, hEd, Q, hQ, hMh, hMf, hEU, lim, g, z, K, hK, hNU, Gx9.pt(1n+F1, Rr.mem_new(W.Wz{Hb.BR(d, Lk.rev_onto(zw, []), n, r), out, pos, W.PFull{p}, last}, crc, cnt, total, from, True{}, seen), kg, g, ss, base, acc, z, lim),
            FW1(F1, kg, Crc32.fast(out, from, (pos - from : U32), crc), d, hd, h2, zw, hl, n, hn, hN8, dE, hdE, E, hEd, Q, hQ, hMh, hMf, hEU, lim, g, z, K, hK, hNU, r, hi, hle, h33, p, k, pos, last, (cnt + (pos - from : U32) : U32), (total + (pos - from : U32) : U32), Rr.mem_seen(seen, (pos - from : U32)), ss, base, acc))

# the member's end (SEd, last) on a far reader (J.FARE, xgs 16): the
# trailer at its byte e, N < e < E (TRA)
def FE1(eof: Bool, F: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +zw: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(zw, [])), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(Lk.rev_onto(zw, [])) : Nat}, +hN8: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +hMh: {Nat.is_lt(Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n)), 8n), Nat.add(3n, Nat.add(71n, Nat.add(7n, Sh3.wm(320n))))) == False{} : Bool}, +hMf: {Nat.is_lt(Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n)), 8n), Nat.add(Fz.N52(8n), Nat.add(Ffl.N80(9n), 200n))) == False{} : Bool}, +hEU: {Nat.is_lt(Nat.add(E, 131072n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +lim: U32, +g: Rr.Gi, +z: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(K, Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 4n)), 8n)) == True{} : Bool}, +crc: U32, +cnt: U32, +total: U32, +from: U32, +seen: U32, +kg: Nat, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Dr.Wv>,
    +r: Hb.RS, out: Array<U32>, +pos: U32, +hi: {Hb.rinv(r) == True{} : Bool}, +hle: {Nat.is_lt(S.blen(Hb.rview(Lk.rev_onto(zw, []), E, r)), 1n+K) == True{} : Bool}, +h33: {Nat.is_lt(S.blen(Hb.rview(Lk.rev_onto(zw, []), E, r)), 33n) == False{} : Bool})
    -> {Bool.and(eof, Gx9.pt(F, Rr.mem_new(W.Wz{Hb.BR(d, Lk.rev_onto(zw, []), n, r), out, pos, W.PEnd{}, True{}}, crc, cnt, total, from, eof, seen), kg, g, ss, base, acc, z, lim)) == False{} : Bool}:
  match eof:
    case False{}:
      {==}
    case True{}:
      match F:
        case 0n:
          {==}
        case 1n+(+F1):
          +hNP = Nt.le.lt(Pk.lenn(Lk.rev_onto(zw, [])), Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 4n), Hb.rP(r), Nt.le.addr(Pk.lenn(Lk.rev_onto(zw, [])), 4n), Fwk.FARP(Lk.rev_onto(zw, []), E, r, Pk.lenn(Lk.rev_onto(zw, [])), K, hK, hle))
          +hNE = Arr.BP.lt.trans(Pk.lenn(Lk.rev_onto(zw, [])), Hb.rP(r), E, hNP, PEB(zw, E, r, hi, h33))
          +hNU = Arr.BP.lt.trans(Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 1536n), Nat.add(E, 1536n), Arr.C4.Nat.up(32n, 1n), Gsk.ADDR(Pk.lenn(Lk.rev_onto(zw, [])), E, 1536n, hNE), Arr.BP.lt.trans(Nat.add(E, 1536n), Nat.add(E, 131072n), Arr.C4.Nat.up(32n, 1n), Nt.lt.addl(E, 1536n, 131072n, {==}), hEU))
          TRA(F1, kg, Crc32.fast(out, from, (pos - from : U32), crc), d, hd, h2, zw, hl, n, hn, hN8, dE, hdE, E, hEd, Q, hQ, hMh, hMf, hEU, lim, g, z, K, hK, hNU, r, hi, hle, h33, pos, (cnt + (pos - from : U32) : U32), (total + (pos - from : U32) : U32), Rr.mem_seen(seen, (pos - from : U32)), ss, base, acc)

# Exported: J.FAR for the frame's continuation (the done point after
# mem_new; any drive fuel F, go fuel kg, drive state): a far reader's full
# window (FJ1) or stream end (FE1) in the input's last window never leads
# to done
def FJ(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +zw: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(zw, [])), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(Lk.rev_onto(zw, [])) : Nat}, +hN8: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +hMh: {Nat.is_lt(Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n)), 8n), Nat.add(3n, Nat.add(71n, Nat.add(7n, Sh3.wm(320n))))) == False{} : Bool}, +hMf: {Nat.is_lt(Nat.mul(Nat.sub(E, Nat.add(Pk.lenn(Lk.rev_onto(zw, [])), 8n)), 8n), Nat.add(Fz.N52(8n), Nat.add(Ffl.N80(9n), 200n))) == False{} : Bool}, +hEU: {Nat.is_lt(Nat.add(E, 131072n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +lim: U32, +g: Rr.Gi, +z: List<&2, U32>, +F: Nat, +crc: U32, +cnt: U32, +total: U32, +from: U32, +seen: U32, +kg: Nat, +ss: List<&2, U32>, +base: U64.U64, +acc: List<&2, Dr.Wv>, +eof: Bool)
    -> J.FAR(d, Lk.rev_onto(zw, []), n, E, Q, eof, y => Gx9.pt(F, Rr.mem_new(y, crc, cnt, total, from, eof, seen), kg, g, ss, base, acc, z, lim)):
  S5r.RX{K => hK => r => out => pos => last => hi => hle => h33 => p => k => FJ1(eof, F, d, hd, h2, zw, hl, n, hn, hN8, dE, hdE, E, hEd, Q, hQ, hMh, hMf, hEU, lim, g, z, K, hK, crc, cnt, total, from, seen, kg, ss, base, acc, r, out, pos, last, hi, hle, h33, p, k),
    K => hK => r => out => pos => hi => hle => h33 => FE1(eof, F, d, hd, h2, zw, hl, n, hn, hN8, dE, hdE, E, hEd, Q, hQ, hMh, hMf, hEU, lim, g, z, K, hK, crc, cnt, total, from, seen, kg, ss, base, acc, r, out, pos, hi, hle, h33)}
